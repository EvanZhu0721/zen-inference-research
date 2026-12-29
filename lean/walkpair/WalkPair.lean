import Common

/-!
One simultaneous step of two walks on opposite sides of a bipartite graph.
The states record the row and column at a given time. Exchanging their
columns recovers the two edges, both written in row-column order.
-/

noncomputable section
open Finset

namespace Matched
namespace WalkPair

variable {I J : Type} [Fintype I] [Fintype J]

/-- The joint weight of the two states at successive times. -/
def cross (p : I → J → ℝ) (a b : I × J) : ℝ :=
  p a.1 b.2 * p b.1 a.2

/-- Within a single time slice the row and column have product law. -/
def product (p : I → J → ℝ) (a : I × J) : ℝ :=
  (∑ j, p a.1 j) * (∑ i, p i a.2)

theorem symmetric (p : I → J → ℝ) (a b : I × J) :
    cross p a b = cross p b a := mul_comm _ _

theorem marginal (p : I → J → ℝ) (a : I × J) :
    (∑ b, cross p a b) = product p a := by
  simp only [Fintype.sum_prod_type, cross, product, ← sum_mul, ← mul_sum]

/-- Every test of the two crossed edges has the same sum as under two
independent draws. The change of variables is its own inverse. -/
theorem joint (p : I → J → ℝ) (f : I × J → I × J → ℝ) :
    (∑ a, ∑ b, cross p a b * f (a.1, b.2) (b.1, a.2)) =
      ∑ u : I × J, ∑ v : I × J, p u.1 u.2 * p v.1 v.2 * f u v := by
  let exchange (x : (I × J) × (I × J)) := ((x.1.1, x.2.2), (x.2.1, x.1.2))
  let e : (I × J) × (I × J) ≃ (I × J) × (I × J) :=
    ⟨exchange, exchange, fun _ => rfl, fun _ => rfl⟩
  have h := e.sum_comp (fun x => p x.1.1 x.1.2 * p x.2.1 x.2.2 * f x.1 x.2)
  simp only [Fintype.sum_prod_type (α₁ := I × J) (α₂ := I × J)] at h
  exact h

/-- For a probability plan, consecutive states are independent exactly when
the plan itself factors. Testing the diagonal already forces this. -/
theorem state_independence_iff (p : I → J → ℝ) (hn : ∀ i j, 0 ≤ p i j) :
    (∀ a b, cross p a b = product p a * product p b) ↔
      ∀ i j, p i j = product p (i, j) := by
  constructor
  · intro h i j
    have hprod : 0 ≤ product p (i, j) :=
      mul_nonneg (sum_nonneg fun k _ => hn i k) (sum_nonneg fun k _ => hn k j)
    exact (mul_self_inj_of_nonneg (hn i j) hprod).mp (h (i, j) (i, j))
  · intro h a b
    unfold cross
    rw [h a.1 b.2, h b.1 a.2]
    simp only [product]
    ac_rfl

theorem edge_cost (p c : I → J → ℝ) (hp : (∑ i, ∑ j, p i j) = 1) :
    (∑ a, ∑ b, cross p a b * c a.1 b.2) = ∑ i, ∑ j, p i j * c i j := by
  have mass : (∑ v : I × J, p v.1 v.2) = 1 := by
    rw [Fintype.sum_prod_type]
    exact hp
  calc
    _ = ∑ u : I × J, ∑ v : I × J, p u.1 u.2 * p v.1 v.2 * c u.1 u.2 :=
      joint p (fun u _ => c u.1 u.2)
    _ = ∑ u : I × J, p u.1 u.2 * c u.1 u.2 := by
      simp only [← sum_mul, ← mul_sum, mass, mul_one]
    _ = _ := Fintype.sum_prod_type

/-- Reversing time preserves the weighted sum of any function of the states. -/
theorem reverse_sum (p : I → J → ℝ) (f : I × J → I × J → ℝ) :
    (∑ a, ∑ b, cross p a b * f b a) = ∑ a, ∑ b, cross p a b * f a b := by
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [symmetric p a b]

/-- Replace the two within-time pairings by the two walk edges. -/
theorem cost_change (p c : I → J → ℝ) (hp : (∑ i, ∑ j, p i j) = 1) :
    (∑ a, ∑ b, cross p a b * (c a.1 b.2 + c b.1 a.2 - c a.1 a.2 - c b.1 b.2)) =
      2 * ((∑ i, ∑ j, p i j * c i j) - ∑ a, product p a * c a.1 a.2) := by
  have base : (∑ a, ∑ b, cross p a b * c a.1 a.2) =
      ∑ a, product p a * c a.1 a.2 := by
    simp only [← sum_mul, marginal]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [reverse_sum p (fun a b => c a.1 b.2), reverse_sum p (fun a _ => c a.1 a.2),
    edge_cost p c hp, base, sub_sub, two_mul, two_mul]

end WalkPair

open WalkPair

/-- All labels couple the same two state marginals. Costs may be signed. -/
theorem pair_kernel {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] [Nonempty Y]
    (w c : Y → I → J → ℝ) (hw : Common w) :
    ∃ (μ : I × J → ℝ) (g : Y → I × J → I × J → ℝ),
      (∀ a, 0 ≤ μ a) ∧ (∑ a, μ a = 1) ∧ (∀ y a b, 0 ≤ g y a b) ∧
      (∀ y a, ∑ b, g y a b = μ a) ∧ (∀ y b, ∑ a, g y a b = μ b) ∧
      ∀ y, (∑ a, ∑ b, g y a b * (c y a.1 b.2 + c y b.1 a.2 - c y a.1 a.2 - c y b.1 b.2)) =
        2 * ((∑ i, ∑ j, w y i j * c y i j) - ∑ a : I × J, μ a * c y a.1 a.2) := by
  obtain ⟨z⟩ := ‹Nonempty Y›
  obtain ⟨hn, hm, hr, hs⟩ := hw
  let μ := product (w z)
  have same (y : Y) : product (w y) = μ := by
    funext a
    unfold product
    rw [hr y z a.1, hs y z a.2]
    rfl
  have row (y : Y) (a : I × J) : (∑ b, cross (w y) a b) = μ a := by
    rw [marginal, same]
  have pos (y : Y) (a b : I × J) : 0 ≤ cross (w y) a b :=
    mul_nonneg (hn y a.1 b.2) (hn y b.1 a.2)
  refine ⟨μ, fun y => cross (w y), ?_, ?_, pos, row, ?_, ?_⟩
  · intro a
    rw [← row z a]
    exact sum_nonneg fun b _ => pos z a b
  · have total := edge_cost (w z) (fun _ _ => 1) (hm z)
    simpa only [mul_one, row, hm] using total
  · intro y b
    simp_rw [symmetric (w y) _ b]
    exact row y b
  · intro y
    rw [← same y]
    exact cost_change (w y) (c y) (hm y)

#print axioms WalkPair.joint
#print axioms WalkPair.state_independence_iff
#print axioms pair_kernel

end Matched
