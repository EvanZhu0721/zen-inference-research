import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Distinct ordered pairs and the cost of exclusions

Finite real inequalities for (4) and H in `derivations/shallow-prices.md`.
The pair estimate spends a submass of total q. The deletion estimate uses
the original clipped mass, even when q is smaller.
-/

open Finset
open scoped BigOperators

namespace OrderedPairCost

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each ordered pair of different indices occurs once. -/
def orderedPairs (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, x i * x j

theorem orderedPairs_eq (x : ι → ℝ) :
    orderedPairs x = (∑ i, x i) ^ 2 - ∑ i, (x i) ^ 2 := by
  apply eq_sub_iff_add_eq.mpr
  unfold orderedPairs
  rw [← sum_add_distrib, pow_two, sum_mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_two]
  exact sum_erase_add univ (fun j => x i * x j) (mem_univ i)

theorem orderedPairs_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ orderedPairs x :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hx i) (hx j)

/-- The exact remainder in the first inequality of (4). The diagonal of w
and all off-diagonal products of the residual are retained here. -/
theorem orderedPairs_decomposition (x w : ι → ℝ) :
    orderedPairs x =
      2 * (∑ i, x i) * (∑ i, w i) - (∑ i, w i) ^ 2 - 2 * (∑ i, x i * w i)
        + (∑ i, (w i) ^ 2) + orderedPairs (fun i => x i - w i) := by
  have diag : (∑ i, (x i - w i) ^ 2) =
      (∑ i, (x i) ^ 2) - 2 * (∑ i, x i * w i) + ∑ i, (w i) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [orderedPairs_eq, orderedPairs_eq, sum_sub_distrib, diag]
  ring

/-- Any pointwise minorant w gives the first inequality of (4). -/
theorem orderedPairs_lower {x w : ι → ℝ} (hw : ∀ i, w i ≤ x i) :
    2 * (∑ i, x i) * (∑ i, w i) - (∑ i, w i) ^ 2 - 2 * (∑ i, x i * w i)
      ≤ orderedPairs x := by
  rw [orderedPairs_decomposition x w]
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg (w i)))
    (orderedPairs_nonneg fun i => sub_nonneg.mpr (hw i))

/-- A common coordinate bound on w pays for the excluded diagonal.
The two inequalities are stated separately so the middle term is visible. -/
theorem orderedPairs_bounds {x w : ι → ℝ} {q L : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, w i ≤ x i)
    (hL : ∀ i, w i ≤ L) (hq : ∑ i, w i = q) :
    2 * (∑ i, x i) * q - q ^ 2 - 2 * (∑ i, x i * w i) ≤ orderedPairs x ∧
    2 * (∑ i, x i) * (q - L) - q ^ 2 ≤
      2 * (∑ i, x i) * q - q ^ 2 - 2 * (∑ i, x i * w i) := by
  have hcost : (∑ i, x i * w i) ≤ (∑ i, x i) * L := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hL i) (hx i)
  constructor
  · rw [← hq]
    exact orderedPairs_lower hw
  · linarith only [hcost]

/-- Proportional reduction. Real division by zero yields zero in Lean. -/
def shrink (w : ι → ℝ) (q : ℝ) (i : ι) : ℝ := (q / ∑ j, w j) * w i

/-- No mass is lost beyond the prescribed reduction, even at total zero. -/
theorem shrink_spec {w : ι → ℝ} {q : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hq : 0 ≤ q) (hle : q ≤ ∑ i, w i) :
    (∀ i, 0 ≤ shrink w q i) ∧ (∀ i, shrink w q i ≤ w i) ∧
      ∑ i, shrink w q i = q := by
  have ht : 0 ≤ ∑ i, w i := sum_nonneg' hw
  have hfactor : q / (∑ i, w i) ≤ 1 := by
    rcases ht.eq_or_lt with h | h
    · rw [← h, div_zero]
      exact zero_le_one
    · exact (div_le_one h).mpr hle
  refine ⟨fun i => mul_nonneg (div_nonneg hq ht) (hw i), fun i => ?_, ?_⟩
  · exact mul_le_of_le_one_left (hw i) hfactor
  · unfold shrink
    rw [← mul_sum]
    rcases ht.eq_or_lt with h | h
    · rw [mul_comm, ← h, zero_mul]
      exact le_antisymm hq (hle.trans h.ge)
    · exact div_mul_cancel₀ _ h.ne'

/-- Clipping is applied only on cheap indices. -/
def clip (S : Finset ι) (p x : ι → ℝ) (r : ℝ) (i : ι) : ℝ :=
  if i ∈ S then min (x i) (p i / r) else 0

theorem clip_bounds {S : Finset ι} {p x : ι → ℝ} {r τ : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) (hr : 0 < r)
    (hτ : ∀ i, p i ≤ τ) (i : ι) :
    0 ≤ clip S p x r i ∧ clip S p x r i ≤ x i ∧ clip S p x r i ≤ τ / r := by
  have hcap := div_le_div_of_nonneg_right (hτ i) hr.le
  have hnonneg := div_nonneg (hp i) hr.le
  unfold clip
  split
  · exact ⟨le_min (hx i) hnonneg, min_le_left _ _, (min_le_right _ _).trans hcap⟩
  · exact ⟨le_rfl, hx i, hnonneg.trans hcap⟩

/-- The local inequality survives clipping because the other term is nonnegative. -/
theorem clip_comparison {S : Finset ι} {p x y : ι → ℝ} {r b : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ i ∈ S, p i ≤ r * x i + b * y i) :
    ∀ i ∈ S, p i ≤ r * clip S p x r i + b * y i := by
  intro i hi
  rw [clip, if_pos hi]
  rcases le_total (x i) (p i / r) with hmin | hmin
  · rw [min_eq_left hmin]
    exact h i hi
  · rw [min_eq_right hmin, mul_div_cancel₀ _ hr.ne']
    exact le_add_of_nonneg_right (mul_nonneg hb (hy i))

/-- Exact charge for deletions. Only indices in both S and D can remove
mass from S. The right side still counts y only on surviving cheap indices. -/
theorem deletion_charge {S : Finset ι} {p w y : ι → ℝ} {r b : ℝ}
    (hr : 0 ≤ r) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i ∈ S, p i ≤ r * w i + b * y i) (D : Finset ι) :
    (∑ i ∈ S, p i) - (∑ i ∈ S ∩ D, p i) ≤
      r * (∑ i, w i) + b * (∑ i ∈ S \ D, y i) := by
  rw [← sum_sdiff_eq_sub inter_subset_left, sdiff_inter_self_left]
  calc
    _ ≤ ∑ i ∈ S \ D, (r * w i + b * y i) :=
      sum_le_sum fun i hi => h i (mem_sdiff.mp hi).1
    _ = r * (∑ i ∈ S \ D, w i) + b * (∑ i ∈ S \ D, y i) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := by
      have hw' : (∑ i ∈ S \ D, w i) ≤ ∑ i, w i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hw i
      exact add_le_add (mul_le_mul_of_nonneg_left hw' hr) le_rfl

/-- The positive part in the manuscript, with z the total before shrinking. -/
def H (k : ℕ) (τ r b z : ℝ) : ℝ :=
  max ((1 - ((k : ℝ) + 1) * τ - r * z) / b) 0

/-- The bound holds for any exclusion set of size at most k. No probability
normalization is needed once a lower bound on cheap mass is available. -/
theorem cheap_remainder {S D : Finset ι} {p w y : ι → ℝ} {r b τ : ℝ} {k : ℕ}
    (hr : 0 ≤ r) (hb : 0 < b) (hτ : 0 ≤ τ)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 ≤ y i)
    (hpτ : ∀ i ∈ S, p i ≤ τ) (hS : 1 - τ ≤ ∑ i ∈ S, p i)
    (h : ∀ i ∈ S, p i ≤ r * w i + b * y i) (hD : D.card ≤ k) :
    H k τ r b (∑ i, w i) ≤ ∑ i ∈ S \ D, y i := by
  have hcard : ((S ∩ D).card : ℝ) ≤ (k : ℝ) :=
    Nat.cast_le.mpr ((card_le_card inter_subset_right).trans hD)
  have hcost : (∑ i ∈ S ∩ D, p i) ≤ (k : ℝ) * τ := by
    calc
      _ ≤ ∑ _i ∈ S ∩ D, τ := sum_le_sum fun i hi => hpτ i (mem_inter.mp hi).1
      _ = ((S ∩ D).card : ℝ) * τ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hτ
  apply max_le _ (sum_nonneg' hy)
  apply (div_le_iff hb).mpr
  linarith only [hS, hcost, deletion_charge hr hw h D]

/-- Equation (4) together with the deletion estimate, for an arbitrary
nonnegative cap Q. The intended value of Q is c / u. -/
theorem pair_and_remainder {S : Finset ι} {p x y : ι → ℝ} {r b τ Q : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hτ : 0 ≤ τ) (hQ : 0 ≤ Q)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hpτ : ∀ i, p i ≤ τ) (hS : 1 - τ ≤ ∑ i ∈ S, p i)
    (h : ∀ i ∈ S, p i ≤ r * x i + b * y i) :
    let z := ∑ i, clip S p x r i
    let q := min z Q
    2 * (∑ i, x i) * (q - τ / r) - q ^ 2 ≤ orderedPairs x ∧
    ∀ (k : ℕ) (D : Finset ι), D.card ≤ k → H k τ r b z ≤ ∑ i ∈ univ \ D, y i := by
  let w := clip S p x r
  let q := min (∑ i, w i) Q
  have bounds := clip_bounds (S := S) hp hx hr hpτ
  have hw : ∀ i, 0 ≤ w i := fun i => (bounds i).1
  constructor
  · have hq : 0 ≤ q := le_min (sum_nonneg' hw) hQ
    obtain ⟨_, hsub, hsum⟩ := shrink_spec hw hq (min_le_left _ _)
    have hminor : ∀ i, shrink w q i ≤ x i :=
      fun i => (hsub i).trans (bounds i).2.1
    have hcap : ∀ i, shrink w q i ≤ τ / r :=
      fun i => (hsub i).trans (bounds i).2.2
    obtain ⟨hfirst, hsecond⟩ := orderedPairs_bounds hx hminor hcap hsum
    exact hsecond.trans hfirst
  · intro k D hD
    have hc := clip_comparison hr hb.le hy h
    apply (cheap_remainder hr.le hb hτ hw hy (fun i _ => hpτ i) hS hc hD).trans
    exact sum_le_sum_of_subset_of_nonneg
      (sdiff_subset_sdiff (subset_univ S) (Subset.refl D)) fun i _ _ => hy i

/-- On the complement of S every price is covered by the local cost.
Consequently the total budget controls the missing probability. -/
theorem cheap_weight {S : Finset ι} {price cost : ι → ℝ} {τ : ℝ}
    (hs : 0 < ∑ i, price i) (hc : ∀ i, 0 ≤ cost i)
    (hbudget : (∑ i, cost i) ≤ τ * ∑ i, price i)
    (hexpensive : ∀ i, i ∉ S → price i ≤ cost i) :
    1 - τ ≤ ∑ i ∈ S, price i / (∑ j, price j) := by
  have hmiss : (∑ i ∈ univ \ S, price i) ≤ τ * ∑ i, price i := by
    calc
      _ ≤ ∑ i ∈ univ \ S, cost i :=
        sum_le_sum fun i hi => hexpensive i (mem_sdiff.mp hi).2
      _ ≤ ∑ i, cost i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hc i
      _ ≤ _ := hbudget
  rw [sum_sdiff_eq_sub (subset_univ S)] at hmiss
  rw [← sum_div, le_div_iff hs]
  linarith only [hmiss]

/-- Pass from the comparison on local event masses to its normalized form. -/
theorem normalized_comparison {S : Finset ι} {p a d e : ι → ℝ} {r b : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i ∈ S, 0 < a i)
    (h : ∀ i ∈ S, a i ≤ r * d i + b * e i) :
    ∀ i ∈ S, p i ≤ r * (p i * d i / a i) + b * (p i * e i / a i) := by
  intro i hi
  calc
    p i = p i * a i / a i := (mul_div_cancel_right₀ _ (ha i hi).ne').symm
    _ ≤ p i * (r * d i + b * e i) / a i :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h i hi) (hp i)) (ha i hi).le
    _ = _ := by ring

/-- The normalized conclusions directly from prices, costs and local masses.
This step assumes positive denominators. It does not take a limit at zero. -/
theorem from_prices {price cost a d e : ι → ℝ} {τ r b c u : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hτ : 0 ≤ τ) (hc : 0 ≤ c) (hu : 0 < u)
    (hs : 0 < ∑ i, price i) (hw : ∀ i, 0 ≤ price i)
    (hsmall : ∀ i, price i / (∑ j, price j) ≤ τ)
    (hcost : ∀ i, 0 ≤ cost i) (hbudget : (∑ i, cost i) ≤ τ * ∑ i, price i)
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hlocal : ∀ i, cost i < price i → a i ≤ r * d i + b * e i) :
    let S := univ.filter (fun i => cost i < price i)
    let p := fun i => price i / (∑ j, price j)
    let x := fun i => p i * d i / a i
    let y := fun i => p i * e i / a i
    let z := ∑ i, clip S p x r i
    let q := min z (c / u)
    2 * (∑ i, x i) * (q - τ / r) - q ^ 2 ≤ orderedPairs x ∧
    ∀ (k : ℕ) (D : Finset ι), D.card ≤ k → H k τ r b z ≤ ∑ i ∈ univ \ D, y i := by
  let S := univ.filter (fun i => cost i < price i)
  let p := fun i => price i / (∑ j, price j)
  have hp : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw i) hs.le
  have hS : 1 - τ ≤ ∑ i ∈ S, p i := by
    apply cheap_weight hs hcost hbudget
    intro i hi
    exact le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ i, h⟩)
  have hlin : ∀ i ∈ S, a i ≤ r * d i + b * e i :=
    fun i hi => hlocal i (mem_filter.mp hi).2
  exact pair_and_remainder hr hb hτ (div_nonneg hc hu.le) hp
    (fun i => div_nonneg (mul_nonneg (hp i) (hd i)) (ha i).le)
    (fun i => div_nonneg (mul_nonneg (hp i) (he i)) (ha i).le)
    hsmall hS (normalized_comparison hp (fun i _ => ha i) hlin)

/-- Replacing z by q in H would fail even with the manuscript constants
and the stronger local comparison. All mass can be supplied by x alone.
Only the cardinality of the finite type enters the calculation. -/
theorem shrinking_breaks_H :
    let τ : ℝ := 1 / 65536
    let r : ℝ := 37 / 100
    let b : ℝ := 74 / 100
    let u : ℝ := 11 / 8
    let c := 1 + u * τ / r
    let p : Fin 65536 → ℝ := fun _ => τ
    let x : Fin 65536 → ℝ := fun _ => τ / ((1 - τ) * r)
    let y : Fin 65536 → ℝ := fun _ => 0
    let z := ∑ i, clip univ p x r i
    let q := min z (c / u)
    (∑ i, p i) = 1 ∧
    (∀ i, 0 ≤ p i ∧ p i ≤ τ ∧ 0 ≤ x i ∧ 0 ≤ y i ∧
      p i ≤ (1 - τ) * (r * x i + b * y i)) ∧
    H 64 τ r b z = 0 ∧ (∑ i, y i) < H 64 τ r b q := by
  intro τ r b u c p x y z q
  have hz : z = 1 / r := by
    have heq : ∀ i, clip univ p x r i = τ / r := by
      intro i
      rw [clip, if_pos (mem_univ i), min_eq_right]
      norm_num [x, p, τ, r]
    simp only [z, heq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [τ, r]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [p, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [τ]
  · intro i
    norm_num [x, p, y, τ, r, b]
  · rw [H, hz, max_eq_right]
    norm_num [τ, r, b]
  · apply lt_of_lt_of_le _ (le_max_left _ _)
    have hq : q = c / u := by
      change min z (c / u) = _
      rw [hz, min_eq_right]
      norm_num [c, u, τ, r]
    rw [show (∑ i, y i) = 0 from sum_const_zero, hq]
    norm_num [c, u, τ, r, b]

end

#print axioms orderedPairs_decomposition
#print axioms orderedPairs_bounds
#print axioms shrink_spec
#print axioms clip_comparison
#print axioms cheap_remainder
#print axioms pair_and_remainder
#print axioms from_prices
#print axioms shrinking_breaks_H

end OrderedPairCost
