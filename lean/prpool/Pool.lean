import Promise

/-! Pooling the residual means and the absolute rectangle differences.
Each independent edge supplies just one endpoint. The joint law of its
two endpoints can depend on the color. -/

noncomputable section
open Finset

namespace Matched.Promise

variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]
variable {π R : Y → I → J → ℝ} {t D : ℝ}

namespace Pool

/-- Integrate a test of a single projection of an edge. -/
def marginal {X A : Type} [Fintype X] (p : X → ℝ) (u : X → A) (f : A → ℝ) : ℝ :=
  ∑ x, p x * f (u x)

theorem rows (hc : Common π) (y z : Y) :
    marginal (weights π y) Prod.fst = marginal (weights π z) Prod.fst := by
  funext f
  unfold marginal
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [weights, ← sum_mul, hc.2.2.1 y z]

theorem columns (hc : Common π) (y z : Y) :
    marginal (weights π y) Prod.snd = marginal (weights π z) Prod.snd := by
  funext f
  unfold marginal
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
  conv_rhs => rw [sum_comm]
  simp only [weights, ← sum_mul, hc.2.2.2 y z]

/-- Two independent edges suffice for any cell test. -/
theorem average_eq (hc : Common π) (y z : Y) (A : I → J → ℝ) :
    average (weights π y) (fun a b => A a.1 b.2) =
    average (weights π z) (fun a b => A a.1 b.2) := by
  let E (u : Y) := marginal (weights π u) Prod.fst fun i =>
    marginal (weights π u) Prod.snd (A i)
  change E y = E z
  simp only [E, rows hc y z, columns hc y z]

/-- For a rectangle the first two edges supply rows and the last two
supply columns. The entire absolute difference is inside the expectation. -/
theorem variation_eq (hc : Common π) (y z : Y) (A : I → J → ℝ) :
    variation (weights π y) (fun a b => A a.1 b.2) =
    variation (weights π z) (fun a b => A a.1 b.2) := by
  let E (u : Y) :=
    marginal (weights π u) Prod.fst fun i =>
    marginal (weights π u) Prod.fst fun i' =>
    marginal (weights π u) Prod.snd fun j =>
    marginal (weights π u) Prod.snd fun j' =>
      |A i j + A i' j' - A i j' - A i' j|
  change E y = E z
  simp only [E, rows hc y z, columns hc y z]

variable {X : Type} [Fintype X]

/-- Move the color sum through one draw with a fixed law. -/
theorem sum_draw (p : X → ℝ) (F : Y → X → ℝ) :
    (∑ y, ∑ x, p x * F y x) = ∑ x, p x * ∑ y, F y x := by
  rw [sum_comm]
  simp only [mul_sum]

theorem draw_le {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1)
    ⦃F : X → ℝ⦄ ⦃b : ℝ⦄ (hb : ∀ x, F x ≤ b) : (∑ x, p x * F x) ≤ b := by
  calc
    _ ≤ ∑ x, p x * b := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x) (hp x)
    _ = b := by rw [← sum_mul, hm, one_mul]

end Pool

variable [Nonempty Y]

/-- Every color keeps its own residual kernel. After replacing the drawing
law by a fixed plan, the cellwise total integrates to the same constant. -/
theorem Witness.average_sum (h : Witness π R t D) :
    (∑ y, average (weights π y) (kernel R y)) = t := by
  obtain ⟨z⟩ := ‹Nonempty Y›
  calc
    _ = ∑ y, average (weights π z) (kernel R y) :=
      sum_congr rfl fun y _ => Pool.average_eq h.common y z (R y)
    _ = t := by
      unfold average
      simp_rw [Pool.sum_draw (weights π z), kernel, h.total, ← sum_mul,
        (h.perColor z).mass, one_mul]

/-- Pool all colors on a single random rectangle before applying the
pointwise bound on the sum of absolute alternating differences. -/
theorem Witness.variation_sum (h : Witness π R t D) :
    (∑ y, variation (weights π y) (kernel R y)) ≤ 4 * D := by
  obtain ⟨z⟩ := ‹Nonempty Y›
  calc
    _ = ∑ y, variation (weights π z) (kernel R y) :=
      sum_congr rfl fun y _ => Pool.variation_eq h.common y z (R y)
    _ ≤ 4 * D := by
      unfold variation
      simp_rw [Pool.sum_draw (weights π z)]
      have bound := Pool.draw_le (h.perColor z).nonneg (h.perColor z).mass
      exact bound fun a => bound fun b => bound fun c => bound fun d =>
        h.alternation a b c d

/-- A witness need not give the same law on four whole edges. Compare
the probability that all four independent edges are (false, false). -/
theorem Pool.distinct_joint :
    ∃ π : Bool → Bool → Bool → ℝ, Witness π (fun _ _ _ => 0) 0 0 ∧
      (weights π false (false, false)) ^ 4 ≠ (weights π true (false, false)) ^ 4 := by
  let π : Bool → Bool → Bool → ℝ := fun y i j => if (i == j) = y then 1 / 2 else 0
  have row (y i : Bool) : (∑ j, π y i j) = 1 / 2 := by
    cases y <;> cases i <;> simp [π, Fintype.sum_bool]
  have col (y j : Bool) : (∑ i, π y i j) = 1 / 2 := by
    cases y <;> cases j <;> simp [π, Fintype.sum_bool]
  have hc : Common π := by
    refine ⟨?_, ?_, fun y z i => (row y i).trans (row z i).symm,
      fun y z j => (col y j).trans (col z j).symm⟩
    · intro y i j
      dsimp [π]
      split <;> norm_num
    · intro y
      simp_rw [row]
      norm_num [Fintype.sum_bool]
  refine ⟨π, ⟨hc, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · intro y
    refine ⟨fun a => hc.1 y a.1 a.2, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.sum_prod_type]
      exact hc.2.1 y
    all_goals simp [kernel]
  · simp [cross, kernel]
  · norm_num [weights, π]

#print axioms Pool.distinct_joint
#print axioms Witness.average_sum
#print axioms Witness.variation_sum

end Matched.Promise
