import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.Linarith

open MeasureTheory Filter

namespace ClosedSimplex

noncomputable def edgeCost (z x m : ℝ) : ℝ :=
  if z = 0 then m - x ^ 2 else 0

theorem trivial (z x : ℝ) : edgeCost z x (x ^ 2) = 0 := by
  simp [edgeCost]

theorem monotone (z x a b : ℝ) (h : a ≤ b) :
    edgeCost z x a ≤ edgeCost z x b := by
  unfold edgeCost
  split
  · exact sub_le_sub_right h _
  · exact le_rfl

theorem nonneg (z x m : ℝ) (h : x ^ 2 ≤ m) : 0 ≤ edgeCost z x m := by
  rw [← trivial z x]
  exact monotone z x (x ^ 2) m h

-- Conditional moments z = E[q₃], x = E[q₁], m = E[q₁²] at the interim signals.
theorem twoStep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (z x m : Ω → ℝ)
    (hz : 0 ≤ᵐ[μ] z) (hvar : ∀ᵐ i ∂μ, x i ^ 2 ≤ m i)
    (hzi : Integrable z μ) (hmi : Integrable m μ)
    (hxi : Integrable (fun i => x i ^ 2) μ) :
    edgeCost (∫ i, z i ∂μ) (∫ i, x i ∂μ) (∫ i, m i ∂μ) ≤
      edgeCost (∫ i, z i ∂μ) (∫ i, x i ∂μ) (∫ i, x i ^ 2 ∂μ) +
      ∫ i, edgeCost (z i) (x i) (m i) ∂μ := by
  by_cases h : (∫ i, z i ∂μ) = 0
  · have hzero := (integral_eq_zero_iff_of_nonneg_ae hz hzi).mp h
    have eq : (∫ i, edgeCost (z i) (x i) (m i) ∂μ) =
        (∫ i, m i ∂μ) - ∫ i, x i ^ 2 ∂μ := by
      rw [← integral_sub hmi hxi]
      apply integral_congr_ae
      filter_upwards [hzero] with i hi
      have hzi' : z i = 0 := hi
      simp only [edgeCost, if_pos hzi']
    rw [eq]
    simp only [edgeCost, if_pos h]
    linarith
  · have hpos : 0 ≤ ∫ i, edgeCost (z i) (x i) (m i) ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hvar] with i hi
      exact nonneg _ _ _ hi
    rw [edgeCost, if_neg h, edgeCost, if_neg h, zero_add]
    exact hpos

-- The five potential values are at e₁, e₂, e₃, their first-pair mean, and the uniform prior.
theorem quarterGap (a b c pair uniform : ℝ)
    (convex : uniform ≤ (2 * pair + c) / 3)
    (dominated : (a + b + c) / 3 - uniform ≤ edgeCost (1 / 3) (1 / 3) (1 / 3)) :
    (a + b) / 2 - pair + 1 / 4 ≤ edgeCost 0 (1 / 2) (1 / 2) := by
  norm_num [edgeCost] at dominated ⊢
  linarith

theorem positiveVariant (a b c pair uniform ε : ℝ)
    (convex : uniform ≤ (2 * pair + c) / 3)
    (dominated : (a + b + c) / 3 - uniform ≤ ε * (2 / 3))
    (hε : ε < 1 / 2) :
    (a + b) / 2 - pair < edgeCost 0 (1 / 2) (1 / 2) + ε * (1 / 2) := by
  norm_num [edgeCost]
  linarith

set_option linter.hashCommand false in
#print axioms twoStep
set_option linter.hashCommand false in
#print axioms quarterGap
set_option linter.hashCommand false in
#print axioms positiveVariant

end ClosedSimplex
