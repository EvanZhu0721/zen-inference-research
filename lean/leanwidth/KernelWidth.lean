import CutKernel
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Width and the cost of a single device

All sums run over the original alphabet. A symbol with two zero entries
has zero mixture mass and width zero by Lean's convention for division.
-/

open Finset

namespace Switch.Cut

variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]

private theorem gap_le_mass (e : Device Z) (z : Z) :
    |e.a z - e.b z| ≤ e.a z + e.b z := by
  rw [abs_le]
  constructor <;> linarith [e.ha.nn z, e.hb.nn z]

theorem width_bounds (e : Device Z) (z : Z) : 0 ≤ width e z ∧ width e z ≤ 1 := by
  have h := add_nonneg (e.ha.nn z) (e.hb.nn z)
  exact ⟨div_nonneg (abs_nonneg _) h, div_le_one_of_le (gap_le_mass e z) h⟩

private theorem one_add_width_pos (e : Device Z) (z : Z) : 0 < 1 + width e z :=
  add_pos_of_pos_of_nonneg one_pos (width_bounds e z).1

theorem mu_nn (e : Device Z) (z : Z) : 0 ≤ mu e z :=
  div_nonneg (add_nonneg (e.ha.nn z) (e.hb.nn z)) zero_le_two

theorem mu_total (e : Device Z) : ∑ z, mu e z = 1 := by
  unfold mu
  rw [← sum_div, sum_add_distrib, e.ha.total, e.hb.total]
  norm_num

/-- Recover the gap without cancelling a possibly zero mixture mass. -/
private theorem gap_eq (e : Device Z) (z : Z) :
    |e.a z - e.b z| = 2 * (mu e z * width e z) := by
  rw [← mul_assoc, mu, mul_div_cancel₀ _ two_ne_zero]
  by_cases h : e.a z + e.b z = 0
  · rw [h, zero_mul]
    exact le_antisymm ((gap_le_mass e z).trans_eq h) (abs_nonneg _)
  · exact (mul_div_cancel₀ _ h).symm

/-- The positive-part convention for TV agrees with half the sum of gaps. -/
theorem variation_def (e : Device Z) : variation e = Switch.Repeat.tv e.a e.b := by
  have term (z : Z) : mu e z * width e z =
      max (e.a z - e.b z) 0 - (e.a z - e.b z) / 2 := by
    have h := gap_eq e z
    rcases le_total 0 (e.a z - e.b z) with hle | hle
    · rw [max_eq_left hle]
      rw [abs_of_nonneg hle] at h
      linarith
    · rw [max_eq_right hle]
      rw [abs_of_nonpos hle] at h
      linarith
  unfold variation Switch.Repeat.tv
  simp_rw [term]
  rw [sum_sub_distrib, ← sum_div, sum_sub_distrib, e.ha.total, e.hb.total,
    sub_self, zero_div, sub_zero]

private theorem max_eq_mass (e : Device Z) (z : Z) :
    max (e.a z) (e.b z) = mu e z * (1 + width e z) := by
  have hgap : mu e z * width e z = |e.a z - e.b z| / 2 := by linarith [gap_eq e z]
  rw [mul_add, mul_one, hgap]
  unfold mu
  rcases le_total (e.b z) (e.a z) with h | h
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring

/-- The denominator in the cut cost is the larger entry, including at a tie. -/
private theorem B_eq_sum (e : Device Z) :
    B e = ∑ z, mu e z * C (width e z) := by
  rw [B, sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [← sq_abs, gap_eq, max_eq_mass, C]
  by_cases hm : mu e z = 0
  · simp [hm]
  · field_simp [hm, (one_add_width_pos e z).ne']
    ring

/-- Exact tangent remainder at an arbitrary nonnegative reference width. -/
private theorem C_tangent {w d : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d) :
    C w = C d + (2*d*(2+d)/(1+d)^2) * (w - d) +
      2 * (w - d)^2 / ((1+d)^2 * (1+w)) := by
  have hw' := add_pos_of_pos_of_nonneg one_pos hw
  have hd' := add_pos_of_pos_of_nonneg one_pos hd
  unfold C
  field_simp [hw'.ne', hd'.ne']
  ring

/-- The reference may differ from the variation of this particular device. -/
theorem B_decomp (e : Device Z) {d : ℝ} (hd : 0 ≤ d) :
    B e = C d + (2*d*(2+d)/(1+d)^2) * (variation e - d) + defect e d := by
  have term (z : Z) : mu e z * C (width e z) =
      mu e z * C d + (2*d*(2+d)/(1+d)^2) * (mu e z * width e z - mu e z * d) +
      mu e z * (2 * (width e z - d)^2 / ((1+d)^2 * (1 + width e z))) := by
    rw [C_tangent (width_bounds e z).1 hd]
    ring
  rw [B_eq_sum]
  simp_rw [term]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib,
    ← sum_mul, mu_total, one_mul, one_mul]
  rfl

private theorem defect_term_nn (e : Device Z) (d : ℝ) (z : Z) :
    0 ≤ mu e z * (2 * (width e z - d)^2 / ((1+d)^2 * (1 + width e z))) :=
  mul_nonneg (mu_nn e z) (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (one_add_width_pos e z).le))

theorem defect_nn (e : Device Z) (d : ℝ) : 0 ≤ defect e d :=
  sum_nonneg fun z _ => defect_term_nn e d z

/-- A common null has zero cost for every reference, even when its width
differs from the reference. Keep the mass factor on both sides. -/
private theorem defect_term_zero (e : Device Z) {d : ℝ} (hd : 0 ≤ d) (z : Z) :
    mu e z * (2 * (width e z - d)^2 / ((1+d)^2 * (1 + width e z))) = 0 ↔
      |e.a z - e.b z| = d * (e.a z + e.b z) := by
  have hd' := add_pos_of_pos_of_nonneg one_pos hd
  have hden := mul_pos (pow_pos hd' 2) (one_add_width_pos e z)
  have mass : e.a z + e.b z = 2 * mu e z := by unfold mu; ring
  rw [gap_eq, mass]
  conv_rhs => rw [← sub_eq_zero]
  rw [show
      2 * (mu e z * width e z) - d * (2 * mu e z) =
      2 * (mu e z * (width e z - d)) by ring]
  simp only [mul_eq_zero, div_eq_zero_iff, hden.ne', two_ne_zero, false_or, or_false,
    sq_eq_zero_iff]

theorem defect_zero (e : Device Z) {d : ℝ} (hd : 0 ≤ d) :
    defect e d = 0 ↔ Switch.Repeat.Refines e.a e.b d := by
  unfold defect Switch.Repeat.Refines
  rw [sum_eq_zero_iff_of_nonneg (fun z _ => defect_term_nn e d z)]
  simp only [mem_univ, forall_true_left, defect_term_zero e hd]

/-- The second inequality in (4) of the cut proof, with equality also
covered at both endpoints of the variation interval. -/
theorem B_width_minimum (e : Device Z) :
    C (variation e) ≤ B e ∧
      (B e = C (variation e) ↔ Switch.Repeat.Refines e.a e.b (variation e)) := by
  have hv : 0 ≤ variation e :=
    sum_nonneg fun z _ => mul_nonneg (mu_nn e z) (width_bounds e z).1
  rw [B_decomp e hv, sub_self, mul_zero, add_zero, le_add_iff_nonneg_right,
    ← defect_zero e hv]
  exact ⟨defect_nn e _, by simp⟩

private theorem scaled_defect (e : Device Z) {d : ℝ} (hd : 0 ≤ d) :
    (1+d)^2/2 * defect e d = ∑ z, mu e z * ((width e z - d)^2 / (1 + width e z)) := by
  rw [defect, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have hd' := add_pos_of_pos_of_nonneg one_pos hd
  field_simp [hd'.ne', (one_add_width_pos e z).ne']
  ring

/-- The mixture mean square about a reference width controls the defect
in both directions. No common alphabet across sites is needed. -/
theorem defect_moment_bounds (e : Device Z) {d : ℝ} (hd : 0 ≤ d) :
    (∑ z, mu e z * (width e z - d)^2) ≤ (1+d)^2 * defect e d ∧
      (1+d)^2 * defect e d ≤ 2 * ∑ z, mu e z * (width e z - d)^2 := by
  have scaled : (1+d)^2 * defect e d =
      2 * ∑ z, mu e z * ((width e z - d)^2 / (1 + width e z)) := by
    rw [← scaled_defect e hd]
    ring
  rw [scaled, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun z _ => ?_
    rw [mul_left_comm, ← mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (mu_nn e z)
    rw [le_div_iff (one_add_width_pos e z), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(width_bounds e z).2]) (sq_nonneg _)
  · refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (mu_nn e z)) zero_le_two
    exact div_le_self (sq_nonneg _) (le_add_of_nonneg_right (width_bounds e z).1)

/-- Weighted Cauchy–Schwarz with a positive scale. Only the scale occurs
as a divisor, so the weights themselves may vanish. -/
private theorem weighted_cs (m r f : Z → ℝ) (hm : ∀ z, 0 ≤ m z) (hr : ∀ z, 0 < r z) :
    (∑ z, m z * f z)^2 ≤ (∑ z, m z * r z) * ∑ z, m z * (f z ^ 2 / r z) := by
  let u (z : Z) := Real.sqrt (m z / r z)
  have hu (z : Z) : u z ^ 2 = m z / r z := Real.sq_sqrt (div_nonneg (hm z) (hr z).le)
  have hxy (z : Z) : u z * r z * (u z * f z) = m z * f z := by
    rw [mul_mul_mul_comm, ← sq, hu, ← mul_assoc, div_mul_cancel₀ _ (hr z).ne']
  have hx (z : Z) : (u z * r z)^2 = m z * r z := by
    rw [mul_pow, hu, sq (r z), ← mul_assoc, div_mul_cancel₀ _ (hr z).ne']
  have hy (z : Z) : (u z * f z)^2 = m z * (f z ^ 2 / r z) := by
    rw [mul_pow, hu, div_mul_eq_mul_div, mul_div_assoc]
  simpa only [hxy, hx, hy] using
    sum_mul_sq_le_sq_mul_sq univ (fun z => u z * r z) (fun z => u z * f z)

/-- The first factor uses the device's own variation, even when the
reference width is the average across other devices as well. -/
theorem deviation_cs (e : Device Z) {d : ℝ} (hd : 0 ≤ d) :
    (deviation e d)^2 ≤ (1+variation e) * ((1+d)^2/2) * defect e d := by
  have h := weighted_cs (mu e) (fun z => 1 + width e z)
    (fun z => |width e z - d|) (mu_nn e) (one_add_width_pos e)
  have total : (∑ z, mu e z * (1 + width e z)) = 1 + variation e := by
    simp only [mul_add, mul_one, sum_add_distrib, mu_total, variation]
  simp only [sq_abs] at h
  rw [total, ← scaled_defect e hd, ← mul_assoc] at h
  exact h

/-- Replacing the local variation in the first factor of deviation_cs by d
fails at a perfectly revealing device for every reference below one. -/
theorem deviation_reference_counterexample {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1) :
    let e := flip 1 zero_le_one le_rfl
    (1+d) * ((1+d)^2/2) * defect e d < (deviation e d)^2 := by
  intro e
  rw [mul_assoc, scaled_defect e hd]
  have hgap := sub_pos.mpr hd1
  norm_num [e, flip, deviation, Fintype.sum_bool, mu, width, Switch.Repeat.bern,
    abs_of_pos hgap]
  nlinarith [pow_pos hgap 3]

#print axioms variation_def
#print axioms width_bounds
#print axioms mu_nn
#print axioms mu_total
#print axioms B_decomp
#print axioms defect_nn
#print axioms defect_zero
#print axioms deviation_cs
#print axioms B_width_minimum
#print axioms defect_moment_bounds
#print axioms deviation_reference_counterexample

end Switch.Cut
