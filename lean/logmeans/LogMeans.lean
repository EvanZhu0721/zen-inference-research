import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The reverse-match length function

For the function in *Shared inputs* after (12), the curvature factors into
two positive terms. The inequalities at both signs of the argument in
`Real.add_one_lt_exp` suffice to control the factors.
-/

noncomputable section

open Real Set

namespace LogMeans

/-- The length function in the reverse-match construction, with real powers. -/
def f (g x : ℝ) : ℝ :=
  ((exp x - 1) ^ g * (1 - exp (-g * x))) ^ (1 / (1 + g))

/-- Reciprocal of the exponential increment. Only used at positive arguments. -/
def r (t : ℝ) : ℝ := (exp t - 1)⁻¹

variable {g x : ℝ}

private lemma inc_pos (hx : 0 < x) : 0 < exp x - 1 :=
  sub_pos.mpr (one_lt_exp_iff.mpr hx)

/-- The reciprocal and its translate bracket the reciprocal argument. -/
theorem r_bounds (hx : 0 < x) : r x < 1 / x ∧ 1 / x < 1 + r x := by
  have he := inc_pos hx
  have hm := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  rw [Real.exp_neg, ← one_div, lt_div_iff (Real.exp_pos x)] at hm
  unfold r
  rw [← one_div]
  constructor
  · exact one_div_lt_one_div_of_lt hx (by linarith [Real.add_one_lt_exp hx.ne'])
  · have hsum : 1 + 1 / (exp x - 1) = exp x / (exp x - 1) := by
      field_simp
    rw [hsum, div_lt_div_iff hx he]
    linarith

private lemma hasDerivAt_log_inc (hx : 0 < x) :
    HasDerivAt (fun t => log (exp t - 1)) (1 + r x) x := by
  have he := (inc_pos hx).ne'
  apply (((Real.hasDerivAt_exp x).sub_const 1).log he).congr_deriv
  unfold r
  field_simp

theorem hasDerivAt_r (hx : 0 < x) :
    HasDerivAt r (-(r x * (1 + r x))) x := by
  have he := (inc_pos hx).ne'
  apply (((Real.hasDerivAt_exp x).sub_const 1).inv he).congr_deriv
  unfold r
  field_simp
  ring

/-- The two factors that determine the sign of the second derivative. -/
theorem r_diff_bounds (hg : 0 < g) (hx : 0 < x) :
    -1 < r x - g * r (g * x) ∧ r x - g * r (g * x) < g := by
  obtain ⟨h₁, h₂⟩ := r_bounds hx
  obtain ⟨h₃, h₄⟩ := r_bounds (mul_pos hg hx)
  have h₅ := mul_lt_mul_of_pos_left h₃ hg
  have h₆ := mul_lt_mul_of_pos_left h₄ hg
  have heq : g * (1 / (g * x)) = 1 / x := by
    field_simp
  rw [heq] at h₅ h₆
  constructor
  · linarith only [h₂, h₅]
  · linarith only [h₁, h₆]

private def logShape (g x : ℝ) : ℝ :=
  (g * log (exp x - 1) + (log (exp (g * x) - 1) - g * x)) / (1 + g)

private lemma f_eq_exp (hg : 0 < g) (hx : 0 < x) :
    f g x = exp (logShape g x) := by
  have ha := inc_pos hx
  have hb := inc_pos (mul_pos hg hx)
  have hc := Real.exp_pos (g * x)
  have h : 1 - exp (-g * x) = (exp (g * x) - 1) / exp (g * x) := by
    rw [neg_mul, Real.exp_neg, sub_div, div_self hc.ne', one_div]
  have hd := Real.rpow_pos_of_pos ha g
  have he := div_pos hb hc
  rw [f, h, Real.rpow_def_of_pos (mul_pos hd he), Real.log_mul hd.ne' he.ne',
    Real.log_rpow ha, Real.log_div hb.ne' hc.ne', Real.log_exp, logShape, ← mul_div_assoc, mul_one]

theorem f_pos (hg : 0 < g) (hx : 0 < x) : 0 < f g x := by
  rw [f_eq_exp hg hx]
  exact Real.exp_pos _

private lemma hasDerivAt_scale (g x : ℝ) : HasDerivAt (fun t : ℝ => g * t) g x := by
  simpa using (hasDerivAt_id' x).const_mul g

private lemma hasDerivAt_logShape (hg : 0 < g) (hx : 0 < x) :
    HasDerivAt (logShape g) (g * (1 + r x + r (g * x)) / (1 + g)) x := by
  have hlin := hasDerivAt_scale g x
  have h₁ := (hasDerivAt_log_inc hx).const_mul g
  have h₂ := (hasDerivAt_log_inc (mul_pos hg hx)).comp x hlin
  apply ((h₁.add (h₂.sub hlin)).div_const (1 + g)).congr_deriv
  ring

/-- First derivative of the original function on the open positive ray. -/
theorem hasDerivAt_f (hg : 0 < g) (hx : 0 < x) :
    HasDerivAt (f g) (f g x * (g * (1 + r x + r (g * x)) / (1 + g))) x := by
  rw [f_eq_exp hg hx]
  apply (hasDerivAt_logShape hg hx).exp.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact f_eq_exp hg ht

/-- The cancellation in the second derivative is polynomial after clearing
the common denominator. Here `z = f g x`, `a = r x` and `b = r (g * x)`. -/
private lemma factor (hg : 0 < g) (z a b : ℝ) :
    z * (g * (1 + a + b) / (1 + g)) * (g * (1 + a + b) / (1 + g)) +
      z * (g * (-(a * (1 + a)) + -(b * (1 + b)) * g) / (1 + g)) =
    z * g / (1 + g) ^ 2 * (1 + (a - g * b)) * (g - (a - g * b)) := by
  have h : 1 + g ≠ 0 := (add_pos zero_lt_one hg).ne'
  field_simp
  ring

/-- Factored second derivative. Both final factors are positive by
`r_diff_bounds`, even when the two reciprocal increments are large. -/
theorem hasDerivAt_deriv_f (hg : 0 < g) (hx : 0 < x) :
    HasDerivAt (deriv (f g))
      (f g x * g / (1 + g) ^ 2 * (1 + (r x - g * r (g * x))) *
        (g - (r x - g * r (g * x)))) x := by
  have ha := (hasDerivAt_r hx).const_add 1
  have hb := (hasDerivAt_r (mul_pos hg hx)).comp x (hasDerivAt_scale g x)
  have hs := ((ha.add hb).const_mul g).div_const (1 + g)
  have hd := (hasDerivAt_f hg hx).mul hs
  apply (hd.congr_deriv (factor hg (f g x) (r x) (r (g * x)))).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact (hasDerivAt_f hg ht).deriv

theorem deriv2_f_pos (hg : 0 < g) (hx : 0 < x) : 0 < deriv (deriv (f g)) x := by
  rw [(hasDerivAt_deriv_f hg hx).deriv]
  obtain ⟨hl, hu⟩ := r_diff_bounds hg hx
  have h₀ := div_pos (mul_pos (f_pos hg hx) hg) (pow_pos (add_pos zero_lt_one hg) 2)
  exact mul_pos (mul_pos h₀ (by linarith only [hl])) (sub_pos.mpr hu)

/-- The defining formula already gives the endpoint value used after (26). -/
theorem f_zero (hg : 0 < g) : f g 0 = 0 := by
  have hp : 0 < 1 / (1 + g) := one_div_pos.mpr (add_pos zero_lt_one hg)
  rw [f, mul_zero, Real.exp_zero, sub_self, mul_zero, Real.zero_rpow hp.ne']

/-- Continuity at the endpoint only requires positive powers. -/
theorem continuous_f (hg : 0 < g) : Continuous (f g) := by
  have hp : 0 < 1 / (1 + g) := one_div_pos.mpr (add_pos zero_lt_one hg)
  have hu : Continuous (fun t : ℝ => (exp t - 1) ^ g) :=
    (Real.continuous_rpow_const hg.le).comp (Real.continuous_exp.sub continuous_const)
  have hv : Continuous (fun t : ℝ => 1 - exp (-g * t)) :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  exact (Real.continuous_rpow_const hp.le).comp (hu.mul hv)

/-- The closed ray also works. Only its interior needs the derivative bound. -/
theorem strictConvexOn_f_Ici (hg : 0 < g) :
    StrictConvexOn ℝ (Ici (0 : ℝ)) (f g) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ici _) (continuous_f hg).continuousOn
  rw [interior_Ici]
  exact fun _ hx => deriv2_f_pos hg hx

/-- Strict convexity after (12), for every real `g > 0`. -/
theorem strictConvexOn_f (hg : 0 < g) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (f g) :=
  (strictConvexOn_f_Ici hg).subset Ioi_subset_Ici_self (convex_Ioi _)

variable {ι : Type*} {s : Finset ι} {h : ι → ℝ} {D : ℝ}

/-- The uniform Jensen bound and its exact equality case on the closed
simplex. Repetitions among lengths are allowed. The index set is nonempty. -/
theorem jensen_sum_Ici (hg : 0 < g) (hs : s.Nonempty)
    (hh : ∀ j ∈ s, 0 ≤ h j) (hD : ∑ j ∈ s, h j = D) :
    (s.card : ℝ) * f g (D / s.card) ≤ ∑ j ∈ s, f g (h j) ∧
    ((∑ j ∈ s, f g (h j)) = (s.card : ℝ) * f g (D / s.card) ↔
      ∀ j ∈ s, h j = D / s.card) := by
  have hV : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hw : ∀ _j ∈ s, 0 < (s.card : ℝ)⁻¹ := fun _ _ => inv_pos.mpr hV
  have hw1 : ∑ _j ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel hV.ne']
  have havg (u : ι → ℝ) :
      ∑ j ∈ s, (s.card : ℝ)⁻¹ • u j = (∑ j ∈ s, u j) / s.card := by
    rw [← Finset.smul_sum, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hmem : ∀ j ∈ s, h j ∈ Ici (0 : ℝ) := hh
  have hc := strictConvexOn_f_Ici hg
  have hle := hc.convexOn.map_sum_le (fun j hj => (hw j hj).le) hw1 hmem
  have heq := hc.map_sum_eq_iff hw hw1 hmem
  rw [havg h, hD, havg (fun j => f g (h j))] at hle heq
  refine ⟨(le_div_iff' hV).mp hle, ?_⟩
  rw [← heq, eq_div_iff hV.ne', mul_comm, eq_comm]

/-- Original positive-length version, with `V = s.card` and total length `D`. -/
theorem jensen_sum (hg : 0 < g) (hs : s.Nonempty)
    (hh : ∀ j ∈ s, 0 < h j) (hD : ∑ j ∈ s, h j = D) :
    (s.card : ℝ) * f g (D / s.card) ≤ ∑ j ∈ s, f g (h j) ∧
    ((∑ j ∈ s, f g (h j)) = (s.card : ℝ) * f g (D / s.card) ↔
      ∀ j ∈ s, h j = D / s.card) :=
  jensen_sum_Ici hg hs (fun j hj => (hh j hj).le) hD

/-- At order zero the lengths 1 and 2 already violate the strict midpoint
inequality. The positivity condition on the order cannot be weakened to `0 ≤ g`. -/
theorem not_strictConvexOn_f_zero : ¬ StrictConvexOn ℝ (Ioi (0 : ℝ)) (f 0) := by
  intro hc
  have h₁ : (1 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.mpr zero_lt_one
  have h₂ : (2 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.mpr zero_lt_two
  have hw : 0 < (1 : ℝ) / 2 := half_pos zero_lt_one
  have hlt := hc.2 h₁ h₂ one_lt_two.ne hw hw (add_halves 1)
  simp [f] at hlt

end LogMeans

#print axioms LogMeans.deriv2_f_pos
#print axioms LogMeans.f_zero
#print axioms LogMeans.strictConvexOn_f_Ici
#print axioms LogMeans.strictConvexOn_f
#print axioms LogMeans.jensen_sum_Ici
#print axioms LogMeans.jensen_sum
#print axioms LogMeans.not_strictConvexOn_f_zero
