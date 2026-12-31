import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# One-step bounds for the face test

The absolute value in the penalty need not preserve the sign of a step.
We keep the exact correction for the change of radius. All scales, costs,
and perturbations are real. The optimization domain is the closed simplex.
-/

noncomputable section

namespace FacetStep

open Real Finset Filter

/-- The paper evaluates this function at nonnegative arguments. We also
use the same formula at signed relative changes larger than -1. -/
def rho (x : ℝ) : ℝ := x - log (1 + x)

/-- Scale ε with arbitrary affine perturbation a s + b. -/
def penalty (ε a b s : ℝ) : ℝ := rho (|s| / ε) + a * s + b

def gradient (ε a s : ℝ) : ℝ := s / (ε * (ε + |s|)) + a

variable {ε B s t a b l : ℝ}

theorem rho_deriv {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt rho (x / (1 + x)) x := by
  have h := hasDerivAt_id' x
  convert h.sub ((h.const_add 1).log hx.ne') using 1
  field_simp

private theorem decreasing {S : Set ℝ} {f : ℝ → ℝ} (hS : Convex ℝ S)
    (h : ∀ x ∈ S, ∃ d, HasDerivAt f d x ∧ d ≤ 0) : AntitoneOn f S := by
  have hd : DifferentiableOn ℝ f S := fun x hx =>
    (h x hx).choose_spec.1.differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos hS hd.continuousOn (hd.mono interior_subset)
  intro x hx
  obtain ⟨d, hder, hsign⟩ := h x (interior_subset hx)
  rw [hder.deriv]
  exact hsign

/-- The cubic remainder decreases even to the left of the origin. -/
theorem rho_remainder :
    AntitoneOn (fun x => rho x - x ^ 2 / 2) (Set.Ioi (-1 : ℝ)) := by
  apply decreasing (convex_Ioi _)
  intro x hx
  have h : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
  refine ⟨_, (rho_deriv h).sub (((hasDerivAt_id' x).pow 2).div_const 2), ?_⟩
  have hid : x / (1 + x) - (↑(2 : ℕ) * x ^ (2 - 1 : ℕ) * 1) / 2 =
      -(x ^ 2) / (1 + x) := by
    norm_num
    field_simp
    ring
  rw [hid]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) h.le

/-- The negative argument is needed for the conjugate bound. -/
theorem rho_neg_le (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) : rho (-a) ≤ a ^ 2 := by
  have hm : AntitoneOn (fun x => x ^ 2 - rho x) (Set.Icc (-(1 / 2 : ℝ)) 0) := by
    apply decreasing (convex_Icc _ _)
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := Set.mem_Icc.mp hx
    have h : 0 < 1 + x := by linarith
    refine ⟨_, ((hasDerivAt_id' x).pow 2).sub (rho_deriv h), ?_⟩
    norm_num
    rw [le_div_iff h]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hx₂ (show 0 ≤ 1 + 2 * x by linarith)]
  have hi := hm (show -a ∈ Set.Icc (-(1 / 2 : ℝ)) 0 from
    ⟨neg_le_neg ha', neg_nonpos.mpr ha⟩) (Set.right_mem_Icc.mpr (by norm_num))
    (neg_nonpos.mpr ha)
  simpa [rho] using hi

/-- Uniform over v ≥ 0, including the endpoint a = 1/2. -/
theorem conjugate_le {v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hv : 0 ≤ v) :
    a * v - rho v ≤ a ^ 2 := by
  have h : 0 < 1 + -a := by linarith
  have k : 0 < 1 + v := by linarith
  apply le_trans _ (rho_neg_le ha ha')
  have ht := log_le_sub_one_of_pos (mul_pos h k)
  rw [log_mul h.ne' k.ne'] at ht
  unfold rho
  linarith

/-- Differentiability at zero follows by joining the two closed half-lines. -/
theorem penalty_deriv (he : 0 < ε) (a b s : ℝ) :
    HasDerivAt (penalty ε a b) (gradient ε a s) s := by
  have hr (hs : 0 ≤ s) :
      HasDerivWithinAt (penalty ε a b) (gradient ε a s) (Set.Ici 0) s := by
    have hu := (hasDerivAt_id' s).div_const ε
    have hd := (rho_deriv (show 0 < 1 + s / ε by positivity)).comp s hu
    have h := (hd.add ((hasDerivAt_id' s).const_mul a)).add_const b
    have hd' : gradient ε a s = s / ε / (1 + s / ε) * (1 / ε) + a * 1 := by
      rw [gradient, abs_of_nonneg hs]
      field_simp
      ring
    rw [hd']
    apply h.hasDerivWithinAt.congr_of_mem _ hs
    intro y hy
    simp only [penalty, abs_of_nonneg (Set.mem_Ici.mp hy), Function.comp_apply]
  have hl (hs : s ≤ 0) :
      HasDerivWithinAt (penalty ε a b) (gradient ε a s) (Set.Iic 0) s := by
    have hu := (hasDerivAt_id' s).neg.div_const ε
    have hn : 0 ≤ -s := neg_nonneg.mpr hs
    have hd := (rho_deriv (show 0 < 1 + -s / ε by positivity)).comp s hu
    have h := (hd.add ((hasDerivAt_id' s).const_mul a)).add_const b
    have hd' : gradient ε a s = -s / ε / (1 + -s / ε) * (-1 / ε) + a * 1 := by
      rw [gradient, abs_of_nonpos hs]
      field_simp
      ring
    rw [hd']
    apply h.hasDerivWithinAt.congr_of_mem _ (Set.mem_Iic.mpr hs)
    intro y hy
    simp only [penalty, abs_of_nonpos (Set.mem_Iic.mp hy), Function.comp_apply]
  rcases lt_trichotomy s 0 with h | h | h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · have h0 := (hl h.le).union (hr h.ge)
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h0
  · exact (hr h.le).hasDerivAt (Ici_mem_nhds h)


private theorem radius_ratio (he : 0 < ε) (s t : ℝ) :
    1 + (|t| - |s|) / (ε + |s|) = (1 + |t| / ε) / (1 + |s| / ε) := by
  field_simp

/-- Exact identity. Dropping the last term before comparing the two
relative changes would lose the sign-crossing case. -/
theorem radial_identity (he : 0 < ε) (a b s t : ℝ) :
    penalty ε a b t - penalty ε a b s - gradient ε a s * (t - s) =
      rho ((|t| - |s|) / (ε + |s|)) +
        ((t - s) ^ 2 - (|t| - |s|) ^ 2) / (2 * ε * (ε + |s|)) := by
  have h : 0 < ε + |s| := by positivity
  have hu : 0 < 1 + |t| / ε := by positivity
  have hv : 0 < 1 + |s| / ε := by positivity
  have hp : (t - s) ^ 2 - (|t| - |s|) ^ 2 = 2 * (|s| * |t| - s * t) := by
    nlinarith only [sq_abs t, sq_abs s]
  have hid : |t| / ε - |s| / ε - s / (ε * (ε + |s|)) * (t - s) =
      (|t| - |s|) / (ε + |s|) + (|s| * |t| - s * t) / (ε * (ε + |s|)) := by
    rw [← sub_div, div_mul_eq_mul_div, ← mul_div_mul_right (|t| - |s|) ε h.ne',
      ← mul_div_mul_left (|t| - |s|) (ε + |s|) he.ne', ← sub_div, ← add_div]
    congr 1
    linarith only [sq_abs s]
  unfold penalty gradient rho
  rw [radius_ratio he, log_div hu.ne' hv.ne', hp, mul_assoc 2 ε,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  linarith only [hid]

/-- The scalar remainder in Section 4, with no ordering or sign
restriction on either endpoint. -/
theorem remainder_lower (he : 0 < ε) (a b s t : ℝ) :
    rho (|t - s| / (ε + |s|)) ≤
      penalty ε a b t - penalty ε a b s - gradient ε a s * (t - s) := by
  let D := ε + |s|
  have hD : 0 < D := by dsimp [D]; positivity
  have hx : (|t| - |s|) / D ∈ Set.Ioi (-1 : ℝ) := by
    rw [Set.mem_Ioi, lt_div_iff hD]
    dsimp [D]
    linarith [abs_nonneg t]
  have hv : |t - s| / D ∈ Set.Ioi (-1 : ℝ) :=
    lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (by positivity)
  have htri := abs_abs_sub_abs_le_abs_sub t s
  have hm := rho_remainder hx hv
    (div_le_div_of_nonneg_right ((le_abs_self _).trans htri) hD.le)
  have hsq : 0 ≤ (t - s) ^ 2 - (|t| - |s|) ^ 2 := by
    simpa only [sq_abs, sub_nonneg] using pow_le_pow_left (abs_nonneg _) htri 2
  have hden : 2 * ε * D ≤ 2 * D ^ 2 := by
    have hED : ε ≤ D := le_add_of_nonneg_right (abs_nonneg s)
    nlinarith [mul_le_mul_of_nonneg_right hED hD.le]
  have hc := div_le_div_of_nonneg_left hsq (by positivity : 0 < 2 * ε * D) hden
  rw [radial_identity he]
  change rho (|t - s| / D) ≤ rho ((|t| - |s|) / D) + _ / (2 * ε * D)
  simp only [div_pow, sq_abs] at hm
  rw [div_mul_eq_div_div_swap, sub_div, sub_div] at hc
  linarith only [hm, hc]

/-- The one-coordinate bound with exactly the normalization of (9). -/
theorem scalar_step (he : 0 < ε) (hB : 0 < B) (a b t : ℝ)
    (hl : |l| * (ε + |s|) ≤ B / 2) :
    l * (t - s) - B * (penalty ε a b t - penalty ε a b s -
      gradient ε a s * (t - s)) ≤ l ^ 2 * (ε + |s|) ^ 2 / B := by
  let D := ε + |s|
  have ha : |l| * D / B ≤ 1 / 2 := by
    rw [div_le_iff hB]
    linarith
  have h := conjugate_le (by positivity) ha
    (by positivity : 0 ≤ |t - s| / D)
  calc
    _ ≤ |l * (t - s)| - B * rho (|t - s| / D) :=
      sub_le_sub (le_abs_self _) (mul_le_mul_of_nonneg_left (remainder_lower he a b s t) hB.le)
    _ = B * (|l| * D / B * (|t - s| / D) - rho (|t - s| / D)) := by
      rw [abs_mul, mul_sub]
      congr 1
      field_simp
      ring
    _ ≤ B * (|l| * D / B) ^ 2 := mul_le_mul_of_nonneg_left h hB.le
    _ = l ^ 2 * (ε + |s|) ^ 2 / B := by
      rw [div_pow, mul_pow, sq_abs]
      change _ = l ^ 2 * D ^ 2 / B
      field_simp
      ring

/-- One cannot replace the cap B/2 by B with the same conclusion. -/
theorem cap_counterexample :
    ∃ t : ℝ, 1 * (t - 0) - 1 * (penalty 1 0 0 t - penalty 1 0 0 0 -
      gradient 1 0 0 * (t - 0)) > 1 ^ 2 * (1 + |(0 : ℝ)|) ^ 2 / 1 := by
  refine ⟨exp 2 - 1, ?_⟩
  have h : 0 ≤ exp 2 - 1 := by linarith [add_one_le_exp (2 : ℝ)]
  simp only [penalty, rho, gradient, abs_of_nonneg h, abs_zero, div_one, zero_mul,
    zero_div, add_zero, show 1 + (exp 2 - 1) = exp 2 by ring, log_exp, log_one]
  linarith


/-! ## Optimization on the closed simplex -/

section Potential

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A vector of coefficients represents a linear form in the weights. -/
def form (x w : I → ℝ) : ℝ := ∑ i, w i * x i

def objective (A : J → I → ℝ) (B : ℝ) (p : ℝ → ℝ) (x w : I → ℝ) : ℝ :=
  form x w - B * ∑ j, p (form (A j) w)

def potential (A : J → I → ℝ) (B : ℝ) (p : ℝ → ℝ) (x : I → ℝ) : ℝ :=
  sSup (objective A B p x '' stdSimplex ℝ I)

/-- Membership is explicit, since IsMaxOn alone does not assert it. -/
def Optimizes (A : J → I → ℝ) (B : ℝ) (p : ℝ → ℝ) (x w : I → ℝ) : Prop :=
  w ∈ stdSimplex ℝ I ∧ IsMaxOn (objective A B p x) (stdSimplex ℝ I) w

variable {A : J → I → ℝ} {x w v u : I → ℝ} {p : ℝ → ℝ}

theorem Optimizes.value (hw : Optimizes A B p x w) :
    potential A B p x = objective A B p x w := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨w, hw.1, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hw.2 hv

theorem exists_optimizer [Nonempty I] (A : J → I → ℝ) (B : ℝ)
    (hp : Continuous p) (x : I → ℝ) : ∃ w, Optimizes A B p x w := by
  classical
  have ne : (stdSimplex ℝ I).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary I)⟩
  have hlin (z : I → ℝ) : Continuous (form z) :=
    continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)
  have hc : Continuous (objective A B p x) :=
    (hlin x).sub (continuous_const.mul (continuous_finset_sum _
      (fun j _ => hp.comp (hlin (A j)))))
  exact (isCompact_stdSimplex I).exists_isMaxOn ne hc.continuousOn

theorem penalty_continuous (he : 0 < ε) (a b : ℝ) : Continuous (penalty ε a b) :=
  continuous_iff_continuousAt.mpr (fun s => (penalty_deriv he a b s).continuousAt)

def segment (w v : I → ℝ) (r : ℝ) : I → ℝ := (1 - r) • w + r • v

theorem segment_zero (w v : I → ℝ) : segment w v 0 = w := by simp [segment]

theorem form_segment (x w v : I → ℝ) (r : ℝ) :
    form x (segment w v r) = form x w + r * (form x v - form x w) := by
  simp only [segment, form, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  ring

theorem form_direction (x w v : I → ℝ) :
    HasDerivAt (fun r => form x (segment w v r)) (form x v - form x w) 0 := by
  simp only [form_segment]
  simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const
    (form x v - form x w)).const_add (form x w)

/-- A one-sided test at the actual maximizer. No interiority or
uniqueness of the maximizer is needed. -/
theorem direction_nonpos (he : 0 < ε) (hw : Optimizes A B (penalty ε a b) x w)
    (hv : v ∈ stdSimplex ℝ I) :
    form x v - form x w - B * ∑ j, gradient ε a (form (A j) w) *
        (form (A j) v - form (A j) w) ≤ 0 := by
  have hj (j : J) : HasDerivAt
      (fun r => penalty ε a b (form (A j) (segment w v r)))
      (gradient ε a (form (A j) w) * (form (A j) v - form (A j) w)) 0 := by
    have h := (penalty_deriv he a b (form (A j) (segment w v 0))).comp 0
      (form_direction (A j) w v)
    rw [segment_zero] at h
    exact h
  have hd := (form_direction x w v).sub
    ((HasDerivAt.sum (u := univ) (fun j _ => hj j)).const_mul B)
  apply le_of_tendsto hd.tendsto_slope_zero_right
  have hevent : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), r ∈ Set.Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsWithin_Ioi ⟨le_rfl, zero_lt_one⟩
  apply hevent.mono
  intro r hr
  have hm : segment w v r ∈ stdSimplex ℝ I :=
    convex_stdSimplex ℝ I hw.1 hv (sub_nonneg.mpr hr.2) hr.1.le (sub_add_cancel _ _)
  change r⁻¹ • (objective A B (penalty ε a b) x (segment w v (0 + r)) -
    objective A B (penalty ε a b) x (segment w v 0)) ≤ 0
  rw [zero_add, segment_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.1.le) (sub_nonpos.mpr (hw.2 hm))

/-- Equation (9). Only the restriction of the form identity to the
simplex is needed. The optimizer is fixed before choosing u and l. -/
theorem potential_step (he : 0 < ε) (hB : 0 < B)
    (hw : Optimizes A B (penalty ε a b) x w)
    (l : J → ℝ)
    (hu : ∀ v ∈ stdSimplex ℝ I, form u v = ∑ j, l j * form (A j) v)
    (hl : ∀ j, |l j| * (ε + |form (A j) w|) ≤ B / 2) :
    potential A B (penalty ε a b) (x + u) ≤
      potential A B (penalty ε a b) x + form u w +
        B⁻¹ * ∑ j, l j ^ 2 * (ε + |form (A j) w|) ^ 2 := by
  haveI : Nonempty I := by
    by_contra h
    haveI : IsEmpty I := not_nonempty_iff.mp h
    simpa using hw.1.2
  obtain ⟨v, hv⟩ := exists_optimizer A B (penalty_continuous he a b) (x + u)
  have hd := direction_nonpos he hw hv.1
  have hs := sum_le_sum (s := univ) (fun j _ =>
    scalar_step he hB a b (form (A j) v) (hl j))
  simp only [sum_sub_distrib, ← mul_sum, ← sum_div] at hs
  have hxu : form (x + u) v = form x v + form u v := by
    simp only [form, Pi.add_apply, mul_add, sum_add_distrib]
  have hdiff : ∑ j, l j * (form (A j) v - form (A j) w) = form u v - form u w := by
    rw [hu v hv.1, hu w hw.1]
    simp only [mul_sub, sum_sub_distrib]
  rw [hdiff] at hs
  rw [hv.value, hw.value, ← div_eq_inv_mul]
  unfold objective
  rw [hxu]
  linarith only [hs, hd]

end Potential

#print axioms FacetStep.penalty_deriv
#print axioms FacetStep.radial_identity
#print axioms FacetStep.remainder_lower
#print axioms FacetStep.conjugate_le
#print axioms FacetStep.scalar_step
#print axioms FacetStep.cap_counterexample
#print axioms FacetStep.exists_optimizer
#print axioms FacetStep.direction_nonpos
#print axioms FacetStep.potential_step

end FacetStep
end
