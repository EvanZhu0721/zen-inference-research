import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Real.Sign
import Mathlib.Tactic.Linarith

/-!
# A power potential under an arbitrary binary prior

The two inequalities in (3) of `derivations/sharp-alphabet-loss.md`.
All powers with parameter p or q are real powers. Finite sums represent
expectations, including atoms of zero mass.
-/

namespace ShPrior

noncomputable section

open Real
open scoped BigOperators

/-- The odd extension, with value zero at the origin even for q = 0. -/
def signedPow (q x : ℝ) : ℝ := Real.sign x * |x| ^ q

/-- The derivative for p > 1. At p = 1 we select sign(0) = 0. -/
def tangent (p x : ℝ) : ℝ := p * signedPow (p - 1) x

variable {p q x y : ℝ}

private lemma sign_bound (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

private lemma signed_nonneg_ray (hq : 0 < q) (hx : 0 ≤ x) :
    signedPow q x = x ^ q := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [signedPow, Real.zero_rpow hq.ne']
  · rw [signedPow, Real.sign_of_pos hx, one_mul, abs_of_pos hx]

private lemma signed_odd (q x : ℝ) : signedPow q (-x) = -signedPow q x := by
  rw [signedPow, signedPow, Real.sign_neg, abs_neg, neg_mul]

private lemma on_ray (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ q ≤ x ^ q + y ^ q := by
  exact_mod_cast NNReal.rpow_add_le_add_rpow ⟨x, hx⟩ ⟨y, hy⟩ hq hq'

private lemma across_zero (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ q + y ^ q ≤ (2:ℝ) ^ (1 - q) * (x + y) ^ q := by
  have h := (Real.concaveOn_rpow hq hq').2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1:ℝ)/2 * x + 1/2 * y = (x + y)/2 by ring,
      Real.div_rpow (add_nonneg hx hy) (by norm_num)] at h
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  rw [show 2 / (2:ℝ)^q * (x+y)^q = 2 * ((x+y)^q / (2:ℝ)^q) by ring]
  linarith only [h]

private lemma holder_ordered (hq : 0 < q) (hq' : q ≤ 1) (hyx : y ≤ x) :
    |signedPow q x - signedPow q y| ≤ (2:ℝ) ^ (1 - q) * |x - y| ^ q := by
  have ray : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      |signedPow q a - signedPow q b| ≤ (2:ℝ) ^ (1 - q) * |a - b| ^ q := by
    intro a b hb hba
    have hab := sub_nonneg.mpr hba
    have h := on_ray hq.le hq' hab hb
    rw [sub_add_cancel] at h
    rw [signed_nonneg_ray hq (hb.trans hba), signed_nonneg_ray hq hb,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hq.le)), abs_of_nonneg hab]
    exact (sub_le_iff_le_add.mpr h).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hab q)
        (Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hq')))
  rcases le_total 0 y with hy | hy
  · exact ray x y hy hyx
  rcases le_total x 0 with hx | hx
  · simpa only [signed_odd, neg_sub_neg] using ray (-y) (-x) (neg_nonneg.mpr hx) (neg_le_neg hyx)
  have hny := neg_nonneg.mpr hy
  have he : signedPow q y = -((-y) ^ q) := by
    rw [← signed_nonneg_ray hq hny, signed_odd, neg_neg]
  rw [signed_nonneg_ray hq hx, he, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg (Real.rpow_nonneg hx q) (Real.rpow_nonneg hny q)),
      abs_of_nonneg (sub_nonneg.mpr hyx), sub_eq_add_neg x]
  exact across_zero hq.le hq' hx hny

/-- The constant is attained on opposite rays at equal radii. -/
theorem signedPow_holder (hq : 0 ≤ q) (hq' : q ≤ 1) (x y : ℝ) :
    |signedPow q x - signedPow q y| ≤ (2:ℝ) ^ (1 - q) * |x - y| ^ q := by
  rcases hq.eq_or_lt with rfl | hq
  · simp only [signedPow, Real.rpow_zero, mul_one, sub_zero, Real.rpow_one]
    exact (abs_sub _ _).trans (by linarith [sign_bound x, sign_bound y])
  rcases le_total y x with h | h
  · exact holder_ordered hq hq' h
  · rw [abs_sub_comm, abs_sub_comm x]
    exact holder_ordered hq hq' h

theorem power_derivative (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun w : ℝ => |w| ^ p) (tangent p x) x := by
  have h : tangent p x = p * |x| ^ (p - 2) * x := by
    unfold tangent signedPow
    rw [show p - 1 = p - 2 + 1 by ring,
      Real.rpow_add_one' (abs_nonneg x) (by linarith : p - 2 + 1 ≠ 0)]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
    · simp
    · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring
  rw [h]
  exact hasDerivAt_abs_rpow x hp

theorem tangent_holder (hp : 1 ≤ p) (hp' : p ≤ 2) (x y : ℝ) :
    |tangent p x - tangent p y| ≤ p * (2:ℝ) ^ (2 - p) * |x - y| ^ (p - 1) := by
  have hp0 : 0 ≤ p := by linarith
  rw [tangent, tangent, ← mul_sub, abs_mul, abs_of_nonneg hp0, mul_assoc,
    show 2 - p = 1 - (p - 1) by ring]
  exact mul_le_mul_of_nonneg_left
    (signedPow_holder (sub_nonneg.mpr hp) (by linarith) x y) hp0


/-- The gradient bound is sharp already for the pair 1, -1. -/
theorem holder_equality (q : ℝ) :
    |signedPow q 1 - signedPow q (-1)| = (2:ℝ) ^ (1-q) * |(1:ℝ) - (-1)| ^ q := by
  rw [signed_odd, show signedPow q 1 = 1 by simp [signedPow]]
  norm_num
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), sub_add_cancel, Real.rpow_one]

private lemma euler (hp : 1 ≤ p) (x : ℝ) :
    tangent p x * x = p * |x| ^ p := by
  have hsign : Real.sign x * x = |x| := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx, abs_of_neg hx, neg_one_mul]
    · simp
    · rw [Real.sign_of_pos hx, abs_of_pos hx, one_mul]
  calc
    _ = p * (|x| ^ (p-1) * (Real.sign x * x)) := by unfold tangent signedPow; ring
    _ = _ := by
      rw [hsign, ← Real.rpow_add_one' (abs_nonneg x) (by linarith : p - 1 + 1 ≠ 0),
          sub_add_cancel]

/-- A radial form of the gradient estimate. -/
private lemma tangent_increment (hp : 1 ≤ p) (hp' : p ≤ 2) (x u : ℝ) :
    (tangent p (x + u) - tangent p x) * u ≤
      (2:ℝ) ^ (2-p) * (tangent p u * u) := by
  have h := tangent_holder hp hp' (x + u) x
  rw [add_sub_cancel_left] at h
  refine (le_abs_self _).trans ?_
  rw [abs_mul, euler hp]
  refine (mul_le_mul_of_nonneg_right h (abs_nonneg u)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add_one' (abs_nonneg u) (by linarith : p - 1 + 1 ≠ 0),
      sub_add_cancel]
  ring

/-- Bound the remainder along x + t h. The comparison term has derivative
p C |t h|^(p-1) |h|, so the mean value theorem loses no factor p. -/
private theorem smooth_remainder (hp : 1 < p) (hp' : p ≤ 2) (x h : ℝ) :
    |x + h| ^ p - |x| ^ p - tangent p x * h ≤ (2:ℝ) ^ (2-p) * |h| ^ p := by
  let C := (2:ℝ) ^ (2-p)
  let g := fun t : ℝ => |x + t*h| ^ p - tangent p x * (t*h) - C * |t*h| ^ p
  let dg := fun t : ℝ =>
    tangent p (x + t*h) * h - tangent p x * h - C * (tangent p (t*h) * h)
  have hd (t : ℝ) : HasDerivAt g (dg t) t := by
    have hm : HasDerivAt (fun s : ℝ => s*h) h t := by
      simpa using (hasDerivAt_id' t).mul_const h
    exact (((power_derivative hp _).comp t (hm.const_add x)).sub
      (hm.const_mul (tangent p x))).sub (((power_derivative hp _).comp t hm).const_mul C)
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope g dg zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hle : dg c ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hc.1
    dsimp only [dg, C]
    linarith only [tangent_increment hp.le hp' x (c*h)]
  rw [he, sub_zero, div_one] at hle
  simp only [g, C, one_mul, zero_mul, add_zero, abs_zero,
    Real.zero_rpow (show p ≠ 0 by linarith), mul_zero, sub_zero] at hle
  linarith only [hle]

/-- Power Bregman upper bound. For p = 1 this uses a selected subgradient. -/
theorem power_bregman (hp : 1 ≤ p) (hp' : p ≤ 2) (x y : ℝ) :
    |y| ^ p - |x| ^ p - tangent p x * (y-x) ≤ (2:ℝ) ^ (2-p) * |y-x| ^ p := by
  rcases hp.eq_or_lt with rfl | hp
  · have ht : - (Real.sign x * (y-x)) ≤ |y-x| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (sign_bound x)
    norm_num [tangent, signedPow]
    linarith only [ht, abs_sub_abs_le_abs_sub y x]
  · simpa only [add_sub_cancel] using smooth_remainder hp hp' x (y-x)


/-- At the nonsmooth endpoint the selected slope really supports |·|. -/
theorem abs_support (x y : ℝ) : |x| + tangent 1 x * (y-x) ≤ |y| := by
  have hx := euler (p := 1) le_rfl x
  rw [Real.rpow_one, one_mul] at hx
  rw [mul_sub, hx, add_sub_cancel, tangent, signedPow, sub_self, Real.rpow_zero, mul_one, one_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg y) (sign_bound x)

/-! ## Bayes update, including the boundary of the prior interval -/

/-- Predictive mass divided by fair mass on a possible letter. -/
def tilt (z b : ℝ) := 1 + z*b

/-- Updated posterior mean. On the null event 1 + z b = 0, division
in ℝ assigns zero. We only use this value under its predictive mass. -/
def update (z b : ℝ) := (z + b) / tilt z b

/-- d(|b|) with the threshold included in the lower branch. -/
def charge (τ b : ℝ) : ℝ := if |b| ≤ τ then 1 else 2

variable {τ z b : ℝ}

theorem tilt_dominates (hz : |z| ≤ 1) (hb : |b| ≤ 1) :
    |z + b| ≤ tilt z b := by
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  unfold tilt
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_nonneg (show 0 ≤ 1+z by linarith) (show 0 ≤ 1+b by linarith)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hz₂) (sub_nonneg.mpr hb₂)]

theorem tilt_nonneg (hz : |z| ≤ 1) (hb : |b| ≤ 1) : 0 ≤ tilt z b :=
  (abs_nonneg _).trans (tilt_dominates hz hb)

theorem update_bounded (hz : |z| ≤ 1) (hb : |b| ≤ 1) : |update z b| ≤ 1 := by
  rcases (tilt_nonneg hz hb).eq_or_lt with hw | hw
  · simp [update, ← hw]
  rw [update, abs_div, abs_of_pos hw, div_le_iff hw, one_mul]
  exact tilt_dominates hz hb

/-- Denominator cancellation remains true on a null observation. -/
theorem tilt_mul_update (hz : |z| ≤ 1) (hb : |b| ≤ 1) :
    tilt z b * update z b = z + b := by
  rcases (tilt_nonneg hz hb).eq_or_lt with hw | hw
  · have hn := tilt_dominates hz hb
    rw [← hw, abs_nonpos_iff] at hn
    rw [← hw, zero_mul, hn]
  · exact mul_div_cancel₀ _ hw.ne'

theorem weighted_step (hz : |z| ≤ 1) (hb : |b| ≤ 1) :
    tilt z b * (update z b - z) = (1 - z^2) * b := by
  rw [mul_sub, tilt_mul_update hz hb, tilt]
  ring

/-- Even an impossible letter contributes zero under a certain prior. -/
theorem endpoint_step (hz : |z| = 1) (hb : |b| ≤ 1) (hp : 0 < p) :
    tilt z b * |update z b - z| ^ p = 0 := by
  have hs : z^2 = 1 := by rw [← sq_abs, hz, one_pow]
  have h := weighted_step hz.le hb
  rw [hs, sub_self, zero_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · rw [h, zero_mul]
  · rw [h, abs_zero, Real.zero_rpow hp.ne', mul_zero]

private lemma variance_nonneg (hz : |z| ≤ 1) : 0 ≤ 1 - z^2 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg z]

private lemma tilt_lower (z b : ℝ) : 1 - |z| * |b| ≤ tilt z b := by
  rw [← abs_mul, tilt]
  linarith only [neg_le_abs (z*b)]

private lemma mass_power {w : ℝ} (hw : 0 ≤ w) (hp : 0 < p) (x : ℝ) :
    w * |x| ^ p = |w*x| ^ p / w ^ (p-1) := by
  rcases hw.eq_or_lt with rfl | hw
  · simp [Real.zero_rpow hp.ne']
  rw [abs_mul, abs_of_pos hw, Real.mul_rpow hw.le (abs_nonneg x),
    Real.rpow_sub_one hw.ne']
  field_simp
  ring

/-- The exact change of measure in (3), extended by zero at a null tilt. -/
theorem change_of_measure (hp : 0 < p) (hz : |z| ≤ 1) (hb : |b| ≤ 1) :
    tilt z b * |update z b - z| ^ p =
      ((1 - z^2) ^ p / tilt z b ^ (p-1)) * |b| ^ p := by
  have hv := variance_nonneg hz
  rw [mass_power (tilt_nonneg hz hb) hp, weighted_step hz hb,
    abs_mul, abs_of_nonneg hv, Real.mul_rpow hv (abs_nonneg b), div_mul_eq_mul_div]

/-- A common bound for both size regimes. Retaining the variance factor
gives a zero upper bound at the two certain priors. -/
private lemma ratio_power {v w C : ℝ} (hp : 1 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hC : 0 ≤ C) (hr : v ≤ C*w) :
    v ^ p / w ^ (p-1) ≤ v * C ^ (p-1) := by
  have hr' : v / w ≤ C := by
    rcases hw.eq_or_lt with rfl | hw
    · simpa using hC
    · exact (div_le_iff hw).mpr hr
  calc
    _ = v * (v / w) ^ (p-1) := by
      rw [Real.div_rpow hv hw, ← mul_div_assoc, mul_comm v,
        ← Real.rpow_add_one' hv (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hv hw) hr' (sub_nonneg.mpr hp)) hv

theorem global_ratio (hp : 1 ≤ p) (hz : |z| ≤ 1) (hb : |b| ≤ 1) :
    (1 - z^2) ^ p / tilt z b ^ (p-1) ≤ (1-z^2) * (1+|z|) ^ (p-1) := by
  have ha : 0 ≤ 1 + |z| := by positivity
  apply ratio_power hp (variance_nonneg hz) (tilt_nonneg hz hb) ha
  have h : 1 - |z| ≤ tilt z b := (sub_le_sub_left
    (mul_le_of_le_one_right (abs_nonneg z) hb) 1).trans (tilt_lower z b)
  calc
    1 - z^2 = (1 + |z|) * (1 - |z|) := by rw [← sq_abs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h ha

theorem small_ratio (hp : 1 ≤ p) (hz : |z| ≤ 1) (hb : |b| ≤ τ) (hτ : τ < 1) :
    (1 - z^2) ^ p / tilt z b ^ (p-1) ≤ (1-z^2) * (1/(1-τ)) ^ (p-1) := by
  have ht := sub_pos.mpr hτ
  have hw : 1 - τ ≤ tilt z b := (sub_le_sub_left
    ((mul_le_of_le_one_left (abs_nonneg b) hz).trans hb) 1).trans (tilt_lower z b)
  apply ratio_power hp (variance_nonneg hz) (ht.le.trans hw) (by positivity)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff ht]
  exact (mul_le_of_le_one_left ht.le (sub_le_self _ (sq_nonneg z))).trans hw

private lemma relax_ratio {C : ℝ} (hp' : p ≤ 2) (z : ℝ) (hC : 1 ≤ C) :
    (1-z^2) * C ^ (p-1) ≤ C := by
  calc
    _ ≤ C ^ (p-1) := mul_le_of_le_one_left
      (Real.rpow_nonneg (zero_le_one.trans hC) _) (sub_le_self _ (sq_nonneg z))
    _ ≤ C ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hC (by linarith)
    _ = C := Real.rpow_one _

theorem multiplier_bound (hp : 1 ≤ p) (hp' : p ≤ 2) (hτ₀ : 0 ≤ τ) (hτ : τ < 1)
    (hz : |z| ≤ 1) (hb : |b| ≤ 1) :
    (1 - z^2) ^ p / tilt z b ^ (p-1) ≤ charge τ b / (1-τ) := by
  have ht := sub_pos.mpr hτ
  unfold charge
  split
  · next h =>
    refine (small_ratio hp hz h hτ).trans (relax_ratio hp' z ?_)
    rw [le_div_iff ht]
    linarith
  · refine (global_ratio hp hz hb).trans
      ((relax_ratio hp' z (le_add_of_nonneg_right (abs_nonneg z))).trans ?_)
    rw [le_div_iff ht]
    nlinarith [mul_nonneg (abs_nonneg z) hτ₀]


/-! ## Conditional drift on arbitrary finite outcome spaces -/

variable {ι : Type*} [Fintype ι]

/-- No restriction on the size or range of the finite martingale step.
The linear term vanishes after averaging against w. -/
theorem finite_power_drift (hp : 1 ≤ p) (hp' : p ≤ 2)
    (w u : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (hu : ∑ i, w i * u i = z) :
    (∑ i, w i * |u i| ^ p) - |z| ^ p ≤
      (2:ℝ) ^ (2-p) * ∑ i, w i * |u i - z| ^ p := by
  have hzero : ∑ i, w i * (u i - z) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, hu, one_mul, sub_self]
  calc
    _ = ∑ i, (w i * |u i| ^ p - w i * |z| ^ p -
        tangent p z * (w i * (u i - z))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hzero, mul_zero, sub_zero, ← Finset.sum_mul, hm, one_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (power_bregman hp hp' z (u i)) (hw i)]

/-- Fair masses a and posterior means f determine the law at every prior z.
Both normalization and the martingale identity are consequences. -/
theorem tilted_law (hz : |z| ≤ 1) (a f : ι → ℝ)
    (hm : ∑ i, a i = 1) (hf : ∀ i, |f i| ≤ 1) (hc : ∑ i, a i * f i = 0) :
    (∑ i, a i * tilt z (f i)) = 1 ∧
      (∑ i, a i * tilt z (f i) * update z (f i)) = z := by
  constructor
  · calc
      _ = ∑ i, (a i + z * (a i * f i)) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold tilt
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm, hc, mul_zero, add_zero]
  · calc
      _ = ∑ i, (a i * z + a i * f i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc, tilt_mul_update hz (hf i), mul_add]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hm, hc, one_mul, add_zero]

/-- The change-of-measure bound needs no normalization or centering. -/
theorem tilted_moment (hp : 1 ≤ p) (hp' : p ≤ 2) (hτ₀ : 0 ≤ τ) (hτ : τ < 1)
    (hz : |z| ≤ 1) (a f : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, |f i| ≤ 1) :
    (∑ i, a i * tilt z (f i) * |update z (f i) - z| ^ p) ≤
      1/(1-τ) * ∑ i, a i * charge τ (f i) * |f i| ^ p := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc, change_of_measure (zero_lt_one.trans_le hp) hz (hf i)]
  have h := multiplier_bound hp hp' hτ₀ hτ hz (hf i)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (abs_nonneg _) _)) (ha i)).trans_eq ?_
  ring

/-- Equation (3) for a centered law. Each inequality is exposed separately. -/
theorem prior_drift {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1)
    (hτ₀ : 0 ≤ τ) (hτ : τ < 1) (hz : |z| ≤ 1) (a f : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hm : ∑ i, a i = 1)
    (hf : ∀ i, |f i| ≤ 1) (hc : ∑ i, a i * f i = 0) :
    let p := 2 - α
    let w := fun i => a i * tilt z (f i)
    let u := fun i => update z (f i)
    (∑ i, w i * |u i| ^ p) - |z| ^ p ≤
      (2:ℝ) ^ α * ∑ i, w i * |u i - z| ^ p ∧
    (2:ℝ) ^ α * (∑ i, w i * |u i - z| ^ p) ≤
      (2:ℝ) ^ α / (1-τ) * ∑ i, a i * charge τ (f i) * |f i| ^ p := by
  intro p w u
  have hp : 1 ≤ p := by change 1 ≤ 2 - α; linarith
  have hp' : p ≤ 2 := by change 2 - α ≤ 2; linarith
  obtain ⟨hw, hu⟩ := tilted_law hz a f hm hf hc
  constructor
  · have h := finite_power_drift hp hp' w u
      (fun i => mul_nonneg (ha i) (tilt_nonneg hz (hf i))) hw hu
    rw [show 2 - p = α by change 2 - (2 - α) = α; ring] at h
    exact h
  · refine (mul_le_mul_of_nonneg_left (tilted_moment hp hp' hτ₀ hτ hz a f ha hf)
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) α)).trans_eq ?_
    rw [← mul_assoc, ← mul_div_assoc, mul_one]

/-- At either certain prior, every test function has exactly zero drift. -/
theorem endpoint_drift (hz : |z| = 1) (a f : ι → ℝ) (hm : ∑ i, a i = 1)
    (hf : ∀ i, |f i| ≤ 1) (hc : ∑ i, a i * f i = 0) (F : ℝ → ℝ) :
    (∑ i, a i * tilt z (f i) * F (update z (f i))) - F z = 0 := by
  have hs : z^2 = 1 := by rw [← sq_abs, hz, one_pow]
  apply sub_eq_zero.mpr
  calc
    _ = ∑ i, a i * tilt z (f i) * F z := by
      apply Finset.sum_congr rfl
      intro i _
      have h := weighted_step hz.le (hf i)
      rw [hs, sub_self, zero_mul] at h
      rcases mul_eq_zero.mp h with h | h
      · simp [h]
      · rw [sub_eq_zero.mp h]
    _ = _ := by rw [← Finset.sum_mul, (tilted_law hz.le a f hm hf hc).1, one_mul]


/-! ## From the two conditional rows to (3) -/

/-- Predictive probability of a letter with likelihoods r and s under +1 and -1. -/
def predict (z r s : ℝ) : ℝ := (1 + z)/2 * r + (1 - z)/2 * s

/-- The signed conditional mean, set to zero on predictive nulls. -/
def posterior (z r s : ℝ) : ℝ := ((1 + z)/2 * r - (1 - z)/2 * s) / predict z r s

variable {r s : ℝ}

private lemma fair_coordinates (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ predict 0 r s ∧ |posterior 0 r s| ≤ 1 ∧
      predict 0 r s * posterior 0 r s = (r-s)/2 := by
  have hm : 0 ≤ predict 0 r s := by unfold predict; linarith
  refine ⟨hm, ?_⟩
  rcases hm.eq_or_lt with he | he
  · have hrs : r = s := by unfold predict at he; linarith
    simp [posterior, ← he, hrs]
  · unfold posterior
    constructor
    · rw [abs_div, abs_of_pos he, div_le_iff he, one_mul]
      unfold predict
      apply abs_le.mpr
      constructor <;> linarith
    · rw [mul_div_cancel₀ _ he.ne']
      ring

/-- The Bayes relation for a binary hidden state. When r = s = 0 the two
posterior conventions may differ, but integration against any test agrees. -/
theorem binary_change (hr : 0 ≤ r) (hs : 0 ≤ s) (z : ℝ) :
    predict z r s = predict 0 r s * tilt z (posterior 0 r s) ∧
    ∀ F : ℝ → ℝ, predict z r s * F (posterior z r s) =
      predict 0 r s * tilt z (posterior 0 r s) * F (update z (posterior 0 r s)) := by
  have h := (fair_coordinates hr hs).2.2
  have hm : predict z r s = predict 0 r s * tilt z (posterior 0 r s) := by
    rw [tilt, mul_add, mul_one, mul_left_comm (predict 0 r s) z, h, predict, predict]
    ring
  refine ⟨hm, ?_⟩
  intro F
  rw [hm]
  by_cases hzero : predict 0 r s = 0
  · simp [hzero]
  have hn : (1 + z)/2 * r - (1 - z)/2 * s =
      predict 0 r s * (z + posterior 0 r s) := by
    rw [mul_add, h, predict]
    ring
  have hu : posterior z r s = update z (posterior 0 r s) := by
    rw [posterior, hn, hm, mul_div_mul_left _ _ hzero, update]
  rw [hu]

/-- Arbitrary finite channel, given only two probability rows. In particular
there is no positivity, symmetry, martingale or lower-mass hypothesis. -/
theorem binary_channel_drift {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1)
    (hτ₀ : 0 ≤ τ) (hτ : τ < 1) (hz : |z| ≤ 1) (R S : ι → ℝ)
    (hr : ∀ i, 0 ≤ R i) (hs : ∀ i, 0 ≤ S i)
    (hR : ∑ i, R i = 1) (hS : ∑ i, S i = 1) :
    let p := 2 - α
    let m := fun z i => predict z (R i) (S i)
    let u := fun z i => posterior z (R i) (S i)
    (∑ i, m z i * |u z i| ^ p) - |z| ^ p ≤
      (2:ℝ) ^ α * ∑ i, m z i * |u z i - z| ^ p ∧
    (2:ℝ) ^ α * (∑ i, m z i * |u z i - z| ^ p) ≤
      (2:ℝ) ^ α / (1-τ) * ∑ i, m 0 i * charge τ (u 0 i) * |u 0 i| ^ p := by
  intro p m u
  have coord (i : ι) := fair_coordinates (hr i) (hs i)
  have hm : ∑ i, m 0 i = 1 := by
    simp only [m, predict, Finset.sum_add_distrib, ← Finset.mul_sum, hR, hS]
    norm_num
  have hc : ∑ i, m 0 i * u 0 i = 0 := by
    calc
      _ = ∑ i, (R i - S i)/2 := Finset.sum_congr rfl fun i _ => (coord i).2.2
      _ = _ := by rw [← Finset.sum_div, Finset.sum_sub_distrib, hR, hS, sub_self, zero_div]
  have transfer (F : ℝ → ℝ) : (∑ i, m z i * F (u z i)) =
      ∑ i, m 0 i * tilt z (u 0 i) * F (update z (u 0 i)) :=
    Finset.sum_congr rfl fun i _ => (binary_change (hr i) (hs i) z).2 F
  have hF := transfer (fun x => |x| ^ p)
  have hD := transfer (fun x => |x-z| ^ p)
  rw [hF, hD]
  exact prior_drift hα₀ hα hτ₀ hτ hz (m 0) (u 0)
    (fun i => (coord i).1) hm (fun i => (coord i).2.1) hc


/-! ## A test of the weight d

If both branches of d are replaced by 1, centering does not rescue the
second inequality. The witness even has strictly interior means.
-/

private lemma large_step_lower (hp : 5/3 ≤ p) : (11:ℝ)/8 ≤ (945/772:ℝ) ^ p := by
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
  apply (Real.rpow_le_rpow_iff (by norm_num) (by positivity) (show (0:ℝ) < 3 by norm_num)).mp
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 945/772)]
  norm_num

private lemma small_mean_upper (hp : 5/3 ≤ p) : (1/512:ℝ) ^ p ≤ 1/32768 := by
  refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp).trans ?_
  apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num) (show (0:ℝ) < 3 by norm_num)).mp
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/512)]
  norm_num

/-- For every exponent in the manuscript, the unweighted version fails
at z = 1/4 for every threshold up to 1/64. -/
theorem unweighted_fails (hp : 5/3 ≤ p) (hτ : τ ≤ 1/64) :
    let a : Bool → ℝ := fun i => if i then 1/505 else 504/505
    let f : Bool → ℝ := fun i => if i then -63/64 else 1/512
    let z : ℝ := 1/4
    (∀ i, 0 < a i ∧ |f i| < 1) ∧ (∑ i, a i) = 1 ∧ (∑ i, a i * f i) = 0 ∧
    1/(1-τ) * (∑ i, a i * |f i| ^ p) <
      ∑ i, a i * tilt z (f i) * |update z (f i) - z| ^ p := by
  intro a f z
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    cases i <;> norm_num [a, f, abs_lt]
  · norm_num [Fintype.sum_bool, a]
  · norm_num [Fintype.sum_bool, a, f]
  have h₁ : (63/64:ℝ) ^ p ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
  have hfair : (∑ i, a i * |f i| ^ p) ≤ (1/505:ℝ) * (1 + 1/64) := by
    norm_num [Fintype.sum_bool, a, f]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 63/64),
        abs_of_pos (by norm_num : (0:ℝ) < 1/512)]
    linarith only [h₁, small_mean_upper hp]
  have htilt : (1/505:ℝ) * (193/256) * (11/8) ≤
      ∑ i, a i * tilt z (f i) * |update z (f i) - z| ^ p := by
    have hpos : 0 ≤ a false * tilt z (f false) * |update z (f false) - z| ^ p := by
      exact mul_nonneg (by norm_num [a, f, tilt, z]) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Fintype.sum_bool]
    refine le_trans ?_ (le_add_of_nonneg_right hpos)
    norm_num [a, f, z, update, tilt]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 945/772)]
    linarith only [large_step_lower hp]
  refine lt_of_lt_of_le ?_ htilt
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff (by linarith : 0 < 1-τ)]
  linarith only [hτ, hfair]

end
end ShPrior

#print axioms ShPrior.signedPow_holder
#print axioms ShPrior.holder_equality
#print axioms ShPrior.power_derivative
#print axioms ShPrior.tangent_holder
#print axioms ShPrior.power_bregman
#print axioms ShPrior.abs_support
#print axioms ShPrior.tilt_dominates
#print axioms ShPrior.tilt_nonneg
#print axioms ShPrior.tilt_mul_update
#print axioms ShPrior.update_bounded
#print axioms ShPrior.weighted_step
#print axioms ShPrior.endpoint_step
#print axioms ShPrior.change_of_measure
#print axioms ShPrior.global_ratio
#print axioms ShPrior.small_ratio
#print axioms ShPrior.multiplier_bound
#print axioms ShPrior.finite_power_drift
#print axioms ShPrior.tilted_law
#print axioms ShPrior.tilted_moment
#print axioms ShPrior.prior_drift
#print axioms ShPrior.endpoint_drift
#print axioms ShPrior.binary_change
#print axioms ShPrior.binary_channel_drift
#print axioms ShPrior.unweighted_fails
