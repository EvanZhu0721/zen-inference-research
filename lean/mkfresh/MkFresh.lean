import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One fresh symmetric sign

The hidden sign has prior mean `m`. For an observation of sign `s` and a
channel of correlation `b`, the signed parameter of its branch is `t = s*b`.
The two branches are written out to include zero probabilities explicitly.
All expectations and inequalities are over the reals.
-/

namespace MkFresh

noncomputable section

variable {m b t u : ℝ}

/-- Probability of one observation. -/
def mass (m t : ℝ) : ℝ := (1 + m*t)/2

/-- Mean of the hidden sign in this branch. Division by zero selects 0
on a null branch. Its value there will have no effect on any expectation. -/
def posterior (m t : ℝ) : ℝ := (m+t)/(1+m*t)

/-- Expected value of a function of the new posterior mean. -/
def after (V : ℝ → ℝ) (m b : ℝ) : ℝ :=
  mass m b * V (posterior m b) + mass m (-b) * V (posterior m (-b))

def drift (V : ℝ → ℝ) (m b : ℝ) : ℝ := after V m b - V m

/-- Joint masses for hidden signs +1 and -1 are prior times likelihood. -/
theorem branch_bayes (m t : ℝ) :
    let p := (1+m)/2 * ((1+t)/2)
    let q := (1-m)/2 * ((1-t)/2)
    mass m t = p + q ∧ posterior m t = (p-q)/(p+q) := by
  dsimp only
  have h : (1+m)/2 * ((1+t)/2) + (1-m)/2 * ((1-t)/2) = (1+m*t)/2 := by ring
  have g : (1+m)/2 * ((1+t)/2) - (1-m)/2 * ((1-t)/2) = (m+t)/2 := by ring
  rw [h, g]
  refine ⟨rfl, ?_⟩
  unfold posterior
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)]

theorem mass_sum (m b : ℝ) : mass m b + mass m (-b) = 1 := by
  unfold mass
  ring

private theorem branch_abs (hm : |m| ≤ 1) (ht : |t| ≤ 1) :
    |m+t| ≤ 1+m*t := by
  obtain ⟨ml, mr⟩ := abs_le.mp hm
  obtain ⟨tl, tr⟩ := abs_le.mp ht
  apply abs_le.mpr
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr tl)]
  · linarith only [mul_nonneg (sub_nonneg.mpr mr) (sub_nonneg.mpr tr)]

theorem mass_nonneg (hm : |m| ≤ 1) (ht : |t| ≤ 1) : 0 ≤ mass m t :=
  div_nonneg ((abs_nonneg _).trans (branch_abs hm ht)) (by norm_num)

theorem posterior_abs_le (hm : |m| ≤ 1) (ht : |t| ≤ 1) :
    |posterior m t| ≤ 1 := by
  have h := branch_abs hm ht
  have hd := (abs_nonneg _).trans h
  unfold posterior
  rw [abs_div, abs_of_nonneg hd]
  rcases hd.eq_or_lt with he | hp
  · rw [← he, div_zero]
    exact zero_le_one
  exact (div_le_iff hp).mpr (by simpa using h)

theorem null_branch (hm : |m| ≤ 1) (ht : |t| ≤ 1) (hz : mass m t = 0) :
    m+t = 0 ∧ posterior m t = 0 := by
  unfold mass at hz
  have h : 1+m*t = 0 := by linarith
  have hmt := branch_abs hm ht
  rw [h] at hmt
  exact ⟨abs_nonpos_iff.mp hmt, by simp [posterior, h]⟩

/-- The undivided Bayes identity also holds on null observations. -/
theorem mass_posterior (hm : |m| ≤ 1) (ht : |t| ≤ 1) :
    mass m t * posterior m t = (m+t)/2 := by
  by_cases hz : mass m t = 0
  · rw [(null_branch hm ht hz).1, hz, zero_mul, zero_div]
  unfold mass at hz ⊢
  have hd : 1+m*t ≠ 0 := fun h => hz (by rw [h, zero_div])
  unfold posterior
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hd]

/-- Any choices of means satisfying the two undivided Bayes identities
give the same expectation, even with unrestricted values on null events. -/
theorem after_of_bayes (V : ℝ → ℝ) (hm : |m| ≤ 1) (hb : |b| ≤ 1)
    {p q : ℝ} (hp : mass m b * p = (m+b)/2)
    (hq : mass m (-b) * q = (m+ -b)/2) :
    after V m b = mass m b * V p + mass m (-b) * V q := by
  have branch {t z : ℝ} (ht : |t| ≤ 1) (hz : mass m t * z = (m+t)/2) :
      mass m t * V (posterior m t) = mass m t * V z := by
    by_cases h : mass m t = 0
    · simp [h]
    rw [mul_left_cancel₀ h ((mass_posterior hm ht).trans hz.symm)]
  exact congrArg₂ (· + ·) (branch hb hp) (branch (by rwa [abs_neg]) hq)

theorem after_mean (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    after id m b = m := by
  unfold after
  simp only [id_eq, mass_posterior hm hb, mass_posterior hm (show |-b| ≤ 1 by rwa [abs_neg])]
  ring

theorem after_neg (V : ℝ → ℝ) (m b : ℝ) : after V m (-b) = after V m b := by
  unfold after
  rw [neg_neg, add_comm]

theorem drift_abs_strength (V : ℝ → ℝ) (m b : ℝ) : drift V m |b| = drift V m b := by
  rcases le_total 0 b with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, drift, drift, after_neg]

theorem drift_zero_strength (V : ℝ → ℝ) (m : ℝ) : drift V m 0 = 0 := by
  simp [drift, after, mass, posterior]
  ring

theorem drift_known (V : ℝ → ℝ) (hm : |m| = 1) (b : ℝ) : drift V m b = 0 := by
  have hsq : m^2 = 1 := by rw [← sq_abs, hm, one_pow]
  have branch (t : ℝ) : mass m t * V (posterior m t) = mass m t * V m := by
    by_cases h : 1+m*t = 0
    · simp [mass, h]
    have he : posterior m t = m := by
      apply (div_eq_iff h).mpr
      linarith only [congrArg (· * t) hsq]
    rw [he]
  unfold drift after
  rw [branch, branch, ← add_mul, mass_sum, one_mul, sub_self]


/-! ## Absolute value and variance -/

private theorem abs_sum (m b : ℝ) : |m+b| + |m-b| = 2 * max |m| |b| := by
  apply le_antisymm
  · have h := abs_le.mp (le_max_left |m| |b|)
    have k := abs_le.mp (le_max_right |m| |b|)
    rcases le_total 0 (m+b) with h₁ | h₁
    · rw [abs_of_nonneg h₁, add_comm, ← le_sub_iff_add_le, abs_le]
      constructor <;> linarith
    rw [abs_of_nonpos h₁, add_comm, ← le_sub_iff_add_le, abs_le]
    constructor <;> linarith
  · have h := abs_le.mp (le_refl |m+b|)
    have k := abs_le.mp (le_refl |m-b|)
    rw [mul_max_of_nonneg _ _ (show (0 : ℝ) ≤ 2 by norm_num)]
    apply max_le
    · rw [← le_div_iff' (show (0 : ℝ) < 2 by norm_num)]
      apply abs_le.mpr
      constructor <;> linarith
    · rw [← le_div_iff' (show (0 : ℝ) < 2 by norm_num)]
      apply abs_le.mpr
      constructor <;> linarith

theorem after_abs (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    after abs m b = max |m| |b| := by
  have branch {t : ℝ} (ht : |t| ≤ 1) :
      mass m t * |posterior m t| = |m+t|/2 := by
    have h := congrArg abs (mass_posterior hm ht)
    rwa [abs_mul, abs_of_nonneg (mass_nonneg hm ht), abs_div,
      abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h
  unfold after
  rw [branch hb, branch (show |-b| ≤ 1 by rwa [abs_neg]), ← sub_eq_add_neg]
  linarith only [abs_sum m b]

theorem drift_abs (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    drift abs m b = max (|b| - |m|) 0 := by
  rw [drift, after_abs hm hb]
  rcases le_total |b| |m| with h | h
  · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
  rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]

theorem abs_saving (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    |b| - drift abs m b = min |b| |m| := by
  rw [drift_abs hm hb]
  rcases le_total |b| |m| with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_zero]
  rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h, sub_sub_cancel]

/-- The conditional second moment of the posterior displacement. -/
def variance (m b : ℝ) : ℝ := after (fun z => (z-m)^2) m b

private theorem branch_variance (hm : |m| ≤ 1) (ht : |t| ≤ 1) :
    2*(1+m*t) * (mass m t * (posterior m t-m)^2) = t^2 * (1-m^2)^2 := by
  have h : 2*(mass m t * posterior m t) - (1+m*t)*m = t*(1-m^2) := by
    rw [mass_posterior hm ht]
    ring
  calc
    _ = (2*(mass m t * posterior m t) - (1+m*t)*m)^2 := by unfold mass; ring
    _ = _ := by rw [h, mul_pow]

theorem variance_eq (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    variance m b = b^2 * (1-m^2)^2 / (1-b^2*m^2) := by
  have hm2 := (sq_le_one_iff_abs_le_one m).mpr hm
  have hb2 := (sq_le_one_iff_abs_le_one b).mpr hb
  by_cases hz : 1-b^2*m^2 = 0
  · have he : |m| = 1 := by
      have : m^2 = 1 := by
        linarith only [hm2, hz, mul_le_of_le_one_left (sq_nonneg m) hb2]
      rcases hm.eq_or_lt with h | h
      · exact h
      exact False.elim (((sq_lt_one_iff_abs_lt_one m).mpr h).ne this)
    have h := drift_known (fun z => (z-m)^2) he b
    rw [hz, div_zero]
    simpa [variance, drift] using h
  apply (eq_div_iff hz).mpr
  have hp := branch_variance hm hb
  have hn := branch_variance hm (show |-b| ≤ 1 by rwa [abs_neg])
  simp only [variance, after]
  have h₁ := congrArg (fun x => (1-m*b)*x) hp
  have h₂ := congrArg (fun x => (1+m*b)*x) hn
  dsimp only at h₁ h₂
  linarith only [h₁, h₂]

theorem variance_le (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    variance m b ≤ b^2 * (1-m^2) := by
  rw [variance_eq hm hb]
  have a := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one m).mpr hm)
  have h : 1-m^2 ≤ 1-b^2*m^2 :=
    sub_le_sub_left (mul_le_of_le_one_left (sq_nonneg m)
      ((sq_le_one_iff_abs_le_one b).mpr hb)) 1
  rcases (a.trans h).eq_or_lt with he | hp
  · rw [← he, div_zero]
    exact mul_nonneg (sq_nonneg b) a
  rw [div_le_iff hp, pow_two (1-m^2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg b) a)


/-! ## Huber potential and the pointwise quadratic bound -/

/-- The quadratic and linear pieces meet at `|x| = u`. -/
def huber (u x : ℝ) : ℝ :=
  if |x| ≤ u then x^2/2 else u*|x| - u^2/2

/-- The maximizing slope of the supporting line. -/
def clip (u x : ℝ) : ℝ :=
  if |x| ≤ u then x else if 0 ≤ x then u else -u

def line (w x : ℝ) : ℝ := w*x - w^2/2

theorem huber_even (u x : ℝ) : huber u (-x) = huber u x := by
  simp only [huber, abs_neg, neg_sq]

theorem huber_zero (hu : 0 ≤ u) : huber u 0 = 0 := by
  simp [huber, hu]

theorem huber_at_zero_width (x : ℝ) : huber 0 x = 0 := by
  by_cases h : |x| ≤ 0
  · rw [abs_nonpos_iff.mp h, huber_zero le_rfl]
  simp [huber, h]

theorem clip_spec (hu : 0 ≤ u) (x : ℝ) :
    |clip u x| ≤ u ∧ huber u x = line (clip u x) x := by
  unfold huber clip line
  by_cases h : |x| ≤ u
  · rw [if_pos h, if_pos h]
    exact ⟨h, by ring⟩
  rw [if_neg h, if_neg h]
  by_cases hx : 0 ≤ x
  · rw [if_pos hx, abs_of_nonneg hu, abs_of_nonneg hx]
    exact ⟨le_rfl, rfl⟩
  rw [if_neg hx, abs_neg, abs_of_nonneg hu, abs_of_neg (lt_of_not_ge hx)]
  exact ⟨le_rfl, by ring⟩

/-- Loss at a feasible slope controls its squared distance to the optimizer. -/
theorem line_gap {w : ℝ} (hw : |w| ≤ u) (x : ℝ) :
    line w x + (w - clip u x)^2/2 ≤ huber u x := by
  unfold huber clip line
  by_cases h : |x| ≤ u
  · rw [if_pos h, if_pos h]
    exact le_of_eq (by ring)
  rw [if_neg h, if_neg h]
  obtain ⟨hl, hr⟩ := abs_le.mp hw
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at h
    rw [if_pos hx, abs_of_nonneg hx]
    linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (le_of_not_ge h))]
  rw [abs_of_neg (lt_of_not_ge hx)] at h
  rw [if_neg hx, abs_of_neg (lt_of_not_ge hx)]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (le_of_not_ge h))]

theorem line_le_huber {w : ℝ} (hw : |w| ≤ u) (x : ℝ) :
    line w x ≤ huber u x := by
  linarith only [line_gap hw x, sq_nonneg (w - clip u x)]

/-- The two support inequalities replace differentiation at the knots. -/
theorem huber_sandwich (hu : 0 ≤ u) (x z : ℝ) :
    huber u x + clip u x * (z-x) ≤ huber u z ∧
    huber u z ≤ huber u x + clip u x * (z-x) + (z-x)^2/2 := by
  obtain ⟨hx, ex⟩ := clip_spec hu x
  obtain ⟨hz, ez⟩ := clip_spec hu z
  constructor
  · have h := line_le_huber hx z
    unfold line at h ex
    linarith only [h, ex]
  have h := line_gap hz x
  unfold line at h ez
  linarith only [h, ez, sq_nonneg (clip u z - clip u x - (z-x))]

/-- The variance bound holds at every strength, including perfect disclosure. -/
theorem huber_drift_variance (hm : |m| ≤ 1) (hb : |b| ≤ 1) (hu : 0 ≤ u) :
    0 ≤ drift (huber u) m b ∧ drift (huber u) m b ≤ variance m b / 2 := by
  have hn : |-b| ≤ 1 := by rwa [abs_neg]
  have h₁ := mass_nonneg hm hb
  have h₂ := mass_nonneg hm hn
  have hp := huber_sandwich hu m (posterior m b)
  have hq := huber_sandwich hu m (posterior m (-b))
  have center :
      mass m b * (huber u m + clip u m * (posterior m b - m)) +
      mass m (-b) * (huber u m + clip u m * (posterior m (-b) - m)) = huber u m := by
    calc
      _ = (mass m b + mass m (-b)) * huber u m +
          clip u m * (after id m b - (mass m b + mass m (-b))*m) := by
            simp only [after, id_eq]
            ring
      _ = _ := by rw [mass_sum, after_mean hm hb]; ring
  simp only [drift, variance, after]
  constructor
  · linarith only [center, mul_le_mul_of_nonneg_left hp.1 h₁, mul_le_mul_of_nonneg_left hq.1 h₂]
  linarith only [center, mul_le_mul_of_nonneg_left hp.2 h₁, mul_le_mul_of_nonneg_left hq.2 h₂]


/-! ## Affine dependence on the strength -/

/-- A fixed supporting line, weighted by the probability of a branch.
There is no denominator depending on the observation. -/
def affine (m t w : ℝ) : ℝ :=
  ((m+t)*w - (1+m*t)*w^2/2)/2

theorem affine_eq (hm : |m| ≤ 1) (ht : |t| ≤ 1) (w : ℝ) :
    affine m t w = mass m t * line w (posterior m t) := by
  calc
    _ = w * (mass m t * posterior m t) - mass m t * (w^2/2) := by
      rw [mass_posterior hm ht]
      unfold affine mass
      ring
    _ = _ := by unfold line; ring

theorem affine_pair_le (hm : |m| ≤ 1) (hb : |b| ≤ 1)
    {p q : ℝ} (hp : |p| ≤ u) (hq : |q| ≤ u) :
    affine m b p + affine m (-b) q ≤ after (huber u) m b := by
  have hn : |-b| ≤ 1 := by rwa [abs_neg]
  rw [affine_eq hm hb, affine_eq hm hn]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (line_le_huber hp _) (mass_nonneg hm hb))
    (mul_le_mul_of_nonneg_left (line_le_huber hq _) (mass_nonneg hm hn))

theorem affine_pair_attains (hm : |m| ≤ 1) (hb : |b| ≤ 1) (hu : 0 ≤ u) :
    ∃ p q : ℝ, |p| ≤ u ∧ |q| ≤ u ∧
      after (huber u) m b = affine m b p + affine m (-b) q := by
  have hn : |-b| ≤ 1 := by rwa [abs_neg]
  obtain ⟨hp, ep⟩ := clip_spec hu (posterior m b)
  obtain ⟨hq, eq⟩ := clip_spec hu (posterior m (-b))
  refine ⟨_, _, hp, hq, ?_⟩
  rw [after, affine_eq hm hb, affine_eq hm hn, ep, eq]

private def slope (m w : ℝ) : ℝ := w - m*w^2/2

private theorem slope_mono (hm : |m| ≤ 1) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : x ≤ y) :
    slope m x ≤ slope m y := by
  have prod {z : ℝ} (hz : |z| ≤ 1) : m*z ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg m) hz).trans hm
  have fac : 0 ≤ 2 - m*(x+y) := by linarith only [prod hx, prod hy]
  unfold slope
  linarith only [mul_nonneg (sub_nonneg.mpr h) fac]

/-- The change in the entire two-branch expectation is bounded using the
two extremal slopes of the same interval. This includes singular branches. -/
theorem huber_growth (hm : |m| ≤ 1) (ht : |t| ≤ 1) (hb : |b| ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (htb : t ≤ b) :
    drift (huber u) m b ≤ drift (huber u) m t + u*(b-t) := by
  obtain ⟨p, q, hp, hq, he⟩ := affine_pair_attains hm hb hu
  have hp' := slope_mono hm (hp.trans hu1) (show |u| ≤ 1 by rwa [abs_of_nonneg hu])
    (abs_le.mp hp).2
  have hq' := slope_mono hm (show |-u| ≤ 1 by rwa [abs_neg, abs_of_nonneg hu])
    (hq.trans hu1) (abs_le.mp hq).1
  have hs : slope m p - slope m q ≤ 2*u := by
    unfold slope at hp' hq' ⊢
    linarith only [hp', hq']
  have h := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr htb)
  have ht' := affine_pair_le hm ht hp hq
  unfold slope at h
  unfold affine at he ht'
  unfold drift
  linarith only [he, ht', h]


/-! ## The fresh sign estimate -/

theorem huber_split (u b : ℝ) :
    huber u b = (min |b| u)^2/2 + u*(|b| - min |b| u) := by
  unfold huber
  by_cases h : |b| ≤ u
  · rw [if_pos h, min_eq_left h, sq_abs]
    ring
  rw [if_neg h, min_eq_right (le_of_not_ge h)]
  ring

/-- Stop at the smaller of the strength and the knot. This version
retains the actual variance there. Widths larger than one are allowed. -/
theorem huber_drift_refined (hm : |m| ≤ 1) (hb : |b| ≤ 1) (hu : 0 ≤ u) :
    drift (huber u) m b ≤ variance m (min |b| u)/2 + u*(|b| - min |b| u) := by
  have ha : |(|b| : ℝ)| ≤ 1 := by rwa [abs_abs]
  rw [← drift_abs_strength]
  rcases le_total |b| u with h | h
  · rw [min_eq_left h, sub_self, mul_zero, add_zero]
    exact (huber_drift_variance hm ha hu).2
  rw [min_eq_right h]
  have hu' := h.trans hb
  have hk : |u| ≤ 1 := by rwa [abs_of_nonneg hu]
  exact (huber_growth hm hk ha hu hu' h).trans
    (add_le_add (huber_drift_variance hm hk hu).2 le_rfl)

private theorem min_strength_le (hb : |b| ≤ 1) (hu : 0 ≤ u) :
    |min |b| u| ≤ 1 := by
  rw [abs_of_nonneg (le_min (abs_nonneg b) hu)]
  exact (min_le_left _ _).trans hb

/-- Signed correlation form of the one-step inequality. -/
theorem huber_drift (hm : |m| ≤ 1) (hb : |b| ≤ 1) (hu : 0 ≤ u) :
    drift (huber u) m b ≤ huber u b - (min |b| u)^2 * m^2 / 2 := by
  rw [huber_split]
  linarith only [huber_drift_refined hm hb hu, variance_le hm (min_strength_le hb hu)]

/-- Equation (1) with the nonnegative strength convention of the text. -/
theorem fresh_sign (hm : |m| ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hu : 0 < u) :
    drift (huber u) m b ≤ huber u b - 1/2 * (min b u)^2 * m^2 := by
  have h := huber_drift hm (show |b| ≤ 1 by rwa [abs_of_nonneg hb]) hu.le
  rw [abs_of_nonneg hb] at h
  linarith only [h]

theorem huber_drift_strict (hm : |m| ≤ 1) (hb : |b| ≤ 1)
    (hu : 0 < u) (hm0 : m ≠ 0) (hb0 : b ≠ 0) :
    drift (huber u) m b < huber u b := by
  have h := lt_min (abs_pos.mpr hb0) hu
  have hs := mul_pos (sq_pos_of_ne_zero h.ne') (sq_pos_of_ne_zero hm0)
  linarith only [hs, huber_drift hm hb hu.le]

theorem abs_drift_strict (hm : |m| ≤ 1) (hb : |b| ≤ 1)
    (hm0 : m ≠ 0) (hb0 : b ≠ 0) :
    drift abs m b < |b| := by
  have h := lt_min (abs_pos.mpr hb0) (abs_pos.mpr hm0)
  linarith only [h, abs_saving hm hb]

theorem drift_uniform (V : ℝ → ℝ) (even : ∀ x, V (-x) = V x) (b : ℝ) :
    drift V 0 b = V b - V 0 := by
  simp only [drift, after, mass, posterior, zero_add, zero_mul, add_zero, div_one, even]
  ring

theorem huber_drift_uniform (hu : 0 ≤ u) (b : ℝ) :
    drift (huber u) 0 b = huber u b := by
  rw [drift_uniform _ (huber_even u), huber_zero hu, sub_zero]


/-! ## Sharpness and endpoints -/

/-- A perfect observation recovers the prior law of the hidden sign. -/
theorem after_perfect (V : ℝ → ℝ) (hm : |m| ≤ 1) (hb : |b| = 1) :
    after V m b = (1+m)/2 * V 1 + (1-m)/2 * V (-1) := by
  have h : after V m 1 = (1+m)/2 * V 1 + (1-m)/2 * V (-1) := by
    rw [after_of_bayes V hm (show |(1 : ℝ)| ≤ 1 by norm_num) (p := 1) (q := -1)
      (by unfold mass; ring) (by unfold mass; ring)]
    unfold mass
    ring
  have e := drift_abs_strength V m b
  rw [hb, drift, drift, h] at e
  exact (sub_left_inj.mp e).symm

theorem variance_lt (hm : |m| < 1) (hb : |b| < 1) (hm0 : m ≠ 0) (hb0 : b ≠ 0) :
    variance m b < b^2 * (1-m^2) := by
  have a := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one m).mpr hm)
  have h : 1-m^2 < 1-b^2*m^2 :=
    sub_lt_sub_left (mul_lt_of_lt_one_left (sq_pos_of_ne_zero hm0)
      ((sq_lt_one_iff_abs_lt_one b).mpr hb)) 1
  rw [variance_eq hm.le hb.le, div_lt_iff (a.trans h), pow_two (1-m^2), ← mul_assoc]
  exact mul_lt_mul_of_pos_left h (mul_pos (sq_pos_of_ne_zero hb0) a)

/-- For interior, nonzero priors there is further slack even after
subtracting the stated remainder, provided the truncated strength is below 1. -/
theorem huber_strict_remainder (hm : |m| < 1) (hb : |b| ≤ 1) (hu : 0 < u)
    (hm0 : m ≠ 0) (hb0 : b ≠ 0) (hk : min |b| u < 1) :
    drift (huber u) m b < huber u b - (min |b| u)^2 * m^2 / 2 := by
  have hp := lt_min (abs_pos.mpr hb0) hu
  have ht : |min |b| u| < 1 := by rwa [abs_of_pos hp]
  rw [huber_split]
  linarith only [huber_drift_refined hm.le hb hu.le, variance_lt hm ht hm0 hp.ne']

/-- Complete equality set of the bound *with* its remainder. -/
theorem huber_remainder_eq_iff (hm : |m| ≤ 1) (hb : |b| ≤ 1) (hu : 0 ≤ u) :
    drift (huber u) m b = huber u b - (min |b| u)^2 * m^2 / 2 ↔
      m = 0 ∨ b = 0 ∨ u = 0 ∨ (|m| = 1 ∧ |b| ≤ u) ∨ (|b| = 1 ∧ 1 ≤ u) := by
  by_cases hm0 : m = 0
  · subst m
    simp [huber_drift_uniform hu]
  by_cases hb0 : b = 0
  · subst b
    simp [drift_zero_strength, huber_zero hu, min_eq_left hu]
  by_cases hu0 : u = 0
  · subst u
    simp [drift, after, huber_at_zero_width, min_eq_right (abs_nonneg b)]
  have hu' : 0 < u := hu.lt_of_ne (Ne.symm hu0)
  simp only [hm0, hb0, hu0, false_or]
  rcases hm.eq_or_lt with he | hi
  · rw [drift_known _ he, ← sq_abs m, he, huber_split]
    rcases le_or_gt |b| u with hlo | hhi
    · simp [hlo, min_eq_left hlo]
    have hp := mul_pos hu' (sub_pos.mpr hhi)
    rw [min_eq_right hhi.le]
    constructor
    · intro h
      exfalso
      linarith only [h, hp]
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith
  simp only [hi.ne, false_and, false_or]
  constructor
  · intro he
    have hk : 1 ≤ min |b| u := le_of_not_gt fun h =>
      (huber_strict_remainder hi hb hu' hm0 hb0 h).ne he
    exact ⟨le_antisymm hb (le_min_iff.mp hk).1, (le_min_iff.mp hk).2⟩
  rintro ⟨he, h⟩
  have e : b^2 = 1 := by rw [← sq_abs, he, one_pow]
  rw [drift, after_perfect _ hi.le he, huber_even u 1]
  have h₁ : huber u 1 = 1/2 := by simp [huber, h]
  have h₂ : huber u m = m^2/2 := if_pos (hi.le.trans h)
  have h₃ : huber u b = b^2/2 := if_pos (hb.trans h)
  rw [h₁, h₂, h₃, e, he, min_eq_left h]
  ring

/-- The raw signed correlation cannot replace its magnitude inside the
minimum. A known label already contradicts that extension. -/
theorem negative_strength_counterexample (hu : 0 < u) (h : b < -u) :
    huber u b - (min b u)^2 * (1 : ℝ)^2 / 2 < drift (huber u) 1 b := by
  have hb : b < 0 := by linarith
  have hbu : ¬ |b| ≤ u := by rw [abs_of_neg hb]; linarith
  rw [drift_known _ abs_one, huber, if_neg hbu, abs_of_neg hb, min_eq_left (hb.le.trans hu.le)]
  linarith only [sq_pos_of_ne_zero (show b+u ≠ 0 by linarith)]


/-! ## The separate-sign savings used at a second purchase

These are single-step statements relative to the value at a uniform
prior. They do not assume any price bound or model the purchase history.
-/

theorem drift_scale (V : ℝ → ℝ) (k m b : ℝ) :
    drift (fun x => k * V x) m b = k * drift V m b := by
  simp only [drift, after]
  ring

theorem scaled_abs_saving (hm : |m| ≤ 1) (hb : |b| ≤ 1) (a : ℝ) :
    |b|/a - drift (fun x => |x|/a) m b = min |b| |m| / a := by
  have h := drift_scale abs a⁻¹ m b
  simp only [div_eq_mul_inv, mul_comm _ a⁻¹, h, ← mul_sub, abs_saving hm hb]

theorem second_abs_saving (hm : |m| ≤ 1) (hb : |b| ≤ 1)
    {a : ℝ} (ha : 0 < a) (ham : a ≤ |m|) (hab : a ≤ |b|) :
    1 ≤ |b|/a - drift (fun x => |x|/a) m b := by
  rw [scaled_abs_saving hm hb, le_div_iff ha, one_mul]
  exact le_min hab ham

private theorem min_ratio (b : ℝ) (hu : 0 < u) :
    min 1 (b^2/u^2) = (min |b| u)^2/u^2 := by
  have h : 0 < u^2 := sq_pos_of_ne_zero hu.ne'
  rcases le_total |b| u with hlo | hhi
  · have h' : b^2 ≤ u^2 := sq_le_sq.mpr (by rwa [abs_of_pos hu])
    rw [min_eq_left hlo, sq_abs, min_eq_right ((div_le_one h).mpr h')]
  have h' : u^2 ≤ b^2 := sq_le_sq.mpr (by rwa [abs_of_pos hu])
  rw [min_eq_right hhi, div_self h.ne', min_eq_left ((one_le_div h).mpr h')]

theorem scaled_huber_saving (hm : |m| ≤ 1) (hb : |b| ≤ 1) (hu : 0 < u)
    {c : ℝ} (hc : 0 ≤ c) :
    c*m^2 * min 1 (b^2/u^2) ≤
      2*c*huber u b/u^2 - drift (fun x => 2*c*huber u x/u^2) m b := by
  have hk := div_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hc) (sq_nonneg u)
  have h := mul_le_mul_of_nonneg_left (huber_drift hm hb hu.le) hk
  have hs (x : ℝ) : 2*c*huber u x/u^2 = 2*c/u^2 * huber u x := by ring
  simp only [hs, drift_scale, min_ratio b hu]
  calc
    _ = 2*c/u^2 * huber u b - 2*c/u^2 * (huber u b - (min |b| u)^2*m^2/2) := by ring
    _ ≤ _ := sub_le_sub_left h _

theorem second_huber_saving (hm : |m| ≤ 1) (hb : |b| ≤ 1) (hu : 0 < u) (hu1 : u ≤ 1)
    {c a : ℝ} (hc : 1 ≤ c) (ha : 0 ≤ a) (ham : a ≤ |m|) (hab : a ≤ |b|) :
    a^4 ≤ 2*c*huber u b/u^2 - drift (fun x => 2*c*huber u x/u^2) m b := by
  have h₁ : a^2 ≤ m^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg ha])
  have h₂ : a^2 ≤ b^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg ha])
  have h₃ : u^2 ≤ 1 := (sq_le_one_iff_abs_le_one u).mpr (by rwa [abs_of_pos hu])
  have h₄ : a^2 ≤ min 1 (b^2/u^2) := by
    apply le_min (h₂.trans ((sq_le_one_iff_abs_le_one b).mpr hb))
    rw [le_div_iff (sq_pos_of_ne_zero hu.ne')]
    exact (mul_le_of_le_one_right (sq_nonneg a) h₃).trans h₂
  have h₅ := h₁.trans (le_mul_of_one_le_left (sq_nonneg m) hc)
  calc
    a^4 = a^2 * a^2 := by ring
    _ ≤ c*m^2 * min 1 (b^2/u^2) :=
      mul_le_mul h₅ h₄ (sq_nonneg a) ((sq_nonneg a).trans h₅)
    _ ≤ _ := scaled_huber_saving hm hb hu (zero_le_one.trans hc)

end
end MkFresh

#print axioms MkFresh.after_of_bayes
#print axioms MkFresh.drift_known
#print axioms MkFresh.after_perfect
#print axioms MkFresh.variance_eq
#print axioms MkFresh.variance_le
#print axioms MkFresh.drift_abs
#print axioms MkFresh.huber_drift_variance
#print axioms MkFresh.huber_growth
#print axioms MkFresh.huber_drift_refined
#print axioms MkFresh.huber_drift
#print axioms MkFresh.fresh_sign
#print axioms MkFresh.huber_drift_strict
#print axioms MkFresh.abs_drift_strict
#print axioms MkFresh.huber_remainder_eq_iff
#print axioms MkFresh.negative_strength_counterexample
#print axioms MkFresh.scaled_abs_saving
#print axioms MkFresh.second_abs_saving
#print axioms MkFresh.scaled_huber_saving
#print axioms MkFresh.second_huber_saving
