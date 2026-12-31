import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The common-mass gap for independent observations

All laws and tables are finite and strictly positive. The reference record
is fixed. Caps need only compare each row to that reference. We keep arbitrary
positive prefix weights through the induction on the number of letters.
-/

noncomputable section
open Finset Real
namespace BlanketGap

variable {Z Y V : Type*}

def mass [Fintype Y] (p : Y → ℝ) : ℝ := ∑ y, p y

def normalize [Fintype Y] (f : Y → ℝ) (y : Y) : ℝ := f y / mass f

structure Law [Fintype Y] (p : Y → ℝ) : Prop where
  pos : ∀ y, 0 < p y
  total : mass p = 1

def kl [Fintype Y] (p q : Y → ℝ) : ℝ := ∑ y, p y * log (p y / q y)

def J (a : ℝ) := a * tanh (a / 2)

/-- Magnitude of the chord slope, continuously extended at zero. -/
def slope (a : ℝ) := if a = 0 then (1 : ℝ) else a / sinh a

section Analysis

private theorem half_angle (t : ℝ) :
    tanh t * sinh (2 * t) = cosh (2 * t) - 1 := by
  rw [tanh_eq_sinh_div_cosh, sinh_two_mul, cosh_two_mul, cosh_sq]
  field_simp [(cosh_pos t).ne']
  ring

theorem slope_le_one {a : ℝ} (ha : 0 ≤ a) : slope a ≤ 1 := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, slope]
  · rw [slope, if_neg h.ne', div_le_iff (sinh_pos_iff.mpr h), one_mul]
    exact self_le_sinh_iff.mpr ha

/-- The two tangent inequalities for log at u give its secant lower bound.
This form avoids division by the width of the interval. -/
private theorem secant {l u b j k : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hub : u ≤ b)
    (hlb : l < b) (el : -log l = j + k * (1 - l)) (eb : -log b = j + k * (1 - b)) :
    -log u ≤ j + k * (1 - u) := by
  have hu := hl.trans_le hlu
  have tangent (x : ℝ) (hx : 0 < x) : (log x - log u) * u ≤ x - u := by
    have ht := log_le_sub_one_of_pos (div_pos hx hu)
    rw [log_div hx.ne' hu.ne', ← div_self hu.ne', ← sub_div] at ht
    exact (le_div_iff hu).mp ht
  have h₁ := mul_le_mul_of_nonneg_left (tangent l hl) (sub_nonneg.mpr hub)
  have h₂ := mul_le_mul_of_nonneg_left (tangent b (hl.trans hlb)) (sub_nonneg.mpr hlu)
  rw [show log l = -(j + k * (1 - l)) by linarith only [el]] at h₁
  rw [show log b = -(j + k * (1 - b)) by linarith only [eb]] at h₂
  apply le_of_mul_le_mul_right _ (mul_pos hu (sub_pos.mpr hlb))
  linarith only [h₁, h₂]

theorem log_chord {a u : ℝ} (ha : 0 ≤ a) (hl : exp (-a) ≤ u) (hb : u ≤ exp a) :
    -log u ≤ J a + slope a * (1 - u) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp only [neg_zero, exp_zero] at hl hb
    simp [le_antisymm hb hl, J]
  have hk : slope a * sinh a = a := by
    rw [slope, if_neg h.ne', div_mul_cancel₀ _ (sinh_pos_iff.mpr h).ne']
  have hj : J a = slope a * (cosh a - 1) := by
    have hh := half_angle (a / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hh
    rw [← hh, mul_left_comm, hk, mul_comm, J]
  rw [sinh_eq] at hk
  apply secant (exp_pos _) hl hb (exp_lt_exp.mpr (neg_lt_self h))
  · rw [log_exp, hj, cosh_eq]
    linarith only [hk]
  · rw [log_exp, hj, cosh_eq]
    linarith only [hk]

end Analysis

section Laws

variable [Fintype Y] {p q U : Y → ℝ}

theorem mass_pos [Nonempty Y] (hp : ∀ y, 0 < p y) : 0 < mass p :=
  sum_pos (fun y _ => hp y) univ_nonempty

theorem law_normalize [Nonempty Y] (hp : ∀ y, 0 < p y) : Law (normalize p) := by
  have h := mass_pos hp
  refine ⟨fun y => div_pos (hp y) h, ?_⟩
  unfold mass normalize
  rw [← sum_div]
  exact div_self h.ne'

theorem kl_nonneg (hp : Law p) (hq : Law q) : 0 ≤ kl p q := by
  have h (y : Y) : p y - q y ≤ p y * log (p y / q y) := by
    have ht := log_le_sub_one_of_pos (div_pos (hq.pos y) (hp.pos y))
    rw [← inv_div, log_inv, inv_div] at ht
    have hm := mul_le_mul_of_nonneg_left ht (hp.pos y).le
    rw [mul_sub, mul_div_cancel₀ _ (hp.pos y).ne', mul_one] at hm
    linarith only [hm]
  have hs := sum_le_sum (s := univ) fun y _ => h y
  rw [sum_sub_distrib, show ∑ y, p y = 1 from hp.total,
    show ∑ y, q y = 1 from hq.total, sub_self] at hs
  exact hs

def mean (p U : Y → ℝ) : ℝ := ∑ y, p y * U y

theorem mean_pos [Nonempty Y] (hp : Law p) (hu : ∀ y, 0 < U y) : 0 < mean p U :=
  sum_pos (fun y _ => mul_pos (hp.pos y) (hu y)) univ_nonempty

/-- Exact cancellation of the reference row in a normalized density. -/
theorem kl_of_density [Nonempty Y] (hp : Law p) (hu : ∀ y, 0 < U y)
    (hq : ∀ y, q y = p y * U y / mean p U) :
    kl p q = log (mean p U) - ∑ y, p y * log (U y) := by
  have hm := mean_pos hp hu
  have h (y : Y) : log (p y / q y) = log (mean p U) - log (U y) := by
    rw [hq, log_div (hp.pos y).ne' (div_pos (mul_pos (hp.pos y) (hu y)) hm).ne',
      log_div (mul_pos (hp.pos y) (hu y)).ne' hm.ne',
      log_mul (hp.pos y).ne' (hu y).ne']
    ring
  unfold kl
  simp_rw [h, mul_sub]
  rw [sum_sub_distrib, ← sum_mul, show ∑ y, p y = 1 from hp.total, one_mul]

/-- The refined bound still charges the actual mean m of the unnormalized U. -/
theorem density_bound [Nonempty Y] {a : ℝ} (hp : Law p) (ha : 0 ≤ a)
    (bounds : ∀ y, exp (-a) ≤ U y ∧ U y ≤ exp a)
    (hq : ∀ y, q y = p y * U y / mean p U) :
    kl p q ≤ J a + log (mean p U) + (1 - mean p U) * slope a := by
  have hu (y : Y) := (exp_pos _).trans_le (bounds y).1
  have h (y : Y) :
      -(p y * log (U y)) ≤ p y * J a + (p y - p y * U y) * slope a := by
    have hc := log_chord ha (bounds y).1 (bounds y).2
    linarith only [mul_le_mul_of_nonneg_left hc (hp.pos y).le]
  have hs := sum_le_sum (s := univ) fun y _ => h y
  rw [sum_neg_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib,
    show ∑ y, p y = 1 from hp.total, one_mul] at hs
  rw [kl_of_density hp hu hq]
  unfold mean
  linarith only [hs]

theorem kl_le_J_of_density [Nonempty Y] {a : ℝ} (hp : Law p) (ha : 0 ≤ a)
    (bounds : ∀ y, exp (-a) ≤ U y ∧ U y ≤ exp a) (hm : mean p U ≤ 1)
    (hq : ∀ y, q y = p y * U y / mean p U) : kl p q ≤ J a := by
  have hpos := mean_pos hp fun y => (exp_pos _).trans_le (bounds y).1
  have hs := mul_le_mul_of_nonneg_left (slope_le_one ha) (sub_nonneg.mpr hm)
  linarith only [density_bound hp ha bounds hq, log_le_sub_one_of_pos hpos, hs]

end Laws

section Tables

variable [Fintype Z] [Nonempty Z]

/-- A separate minimizing record is allowed for each outcome. -/
def envelope (c : Z → V → ℝ) (v : V) : ℝ := univ.inf' univ_nonempty (fun z => c z v)

theorem envelope_le (c : Z → V → ℝ) (z : Z) (v : V) : envelope c v ≤ c z v :=
  inf'_le (fun t => c t v) (mem_univ z)

theorem envelope_attained (c : Z → V → ℝ) (v : V) : ∃ z, envelope c v = c z v := by
  obtain ⟨z, _, hz⟩ := exists_mem_eq_inf' univ_nonempty (fun z => c z v)
  exact ⟨z, hz⟩

theorem envelope_pos {c : Z → V → ℝ} (hc : ∀ z v, 0 < c z v) (v : V) :
    0 < envelope c v := by
  obtain ⟨z, hz⟩ := envelope_attained c v
  rw [hz]
  exact hc z v

variable [Fintype Y] [Fintype V]

def blanket (c : Z → V → ℝ) : V → ℝ := normalize (envelope c)

/-- Only the distinguished row must be within log distance a of all the others. -/
structure Rows (p : Z → Y → ℝ) (x : Z) (a : ℝ) : Prop where
  law : ∀ z, Law (p z)
  cap : ∀ z y, |log (p z y / p x y)| ≤ a

def joint (p : Z → Y → ℝ) (c : Z → V → ℝ) (z : Z) (t : Y × V) : ℝ :=
  c z t.2 * p z t.1

def marginal (f : Y × V → ℝ) (y : Y) : ℝ := ∑ v, f (y, v)

def U (p : Z → Y → ℝ) (c : Z → V → ℝ) (x : Z) (y : Y) : ℝ :=
  marginal (envelope (joint p c)) y / (mass (envelope c) * p x y)

variable {x : Z} {a : ℝ} {p : Z → Y → ℝ} {c : Z → V → ℝ}

theorem Rows.ratio (hp : Rows p x a) (z : Z) (y : Y) :
    exp (-a) * p x y ≤ p z y ∧ p z y ≤ exp a * p x y := by
  have hx := (hp.law x).pos y
  have hr := div_pos ((hp.law z).pos y) hx
  obtain ⟨hl, hb⟩ := abs_le.mp (hp.cap z y)
  rw [← exp_le_exp, exp_log hr, le_div_iff hx] at hl
  rw [← exp_le_exp, exp_log hr, div_le_iff hx] at hb
  exact ⟨hl, hb⟩

theorem joint_pos (hp : Rows p x a) (hc : ∀ z v, 0 < c z v) (z : Z) (t : Y × V) :
    0 < joint p c z t := mul_pos (hc z t.2) ((hp.law z).pos t.1)

/-- Before summing over suffixes, the upper estimate uses a minimizer of c
alone. The lower estimate holds simultaneously for all records. -/
theorem joint_bounds (hp : Rows p x a) (hc : ∀ z v, 0 < c z v) (y : Y) (v : V) :
    envelope c v * (exp (-a) * p x y) ≤ envelope (joint p c) (y, v) ∧
    envelope (joint p c) (y, v) ≤ envelope c v * (exp a * p x y) := by
  constructor
  · apply le_inf'
    intro z _
    exact mul_le_mul (envelope_le c z v) (hp.ratio z y).1
      (mul_pos (exp_pos _) ((hp.law x).pos y)).le (hc z v).le
  · obtain ⟨z, hz⟩ := envelope_attained c v
    rw [hz]
    exact (envelope_le _ z _).trans (mul_le_mul_of_nonneg_left (hp.ratio z y).2 (hc z v).le)

/-- Moving the minimum outside the letter sum can only increase the result.
The chosen record depends on the suffix, but is held fixed across letters. -/
theorem marginal_mass_le (hp : Rows p x a) (c : Z → V → ℝ) :
    mass (marginal (envelope (joint p c))) ≤ mass (envelope c) := by
  unfold mass marginal
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  obtain ⟨z, hz⟩ := envelope_attained c v
  calc
    _ ≤ ∑ y, c z v * p z y := sum_le_sum fun y _ => envelope_le (joint p c) z (y, v)
    _ = envelope c v := by rw [← mul_sum, show ∑ y, p z y = 1 from (hp.law z).total,
      mul_one, hz]

variable [Nonempty V]

theorem U_bounds (hp : Rows p x a) (hc : ∀ z v, 0 < c z v) (y : Y) :
    exp (-a) ≤ U p c x y ∧ U p c x y ≤ exp a := by
  have hd := mul_pos (mass_pos (envelope_pos hc)) ((hp.law x).pos y)
  unfold U marginal
  rw [le_div_iff hd, div_le_iff hd, mul_left_comm (exp (-a)), mul_left_comm (exp a)]
  unfold mass
  rw [sum_mul, sum_mul]
  exact ⟨sum_le_sum fun v _ => (joint_bounds hp hc y v).1,
    sum_le_sum fun v _ => (joint_bounds hp hc y v).2⟩

theorem weighted_U (hp : Rows p x a) (c : Z → V → ℝ) (y : Y) :
    p x y * U p c x y = marginal (envelope (joint p c)) y / mass (envelope c) := by
  rw [U, ← div_div, mul_div_cancel₀ _ ((hp.law x).pos y).ne']

theorem mean_U (hp : Rows p x a) (c : Z → V → ℝ) :
    mean (p x) (U p c x) = mass (marginal (envelope (joint p c))) / mass (envelope c) := by
  unfold mean
  simp_rw [weighted_U hp, ← sum_div]
  rfl

theorem mean_U_le_one (hp : Rows p x a) (hc : ∀ z v, 0 < c z v) :
    mean (p x) (U p c x) ≤ 1 := by
  rw [mean_U hp, div_le_iff (mass_pos (envelope_pos hc)), one_mul]
  exact marginal_mass_le hp c

theorem marginal_mass (f : Y × V → ℝ) : mass (marginal f) = mass f := by
  unfold mass marginal
  rw [Fintype.sum_prod_type]

theorem marginal_normalize (f : Y × V → ℝ) :
    marginal (normalize f) = normalize (marginal f) := by
  funext y
  unfold normalize
  rw [marginal_mass]
  exact (sum_div _ _ _).symm

/-- The conditional row at this prefix is the marginal of the normalized
joint envelope. No cap on the normalized density is assumed. -/
theorem conditional_density (hp : Rows p x a) (hc : ∀ z v, 0 < c z v) (y : Y) :
    marginal (blanket (joint p c)) y = p x y * U p c x y / mean (p x) (U p c x) := by
  rw [blanket, marginal_normalize, weighted_U hp, mean_U hp,
    div_div_div_cancel_right _ (mass_pos (envelope_pos hc)).ne']
  rfl

variable [Nonempty Y]

theorem mean_U_lower (hp : Rows p x a) (hc : ∀ z v, 0 < c z v) :
    exp (-a) ≤ mean (p x) (U p c x) := by
  calc
    _ = ∑ y, p x y * exp (-a) := by
      rw [← sum_mul, show ∑ y, p x y = 1 from (hp.law x).total, one_mul]
    _ ≤ _ := sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (U_bounds hp hc y).1 ((hp.law x).pos y).le

/-- Normalization preserves the lower cap. The general upper cap here is exp(2a). -/
theorem normalized_bounds (hp : Rows p x a) (hc : ∀ z v, 0 < c z v) (y : Y) :
    exp (-a) ≤ marginal (blanket (joint p c)) y / p x y ∧
      marginal (blanket (joint p c)) y / p x y ≤ exp (2 * a) := by
  have hm := mean_U_lower hp hc
  have hpos := (exp_pos _).trans_le hm
  rw [conditional_density hp hc, div_right_comm, mul_div_cancel_left₀ _ ((hp.law x).pos y).ne',
    le_div_iff hpos, div_le_iff hpos]
  constructor
  · exact (mul_le_of_le_one_right (exp_pos _).le (mean_U_le_one hp hc)).trans (U_bounds hp hc y).1
  · apply (U_bounds hp hc y).2.trans
    exact (show exp a = exp (2 * a) * exp (-a) by rw [← exp_add]; ring_nf).trans_le
      (mul_le_mul_of_nonneg_left hm (exp_pos _).le)

theorem conditional_kl (hp : Rows p x a) (hc : ∀ z v, 0 < c z v) :
    kl (p x) (marginal (blanket (joint p c))) =
      log (mean (p x) (U p c x)) - ∑ y, p x y * log (U p c x y) :=
  kl_of_density (hp.law x) (fun y => (exp_pos _).trans_le (U_bounds hp hc y).1)
    (conditional_density hp hc)

theorem conditional_kl_le_J (hp : Rows p x a) (hc : ∀ z v, 0 < c z v) :
    kl (p x) (marginal (blanket (joint p c))) ≤ J a := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  have ha := (abs_nonneg _).trans (hp.cap x y)
  exact kl_le_J_of_density (hp.law x) ha (U_bounds hp hc) (mean_U_le_one hp hc)
    (conditional_density hp hc)

end Tables

section Chain

variable [Fintype Y] [Fintype V] [Nonempty Y] [Nonempty V]

theorem marginal_pos {f : Y × V → ℝ} (hf : ∀ t, 0 < f t) (y : Y) :
    0 < marginal f y := sum_pos (fun v _ => hf (y, v)) univ_nonempty

/-- Factor the joint normalized law into the first marginal and a normalized
suffix slice. Both normalizers are finite sums of entries of f. -/
theorem normalize_factor {f : Y × V → ℝ} (hf : ∀ t, 0 < f t) (y : Y) (v : V) :
    normalize f (y, v) = marginal (normalize f) y * normalize (fun t => f (y, t)) v := by
  rw [marginal_normalize]
  unfold normalize
  rw [marginal_mass]
  change f (y, v) / mass f = marginal f y / mass f * (f (y, v) / marginal f y)
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (marginal_pos hf y).ne']

theorem kl_chain {p : Y → ℝ} {r : V → ℝ} {f : Y × V → ℝ}
    (hp : Law p) (hr : Law r) (hf : ∀ t, 0 < f t) :
    kl (fun t => p t.1 * r t.2) (normalize f) =
      kl p (marginal (normalize f)) +
        ∑ y, p y * kl r (normalize (fun v => f (y, v))) := by
  have hx := marginal_pos (law_normalize hf).pos
  have hy (y : Y) (v : V) := (law_normalize (fun t => hf (y, t))).pos v
  have hlog (y : Y) (v : V) :
      log (p y * r v / normalize f (y, v)) =
        log (p y / marginal (normalize f) y) +
        log (r v / normalize (fun t => f (y, t)) v) := by
    rw [normalize_factor hf, ← div_mul_div_comm]
    exact log_mul (div_pos (hp.pos y) (hx y)).ne' (div_pos (hr.pos v) (hy y v)).ne'
  unfold kl
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  change (∑ v, p y * r v * log (p y * r v / normalize f (y, v))) = _
  simp_rw [hlog, mul_add, mul_assoc]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, show ∑ v, r v = 1 from hr.total,
    one_mul]

end Chain

section Gap

variable [Fintype Z] [Nonempty Z] [Fintype Y]

def B (p : Z → Y → ℝ) : ℝ := -log (mass (envelope p))

def worstLog (p : Z → Y → ℝ) (x : Z) (y : Y) : ℝ :=
  univ.sup' univ_nonempty (fun z => log (p x y / p z y))

def L (p : Z → Y → ℝ) (x : Z) : ℝ := ∑ y, p x y * worstLog p x y

theorem worstLog_eq {p : Z → Y → ℝ} (hp : ∀ z y, 0 < p z y) (x : Z) (y : Y) :
    worstLog p x y = log (p x y / envelope p y) := by
  apply le_antisymm
  · apply sup'_le
    intro z _
    exact log_le_log (div_pos (hp x y) (hp z y))
      (div_le_div_of_nonneg_left (hp x y).le (envelope_pos hp y) (envelope_le p z y))
  · obtain ⟨z, hz⟩ := envelope_attained p y
    rw [hz]
    exact le_sup' (fun t => log (p x y / p t y)) (mem_univ z)

variable [Nonempty Y] {p : Z → Y → ℝ}

/-- This identity holds for any positive experiment, without independence. -/
theorem gap_eq_kl (hp : ∀ z, Law (p z)) (x : Z) :
    L p x - B p = kl (p x) (blanket p) := by
  have hf := envelope_pos fun z => (hp z).pos
  have hm := mass_pos hf
  have h (y : Y) : log (p x y / blanket p y) = worstLog p x y + log (mass (envelope p)) := by
    rw [worstLog_eq (fun z => (hp z).pos), blanket, normalize,
      log_div ((hp x).pos y).ne' (div_pos (hf y) hm).ne', log_div (hf y).ne' hm.ne',
      log_div ((hp x).pos y).ne' (hf y).ne']
    ring
  unfold L B kl
  simp_rw [h, mul_add]
  rw [sum_add_distrib, ← sum_mul, show ∑ y, p x y = 1 from (hp x).total, one_mul, sub_neg_eq_add]

theorem gap_nonneg (hp : ∀ z, Law (p z)) (x : Z) : 0 ≤ L p x - B p := by
  rw [gap_eq_kl hp]
  exact kl_nonneg (hp x) (law_normalize (envelope_pos (fun z => (hp z).pos)))

end Gap

/-- Reindex a joint law together with its unnormalized comparison weights. -/
theorem kl_reindex [Fintype Y] [Fintype V] (e : Y ≃ V)
    {p f : Y → ℝ} {r g : V → ℝ} (hp : ∀ y, p y = r (e y)) (hf : ∀ y, f y = g (e y)) :
    kl p (normalize f) = kl r (normalize g) := by
  have h : mass f = mass g := Fintype.sum_equiv e f g hf
  unfold kl normalize
  rw [h]
  exact Fintype.sum_equiv e _ _ fun y => by rw [hp y, hf y]

section Products

variable [Fintype Z] [Nonempty Z]

/-- A first-letter bound and a uniform suffix bound add. The suffix comparison
weights are updated using the observed letter, separately for each record. -/
theorem joint_kl_le [Fintype Y] [Fintype V] [Nonempty Y] [Nonempty V]
    {p : Z → Y → ℝ} {c : Z → V → ℝ} {r : V → ℝ} {x : Z} {a d : ℝ}
    (hp : Rows p x a) (hc : ∀ z v, 0 < c z v) (hr : Law r)
    (tail : ∀ y, kl r (blanket (fun z v => c z v * p z y)) ≤ d) :
    kl (fun t => p x t.1 * r t.2) (blanket (joint p c)) ≤ J a + d := by
  rw [blanket, kl_chain (hp.law x) hr (envelope_pos (joint_pos hp hc))]
  apply add_le_add (conditional_kl_le_J hp hc)
  calc
    _ ≤ ∑ y, p x y * d := by
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (tail y) ((hp.law x).pos y).le
    _ = d := by rw [← sum_mul, show ∑ y, p x y = 1 from (hp.law x).total, one_mul]

/-- The row at each date may have a different finite alphabet. -/
def word {n : ℕ} {A : Fin n → Type*} (p : ∀ i, Z → A i → ℝ) (z : Z)
    (w : ∀ i, A i) : ℝ := ∏ i, p i z (w i)

theorem word_law {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {p : ∀ i, Z → A i → ℝ} (hp : ∀ i z, Law (p i z)) (z : Z) : Law (word p z) := by
  refine ⟨fun w => prod_pos (fun i _ => (hp i z).pos (w i)), ?_⟩
  unfold mass word
  rw [← Fintype.prod_sum (fun i => p i z)]
  exact prod_eq_one fun i _ => (hp i z).total

private def splitWord {n : ℕ} (A : Fin (n + 1) → Type*) :
    (∀ i, A i) ≃ A 0 × (∀ i : Fin n, A i.succ) where
  toFun w := (w 0, Fin.tail w)
  invFun t := Fin.cons t.1 t.2
  left_inv := Fin.cons_self_tail
  right_inv t := by
    apply Prod.ext
    · exact Fin.cons_zero (α := A) t.1 t.2
    · exact funext fun i => Fin.cons_succ (α := A) t.1 t.2 i

private theorem kl_singleton [Fintype V] [Unique V] {p f : V → ℝ}
    (hp : Law p) (hf : ∀ v, 0 < f v) : kl p (normalize f) = 0 := by
  have h := hp.total
  unfold mass at h
  rw [Fintype.sum_unique] at h
  unfold kl normalize mass
  rw [Fintype.sum_unique, Fintype.sum_unique, h, div_self (hf default).ne']
  simp

/-- Strong induction invariant. Each positive prefix weight w z multiplies
the whole remaining product at record z. The weights need no normalization. -/
theorem weighted_product {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {p : ∀ i, Z → A i → ℝ} {a : Fin n → ℝ}
    {x : Z} (hp : ∀ i, Rows (p i) x (a i)) (w : Z → ℝ) (hw : ∀ z, 0 < w z) :
    kl (word p x) (blanket (fun z v => w z * word p z v)) ≤ ∑ i, J (a i) := by
  induction n generalizing w with
  | zero =>
    have h := word_law (fun i => (hp i).law)
    rw [blanket, kl_singleton (h x) (envelope_pos (fun z v => mul_pos (hw z) ((h z).pos v)))]
    simp
  | succ n ih =>
    let q : ∀ i : Fin n, Z → A i.succ → ℝ := fun i => p i.succ
    let c := fun z v => w z * word q z v
    have hr : ∀ z, Law (word q z) := word_law fun i => (hp i.succ).law
    have hc : ∀ z v, 0 < c z v := fun z v => mul_pos (hw z) ((hr z).pos v)
    rw [Fin.sum_univ_succ]
    calc
      _ = kl (fun t => p 0 x t.1 * word q x t.2) (blanket (joint (p 0) c)) := by
        apply kl_reindex (splitWord A)
        · intro u
          exact Fin.prod_univ_succ (fun i => p i x (u i))
        · intro u
          have he : (fun z => w z * word p z u) =
              (fun z => joint (p 0) c z (splitWord A u)) := by
            funext z
            change w z * word p z u = (w z * word q z (Fin.tail u)) * p 0 z (u 0)
            unfold word
            rw [Fin.prod_univ_succ]
            change w z * (p 0 z (u 0) * word q z (Fin.tail u)) = _
            rw [← mul_assoc, mul_right_comm]
            rfl
          exact congrArg (fun f => univ.inf' univ_nonempty f) he
      _ ≤ _ := by
        apply joint_kl_le (hp 0) hc (hr x)
        intro y
        have he : (fun z v => c z v * p 0 z y) =
            (fun z v => (w z * p 0 z y) * word q z v) := by
          funext z v
          exact mul_right_comm _ _ _
        rw [he]
        exact ih (p := q) (a := fun i => a i.succ) (fun i => hp i.succ)
          (fun z => w z * p 0 z y) (fun z => mul_pos (hw z) (((hp 0).law z).pos y))

variable {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  {p : ∀ i, Z → A i → ℝ} {a : Fin n → ℝ}

theorem product_kl {x : Z} (hp : ∀ i, Rows (p i) x (a i)) :
    kl (word p x) (blanket (word p)) ≤ ∑ i, J (a i) := by
  simpa only [one_mul] using weighted_product hp (fun _ => 1) (fun _ => zero_lt_one)

theorem independent_gap {x : Z} (hp : ∀ i, Rows (p i) x (a i)) :
    0 ≤ L (word p) x - B (word p) ∧ L (word p) x - B (word p) ≤ ∑ i, J (a i) := by
  have h := word_law (fun i => (hp i).law)
  exact ⟨gap_nonneg h x, (gap_eq_kl h x).trans_le (product_kl hp)⟩

/-- The pairwise hypothesis in the manuscript, with each ordered pair tested. -/
theorem pairwise_gap (laws : ∀ i z, Law (p i z))
    (caps : ∀ i z t y, log (p i z y / p i t y) ≤ a i) (x : Z) :
    0 ≤ L (word p) x - B (word p) ∧ L (word p) x - B (word p) ≤ ∑ i, J (a i) := by
  apply independent_gap
  intro i
  refine ⟨laws i, fun z y => abs_le.mpr ⟨?_, caps i z x y⟩⟩
  have h := caps i x z y
  rw [← inv_div, log_inv] at h
  exact neg_le.mp h

end Products

section SmallTables

variable [Fintype Z] [Nonempty Z] [Fintype Y] [Nonempty Y] [Fintype V] [Nonempty V]
  {p : Z → Y → ℝ} {c : Z → V → ℝ} {x : Z} {a : ℝ}

/-- With at most two records or at most two current symbols, even the
normalized marginal obeys the original upper cap. The two alternatives
enumerate the records from x or the letters from the tested y. -/
theorem binary_upper (hp : Rows p x a) (hc : ∀ z v, 0 < c z v) (y : Y)
    (small : (∃ z, ∀ s, s = x ∨ s = z) ∨ (∃ t, ∀ u, u = y ∨ u = t)) :
    marginal (blanket (joint p c)) y ≤ exp a * p x y := by
  let f := envelope (joint p c)
  have hf : ∀ t, 0 < f t := envelope_pos (joint_pos hp hc)
  have perSuffix (v : V) : f (y, v) ≤ exp a * p x y * ∑ u, f (u, v) := by
    -- At the other symbols, a single rival together with x realizes every minimum.
    have pick : ∃ z, ∀ u, u = y ∨ f (u, v) = c x v * p x u ∨ f (u, v) = c z v * p z u := by
      rcases small with ⟨z, hz⟩ | ⟨t, ht⟩
      · refine ⟨z, fun u => ?_⟩
        obtain ⟨s, hs⟩ := envelope_attained (joint p c) (u, v)
        rcases hz s with rfl | rfl
        · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr hs)
      · obtain ⟨z, hz⟩ := envelope_attained (joint p c) (t, v)
        refine ⟨z, fun u => ?_⟩
        rcases ht u with h | rfl
        · exact Or.inl h
        · exact Or.inr (Or.inr hz)
    obtain ⟨z, hz⟩ := pick
    have h (u : Y) : f (y, v) * p z u ≤ exp a * p x y * f (u, v) := by
      rcases hz u with h | h | h
      · subst u
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hp.ratio z y).2 (hf _).le
      · rw [h]
        calc
          _ ≤ c x v * p x y * (exp a * p x u) :=
            mul_le_mul (envelope_le (joint p c) x (y, v)) (hp.ratio z u).2
              ((hp.law z).pos u).le (mul_pos (hc x v) ((hp.law x).pos y)).le
          _ = _ := by ring
      · rw [h]
        have hzy : f (y, v) ≤ c z v * (exp a * p x y) :=
          (envelope_le (joint p c) z (y, v)).trans
            (mul_le_mul_of_nonneg_left (hp.ratio z y).2 (hc z v).le)
        exact (mul_le_mul_of_nonneg_right hzy ((hp.law z).pos u).le).trans_eq (by ring)
    have hs := sum_le_sum (s := univ) fun u _ => h u
    rw [← mul_sum, ← mul_sum, show ∑ u, p z u = 1 from (hp.law z).total, mul_one] at hs
    exact hs
  rw [blanket, marginal_normalize, normalize, div_le_iff (mass_pos (marginal_pos hf))]
  unfold mass marginal
  rw [sum_comm (f := fun u v => envelope (joint p c) (u, v)), mul_sum]
  exact sum_le_sum fun v _ => perSuffix v

end SmallTables

/-- Conditioning a normalized joint table on a fixed prefix cancels the
global mass. The second coordinate here indexes prefixes. -/
theorem normalize_slice [Fintype Y] [Nonempty Y] [Fintype V] [Nonempty V]
    {f : Y × V → ℝ} (hf : ∀ t, 0 < f t) (v : V) :
    normalize (fun y => normalize f (y, v)) = normalize (fun y => f (y, v)) := by
  funext y
  unfold normalize mass
  rw [← sum_div]
  exact div_div_div_cancel_right _ (mass_pos hf).ne'

/-- A fixed observed prefix and an empty suffix are the one-column instance
of the same table as in conditional_kl_le_J and binary_upper. -/
theorem last_given_prefix [Fintype Z] [Nonempty Z] [Fintype Y] [Nonempty Y]
    [Fintype V] [Nonempty V] {p : Z → Y → ℝ} {r : Z → V → ℝ}
    (hp : ∀ z, Law (p z)) (hr : ∀ z, Law (r z)) (v : V) :
    normalize (fun y => blanket (joint p r) (y, v)) =
      marginal (blanket (joint p (fun z (_ : Unit) => r z v))) := by
  have hf (z : Z) (t : Y × V) : 0 < joint p r z t :=
    mul_pos ((hr z).pos t.2) ((hp z).pos t.1)
  unfold blanket
  rw [normalize_slice (envelope_pos hf), marginal_normalize]
  apply congrArg normalize
  funext y
  unfold marginal
  rw [Fintype.sum_unique]
  rfl

namespace Three

/- A two-date product. Records and second letters are {none, some true,
some false}. Each row of the second table is low on its own symbol. -/

def first (b : ℝ) (z : Option Bool) (v : Bool) : ℝ :=
  (if z.isSome = v then 1 else b) / (1 + b)

def letter (b : ℝ) (z y : Option Bool) : ℝ :=
  (if z = y then 1 else b) / (1 + 2 * b)

variable {b : ℝ}

private theorem level_cap (hb : 1 < b) {d : ℝ} (hd : 0 < d)
    (s t : Prop) [Decidable s] [Decidable t] :
    log (((if s then 1 else b) / d) / ((if t then 1 else b) / d)) ≤ log b := by
  rw [div_div_div_cancel_right _ hd.ne']
  have hp (u : Prop) [Decidable u] : 0 < (if u then 1 else b) := by
    split <;> positivity
  apply log_le_log (div_pos (hp s) (hp t))
  rw [div_le_iff (hp t)]
  split_ifs <;> nlinarith

theorem first_law (hb : 1 < b) (z : Option Bool) : Law (first b z) := by
  constructor
  · intro v
    unfold first
    split <;> positivity
  · unfold mass first
    rw [Fintype.sum_bool, ← add_div]
    apply (div_eq_iff (by positivity : 1 + b ≠ 0)).mpr
    cases z.isSome <;> simp [add_comm]

theorem letter_law (hb : 1 < b) (z : Option Bool) : Law (letter b z) := by
  constructor
  · intro y
    unfold letter
    split <;> positivity
  · unfold mass letter
    rw [Fintype.sum_option, Fintype.sum_bool, ← add_div, ← add_div]
    apply (div_eq_iff (by positivity : 1 + 2 * b ≠ 0)).mpr
    rcases z with _ | (_ | _) <;> simp <;> ring

theorem first_cap (hb : 1 < b) (z t : Option Bool) (v : Bool) :
    log (first b z v / first b t v) ≤ log b :=
  level_cap hb (by linarith : 0 < 1 + b) (z.isSome = v) (t.isSome = v)

theorem letter_cap (hb : 1 < b) (z t y : Option Bool) :
    log (letter b z y / letter b t y) ≤ log b :=
  level_cap hb (by linarith : 0 < 1 + 2 * b) (z = y) (t = y)

/-- The exact unnormalized slice at the first letter true. -/
theorem true_envelope (hb : 1 < b) (y : Option Bool) :
    envelope (joint (letter b) (first b)) (y, true) =
      (if y = none then b else 1) / ((1 + b) * (1 + 2 * b)) := by
  apply le_antisymm
  · apply (envelope_le _ y _).trans
    unfold joint first letter
    rw [div_mul_div_comm]
    cases y <;> simp
  · apply le_inf'
    intro z _
    unfold joint first letter
    rw [div_mul_div_comm, div_le_div_right (by positivity : 0 < (1 + b) * (1 + 2 * b))]
    cases y <;> cases z <;> simp
    all_goals (try split_ifs) <;> nlinarith

/-- Actual second-letter probability given true under the normalized common law. -/
def givenTrue (b : ℝ) : Option Bool → ℝ :=
  normalize (fun y => blanket (joint (letter b) (first b)) (y, true))

theorem true_prob (hb : 1 < b) : givenTrue b none = b / (b + 2) := by
  have hp (z : Option Bool) (t : Option Bool × Bool) :
      0 < joint (letter b) (first b) z t :=
    mul_pos ((first_law hb z).pos t.2) ((letter_law hb z).pos t.1)
  rw [givenTrue, blanket, normalize_slice (envelope_pos hp), normalize, mass,
    Fintype.sum_option, Fintype.sum_bool]
  simp only [true_envelope hb, if_true, Option.some_ne_none, if_false]
  rw [← add_div, ← add_div, div_div_div_cancel_right _ (by positivity)]
  ring

/-- Every multiplier b > 1 admits a violation after normalization. -/
theorem normalized_exceeds (hb : 1 < b) : b * letter b none none < givenTrue b none := by
  rw [true_prob hb, letter, if_pos rfl, ← mul_div_assoc, mul_one,
    div_lt_div_iff (by positivity) (by positivity)]
  nlinarith

/-- A simultaneous certificate for every positive log cap, including the
two normalized input tables, all ordered pair bounds, and the strict failure
for the same marginal operator as in binary_upper. -/
theorem counterexample {a : ℝ} (ha : 0 < a) :
    ∃ (r : Option Bool → Bool → ℝ) (p : Option Bool → Option Bool → ℝ),
      (∀ z, Law (r z)) ∧ (∀ z, Law (p z)) ∧
      (∀ z t v, log (r z v / r t v) ≤ a) ∧
      (∀ z t y, log (p z y / p t y) ≤ a) ∧
      exp a * p none none < marginal (blanket (joint p (fun z (_ : Unit) => r z true))) none := by
  have hb := one_lt_exp_iff.mpr ha
  refine ⟨first (exp a), letter (exp a), first_law hb, letter_law hb, ?_, ?_, ?_⟩
  · simpa only [log_exp] using first_cap hb
  · simpa only [log_exp] using letter_cap hb
  · rw [← last_given_prefix (letter_law hb) (first_law hb) true]
    exact normalized_exceeds hb

end Three

#print axioms U_bounds
#print axioms mean_U_le_one
#print axioms normalized_bounds
#print axioms conditional_density
#print axioms conditional_kl
#print axioms conditional_kl_le_J
#print axioms kl_chain
#print axioms gap_eq_kl
#print axioms weighted_product
#print axioms product_kl
#print axioms independent_gap
#print axioms pairwise_gap
#print axioms binary_upper
#print axioms Three.first_law
#print axioms Three.letter_law
#print axioms Three.first_cap
#print axioms Three.letter_cap
#print axioms Three.normalized_exceeds
#print axioms Three.counterexample

end BlanketGap
