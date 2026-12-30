import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The second test when the charged law changes

A prefix is represented by its finite set of terminal transcripts. Each query
has its own index, even if two successive queries have the same descendants.
The proof works for arbitrary nonnegative masses, without normalizing them.
-/

open MeasureTheory Set
open scoped BigOperators Interval
noncomputable section
namespace KgAtom

/-! ## Optimizing separately on each atom -/

def score (d z a : ℝ) : ℝ := a * d - z * a ^ 2

def L (d z : ℝ) : ℝ := sSup (score d z '' Icc 0 1)

def opt (d z : ℝ) : ℝ :=
  if d ≤ 0 then 0 else if 2 * z ≤ d then 1 else d / (2 * z)

variable {d z a p q f t : ℝ}

theorem opt_mem (d z : ℝ) : opt d z ∈ Icc (0 : ℝ) 1 := by
  unfold opt
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · split
    · exact ⟨zero_le_one, le_rfl⟩
    · have hd : 0 < d := by linarith
      have hz : 0 < 2 * z := by linarith
      exact ⟨(div_pos hd hz).le, (div_le_one hz).mpr (by linarith)⟩

theorem score_le_opt (hz : 0 ≤ z) (ha : a ∈ Icc (0 : ℝ) 1) :
    score d z a ≤ score d z (opt d z) := by
  unfold score opt
  split
  · rename_i hd
    have h₁ := mul_nonpos_of_nonneg_of_nonpos ha.1 hd
    have h₂ := mul_nonneg hz (sq_nonneg a)
    linarith
  · split
    · rename_i _ hd
      have hs : 0 ≤ d - z * (1 + a) := by nlinarith [ha.2]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) hs]
    · have h : 0 < 2 * z := by linarith
      set b := d / (2 * z)
      have he : b * (2 * z) = d := div_mul_cancel₀ d h.ne'
      rw [← he]
      nlinarith only [mul_nonneg hz (sq_nonneg (a - b))]

theorem L_eq_opt (d : ℝ) (hz : 0 ≤ z) : L d z = score d z (opt d z) := by
  have h : IsGreatest (score d z '' Icc 0 1) (score d z (opt d z)) := by
    refine ⟨⟨_, opt_mem d z, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact score_le_opt hz hb
  exact h.csSup_eq

theorem score_le_L (hz : 0 ≤ z) (ha : a ∈ Icc (0 : ℝ) 1) :
    score d z a ≤ L d z := by
  rw [L_eq_opt d hz]
  exact score_le_opt hz ha

theorem L_nonneg (d : ℝ) (hz : 0 ≤ z) : 0 ≤ L d z := by
  simpa [score] using score_le_L (d := d) hz (a := 0) ⟨le_rfl, zero_le_one⟩

theorem L_at_one (d : ℝ) (hz : 0 ≤ z) : d - z ≤ L d z := by
  simpa [score] using score_le_L (d := d) hz (a := 1) ⟨zero_le_one, le_rfl⟩

theorem L_zero (hd : d ≤ 0) (hz : 0 ≤ z) : L d z = 0 := by
  simp [L_eq_opt d hz, opt, hd, score]

theorem L_le (hd : 0 ≤ d) (hz : 0 ≤ z) : L d z ≤ d := by
  rw [L_eq_opt d hz, score]
  exact (sub_le_self _ (mul_nonneg hz (sq_nonneg _))).trans
    (mul_le_of_le_one_left hd (opt_mem d z).2)

/-- Each coordinate can use its own optimizer, including at zero penalty. -/
theorem finite_opt {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    IsGreatest ((fun b : ι → ℝ => ∑ i ∈ s, score (u i) (v i) (b i)) ''
      {b | ∀ i ∈ s, b i ∈ Icc (0 : ℝ) 1}) (∑ i ∈ s, L (u i) (v i)) := by
  constructor
  · refine ⟨fun i => opt (u i) (v i), fun i _ => opt_mem _ _, ?_⟩
    exact Finset.sum_congr rfl fun i hi => (L_eq_opt _ (hv i hi)).symm
  · rintro _ ⟨b, hb, rfl⟩
    exact Finset.sum_le_sum fun i hi => score_le_L (hv i hi) (hb i hi)

/-! ## Geometric identities for the two integrals -/

def ramp (d z t : ℝ) : ℝ := max (d - 2 * z * t) 0

theorem ramp_cont (d z : ℝ) : Continuous (ramp d z) :=
  (continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const

private theorem integral_line (d z a : ℝ) :
    (∫ t in (0 : ℝ)..a, d - 2 * z * t) = score d z a := by
  have hc : Continuous (fun t : ℝ => 2 * z * t) := continuous_const.mul continuous_id
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul, score]
  ring

theorem L_integral (d : ℝ) (hz : 0 ≤ z) :
    L d z = ∫ t in (0 : ℝ)..1, ramp d z t := by
  by_cases hd : d ≤ 0
  · rw [L_zero hd hz]
    conv_lhs => rw [← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 1)
      (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact (max_eq_right (sub_nonpos.mpr (hd.trans
      (mul_nonneg (by positivity : 0 ≤ 2 * z) ht.1)))).symm
  let b := opt d z
  have hb : b ∈ Icc (0 : ℝ) 1 := opt_mem d z
  have hcrit : (b = 1 ∧ 2 * z ≤ d) ∨ 2 * z * b = d := by
    simp only [b, opt, if_neg hd]
    split
    · exact Or.inl ⟨rfl, by assumption⟩
    · exact Or.inr (mul_div_cancel₀ _ (by linarith : 2 * z ≠ 0))
  have hleft : (∫ t in (0 : ℝ)..b, ramp d z t) = score d z b := by
    rw [← integral_line]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb.1]
    intro t ht
    apply max_eq_left
    apply sub_nonneg.mpr
    apply (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2 * z)).trans
    rcases hcrit with h | h
    · simpa [h.1] using h.2
    · exact h.le
  have hright : (∫ t in b..1, ramp d z t) = 0 := by
    rcases hcrit with h | h
    · rw [h.1, intervalIntegral.integral_same]
    · rw [← intervalIntegral.integral_zero (a := b) (b := 1) (μ := volume) (E := ℝ)]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hb.2]
      intro t ht
      exact max_eq_right (sub_nonpos.mpr (h.ge.trans
        (mul_le_mul_of_nonneg_left ht.1 (by positivity))))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((ramp_cont d z).intervalIntegrable 0 b) ((ramp_cont d z).intervalIntegrable b 1),
    hleft, hright, add_zero, L_eq_opt d hz]

theorem integral_triangle (ha : a ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, max (a - t) 0) = a ^ 2 / 2 := by
  have h : (fun t => max (a - t) 0) = ramp a (1 / 2) := by
    funext t
    norm_num [ramp]
  rw [h, ← L_integral a (by norm_num), L_eq_opt a (by norm_num)]
  have hop : opt a (1 / 2) = a := by
    unfold opt
    split
    · linarith [ha.1]
    · split
      · linarith [ha.2]
      · norm_num
  rw [hop, score]
  ring

/-- Remove the small triangle above the horizontal cap. -/
theorem integral_capped {b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1) :
    (∫ t in (0 : ℝ)..1, min (a - b) (max (a - t) 0)) = (a ^ 2 - b ^ 2) / 2 := by
  have h : (fun t => min (a - b) (max (a - t) 0)) =
      fun t => max (a - t) 0 - max (b - t) 0 := by
    funext t
    rcases le_total t b with h | h
    · rw [max_eq_left (by linarith : 0 ≤ a - t), max_eq_left (sub_nonneg.mpr h),
        min_eq_left (by linarith)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, min_eq_right]
      exact max_le (by linarith) (sub_nonneg.mpr hba)
  have hc (r : ℝ) : Continuous (fun t => max (r - t) 0) :=
    (continuous_const.sub continuous_id).max continuous_const
  rw [h, intervalIntegral.integral_sub ((hc a).intervalIntegrable _ _)
    ((hc b).intervalIntegrable _ _), integral_triangle ⟨hb.trans hba, ha⟩,
    integral_triangle ⟨hb, hba.trans ha⟩]
  ring

/-! ## Atom payments before and after stopping -/

def forward (f p q : ℝ) : ℝ := L (p - q) (f * p)

def target (f p q : ℝ) : ℝ := L (p - q) (3 * f / 4 * q)

def share (f p t : ℝ) : ℝ := max (1 - f - t) 0 * p

/-- A continuous lower bound independent of which thresholds cut the atom. -/
def floorPay (f p q t : ℝ) : ℝ := min (forward f p q) (share f p t)

theorem floor_cont (f p q : ℝ) : Continuous (floorPay f p q) :=
  continuous_const.min
    (((continuous_const.sub continuous_id).max continuous_const).mul continuous_const)

theorem floor_nonneg (hf : 0 ≤ f) (hp : 0 ≤ p) (q t : ℝ) : 0 ≤ floorPay f p q t :=
  le_min (L_nonneg _ (mul_nonneg hf hp)) (mul_nonneg (le_max_right _ _) hp)

theorem target_zero (hf : 0 ≤ f) (hq : 0 ≤ q) (h : p ≤ q) : target f p q = 0 :=
  L_zero (sub_nonpos.mpr h) (by positivity)

theorem target_le (hf : 0 ≤ f) (hq : 0 ≤ q) (h : q ≤ p) : target f p q ≤ p - q :=
  L_le (sub_nonneg.mpr h) (by positivity)

/-- For a whole stopped prefix. In general this inequality cannot be
applied to the individual terminal transcripts of the prefix. -/
theorem cut_budget (hf : 0 ≤ f) (hp : 0 ≤ p) (h : q ≤ t * p) :
    share f p t ≤ forward f p q := by
  unfold share forward
  rcases le_total 0 (1 - f - t) with ht | ht
  · rw [max_eq_left ht]
    apply le_trans _ (L_at_one _ (mul_nonneg hf hp))
    linarith
  · rw [max_eq_right ht, zero_mul]
    exact L_nonneg _ (mul_nonneg hf hp)

/-- A first cut may contain an active descendant whose own uncut
score would not pay the share. A third atom outside the prefix with
masses (1/2, 3/4) completes both distributions. -/
theorem child_counterexample :
    (1 / 5 + 1 / 20 : ℝ) < 3 / 4 * (1 / 4 + 1 / 4) ∧
    (3 / 4 : ℝ) * (1 / 4) < 1 / 5 ∧
    forward (1 / 48) (1 / 4) (1 / 5) < share (1 / 48) (1 / 4) (3 / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  unfold forward share
  apply lt_of_le_of_lt (L_le (by norm_num) (by norm_num))
  norm_num

/-- Rescale the optimizer of the new test to give a feasible old test. -/
theorem scale_L {r w : ℝ} (d : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hr : r ∈ Icc (0 : ℝ) 1) (h : r * z ≤ w) : r * L d w ≤ L d z := by
  let b := opt d w
  have hb : b ∈ Icc (0 : ℝ) 1 := opt_mem d w
  have ha : r * b ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hr.1 hb.1, (mul_le_of_le_one_left hb.1 hr.2).trans hb.2⟩
  rw [L_eq_opt _ hw]
  apply le_trans _ (score_le_L hz ha)
  change r * score d w b ≤ score d z (r * b)
  unfold score
  nlinarith only [mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr h)) (sq_nonneg b)]

/-- Write x ≥ 1/5 as p/5 ≤ p-q, avoiding division at p = 0. -/
theorem strong_uncut (hf : 0 ≤ f) (hcap : f ≤ 1 / 5) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : p / 5 ≤ p - q) : (1 - 5 * f) * target f p q ≤ forward f p q := by
  calc
    _ ≤ (1 - 5 * f) * (p - q) :=
      mul_le_mul_of_nonneg_left (target_le hf hq (by linarith)) (by linarith)
    _ ≤ (p - q) - f * p := by nlinarith only [mul_le_mul_of_nonneg_left hx hf]
    _ ≤ _ := L_at_one _ (mul_nonneg hf hp)

theorem strong_cut (hf : 0 ≤ f) (hq : 0 ≤ q) (h : q ≤ p) (t : ℝ) :
    max (1 - f - t) 0 * target f p q ≤ share f p t :=
  mul_le_mul_of_nonneg_left ((target_le hf hq h).trans (sub_le_self _ hq))
    (le_max_right _ _)

theorem strong_floor (hf : 0 ≤ f) (hcap : f ≤ 1 / 5) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : p / 5 ≤ p - q) (t : ℝ) :
    min (1 - 5 * f) (max (1 - f - t) 0) * target f p q ≤ floorPay f p q t := by
  have hD : 0 ≤ target f p q := L_nonneg _ (by positivity)
  exact le_min
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) hD).trans
      (strong_uncut hf hcap hp hq hx))
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hD).trans
      (strong_cut hf hq (by linarith) t))

theorem weak_uncut (hf : 0 ≤ f) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : p - q ≤ p / 5) : 3 / 5 * target f p q ≤ forward f p q := by
  apply scale_L _ (by positivity) (by positivity) (by constructor <;> norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left hx hf]

/-- This is the exact range of the manuscript's intermediate 3p/25 step. -/
theorem weak_constant_iff (f : ℝ) :
    (∀ p t : ℝ, 0 ≤ p → t ≤ 5 / 6 → 3 / 25 * p ≤ share f p t) ↔ f ≤ 7 / 150 := by
  constructor
  · intro h
    have he := h 1 (5 / 6) zero_le_one le_rfl
    unfold share at he
    rw [mul_one, mul_one, le_max_iff] at he
    rcases he with he | he <;> linarith
  · intro hcap p t hp ht
    exact mul_le_mul_of_nonneg_right
      ((show (3 : ℝ) / 25 ≤ 1 - f - t by linarith).trans (le_max_left _ _)) hp

/-- Retaining the target penalty sharpens D ≤ p/5. At the boundary
q = 4p/5 the largest possible score occurs at a = 1 in this range. -/
theorem weak_target (hf : 0 ≤ f) (hcap : f ≤ 1 / 6) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : p - q ≤ p / 5) : target f p q ≤ (1 / 5 - 3 * f / 5) * p := by
  let b := opt (p - q) (3 * f / 4 * q)
  have hb : b ∈ Icc (0 : ℝ) 1 := opt_mem _ _
  have hz : 3 * f / 5 * p ≤ 3 * f / 4 * q := by
    nlinarith only [mul_le_mul_of_nonneg_left hx hf]
  have hm : 0 ≤ p / 5 - (3 * f / 5 * p) * (1 + b) := by
    nlinarith only [mul_le_mul_of_nonneg_right hcap hp,
      mul_le_mul_of_nonneg_left hb.2 (mul_nonneg hf hp)]
  rw [target, L_eq_opt _ (by positivity)]
  change b * (p - q) - 3 * f / 4 * q * b ^ 2 ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hx hb.1,
    mul_le_mul_of_nonneg_right hz (sq_nonneg b), mul_nonneg (sub_nonneg.mpr hb.2) hm]

theorem weak_cut (hf : 0 ≤ f) (hcap : f ≤ 7 / 150) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : q ≤ p) (hx : p - q ≤ p / 5) (ht : t ≤ 5 / 6) :
    3 / 5 * target f p q ≤ share f p t := by
  calc
    _ ≤ 3 / 5 * (p / 5) :=
      mul_le_mul_of_nonneg_left ((target_le hf hq h).trans hx) (by norm_num)
    _ = 3 / 25 * p := by ring
    _ ≤ _ := (weak_constant_iff f).mpr hcap p t hp ht

theorem weak_floor (hf : 0 ≤ f) (hcap : f ≤ 7 / 96) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : q ≤ p) (hx : p - q ≤ p / 5) (ht : t ≤ 5 / 6) :
    3 / 5 * target f p q ≤ floorPay f p q t := by
  refine le_min (weak_uncut hf hp hq hx) ?_
  by_cases hc : f ≤ 7 / 150
  · exact weak_cut hf hc hp hq h hx ht
  calc
    _ ≤ 3 / 5 * ((1 / 5 - 3 * f / 5) * p) :=
      mul_le_mul_of_nonneg_left (weak_target hf (by linarith) hp hq hx) (by norm_num)
    _ ≤ (1 - f - t) * p := by
      nlinarith only [mul_le_mul_of_nonneg_right hcap hp, mul_le_mul_of_nonneg_right ht hp]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hp

/-! ## Integrating the common lower bound -/

theorem strong_area (hf : 0 ≤ f) (hcap : f ≤ 1 / 5) :
    (∫ t in (0 : ℝ)..1, min (1 - 5 * f) (max (1 - f - t) 0)) =
      ((1 - f) ^ 2 - 16 * f ^ 2) / 2 := by
  have h := integral_capped (b := 4 * f) (a := 1 - f)
    (by positivity) (by linarith) (by linarith)
  rw [show 1 - f - 4 * f = 1 - 5 * f by ring, show (4 * f) ^ 2 = 16 * f ^ 2 by ring] at h
  exact h

theorem strong_integral (hf : 0 ≤ f) (hcap : f ≤ 1 / 15) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : p / 5 ≤ p - q) :
    (1 - 3 * f) / 2 * target f p q ≤ ∫ t in (0 : ℝ)..1, floorPay f p q t := by
  have hc : f ≤ 1 / 5 := by linarith
  have hD : 0 ≤ target f p q := L_nonneg _ (by positivity)
  have h : Continuous (fun t => min (1 - 5 * f) (max (1 - f - t) 0) * target f p q) :=
    (continuous_const.min
      ((continuous_const.sub continuous_id).max continuous_const)).mul continuous_const
  calc
    _ ≤ ((1 - f) ^ 2 - 16 * f ^ 2) / 2 * target f p q :=
      mul_le_mul_of_nonneg_right (by nlinarith) hD
    _ = ∫ t in (0 : ℝ)..1, min (1 - 5 * f) (max (1 - f - t) 0) * target f p q := by
      rw [intervalIntegral.integral_mul_const, strong_area hf hc]
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one (h.intervalIntegrable _ _)
      ((floor_cont f p q).intervalIntegrable _ _) (fun t _ => strong_floor hf hc hp hq hx t)

theorem weak_integral (hf : 0 ≤ f) (hcap : f ≤ 7 / 96) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : q ≤ p) (hx : p - q ≤ p / 5) :
    target f p q / 2 ≤ ∫ t in (0 : ℝ)..1, floorPay f p q t := by
  calc
    _ = ∫ _ in (0 : ℝ)..(5 / 6 : ℝ), 3 / 5 * target f p q := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ ∫ t in (0 : ℝ)..(5 / 6 : ℝ), floorPay f p q t :=
      intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _)
        ((floor_cont f p q).intervalIntegrable _ _)
        (fun _ ht => weak_floor hf hcap hp hq h hx ht.2)
    _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num)
      (ae_of_all _ fun t => floor_nonneg hf hp q t) ((floor_cont f p q).intervalIntegrable _ _)

theorem atom_integral (hf : 0 ≤ f) (hcap : f ≤ 1 / 15) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (1 - 3 * f) / 2 * target f p q ≤ ∫ t in (0 : ℝ)..1, floorPay f p q t := by
  rcases le_total p q with h | h
  · rw [target_zero hf hq h, mul_zero]
    exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => floor_nonneg hf hp q t)
  rcases le_total (p / 5) (p - q) with hx | hx
  · exact strong_integral hf hcap hp hq hx
  · have hD : 0 ≤ target f p q := L_nonneg _ (by positivity)
    exact le_trans (by nlinarith only [mul_nonneg hf hD]) (weak_integral hf (by linarith) hp hq h hx)

open scoped Classical

/-- A constant before stopping and a continuous function afterwards.
Either convention at the switching threshold is allowed. -/
theorem integrable_switch {U : ℝ → Prop} (hU : Antitone U)
    {g : ℝ → ℝ} (hg : Continuous g) (c a b : ℝ) :
    IntervalIntegrable (fun t => if U t then c else g t) volume a b := by
  have hi : Antitone (fun t => if U t then (1 : ℝ) else 0) := by
    intro x y hxy
    by_cases hy : U y
    · simp [hy, hU hxy hy]
    · by_cases hx : U x <;> simp [hx, hy]
  have he : (fun t => if U t then c else g t) =
      fun t => g t + (if U t then (1 : ℝ) else 0) * (c - g t) := by
    funext t
    by_cases h : U t <;> simp [h]
  rw [he]
  exact (hg.intervalIntegrable a b).add
    (hi.intervalIntegrable.mul_continuousOn (continuous_const.sub hg).continuousOn)

/-- U t means the transcript survives intact at threshold t. -/
def payment (U : ℝ → Prop) (f p q t : ℝ) : ℝ :=
  if U t then forward f p q else share f p t

theorem payment_integrable {U : ℝ → Prop} (hU : Antitone U) (f p q : ℝ) :
    IntervalIntegrable (payment U f p q) volume 0 1 :=
  integrable_switch hU
    (((continuous_const.sub continuous_id).max continuous_const).mul continuous_const) _ _ _

theorem switched_atom {U : ℝ → Prop} (hU : Antitone U)
    (hf : 0 ≤ f) (hcap : f ≤ 1 / 15) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (1 - 3 * f) / 2 * target f p q ≤ ∫ t in (0 : ℝ)..1, payment U f p q t := by
  apply (atom_integral hf hcap hp hq).trans
  apply intervalIntegral.integral_mono_on zero_le_one
    ((floor_cont f p q).intervalIntegrable _ _) (payment_integrable hU f p q)
  intro t _
  unfold floorPay payment
  split
  · exact min_le_left _ _
  · exact min_le_right _ _

/-! ## A finite collection of queries, ordered ancestors first -/

structure Prefixes (ι κ : Type*) [LinearOrder κ] where
  below : κ → Finset ι
  nested : ∀ {i j k}, k < j → i ∈ below k → i ∈ below j → below j ⊆ below k

namespace Prefixes
variable {ι κ : Type*} [LinearOrder κ] (D : Prefixes ι κ) (P Q : ι → ℝ)

def mass (j : κ) : ℝ := ∑ i ∈ D.below j, P i

theorem mass_nonneg (hP : ∀ i, 0 ≤ P i) (j : κ) : 0 ≤ D.mass P j :=
  Finset.sum_nonneg fun i _ => hP i

/-- Equality at the threshold keeps the query. -/
def passes (j : κ) (t : ℝ) : Prop := t * D.mass P j ≤ D.mass Q j

def reached (j : κ) (t : ℝ) : Prop :=
  ∀ k, k < j → D.below j ⊆ D.below k → D.passes P Q k t

def kept (j : κ) (t : ℝ) : Prop := D.reached P Q j t ∧ D.passes P Q j t

def cut (j : κ) (t : ℝ) : Prop := D.reached P Q j t ∧ ¬ D.passes P Q j t

def uncut (i : ι) (t : ℝ) : Prop := ∀ j, i ∈ D.below j → D.passes P Q j t

theorem passes_anti (hP : ∀ i, 0 ≤ P i) (j : κ) : Antitone (D.passes P Q j) :=
  fun _ _ hst ht => (mul_le_mul_of_nonneg_right hst (D.mass_nonneg P hP j)).trans ht

theorem reached_anti (hP : ∀ i, 0 ≤ P i) (j : κ) : Antitone (D.reached P Q j) :=
  fun _ _ hst ht k hkj hsub => D.passes_anti P Q hP k hst (ht k hkj hsub)

theorem kept_anti (hP : ∀ i, 0 ≤ P i) (j : κ) : Antitone (D.kept P Q j) :=
  fun _ _ hst ht => ⟨D.reached_anti P Q hP j hst ht.1, D.passes_anti P Q hP j hst ht.2⟩

theorem uncut_anti (hP : ∀ i, 0 ≤ P i) (i : ι) : Antitone (D.uncut P Q i) :=
  fun _ _ hst ht j hij => D.passes_anti P Q hP j hst (ht j hij)

variable [Fintype κ]

/-- Every deleted transcript lies below exactly one actual cut. -/
theorem first_cut {i : ι} (h : ¬ D.uncut P Q i t) :
    ∃! j, i ∈ D.below j ∧ D.cut P Q j t := by
  let bad := Finset.univ.filter fun j => i ∈ D.below j ∧ ¬ D.passes P Q j t
  have hne : bad.Nonempty := by
    unfold uncut at h
    push_neg at h
    obtain ⟨j, hij, hj⟩ := h
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hj⟩⟩
  let j := bad.min' hne
  have hj : i ∈ D.below j ∧ ¬ D.passes P Q j t :=
    (Finset.mem_filter.mp (bad.min'_mem hne)).2
  have least (k : κ) (hik : i ∈ D.below k) (hk : ¬ D.passes P Q k t) : j ≤ k :=
    bad.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hk⟩)
  refine ⟨j, ⟨hj.1, ?_, hj.2⟩, ?_⟩
  · intro k hkj hsub
    by_contra hk
    exact (not_le.mpr hkj) (least k (hsub hj.1) hk)
  · rintro k ⟨hik, hr, hk⟩
    exact le_antisymm (le_of_not_gt fun hjk =>
      hj.2 (hr j hjk (D.nested hjk hj.1 hik))) (least k hik hk)

/-- The per-atom accounting identity, prior to summing over transcripts. -/
theorem payment_split (f t : ℝ) (i : ι) :
    payment (D.uncut P Q i) f (P i) (Q i) t =
      (if D.uncut P Q i t then forward f (P i) (Q i) else 0) +
      ∑ j, if i ∈ D.below j ∧ D.cut P Q j t then share f (P i) t else 0 := by
  unfold payment
  by_cases hi : D.uncut P Q i t
  · rw [if_pos hi, if_pos hi, Finset.sum_eq_zero, add_zero]
    intro j _
    exact if_neg fun h => h.2.2 (hi j h.1)
  · obtain ⟨j, hj, hu⟩ := D.first_cut P Q hi
    rw [if_neg hi, if_neg hi, zero_add, Finset.sum_eq_single_of_mem j (Finset.mem_univ j),
      if_pos hj]
    intro k _ hkj
    exact if_neg fun h => hkj (hu k h)

variable [Fintype ι]

def stoppedForward (f t : ℝ) : ℝ :=
  (∑ i, if D.uncut P Q i t then forward f (P i) (Q i) else 0) +
  ∑ j, if D.cut P Q j t then forward f (D.mass P j) (D.mass Q j) else 0

/-- Pool all descendant shares before invoking the prefix mass test. -/
theorem allocation (hf : 0 ≤ f) (hP : ∀ i, 0 ≤ P i) (t : ℝ) :
    (∑ i, payment (D.uncut P Q i) f (P i) (Q i) t) ≤ D.stoppedForward P Q f t := by
  simp_rw [D.payment_split P Q f t]
  rw [Finset.sum_add_distrib, Finset.sum_comm, stoppedForward]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : D.cut P Q j t
  · simp only [hj, and_true, if_true]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp only [share, ← Finset.mul_sum]
    exact cut_budget hf (D.mass_nonneg P hP j) (not_le.mp hj.2).le
  · simp [hj]

private theorem sum_integrable {α : Type*} [Fintype α] {g : α → ℝ → ℝ}
    (h : ∀ i, IntervalIntegrable (g i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i, g i t) volume 0 1 := by
  have he : (fun t => ∑ i, g i t) = ∑ i, g i := by
    funext t
    rw [Finset.sum_apply]
  rw [he]
  exact IntervalIntegrable.sum Finset.univ (fun i _ => h i)

/-- Each cut indicator is a difference of the indicators of reaching
and keeping the query. Both are antitone functions of the threshold. -/
theorem stopped_integrable (hP : ∀ i, 0 ≤ P i) (f : ℝ) :
    IntervalIntegrable (D.stoppedForward P Q f) volume 0 1 := by
  unfold stoppedForward
  apply IntervalIntegrable.add
  · apply sum_integrable
    intro i
    exact integrable_switch (D.uncut_anti P Q hP i) continuous_const _ _ _
  · apply sum_integrable
    intro j
    let c := forward f (D.mass P j) (D.mass Q j)
    have he : (fun t => if D.cut P Q j t then c else 0) =
        fun t => (if D.reached P Q j t then c else 0) - (if D.kept P Q j t then c else 0) := by
      funext t
      by_cases hr : D.reached P Q j t <;> by_cases hk : D.passes P Q j t <;>
        simp [cut, kept, hr, hk]
    change IntervalIntegrable (fun t => if D.cut P Q j t then c else 0) volume 0 1
    rw [he]
    exact (integrable_switch (D.reached_anti P Q hP j) continuous_const c _ _).sub
      (integrable_switch (D.kept_anti P Q hP j) continuous_const c _ _)

/-- The full second test, paid solely by the stopped forward test. -/
theorem second_test (hf : 0 ≤ f) (hcap : f ≤ 1 / 15)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i) :
    (1 - 3 * f) / 2 * (∑ i, target f (P i) (Q i)) ≤
      ∫ t in (0 : ℝ)..1, D.stoppedForward P Q f t := by
  let g := fun i => payment (D.uncut P Q i) f (P i) (Q i)
  have hi (i : ι) : IntervalIntegrable (g i) volume 0 1 :=
    payment_integrable (D.uncut_anti P Q hP i) f _ _
  calc
    _ ≤ ∑ i, ∫ t in (0 : ℝ)..1, g i t := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        switched_atom (D.uncut_anti P Q hP i) hf hcap (hP i) (hQ i)
    _ = ∫ t in (0 : ℝ)..1, ∑ i, g i t :=
      (intervalIntegral.integral_finset_sum (f := g) (fun i _ => hi i)).symm
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one (sum_integrable hi)
      (D.stopped_integrable P Q hP f) (fun t _ => D.allocation P Q hf hP t)

/-! ## Integrating the number of queries -/

/-- The integrated contribution of a query tested only against its own
threshold equals its smaller mass. When p = 0 the query never contributes to the integral. -/
theorem one_query (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∫ t in (0 : ℝ)..1, if t * p ≤ q then p else 0) = min p q := by
  let g := fun t : ℝ => if t * p ≤ q then p else 0
  have head (b : ℝ) (hb : 0 ≤ b) (h : b * p ≤ q) :
      (∫ t in (0 : ℝ)..b, g t) = b * p := by
    calc
      _ = ∫ _ in (0 : ℝ)..b, p := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hb]
        exact fun _ ht => if_pos ((mul_le_mul_of_nonneg_right ht.2 hp).trans h)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  by_cases h : p ≤ q
  · rw [min_eq_left h]
    simpa only [one_mul] using head 1 zero_le_one (by simpa using h)
  have hp' : 0 < p := hq.trans_lt (lt_of_not_ge h)
  have hb : q / p ≤ 1 := (div_le_one hp').mpr (le_of_not_ge h)
  have ha : Antitone (fun t => t * p ≤ q) :=
    fun _ _ hst ht => (mul_le_mul_of_nonneg_right hst hp).trans ht
  have hi (a b : ℝ) : IntervalIntegrable g volume a b :=
    integrable_switch ha continuous_const p a b
  have tail : (∫ t in q / p..1, g t) = 0 := by
    calc
      _ = ∫ _ in q / p..(1 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        rw [uIoc_of_le hb]
        exact ae_of_all _ fun _ ht => if_neg (not_le.mpr ((div_lt_iff hp').mp ht.1))
      _ = 0 := intervalIntegral.integral_zero
  change (∫ t in (0 : ℝ)..1, g t) = min p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (q / p)) (hi (q / p) 1),
    head _ (div_nonneg hq hp) (div_mul_cancel₀ _ hp'.ne').le, tail, add_zero,
    div_mul_cancel₀ _ hp'.ne', min_eq_right (le_of_not_ge h)]

def fullCost (R : ι → ℝ) : ℝ := ∑ j, D.mass R j

def stoppedCost (t : ℝ) : ℝ := ∑ j, if D.kept P Q j t then D.mass P j else 0

/-- Count the queries on a terminal path that satisfy a retention rule. -/
def pathCount (V : κ → Prop) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => i ∈ D.below j ∧ V j).card

theorem count_cost (R : ι → ℝ) (V : κ → Prop) :
    (∑ j, if V j then D.mass R j else 0) = ∑ i, R i * (D.pathCount V i : ℝ) := by
  have h (i : ι) : R i * (D.pathCount V i : ℝ) =
      ∑ j, if i ∈ D.below j ∧ V j then R i else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : V j
  · simp only [hj, if_true, and_true]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, mass]
  · simp [hj]

theorem fullCost_eq (R : ι → ℝ) :
    D.fullCost R = ∑ i, R i * (D.pathCount (fun _ => True) i : ℝ) := by
  simpa only [if_true, fullCost] using D.count_cost R (fun _ => True)

theorem stoppedCost_eq (t : ℝ) :
    D.stoppedCost P Q t = ∑ i, P i * (D.pathCount (fun j => D.kept P Q j t) i : ℝ) :=
  D.count_cost P (fun j => D.kept P Q j t)

theorem query_integrable (hP : ∀ i, 0 ≤ P i) (j : κ) :
    IntervalIntegrable (fun t => if D.kept P Q j t then D.mass P j else 0) volume 0 1 :=
  integrable_switch (D.kept_anti P Q hP j) continuous_const _ _ _

theorem cost_integrable (hP : ∀ i, 0 ≤ P i) :
    IntervalIntegrable (D.stoppedCost P Q) volume 0 1 :=
  sum_integrable (D.query_integrable P Q hP)

/-- Equation (4). Earlier cuts can only remove more queries. -/
theorem integrated_cost (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i) :
    (∫ t in (0 : ℝ)..1, D.stoppedCost P Q t) ≤ D.fullCost Q := by
  unfold stoppedCost fullCost
  rw [intervalIntegral.integral_finset_sum
    (f := fun j t => if D.kept P Q j t then D.mass P j else 0)
    (fun j _ => D.query_integrable P Q hP j)]
  apply Finset.sum_le_sum
  intro j _
  have hp := D.mass_nonneg P hP j
  have hq := D.mass_nonneg Q hQ j
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, if D.passes P Q j t then D.mass P j else 0 := by
      apply intervalIntegral.integral_mono_on zero_le_one (D.query_integrable P Q hP j)
        (integrable_switch (D.passes_anti P Q hP j) continuous_const _ _ _)
      intro t _
      by_cases hk : D.kept P Q j t
      · simp [hk, hk.2]
      · rw [if_neg hk]
        split
        · exact hp
        · exact le_rfl
    _ = min (D.mass P j) (D.mass Q j) := one_query hp hq
    _ ≤ _ := min_le_right _ _

/-- The old bound need only hold on the open interval of stopping thresholds.
No backward payment on the original law is used. -/
theorem reversed_backward {A : ℝ} (hA : 0 ≤ A) (hf : 0 ≤ f) (hcap : f ≤ 1 / 48)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i)
    (old : ∀ t ∈ Ioo (0 : ℝ) 1, A * D.stoppedForward P Q f t ≤ D.stoppedCost P Q t) :
    A * (1 - 3 * f) / 2 * (∑ i, L (P i - Q i) (3 * f / 4 * Q i)) ≤ D.fullCost Q := by
  calc
    _ = A * ((1 - 3 * f) / 2 * (∑ i, target f (P i) (Q i))) := by
      unfold target
      ring
    _ ≤ A * ∫ t in (0 : ℝ)..1, D.stoppedForward P Q f t :=
      mul_le_mul_of_nonneg_left (D.second_test P Q hf (by linarith) hP hQ) hA
    _ = ∫ t in (0 : ℝ)..1, A * D.stoppedForward P Q f t :=
      (intervalIntegral.integral_const_mul A _).symm
    _ ≤ ∫ t in (0 : ℝ)..1, D.stoppedCost P Q t := by
      apply intervalIntegral.integral_mono_ae_restrict zero_le_one
        ((D.stopped_integrable P Q hP f).const_mul A) (D.cost_integrable P Q hP)
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ old)
    _ ≤ _ := D.integrated_cost P Q hP hQ

end Prefixes

#print axioms finite_opt
#print axioms L_integral
#print axioms integral_capped
#print axioms child_counterexample
#print axioms strong_area
#print axioms strong_integral
#print axioms weak_constant_iff
#print axioms weak_target
#print axioms weak_integral
#print axioms atom_integral
#print axioms switched_atom
#print axioms Prefixes.first_cut
#print axioms Prefixes.allocation
#print axioms Prefixes.second_test
#print axioms Prefixes.one_query
#print axioms Prefixes.fullCost_eq
#print axioms Prefixes.stoppedCost_eq
#print axioms Prefixes.integrated_cost
#print axioms Prefixes.reversed_backward

end KgAtom
