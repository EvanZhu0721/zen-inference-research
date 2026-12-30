import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The three-letter interval calculation

Local part of §4 of "When is the last answer enough?".
We start with the actual masses of two children. The ratio formulas (6)
and (7) follow from strict comparisons, including the case of a zero mass.
Pointwise results use the closed unit interval. Integrals use its interior.
-/

noncomputable section
open Set MeasureTheory
namespace LastInterval

/-- Strict tail, including a choice of value at the cut. -/
def tail (x t : ℝ) : ℝ := if x < t then 1 else 0

/-- The demand in one column with mass u, facing mass v in the other. -/
def demand (u v t : ℝ) : ℝ := if v < u * t then u else 0

theorem demand_tail (u v t : ℝ) : demand u v t = u * tail v (u * t) := by
  by_cases h : v < u * t <;> simp [demand, tail, h]

theorem demand_scale {c : ℝ} (hc : 0 ≤ c) (u v t : ℝ) :
    demand (c * u) (c * v) t = c * demand u v t := by
  rcases hc.eq_or_lt with h | h
  · subst c
    simp [demand]
  · simp only [demand, mul_assoc, mul_lt_mul_left h]
    split <;> simp

theorem demand_nonneg {u : ℝ} (hu : 0 ≤ u) (v t : ℝ) : 0 ≤ demand u v t := by
  unfold demand
  split
  · exact hu
  · exact le_rfl

theorem demand_zero {u v t : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (ht : t ≤ 1) :
    demand u v t = 0 :=
  if_neg (not_lt.mpr ((mul_le_of_le_one_right hu ht).trans h))

/-- Increasing the supplied mass and decreasing the opposite mass both help. -/
theorem demand_mono {u u' v v' t : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ u') (hv' : v' ≤ v) (ht : 0 ≤ t) :
    demand u v t ≤ demand u' v' t := by
  by_cases h : v < u * t
  · have h' := lt_of_le_of_lt hv' (h.trans_le (mul_le_mul_of_nonneg_right hu' ht))
    simp only [demand, if_pos h, if_pos h', hu']
  · rw [demand, if_neg h]
    exact demand_nonneg (hu.trans hu') _ _

theorem demand_disjoint {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : t ≤ 1) :
    demand u v t * demand v u t = 0 := by
  rcases le_total u v with h | h
  · rw [demand_zero hu h ht, zero_mul]
  · rw [demand_zero hv h ht, mul_zero]

/-- This is (5) when u is positive. It also equals zero at u = 0. -/
theorem demand_indicator {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    demand u v = (Ioi (v / u)).indicator (fun _ => u) := by
  funext t
  rcases hu.eq_or_lt with h | h
  · subst u
    simp [demand]
  · simp [demand, Set.indicator, div_lt_iff h, mul_comm t u]

/-- Integration throughout is ordinary Lebesgue integration on (0,1). -/
def mass (f : ℝ → ℝ) : ℝ := ∫ t in Ioo (0 : ℝ) 1, f t

abbrev FiniteMass (f : ℝ → ℝ) := IntegrableOn f (Ioo (0 : ℝ) 1) volume

theorem demand_integrable {u : ℝ} (hu : 0 ≤ u) (v : ℝ) : FiniteMass (demand u v) := by
  rw [demand_indicator hu]
  have h : FiniteMass (fun _ => u) := integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)
  exact Integrable.indicator h measurableSet_Ioi

theorem mass_demand {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    mass (demand u v) = max (u - v) 0 := by
  rcases hu.eq_or_lt with h | h
  · subst u
    simp [mass, demand, max_eq_right (neg_nonpos.mpr hv)]
  have hvu := div_nonneg hv hu
  have inter : Ioo (0 : ℝ) 1 ∩ Ioi (v / u) = Ioo (v / u) 1 := by
    ext t
    exact ⟨fun ⟨⟨_, ht⟩, hl⟩ => ⟨hl, ht⟩, fun ⟨hl, ht⟩ => ⟨⟨hvu.trans_lt hl, ht⟩, hl⟩⟩
  rw [mass, demand_indicator hu, setIntegral_indicator measurableSet_Ioi, inter,
      setIntegral_const, Real.volume_Ioo, ENNReal.toReal_ofReal', smul_eq_mul,
      max_mul_of_nonneg _ _ hu, sub_mul, one_mul, div_mul_cancel₀ _ h.ne', zero_mul]

theorem diagonal_plus_mass {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min u v + mass (demand u v) = u := by
  rw [mass_demand hu hv]
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]

structure Row where
  p : ℝ
  q : ℝ
  r : ℝ
  hp : 0 < p
  hq : 0 ≤ q
  hr : 0 ≤ r
  hqp : q ≤ p
  hrp : r ≤ p
  total : p + q + r = 1

namespace Row
variable (w : Row)

def ratio := w.q / w.p

theorem p_ratio : w.p * w.ratio = w.q := mul_div_cancel₀ _ w.hp.ne'

/-- The larger column is listed first, also at a tie. -/
def H (a b : ℝ) := demand (a * w.p) (b * w.q)
def L (a b : ℝ) := demand (a * w.q) (b * w.p)
def N (a b : ℝ) := demand (a * w.r) (b * w.r)
def V (a b : ℝ) := demand (b * w.p) (a * w.q)

/-- Equation (6) with b = a x. No cancellation of a, x, q, or r. -/
theorem formula6 {a : ℝ} (ha : 0 ≤ a) (x t : ℝ) :
    w.H a (a*x) t = a*w.p * tail (w.ratio*x) t ∧
    w.L a (a*x) t = a*w.q * tail x (w.ratio*t) ∧
    w.N a (a*x) t = a*w.r * tail x t ∧
    w.V a (a*x) t = (a*x)*w.p * tail w.ratio (x*t) := by
  have sc (c : ℝ) (hc : 0 ≤ c) (u v : ℝ) :
      demand (a*c*u) (a*c*v) t = a*c*u * tail v (u*t) := by
    rw [demand_scale (mul_nonneg ha hc), demand_tail, ← mul_assoc]
  have pq : a*w.p*w.ratio = a*w.q := by rw [mul_assoc, w.p_ratio]
  have px : a*w.p*x = a*x*w.p := mul_right_comm a _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := sc w.p w.hp.le 1 (w.ratio*x)
    rw [mul_one, one_mul, ← mul_assoc, pq, mul_right_comm a w.q x] at h
    exact h
  · have h := sc w.p w.hp.le w.ratio x
    rw [pq, px] at h
    exact h
  · have h := sc w.r w.hr 1 x
    rw [mul_one, one_mul, mul_right_comm a w.r x] at h
    exact h
  · have h := sc w.p w.hp.le x w.ratio
    rw [pq, px] at h
    exact h

/-- The two unlisted reverse demands vanish, including at t = 1. -/
theorem reverse_zero {a b t : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ht : t ≤ 1) :
    demand (b*w.q) (a*w.p) t = 0 ∧ demand (b*w.r) (a*w.r) t = 0 :=
  ⟨demand_zero (mul_nonneg hb w.hq) (mul_le_mul hba w.hqp w.hq (hb.trans hba)) ht,
   demand_zero (mul_nonneg hb w.hr) (mul_le_mul_of_nonneg_right hba w.hr) ht⟩

theorem endpoint_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    0 ≤ w.H a b t ∧ 0 ≤ w.L a b t ∧ 0 ≤ w.N a b t ∧ 0 ≤ w.V a b t :=
  ⟨demand_nonneg (mul_nonneg ha w.hp.le) _ _, demand_nonneg (mul_nonneg ha w.hq) _ _,
   demand_nonneg (mul_nonneg ha w.hr) _ _, demand_nonneg (mul_nonneg hb w.hp.le) _ _⟩

theorem V_le_H {a b t : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ht : 0 ≤ t) :
    w.V a b t ≤ w.H a b t :=
  demand_mono (mul_nonneg hb w.hp.le) (mul_le_mul_of_nonneg_right hba w.hp.le)
    (mul_le_mul_of_nonneg_right hba w.hq) ht

theorem N_le_H {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    w.N a b t ≤ w.H a b t := by
  by_cases h : b*w.r < a*w.r*t
  · have hbt : b < a*t := by
      by_contra! hn
      exact (not_le.mpr h) (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hn w.hr)
    have h' : b*w.q < a*w.p*t := by
      rw [mul_right_comm a]
      exact (mul_le_mul_of_nonneg_left w.hqp hb).trans_lt (mul_lt_mul_of_pos_right hbt w.hp)
    rw [N, H, demand, if_pos h, demand, if_pos h']
    exact mul_le_mul_of_nonneg_left w.hrp ha
  · rw [N, demand, if_neg h]
    exact demand_nonneg (mul_nonneg ha w.hp.le) _ _

theorem LV_zero {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ≤ 1) :
    w.L a b t * w.V a b t = 0 :=
  demand_disjoint (mul_nonneg ha w.hq) (mul_nonneg hb w.hp.le) ht

/-- At a parent tie the two opposite child demands can both be positive. -/
theorem tie {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1) :
    w.H a a t = w.V a a t ∧ w.L a a t = 0 ∧ w.N a a t = 0 :=
  ⟨rfl, demand_zero (mul_nonneg ha w.hq) (mul_le_mul_of_nonneg_left w.hqp ha) ht,
   demand_zero (mul_nonneg ha w.hr) le_rfl ht⟩

/-- Normalize by a = 1, using the residual high and neutral demands. -/
def F (x t : ℝ) := w.H 1 x t - w.V 1 x t + w.N 1 x t
def G (x t : ℝ) := w.L 1 x t

theorem formula7 (x t : ℝ) :
    w.G x t = w.q * tail x (w.ratio*t) ∧
    w.F x t = w.p * tail (w.ratio*x) t - w.p*x * tail w.ratio (x*t) + w.r * tail x t := by
  obtain ⟨hh, hl, hn, hv⟩ := w.formula6 zero_le_one x t
  simp only [one_mul] at hh hl hn hv
  rw [F, G, hh, hl, hn, hv, mul_comm x w.p]
  exact ⟨rfl, rfl⟩

/-- Scaling an incident tail recovers both external endpoint sums. -/
theorem supply {a : ℝ} (ha : 0 ≤ a) (x t : ℝ) :
    a * w.G x t = w.L a (a*x) t ∧
    a * w.F x t = w.H a (a*x) t - w.V a (a*x) t + w.N a (a*x) t := by
  obtain ⟨hh, hl, hn, hv⟩ := w.formula6 ha x t
  rw [(w.formula7 x t).1, (w.formula7 x t).2, hh, hl, hn, hv]
  constructor <;> ring

theorem at_one {t : ℝ} (ht : t ≤ 1) : w.F 1 t = 0 ∧ w.G 1 t = 0 := by
  obtain ⟨hh, hl, hn⟩ := w.tie zero_le_one ht
  simp only [F, G, hh, hl, hn, sub_self, add_zero, and_self]

theorem equal_signs (he : w.p = w.q) {x t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : t ≤ 1) :
    w.V 1 x t = 0 ∧ w.G x t = w.p * tail x t ∧ w.F x t = (w.p + w.r) * tail x t := by
  have hv : w.V 1 x t = 0 := by
    apply demand_zero (mul_nonneg hx w.hp.le) _ ht
    rw [← he]
    exact mul_le_mul_of_nonneg_right hx' w.hp.le
  have hratio : w.ratio = 1 := by rw [ratio, ← he, div_self w.hp.ne']
  obtain ⟨hh, hl, hn, _⟩ := w.formula6 zero_le_one x t
  simp only [one_mul, hratio] at hh hl hn
  rw [F, G, hh, hl, hn, hv, sub_zero, add_mul, he]
  exact ⟨rfl, rfl, rfl⟩

theorem zero_q (he : w.q = 0) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    w.G x t = 0 ∧ w.F x t = w.p*(1-x) * tail 0 t + w.r * tail x t := by
  have hv : w.p*x * tail 0 (x*t) = w.p*x * tail 0 t := by
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    · have iffPos : 0 < x*t ↔ 0 < t := by
        simpa using (mul_lt_mul_left h : x*0 < x*t ↔ 0 < t)
      simp only [tail, iffPos]
  rw [(w.formula7 x t).1, (w.formula7 x t).2, ratio, he, zero_div, zero_mul, zero_mul, hv]
  constructor
  · rfl
  · ring

/-- Actual differences, defined for all cuts. -/
def gap (K : ℝ → ℝ → ℝ) (l h t : ℝ) := K l t - K h t

theorem gap_add (K : ℝ → ℝ → ℝ) (l m h t : ℝ) :
    gap K l m t + gap K m h t = gap K l h t := by
  unfold gap
  ring

/-- Strict tails represent (l,h] at every t. -/
theorem gap_tail {l h : ℝ} (hlh : l ≤ h) :
    gap tail l h = (Ioc l h).indicator (fun _ => (1 : ℝ)) := by
  funext t
  by_cases ht : h < t
  · simp [gap, tail, ht, hlh.trans_lt ht, Set.indicator, not_le.mpr ht]
  · simp [gap, tail, ht, Set.indicator, not_lt.mp ht]

/-- The open-interval wording cannot be used as a pointwise identity. -/
theorem upper_cut {l h : ℝ} (hlh : l < h) :
    gap tail l h h = 1 ∧ (Ioo l h).indicator (fun _ => (1 : ℝ)) h = 0 := by
  simp [gap, tail, hlh]

theorem F_antitone {t : ℝ} (ht : 0 ≤ t) : AntitoneOn (fun x => w.F x t) (Ici 0) := by
  intro l hl h _ hlh
  have high : w.H 1 h t ≤ w.H 1 l t :=
    demand_mono (mul_nonneg zero_le_one w.hp.le) le_rfl
      (mul_le_mul_of_nonneg_right hlh w.hq) ht
  have neutral : w.N 1 h t ≤ w.N 1 l t :=
    demand_mono (mul_nonneg zero_le_one w.hr) le_rfl
      (mul_le_mul_of_nonneg_right hlh w.hr) ht
  have reverse : w.V 1 l t ≤ w.V 1 h t :=
    demand_mono (mul_nonneg hl w.hp.le) (mul_le_mul_of_nonneg_right hlh w.hp.le) le_rfl ht
  exact add_le_add (sub_le_sub high reverse) neutral

theorem G_antitone {t : ℝ} (ht : 0 ≤ t) : Antitone (fun x => w.G x t) := by
  intro l h hlh
  exact demand_mono (mul_nonneg zero_le_one w.hq) le_rfl
    (mul_le_mul_of_nonneg_right hlh w.hp.le) ht

theorem gap_nonneg {l h t : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) (ht : 0 ≤ t) :
    0 ≤ gap w.F l h t ∧ 0 ≤ gap w.G l h t :=
  ⟨sub_nonneg.mpr (w.F_antitone ht hl (hl.trans hlh) hlh), sub_nonneg.mpr (w.G_antitone ht hlh)⟩

theorem tail_nonneg {x t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ w.F x t ∧ 0 ≤ w.G x t := by
  simpa only [gap, (w.at_one ht').1, (w.at_one ht').2, sub_zero] using w.gap_nonneg hx hx' ht

end Row

theorem mass_sub {f g : ℝ → ℝ} (hf : FiniteMass f) (hg : FiniteMass g) :
    mass (fun t => f t - g t) = mass f - mass g := integral_sub hf hg

theorem mass_add {f g : ℝ → ℝ} (hf : FiniteMass f) (hg : FiniteMass g) :
    mass (fun t => f t + g t) = mass f + mass g := integral_add hf hg

theorem tail_demand (x : ℝ) : tail x = demand 1 x := by
  funext t
  simp [demand, tail]

theorem tail_integrable (x : ℝ) : FiniteMass (tail x) := by
  rw [tail_demand]
  exact demand_integrable zero_le_one _

theorem mass_tail {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : mass (tail x) = 1 - x := by
  rw [tail_demand, mass_demand zero_le_one hx, max_eq_left (sub_nonneg.mpr hx')]

namespace Row
variable (w : Row)

theorem F_integrable {x : ℝ} (hx : 0 ≤ x) : FiniteMass (w.F x) :=
  Integrable.add
    (Integrable.sub (demand_integrable (mul_nonneg zero_le_one w.hp.le) (x*w.q))
      (demand_integrable (mul_nonneg hx w.hp.le) (1*w.q)))
    (demand_integrable (mul_nonneg zero_le_one w.hr) (x*w.r))

theorem G_integrable (x : ℝ) : FiniteMass (w.G x) :=
  demand_integrable (mul_nonneg zero_le_one w.hq) _

theorem mass_F {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    mass (w.F x) = w.p - w.q*x - max (w.p*x - w.q) 0 + w.r*(1-x) := by
  have high : FiniteMass (w.H 1 x) := demand_integrable (mul_nonneg zero_le_one w.hp.le) _
  have rev : FiniteMass (w.V 1 x) := demand_integrable (mul_nonneg hx w.hp.le) _
  have neutral : FiniteMass (w.N 1 x) := demand_integrable (mul_nonneg zero_le_one w.hr) _
  unfold F
  rw [mass_add (f := fun t => w.H 1 x t - w.V 1 x t) (Integrable.sub high rev) neutral,
      mass_sub high rev]
  unfold H V N
  simp only [one_mul]
  rw [mass_demand w.hp.le (mul_nonneg hx w.hq), mass_demand (mul_nonneg hx w.hp.le) w.hq,
      mass_demand w.hr (mul_nonneg hx w.hr),
      max_eq_left (sub_nonneg.mpr ((mul_le_of_le_one_left w.hq hx').trans w.hqp)),
      max_eq_left (sub_nonneg.mpr (mul_le_of_le_one_left w.hr hx')),
      mul_comm x w.p, mul_comm x w.q]
  ring

theorem mass_G {x : ℝ} (hx : 0 ≤ x) :
    mass (w.G x) = max (w.q - w.p*x) 0 := by
  unfold G L
  rw [one_mul, mass_demand w.hq (mul_nonneg hx w.hp.le), mul_comm x w.p]

theorem mass_outputs {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    mass (w.G x) + mass (w.F x) = 1 - x := by
  rw [w.mass_G hx, w.mass_F hx hx']
  have hd : max (w.q - w.p*x) 0 - max (w.p*x - w.q) 0 = w.q - w.p*x := by
    rcases le_total w.q (w.p*x) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
  linarith only [hd, congrArg (fun z : ℝ => z*(1-x)) w.total]

theorem mass_gap {K : ℝ → ℝ → ℝ} {l h : ℝ} (hl : FiniteMass (K l)) (hh : FiniteMass (K h)) :
    mass (gap K l h) = mass (K l) - mass (K h) := mass_sub hl hh

theorem gap_integrable {l h : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h) :
    FiniteMass (gap w.F l h) ∧ FiniteMass (gap w.G l h) :=
  ⟨Integrable.sub (w.F_integrable hl) (w.F_integrable hh),
   Integrable.sub (w.G_integrable l) (w.G_integrable h)⟩

/-- Includes l = h. A normalized sampler would additionally need l < h. -/
theorem interval_conservation {l h : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) (hh : h ≤ 1) :
    mass (gap w.G l h) + mass (gap w.F l h) = mass (gap tail l h) ∧
    mass (gap tail l h) = h - l := by
  have h0 := hl.trans hlh
  have l1 := hlh.trans hh
  rw [mass_gap (w.G_integrable l) (w.G_integrable h),
      mass_gap (w.F_integrable hl) (w.F_integrable h0),
      mass_gap (tail_integrable l) (tail_integrable h),
      mass_tail hl l1, mass_tail h0 hh]
  constructor
  · linarith only [w.mass_outputs hl l1, w.mass_outputs h0 hh]
  · ring

/-- The actual open input interval in the text has the same integral. -/
theorem open_conservation {l h : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) (hh : h ≤ 1) :
    mass (gap w.G l h) + mass (gap w.F l h) =
      mass ((Ioo l h).indicator (fun _ => (1 : ℝ))) := by
  obtain ⟨eq, length⟩ := w.interval_conservation hl hlh hh
  have sub : Ioo l h ⊆ Ioo (0 : ℝ) 1 :=
    fun _ ht => ⟨hl.trans_lt ht.1, ht.2.trans_le hh⟩
  rw [eq, length, mass, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr sub,
      setIntegral_const, Real.volume_Ioo, ENNReal.toReal_ofReal', smul_eq_mul, mul_one,
      max_eq_left (sub_nonneg.mpr hlh)]

/-- Sum of the three new diagonal masses. -/
def diagonals (a b : ℝ) :=
  min (a*w.p) (b*w.q) + min (a*w.q) (b*w.p) + min (a*w.r) (b*w.r)

/-- The new diagonals and the internal split exhaust precisely b.
The three demands in the larger column exhaust its remaining mass. -/
theorem column_totals {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    w.diagonals a b + mass (w.V a b) = b ∧
    w.diagonals a b + mass (w.H a b) + mass (w.L a b) + mass (w.N a b) = a := by
  have ha := hb.trans hba
  unfold diagonals V H L N
  constructor
  · rw [min_eq_right (mul_le_mul hba w.hqp w.hq ha),
        min_eq_right (mul_le_mul_of_nonneg_right hba w.hr), min_comm (a*w.q)]
    linarith only [diagonal_plus_mass (mul_nonneg hb w.hp.le) (mul_nonneg ha w.hq),
      congrArg (fun z : ℝ => b*z) w.total]
  · linarith only [diagonal_plus_mass (mul_nonneg ha w.hp.le) (mul_nonneg hb w.hq),
      diagonal_plus_mass (mul_nonneg ha w.hq) (mul_nonneg hb w.hp.le),
      diagonal_plus_mass (mul_nonneg ha w.hr) (mul_nonneg hb w.hr),
      congrArg (fun z : ℝ => a*z) w.total]

end Row

/-! ## Internal matching and the two endpoint fractions -/

/-- Order of arguments is high, neutral, reverse low. -/
def gamma (h n v : ℝ) : ℝ :=
  if h - v + n = 0 then 0 else max (n - v) 0 / (h - v + n)

theorem gamma_zero {h n v : ℝ} (hz : h - v + n = 0) : gamma h n v = 0 := if_pos hz

theorem residual (n v : ℝ) : max (n - v) 0 = n - min v n := by
  rcases le_total n v with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_right h, sub_self]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_left h]

/-- All equalities are pointwise. e is the available second output. -/
structure Allocation (h n v e : ℝ) : Prop where
  external : 0 ≤ e
  internalZero : 0 ≤ min v n
  internalHigh : 0 ≤ v - min v n
  reverseTotal : min v n + (v - min v n) = v
  lower : 0 ≤ gamma h n v
  upper : gamma h n v ≤ 1/2
  neutralTotal : min v n + gamma h n v * e = n
  highTotal : (v - min v n) + (1 - gamma h n v) * e = h

/-- The half bound covers the zero denominator, for which v = h and n = 0. -/
theorem allocation {h n v : ℝ} (hn : 0 ≤ n) (hv : 0 ≤ v) (hnh : n ≤ h) (hvh : v ≤ h) :
    Allocation h n v (h - v + n) := by
  have he : 0 ≤ h - v + n := add_nonneg (sub_nonneg.mpr hvh) hn
  have hz : 0 ≤ max (n - v) 0 := le_max_right _ _
  have cap : max (n - v) 0 ≤ (h - v + n) / 2 :=
    max_le (by linarith only [hnh, hv]) (by linarith only [he])
  have spec : 0 ≤ gamma h n v ∧ gamma h n v ≤ 1/2 ∧
      gamma h n v * (h - v + n) = max (n - v) 0 := by
    rcases he.eq_or_lt with h0 | hp
    · rw [gamma_zero h0.symm, zero_mul]
      exact ⟨le_rfl, by norm_num, le_antisymm hz (by linarith only [h0, cap])⟩
    · rw [gamma, if_neg hp.ne']
      exact ⟨div_nonneg hz he, (div_le_iff hp).mpr (by linarith only [cap]),
             div_mul_cancel₀ _ hp.ne'⟩
  obtain ⟨lo, hi, prod⟩ := spec
  rw [residual] at prod
  exact ⟨he, le_min hv hn, sub_nonneg.mpr (min_le_left _ _), by ring, lo, hi,
         by linarith only [prod], by linarith only [prod]⟩

namespace Row
variable (w : Row)

/-- Both outputs of the normalized tail supply (6), accounting for the
old diagonal via the internal split. The case a = 0 is harmless. -/
theorem endpoint_allocation {a x t : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ht : 0 ≤ t) :
    a * w.G x t = w.L a (a*x) t ∧
    Allocation (w.H a (a*x) t) (w.N a (a*x) t) (w.V a (a*x) t) (a * w.F x t) := by
  have hb := mul_nonneg ha hx
  obtain ⟨_, _, hn, hv⟩ := w.endpoint_nonneg ha hb t
  obtain ⟨low, other⟩ := w.supply ha x t
  rw [other]
  exact ⟨low, allocation hn hv (w.N_le_H ha hb t)
    (w.V_le_H hb (mul_le_of_le_one_right ha hx') ht)⟩

end Row

/-- The three cells in order are (zero,high), (high,zero), (high,high).
There is no (zero,zero) cell. Local high signs are interpreted by the caller. -/
structure PairSplit (g g' s : ℝ) : Prop where
  leftZero : 0 ≤ g*s
  rightZero : 0 ≤ g'*s
  bothHigh : 0 ≤ (1-g-g')*s
  total : g*s + g'*s + (1-g-g')*s = s
  leftHigh : g'*s + (1-g-g')*s = (1-g)*s
  rightHigh : g*s + (1-g-g')*s = (1-g')*s

theorem pair_split {h n v e h' n' v' e' s : ℝ}
    (A : Allocation h n v e) (B : Allocation h' n' v' e') (hs : 0 ≤ s) :
    PairSplit (gamma h n v) (gamma h' n' v') s := by
  have rest : 0 ≤ 1 - gamma h n v - gamma h' n' v' := by
    linarith only [A.upper, B.upper]
  exact ⟨mul_nonneg A.lower hs, mul_nonneg B.lower hs, mul_nonneg rest hs,
    by ring, by ring, by ring⟩

/-- Apply the split to an actual second-output interval with two parents. -/
theorem Row.split_interval (w : Row) {a x b y t l u : ℝ}
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hb : 0 ≤ b) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hl : 0 ≤ l) (hlu : l ≤ u) (ht : 0 ≤ t) :
    PairSplit (gamma (w.H a (a*x) t) (w.N a (a*x) t) (w.V a (a*x) t))
              (gamma (w.H b (b*y) t) (w.N b (b*y) t) (w.V b (b*y) t))
              (Row.gap w.F l u t) :=
  pair_split (w.endpoint_allocation ha hx hx' ht).2 (w.endpoint_allocation hb hy hy' ht).2
    (w.gap_nonneg hl hlu ht).1

/-! ## Finite incident families

A weighted interval decomposition of (5) can be checked away from any
finite set of input points. To transfer the equality, interpolate the values
of a kernel on the finitely many cuts using strict tail tests. The test
immediately to the right of the least cut isolates that cut.
-/

private theorem next_test (s bad : Finset ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ t ∈ Ioo (0 : ℝ) 1, t ∉ bad ∧ a < t ∧ ∀ y ∈ s, a < y → t < y := by
  let above := insert (1 : ℝ) ((s ∪ bad).filter fun y => a < y)
  have one : 1 ∈ above := Finset.mem_insert_self _ _
  have ne : above.Nonempty := ⟨1, one⟩
  have lt : a < above.min' ne := by
    have hm := above.min'_mem ne
    rcases Finset.mem_insert.mp hm with h | h
    · exact h.symm ▸ ha'
    · exact (Finset.mem_filter.mp h).2
  obtain ⟨t, ht, ht'⟩ := exists_between lt
  have small : ∀ y ∈ s ∪ bad, a < y → t < y := by
    intro y hy hay
    exact ht'.trans_le (above.min'_le y
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy, hay⟩)))
  refine ⟨t, ⟨ha.trans_lt ht, ht'.trans_le (above.min'_le 1 one)⟩, ?_, ht, ?_⟩
  · intro h
    exact lt_irrefl t (small t (Finset.mem_union_right _ h) ht)
  · exact fun y hy => small y (Finset.mem_union_left _ hy)

private theorem interpolate (bad : Finset ℝ) (K : ℝ → ℝ) (hK : K 1 = 0)
    (P : (ℝ → ℝ) → Prop) (base : P (fun _ => 0))
    (step : ∀ f, P f → ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ bad → ∀ c : ℝ,
      P (fun x => f x + c * tail x t))
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Icc (0 : ℝ) 1) :
    ∃ f, P f ∧ ∀ x ∈ s, f x = K x := by
  induction' s using Finset.strongInductionOn with s ih
  rcases s.eq_empty_or_nonempty with h | h
  · exact ⟨_, base, by simp [h]⟩
  let a := s.min' h
  have hm : a ∈ s := s.min'_mem h
  have least (y : ℝ) (hy : y ∈ s) : a ≤ y := s.min'_le y hy
  obtain ⟨ha, ha'⟩ := hs a hm
  rcases ha'.eq_or_lt with e | lt
  · refine ⟨_, base, fun y hy => ?_⟩
    have hy1 : y = 1 := le_antisymm (hs y hy).2 (e ▸ least y hy)
    rw [hy1, hK]
  obtain ⟨t, ht, good, hat, small⟩ := next_test s bad ha lt
  obtain ⟨f, hf, eq⟩ := ih (s.erase a) (Finset.erase_ssubset hm)
    (fun y hy => hs y (Finset.mem_of_mem_erase hy))
  refine ⟨_, step f hf t ht good (K a - f a), fun y hy => ?_⟩
  by_cases hya : y = a
  · subst y
    simp [tail, hat]
  · have hty := small y hy (lt_of_le_of_ne (least y hy) (Ne.symm hya))
    simp only [tail, if_neg (not_lt.mpr hty.le), mul_zero, add_zero]
    exact eq y (Finset.mem_erase.mpr ⟨hya, hy⟩)

open scoped BigOperators

variable {ι : Type*}

/-- Finite interval data before transport. Weights may be signed for equalities. -/
structure Intervals (ι : Type*) where
  ids : Finset ι
  l : ι → ℝ
  u : ι → ℝ
  weight : ι → ℝ
  bounds : ∀ i ∈ ids, 0 ≤ l i ∧ l i ≤ u i ∧ u i ≤ 1

namespace Intervals
variable (d : Intervals ι)

/-- Evaluate all weighted differences against a function of the cut. -/
def eval (k : ℝ → ℝ) := ∑ i ∈ d.ids, d.weight i * (k (d.l i) - k (d.u i))

def density (K : ℝ → ℝ → ℝ) (t : ℝ) := d.eval (fun x => K x t)

/-- Transfer an incident sum (5) to an arbitrary kernel section vanishing at 1.
The hypothesis concerns only the input. The output equality is pointwise. -/
theorem transfer {x a : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (bad : Finset ℝ)
    (old : ∀ θ ∈ Ioo (0 : ℝ) 1, θ ∉ bad → d.density tail θ = a * tail x θ)
    (K : ℝ → ℝ) (hK : K 1 = 0) : d.eval K = a * K x := by
  let cuts := insert x (d.ids.image d.l ∪ d.ids.image d.u)
  have valid : ∀ y ∈ cuts, y ∈ Icc (0 : ℝ) 1 := by
    intro y hy
    rcases Finset.mem_insert.mp hy with h | h
    · exact h.symm ▸ hx
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hl, hu, hu'⟩ := d.bounds i hi
      exact ⟨hl, hu.trans hu'⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hl, hu, hu'⟩ := d.bounds i hi
      exact ⟨hl.trans hu, hu'⟩
  let P := fun k : ℝ → ℝ => d.eval k = a * k x
  have base : P (fun _ => 0) := by simp [P, eval]
  have step : ∀ f, P f → ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ bad → ∀ c : ℝ,
      P (fun y => f y + c * tail y t) := by
    intro f hf t ht good c
    have linear : d.eval (fun y => f y + c * tail y t) = d.eval f + c * d.density tail t := by
      unfold density eval
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    dsimp only [P] at hf ⊢
    rw [linear, hf, old t ht good]
    ring
  obtain ⟨f, hf, eq⟩ := interpolate bad K hK P base step cuts valid
  have same : d.eval K = d.eval f := by
    apply Finset.sum_congr rfl
    intro i hi
    have hl : d.l i ∈ cuts := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
    have hu : d.u i ∈ cuts := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
    rw [eq _ hl, eq _ hu]
  rw [same, hf, eq x (Finset.mem_insert_self _ _)]

/-- Equation (5) at one parent implies the exact external and internal
balances at every output point, even an output breakpoint. -/
theorem incident (w : Row) {x a t : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc (0 : ℝ) 1)
    (bad : Finset ℝ) (old : ∀ θ ∈ Ioo (0 : ℝ) 1, θ ∉ bad →
      d.density tail θ = a * tail x θ) (ht : t ∈ Icc (0 : ℝ) 1) :
    d.density w.G t = w.L a (a*x) t ∧
    Allocation (w.H a (a*x) t) (w.N a (a*x) t) (w.V a (a*x) t) (d.density w.F t) := by
  obtain ⟨hf, hg⟩ := w.at_one ht.2
  unfold density
  rw [d.transfer hx bad old (fun y => w.G y t) hg, d.transfer hx bad old (fun y => w.F y t) hf]
  exact w.endpoint_allocation ha hx.1 hx.2 ht.1

theorem nonneg (w : Row) (hw : ∀ i ∈ d.ids, 0 ≤ d.weight i) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ d.density w.F t ∧ 0 ≤ d.density w.G t := by
  have pos (i) (hi : i ∈ d.ids) :=
    w.gap_nonneg (d.bounds i hi).1 (d.bounds i hi).2.1 ht
  exact ⟨Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (pos i hi).1),
         Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (pos i hi).2)⟩

theorem density_integral (K : ℝ → ℝ → ℝ)
    (ok : ∀ i ∈ d.ids, FiniteMass (Row.gap K (d.l i) (d.u i))) :
    FiniteMass (d.density K) ∧
    mass (d.density K) =
      ∑ i ∈ d.ids, d.weight i * mass (Row.gap K (d.l i) (d.u i)) := by
  let f := fun i t => d.weight i * Row.gap K (d.l i) (d.u i) t
  have hf : ∀ i ∈ d.ids, FiniteMass (f i) :=
    fun i hi => Integrable.const_mul (ok i hi) _
  refine ⟨integrable_finset_sum d.ids hf, ?_⟩
  change (∫ t in Ioo (0 : ℝ) 1, ∑ i ∈ d.ids, f i t) = _
  rw [integral_finset_sum d.ids hf]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_smul (d.weight i) (Row.gap K (d.l i) (d.u i))

/-- No endpoint invariant is needed for mass conservation of one old pair. -/
theorem conservation (w : Row) :
    mass (d.density w.G) + mass (d.density w.F) = mass (d.density tail) ∧
    mass (d.density tail) = ∑ i ∈ d.ids, d.weight i * (d.u i - d.l i) := by
  have ig (i) (hi : i ∈ d.ids) :=
    w.gap_integrable (d.bounds i hi).1 ((d.bounds i hi).1.trans (d.bounds i hi).2.1)
  have it (i) (_ : i ∈ d.ids) : FiniteMass (Row.gap tail (d.l i) (d.u i)) :=
    Integrable.sub (tail_integrable _) (tail_integrable _)
  have eq (i) (hi : i ∈ d.ids) := w.interval_conservation
    (d.bounds i hi).1 (d.bounds i hi).2.1 (d.bounds i hi).2.2
  rw [(d.density_integral w.G (fun i hi => (ig i hi).2)).2,
      (d.density_integral w.F (fun i hi => (ig i hi).1)).2,
      (d.density_integral tail it).2, ← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_add, (eq i hi).1]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [(eq i hi).2]

end Intervals

/-! ## Boundary checks for the matching rule -/

/-- At a fully separated parent, v vanishes and the positive demands
are just the respective row entries. This also tests rows outside Row. -/
theorem separated {p r t : ℝ} (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) (q : ℝ) :
    demand p (0*q) t = p ∧ demand r (0*r) t = r ∧ demand (0*p) q t = 0 := by
  simp [demand, mul_pos hp ht, mul_pos hr ht]

/-- If r exceeds p, two identical endpoints after full separation would
need more than the whole second output. This is local to the stated rule. -/
theorem excess_neutral {p r t : ℝ} (q : ℝ) (hp : 0 < p) (hr : p < r) (ht : 0 < t) :
    let g := gamma (demand p (0*q) t) (demand r (0*r) t) (demand (0*p) q t)
    1 < g + g := by
  have hr0 := hp.trans hr
  obtain ⟨h, n, v⟩ := separated hp hr0 ht q
  have pos := add_pos hp hr0
  dsimp only
  rw [h, n, v, gamma, sub_zero, sub_zero, if_neg pos.ne', max_eq_left hr0.le]
  have half : 1/2 < r / (p+r) := (lt_div_iff pos).mpr (by linarith only [hr])
  linarith only [half]

/-- At r = p, independent placement of two zeros would put p/2 density
in the forbidden cell, with unit parent mass and no reverse demand. -/
theorem independent_collision {p : ℝ} (hp : 0 < p) :
    gamma p p 0 * gamma p p 0 * (p + p) = p / 2 ∧ 0 < p / 2 := by
  have A := allocation hp.le le_rfl le_rfl hp.le
  have eq := A.neutralTotal
  rw [min_eq_left hp.le, zero_add, sub_zero] at eq
  have half : gamma p p 0 = 1/2 := by
    apply mul_right_cancel₀ (add_pos hp hp).ne'
    rw [eq]
    ring
  rw [half]
  exact ⟨by ring, half_pos hp⟩

/- Dependency audit for the core results. -/
#print axioms mass_demand
#print axioms Row.formula6
#print axioms Row.reverse_zero
#print axioms Row.endpoint_nonneg
#print axioms Row.V_le_H
#print axioms Row.N_le_H
#print axioms Row.LV_zero
#print axioms Row.tie
#print axioms Row.formula7
#print axioms Row.at_one
#print axioms Row.equal_signs
#print axioms Row.zero_q
#print axioms Row.gap_tail
#print axioms Row.upper_cut
#print axioms Row.gap_nonneg
#print axioms Row.mass_F
#print axioms Row.mass_G
#print axioms Row.interval_conservation
#print axioms Row.open_conservation
#print axioms Row.column_totals
#print axioms allocation
#print axioms Row.endpoint_allocation
#print axioms Row.split_interval
#print axioms Intervals.transfer
#print axioms Intervals.incident
#print axioms Intervals.nonneg
#print axioms Intervals.conservation
#print axioms excess_neutral
#print axioms independent_collision

end LastInterval
