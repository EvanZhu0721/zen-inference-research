import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
Real interval, finite jump law. The exit probability and mean lifetime are
specified by their first-step equations. The integration variable is the
exterior origin with Lebesgue density one. No spatial lattice is used.
-/
open MeasureTheory Set
noncomputable section
namespace Passage

def ramp (x : ℝ) := max x 0
def base (x : ℝ) : ℝ := if x ≤ 0 then 1 else 0
def step (x : ℝ) : ℝ := if 0 < x then 1 else 0

/-- Remainder after linearizing the positive part away from the origin. -/
def wedge (z x : ℝ) := ramp (x+z) - ramp x - z*step x

theorem wedge_nonneg (z x : ℝ) : 0 ≤ wedge z x := by
  have hx : x+z ≤ ramp (x+z) := le_max_left ..
  rcases le_or_lt x 0 with h|h
  · rw [wedge, step, if_neg (not_lt_of_ge h), ramp, ramp, max_eq_right h]
    simp
  rw [wedge, step, if_pos h, ramp, ramp, max_eq_left h.le]
  unfold ramp at hx
  linarith

theorem wedge_area (z : ℝ) :
    Integrable (wedge z) ∧ (∫ x, wedge z x) = z^2/2 := by
  rcases le_total 0 z with h|h
  · have eq : wedge z = (Ioc (-z) 0).indicator (fun x => x+z) := by
      funext x
      unfold wedge ramp step Set.indicator
      simp only [mem_Ioc]
      rcases le_or_lt x (-z) with h1|h1
      · rw [if_neg (by linarith : ¬ 0 < x), if_neg (fun h => h.1.not_le h1),
          max_eq_right (by linarith : x+z ≤ 0), max_eq_right (by linarith : x ≤ 0)]
        ring
      rcases le_or_lt x 0 with h2|h2
      · rw [if_pos (And.intro h1 h2), if_neg (not_lt_of_ge h2), max_eq_left (by linarith),
          max_eq_right h2]
        ring
      rw [if_pos h2, if_neg (fun h => h2.not_le h.2),
        max_eq_left (by linarith : 0 ≤ x+z), max_eq_left h2.le]
      ring
    rw [eq, integrable_indicator_iff measurableSet_Ioc, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -z ≤ 0)]
    refine ⟨(continuous_id.add continuous_const).integrableOn_Ioc, ?_⟩
    rw [intervalIntegral.integral_add ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  · have eq : wedge z = (Ioc 0 (-z)).indicator (fun x => -z-x) := by
      funext x
      unfold wedge ramp step Set.indicator
      simp only [mem_Ioc]
      rcases le_or_lt x 0 with h1|h1
      · rw [if_neg (not_lt_of_ge h1), if_neg (fun h => h.1.not_le h1),
          max_eq_right (by linarith : x+z ≤ 0), max_eq_right h1]
        ring
      rcases le_or_lt x (-z) with h2|h2
      · rw [if_pos (And.intro h1 h2), if_pos h1, max_eq_right (by linarith : x+z ≤ 0),
          max_eq_left h1.le]
        ring
      rw [if_pos h1, if_neg (fun h => h2.not_le h.2),
        max_eq_left (by linarith : 0 ≤ x+z), max_eq_left h1.le]
      ring
    rw [eq, integrable_indicator_iff measurableSet_Ioc, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : 0 ≤ -z)]
    refine ⟨(continuous_const.sub continuous_id).integrableOn_Ioc, ?_⟩
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring

theorem base_flux (t : ℝ) :
    Integrable (fun x => base (x+t) - base x) ∧ (∫ x, base (x+t) - base x) = -t := by
  rcases le_total 0 t with h|h
  · have eq : (fun x => base (x+t) - base x) = (Ioc (-t) 0).indicator (fun _ => -1) := by
      funext x
      unfold base Set.indicator
      simp only [mem_Ioc]
      by_cases h1 : x+t ≤ 0 <;> by_cases h2 : x ≤ 0 <;>
        simp [h1,h2, show x ≤ -t ↔ x+t ≤ 0 by constructor <;> intro <;> linarith,
          show -t < x ↔ ¬ (x+t ≤ 0) by constructor <;> intro <;> linarith,
          show 0 < x ↔ ¬ x ≤ 0 from not_le.symm]
      linarith
    rw [eq, integrable_indicator_iff measurableSet_Ioc, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -t ≤ 0), intervalIntegral.integral_const]
    refine ⟨continuous_const.integrableOn_Ioc, ?_⟩
    simp
  · have eq : (fun x => base (x+t) - base x) = (Ioc 0 (-t)).indicator (fun _ => 1) := by
      funext x
      unfold base Set.indicator
      simp only [mem_Ioc]
      by_cases h1 : x+t ≤ 0 <;> by_cases h2 : x ≤ 0 <;>
        simp [h1,h2, show x ≤ -t ↔ x+t ≤ 0 by constructor <;> intro <;> linarith,
          show -t < x ↔ ¬ (x+t ≤ 0) by constructor <;> intro <;> linarith,
          show 0 < x ↔ ¬ x ≤ 0 from not_le.symm]
      linarith
    rw [eq, integrable_indicator_iff measurableSet_Ioc, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : 0 ≤ -t), intervalIntegral.integral_const]
    refine ⟨continuous_const.integrableOn_Ioc, ?_⟩
    simp

structure Boundary (l : ℝ) (v : ℝ → ℝ) : Prop where
  measurable : Measurable v
  bounds : ∀ x, 0 ≤ v x ∧ v x ≤ 1
  left : ∀ x, x ≤ 0 → v x = 1
  right : ∀ x, l ≤ x → v x = 0

variable {l : ℝ} {v : ℝ → ℝ}

theorem truncation (hv : Boundary l v) (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun x => (Ioc t l).indicator f x * v x) := by
  have hi : Integrable ((Ioc t l).indicator f) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hf.integrableOn_Ioc
  simp_rw [mul_comm _ (v _)]
  apply hi.bdd_mul hv.measurable.aestronglyMeasurable
  exact ⟨1, fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hv.bounds x).1]; exact (hv.bounds x).2⟩

theorem ramp_int (hv : Boundary l v) (t : ℝ) :
    Integrable (fun x => ramp (x-t) * v x) := by
  convert truncation hv t (fun x => x-t) (continuous_id.sub continuous_const) using 1
  funext x
  unfold ramp Set.indicator
  simp only [mem_Ioc]
  rcases le_or_lt x t with h|h
  · rw [if_neg (fun u => u.1.not_le h), max_eq_right (by linarith : x-t ≤ 0)]
  rcases le_or_lt x l with hl|hl
  · rw [if_pos ⟨h,hl⟩, max_eq_left (by linarith : 0 ≤ x-t)]
  simp [hv.right x hl.le]

theorem step_int (hv : Boundary l v) :
    Integrable (fun x => step x * v x) ∧ Integrable (fun x => v x - base x) := by
  have h : (fun x => step x * v x) = (Ioc 0 l).indicator (fun _ => (1:ℝ)) * v := by
    funext x
    simp only [Pi.mul_apply, step, Set.indicator, mem_Ioc]
    rcases le_or_lt x l with h|h
    · simp [h]
    simp [hv.right x h.le]
  have h' : (fun x => v x - base x) = (fun x => step x * v x) := by
    funext x
    rcases le_or_lt x 0 with h|h
    · simp [step, base, h, not_lt_of_ge h, hv.left x h]
    simp [step, base, h, not_le.mpr h]
  rw [h', h]
  exact ⟨truncation hv 0 _ continuous_const, truncation hv 0 _ continuous_const⟩


theorem single_flux (hv : Boundary l v) (t : ℝ) :
    Integrable (fun x => v (x+t) - v x) ∧ (∫ x, v (x+t) - v x) = -t := by
  have ht := (step_int hv).2
  have eq : (fun x => v (x+t)-v x) = (fun x =>
      ((v (x+t)-base (x+t)) - (v x-base x)) + (base (x+t)-base x)) := by
    funext
    ring
  rw [eq]
  have h : Integrable (fun x => (v (x+t)-base (x+t)) - (v x-base x)) :=
    (ht.comp_add_right t).sub ht
  refine ⟨h.add (base_flux t).1, ?_⟩
  rw [integral_add h (base_flux t).1, integral_sub (ht.comp_add_right t) ht,
    integral_add_right_eq_self (fun x => v x-base x) t, (base_flux t).2]
  ring

/-- Translate the ramp to the other side of the integral. Unlike the step
function itself, each product here has bounded support. -/
theorem dual (hv : Boundary l v) (t : ℝ) :
    Integrable (fun x => ramp x * (v (x+t)-v x)) ∧
    (∫ x, ramp x * (v (x+t)-v x)) = ∫ x, (ramp (x-t)-ramp x)*v x := by
  have h := ramp_int hv t
  have hz : Integrable (fun x => ramp x * v x) := by simpa using ramp_int hv 0
  have ht : Integrable (fun x => ramp x * v (x+t)) := by simpa using h.comp_add_right t
  simp only [mul_sub, sub_mul]
  refine ⟨ht.sub hz, ?_⟩
  rw [integral_sub ht hz, integral_sub h hz]
  have hs := integral_add_right_eq_self (μ := volume) (fun x => ramp (x-t)*v x) t
  simp only [add_sub_cancel_right] at hs
  rw [hs]

/-- Bound a single jump before averaging. The linear correction cancels
when g is the mean. Its coefficient is independent of the jump. -/
theorem one_charge (hv : Boundary l v) {g : ℝ} (hg : 0 ≤ g) (t : ℝ) :
    (∫ x, ramp x * (v (x+t)-v x)) ≤
    (g-t)^2/2 + (g-t)*(∫ x, step x * v x) := by
  rw [(dual hv t).2]
  have hz : Integrable (fun x => ramp x * v x) := by simpa using ramp_int hv 0
  have hh : Integrable (fun x => (ramp (x-t) - ramp x)*v x) := by
    simp only [sub_mul]
    exact (ramp_int hv t).sub hz
  have ha := (wedge_area (g-t)).1
  have hb := (step_int hv).1.const_mul (g-t)
  rw [← (wedge_area (g-t)).2, ← integral_mul_left, ← integral_add ha hb]
  apply integral_mono hh (ha.add hb)
  intro x
  have hr : ramp (x-t) ≤ ramp (x+(g-t)) :=
    max_le_max (by linarith) le_rfl
  have h1 := mul_le_mul_of_nonneg_right hr (hv.bounds x).1
  have h2 := mul_le_mul_of_nonneg_left (hv.bounds x).2 (wedge_nonneg (g-t) x)
  unfold wedge at h2 ⊢
  simp only [Pi.add_apply]
  linarith only [h1,h2]

variable {A : Type} [Fintype A]

structure Jump (A : Type) [Fintype A] where
  p : A → ℝ
  x : A → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

namespace Jump
variable (j : Jump A)

def mean := ∑ i, j.p i * j.x i
def variance := ∑ i, j.p i * (j.x i - j.mean)^2
def delta (v : ℝ → ℝ) (x : ℝ) := ∑ i, j.p i * (v (x+j.x i) - v x)

theorem delta_int (hv : Boundary l v) :
    Integrable (j.delta v) ∧ (∫ x, j.delta v x) = -j.mean := by
  have hi (i : A) (_ : i ∈ Finset.univ) := (single_flux hv (j.x i)).1.const_mul (j.p i)
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  unfold delta
  rw [integral_finset_sum _ hi]
  simp only [integral_mul_left, (single_flux hv _).2, mul_neg, Finset.sum_neg_distrib, mean]

theorem charge (hv : Boundary l v) (hg : 0 ≤ j.mean) :
    Integrable (fun x => ramp x * j.delta v x) ∧
    (∫ x, ramp x * j.delta v x) ≤ j.variance/2 := by
  have hi (i : A) (_ : i ∈ Finset.univ) := (dual hv (j.x i)).1.const_mul (j.p i)
  have eq : (fun x => ramp x * j.delta v x) = fun x =>
      ∑ i, j.p i * (ramp x * (v (x+j.x i)-v x)) := by
    funext x
    rw [delta, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [eq]
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  rw [integral_finset_sum _ hi]
  simp only [integral_mul_left]
  refine (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (one_charge hv hg (j.x i)) (j.nonneg i)).trans_eq ?_
  have hmean : ∑ i, j.p i * (j.mean-j.x i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, j.total, one_mul]
    exact sub_self _
  simp only [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div,
    ← mul_assoc, ← Finset.sum_mul, hmean, zero_mul, add_zero]
  unfold variance
  simp_rw [show ∀ t : ℝ, (j.mean-t)^2 = (t-j.mean)^2 by intro t; ring]


def next (v : ℝ → ℝ) (x : ℝ) := ∑ i, j.p i * v (x+j.x i)

theorem delta_eq (v : ℝ → ℝ) (x : ℝ) : j.delta v x = j.next v x - v x := by
  simp only [delta, next, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, j.total, one_mul]

def Harmonic (l : ℝ) (v : ℝ → ℝ) := ∀ x, 0 < x → x < l → j.next v x = v x

/-- v gives the chance of eventual exit to the left, including a landing
already outside. The first jump is made at every exterior origin. -/
def signed (l : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  if x ≤ 0 then 1-j.next v x else if l ≤ x then -j.next v x else 0

theorem signed_eq (hv : Boundary l v) (he : j.Harmonic l v) :
    j.signed l v = fun x => -j.delta v x := by
  funext x
  rw [signed, delta_eq]
  split_ifs with h h'
  · rw [hv.left x h]; ring
  · rw [hv.right x h']; ring
  rw [he x (not_le.mp h) (not_le.mp h')]
  ring

theorem exterior_point (hv : Boundary l v) (he : j.Harmonic l v) (x : ℝ) :
    l * (|j.delta v x| + j.delta v x) ≤ 2 * (ramp x * j.delta v x) := by
  rcases le_or_lt x 0 with hx|hx
  · have h : j.delta v x ≤ 0 := by
      unfold delta
      apply Finset.sum_nonpos
      intro i _
      rw [hv.left x hx]
      exact mul_nonpos_of_nonneg_of_nonpos (j.nonneg _) (sub_nonpos.mpr (hv.bounds _).2)
    rw [abs_of_nonpos h, ramp, max_eq_right hx]
    linarith
  rcases le_or_lt l x with h|h
  · have hp : 0 ≤ j.delta v x := by
      unfold delta
      apply Finset.sum_nonneg
      intro i _
      rw [hv.right x h, sub_zero]
      exact mul_nonneg (j.nonneg _) (hv.bounds _).1
    rw [abs_of_nonneg hp, ramp, max_eq_left hx.le]
    linarith only [mul_le_mul_of_nonneg_right h hp]
  simp [delta_eq, he x hx h]

theorem upper_pos (hl : 0 < l) (hv : Boundary l v) (he : j.Harmonic l v)
    (hg : 0 ≤ j.mean) : (∫ x, |j.delta v x|) ≤ j.mean + j.variance/l := by
  have hd := (j.delta_int hv).1
  have hs : Integrable (fun x => |j.delta v x| + j.delta v x) := hd.abs.add hd
  have hi := (j.charge hv hg).1
  have hh := integral_mono (hs.const_mul l) (hi.const_mul 2) (j.exterior_point hv he)
  rw [integral_mul_left, integral_mul_left, integral_add hd.abs hd, (j.delta_int hv).2] at hh
  rw [← sub_le_iff_le_add', le_div_iff hl]
  linarith only [hh, (j.charge hv hg).2]

def reflect : Jump A := ⟨j.p, fun i => -j.x i, j.nonneg, j.total⟩

theorem reflected_mean : j.reflect.mean = -j.mean := by
  simp [mean, reflect, Finset.sum_neg_distrib]

theorem reflected_var : j.reflect.variance = j.variance := by
  rw [variance, reflected_mean, variance]
  apply Finset.sum_congr rfl
  intro i _
  simp only [reflect]
  ring

def mirror (l : ℝ) (v : ℝ → ℝ) (x : ℝ) := 1-v (l-x)

theorem mirrored (hv : Boundary l v) : Boundary l (mirror l v) where
  measurable := measurable_const.sub (hv.measurable.comp (measurable_const.sub measurable_id))
  bounds x := by
    unfold mirror
    exact ⟨sub_nonneg.mpr (hv.bounds _).2, sub_le_self _ (hv.bounds _).1⟩
  left x hx := by rw [mirror, hv.right _ (by linarith)]; ring
  right x hx := by rw [mirror, hv.left _ (by linarith)]; ring

theorem reflected_delta (x : ℝ) : j.reflect.delta (mirror l v) x = -j.delta v (l-x) := by
  rw [delta, delta, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [reflect, mirror]
  rw [show l-(x + -j.x i) = l-x+j.x i by ring]
  ring

/-- The coefficient of variance is one. No discretization of the entrance
position is needed, even for jumps exceeding the interval length. -/
theorem transmission (hl : 0 < l) (hv : Boundary l v) (he : j.Harmonic l v) :
    (∫ x, j.signed l v x) = j.mean ∧
      |j.mean| ≤ (∫ x, |j.signed l v x|) ∧
      (∫ x, |j.signed l v x|) ≤ |j.mean| + j.variance/l := by
  rw [j.signed_eq hv he]
  simp only [integral_neg, (j.delta_int hv).2, neg_neg, abs_neg, true_and]
  constructor
  · have h := norm_integral_le_integral_norm (μ := volume) (j.delta v)
    simpa only [Real.norm_eq_abs, (j.delta_int hv).2, abs_neg] using h
  rcases le_total 0 j.mean with h|h
  · rw [abs_of_nonneg h]
    exact j.upper_pos hl hv he h
  have hr : j.reflect.Harmonic l (mirror l v) := by
    intro x hx hx'
    apply sub_eq_zero.mp
    rw [← delta_eq, reflected_delta, delta_eq, he (l-x) (by linarith) (by linarith)]
    ring
  have hu := j.reflect.upper_pos hl (mirrored hv) hr (by rw [reflected_mean]; linarith)
  simp only [reflected_delta, abs_neg, reflected_mean, reflected_var] at hu
  rw [abs_of_nonpos h]
  have eq : (∫ x, |j.delta v (l-x)|) = ∫ x, |j.delta v x| := by
    simp only [sub_eq_add_neg]
    rw [integral_neg_eq_self (fun x => |j.delta v (l+x)|),
      integral_add_left_eq_self (fun x => |j.delta v x|)]
  rwa [eq] at hu

def additional (l : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  if x ∈ Ioo 0 l then 0 else j.next u x

/-- For any integrable first-step solution for the lifetime, the bound on
additional jumps is attained. A zero jump law has no such finite lifetime. -/
theorem lifetime (hl : 0 < l) {u : ℝ → ℝ} (hu : Integrable u)
    (hout : ∀ x, x ∉ Ioo 0 l → u x = 0)
    (hin : ∀ x, x ∈ Ioo 0 l → u x = 1 + j.next u x) :
    (∫ x, j.additional l u x) = l := by
  have hi (i : A) (_ : i ∈ Finset.univ) : Integrable
      (fun x => j.p i * (u (x+j.x i) - u x)) :=
    ((hu.comp_add_right _).sub hu).const_mul _
  have hd : Integrable (j.delta u) := integrable_finset_sum _ hi
  have hz : (∫ x, j.delta u x) = 0 := by
    unfold delta
    rw [integral_finset_sum _ hi]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_mul_left, integral_sub (hu.comp_add_right _) hu, integral_add_right_eq_self]
    ring
  have eq : j.additional l u = fun x =>
      j.delta u x + (Ioo 0 l).indicator (fun _ => (1:ℝ)) x := by
    funext x
    rw [additional, delta_eq, Set.indicator]
    by_cases h : x ∈ Ioo 0 l
    · rw [if_pos h, if_pos h, hin x h]; ring
    rw [if_neg h, if_neg h, hout x h]; ring
  have hi' : Integrable ((Ioo 0 l).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const.mpr (Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)))
  rw [eq, integral_add hd hi', hz, integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hl.le]
  simp

#print axioms Passage.wedge_area
#print axioms Passage.Jump.charge
#print axioms Passage.Jump.transmission
#print axioms Passage.Jump.lifetime



/-! Construct the first-step solutions by truncating at a deterministic horizon.
The same recursion pays either an exit reward or one per interior jump. -/
open Filter Topology

def trunc (l r : ℝ) (out : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => if x ∈ Ioo 0 l then 0 else out x
  | n+1 => fun x => if x ∈ Ioo 0 l then r + j.next (trunc l r out n) x else out x

def value (l r : ℝ) (out : ℝ → ℝ) (x : ℝ) := ⨆ n, j.trunc l r out n x

theorem next_mono {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) (x : ℝ) :
    j.next f x ≤ j.next g x :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (j.nonneg i)

theorem trunc_meas {out : ℝ → ℝ} (ho : Measurable out) (l r : ℝ) (n : ℕ) :
    Measurable (j.trunc l r out n) := by
  induction n with
  | zero =>
    simp only [trunc]
    exact Measurable.ite measurableSet_Ioo measurable_const ho
  | succ n ih =>
    simp only [trunc]
    refine Measurable.ite measurableSet_Ioo (measurable_const.add ?_) ho
    exact Finset.measurable_sum _ fun i _ =>
      (ih.comp (measurable_id.add_const (j.x i))).const_mul (j.p i)

structure Solution (l r : ℝ) (out w : ℝ → ℝ) : Prop where
  measurable : Measurable (j.value l r out)
  bounds : ∀ x, 0 ≤ j.value l r out x ∧ j.value l r out x ≤ w x
  inside : ∀ x, x ∈ Ioo 0 l → j.value l r out x = r + j.next (j.value l r out) x
  outside : ∀ x, x ∉ Ioo 0 l → j.value l r out x = out x
  monotone : ∀ x, Monotone fun n => j.trunc l r out n x
  dominated : ∀ n x, j.trunc l r out n x ≤ w x
  limit : ∀ x, Tendsto (fun n => j.trunc l r out n x) atTop (𝓝 (j.value l r out x))

theorem construct {r : ℝ} {out w : ℝ → ℝ} (hr : 0 ≤ r)
    (hm : Measurable out) (ho : ∀ x, 0 ≤ out x)
    (hw : ∀ x, 0 ≤ w x) (hout : ∀ x, x ∉ Ioo 0 l → out x ≤ w x)
    (hin : ∀ x, x ∈ Ioo 0 l → r + j.next w x ≤ w x) :
    j.Solution l r out w := by
  have lo (n : ℕ) (x : ℝ) : 0 ≤ j.trunc l r out n x := by
    induction n generalizing x with
    | zero =>
      simp only [trunc]
      split
      · exact le_rfl
      exact ho x
    | succ n ih =>
      simp only [trunc]
      split
      · exact add_nonneg hr (Finset.sum_nonneg fun i _ => mul_nonneg (j.nonneg i) (ih _))
      exact ho x
  have mono (x : ℝ) : Monotone fun n => j.trunc l r out n x := by
    apply monotone_nat_of_le_succ
    intro n
    induction n generalizing x with
    | zero =>
      by_cases h : x ∈ Ioo 0 l
      · simp only [trunc, if_pos h]
        simpa only [trunc,if_pos h] using lo 1 x
      simp [trunc,h]
    | succ n ih =>
      simp only [trunc]
      split
      · exact add_le_add_left (j.next_mono ih _) _
      exact le_rfl
  have bound (n : ℕ) (x : ℝ) : j.trunc l r out n x ≤ w x := by
    induction n generalizing x with
    | zero =>
      simp only [trunc]
      split
      · exact hw x
      exact hout x ‹_›
    | succ n ih =>
      simp only [trunc]
      split
      · exact (add_le_add_left (j.next_mono ih _) _).trans (hin x ‹_›)
      exact hout x ‹_›
  have bdd (x : ℝ) : BddAbove (range fun n => j.trunc l r out n x) := by
    refine ⟨w x, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact bound _ _
  have lim (x : ℝ) : Tendsto (fun n => j.trunc l r out n x) atTop (𝓝 (j.value l r out x)) :=
    tendsto_atTop_ciSup (mono x) (bdd x)
  refine ⟨measurable_iSup (j.trunc_meas hm l r), fun x =>
    ⟨(lo 0 x).trans (le_ciSup (bdd x) 0), ciSup_le (fun n => bound n x)⟩, ?_, ?_, mono, bound, lim⟩
  · intro x hx
    apply tendsto_nhds_unique ((lim x).comp (tendsto_add_atTop_nat 1))
    have hn : Tendsto (fun n => j.next (j.trunc l r out n) x) atTop
        (𝓝 (j.next (j.value l r out) x)) :=
      tendsto_finset_sum _ fun i _ => tendsto_const_nhds.mul (lim (x+j.x i))
    simp only [Function.comp_def, trunc, if_pos hx]
    exact tendsto_const_nhds.add hn
  intro x hx
  apply tendsto_nhds_unique ((lim x).comp (tendsto_add_atTop_nat 1))
  simp only [Function.comp_def, trunc, if_neg hx]
  exact tendsto_const_nhds

theorem exit_solution {out : ℝ → ℝ} (hm : Measurable out)
    (ho : ∀ x, 0 ≤ out x ∧ out x ≤ 1) (l : ℝ) : j.Solution l 0 out (fun _ => 1) := by
  apply j.construct le_rfl hm (fun x => (ho x).1) (fun _ => zero_le_one)
    (fun x _ => (ho x).2)
  intro x _
  simp [next, j.total]

def leftExit (l : ℝ) := j.value l 0 base

theorem left_solution (l : ℝ) : j.Solution l 0 base (fun _ => 1) := by
  apply j.exit_solution
  · exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  intro x
  unfold base
  split <;> norm_num

theorem exit_data (hl : 0 < l) :
    Boundary l (j.leftExit l) ∧ j.Harmonic l (j.leftExit l) := by
  have h := j.left_solution l
  refine ⟨⟨h.measurable,h.bounds,?_,?_⟩,?_⟩
  · intro x hx
    rw [leftExit, h.outside x (fun u => u.1.not_le hx), base, if_pos hx]
  · intro x hx
    rw [leftExit, h.outside x (fun u => u.2.not_le hx), base, if_neg (by linarith)]
  intro x hx hx'
  simpa [leftExit] using (h.inside x ⟨hx,hx'⟩).symm


def second := ∑ i, j.p i * j.x i ^ 2
def elapsed (l : ℝ) := j.value l 1 (fun _ => 0)

/-- Shift the quadratic towards the upstream endpoint. On an interior start
its expected decrease is at least the raw second moment of the jump. -/
theorem barrier (hl : 0 < l) (hs : 0 < j.second) :
    ∃ w : ℝ → ℝ, (∃ D, ∀ x, w x ≤ D) ∧ j.Solution l 1 (fun _ => 0) w := by
  let a := if 0 ≤ j.mean then 0 else l
  let m := ∑ i, |j.x i|
  let c := (l+m)^2
  let w := fun x : ℝ => max (c-(x-a)^2) 0 / j.second
  have hw (x : ℝ) : 0 ≤ w x := div_nonneg (le_max_right _ _) hs.le
  have hc : 0 ≤ c := sq_nonneg _
  refine ⟨w, ⟨c/j.second, fun x => div_le_div_of_nonneg_right
    (max_le (sub_le_self _ (sq_nonneg _)) hc) hs.le⟩, ?_⟩
  apply j.construct zero_le_one measurable_const (fun _ => le_rfl) hw (fun x _ => hw x)
  intro x hx
  obtain ⟨hx1,hx2⟩ := hx
  have ha : 0 ≤ a ∧ a ≤ l ∧ 0 ≤ (x-a)*j.mean := by
    dsimp only [a]
    split
    · exact ⟨le_rfl, hl.le, mul_nonneg (by linarith) ‹_›⟩
    exact ⟨hl.le, le_rfl, mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)⟩
  have eq (i : A) : w (x+j.x i) =
      ((c-(x-a)^2) - (2*(x-a)*j.x i + j.x i ^ 2)) / j.second := by
    have hmi : |j.x i| ≤ m :=
      Finset.single_le_sum (fun k _ => abs_nonneg (j.x k)) (Finset.mem_univ i)
    obtain ⟨h1,h2⟩ := abs_le.mp hmi
    have h0 : 0 ≤ c - (x+j.x i-a)^2 := by
      dsimp only [c]
      nlinarith [mul_nonneg (show 0 ≤ l+m-(x+j.x i-a) by linarith [ha.1])
        (show 0 ≤ l+m+(x+j.x i-a) by linarith [ha.2.1])]
    dsimp only [w]
    rw [max_eq_left h0]
    ring
  have e : j.next w x = (c-(x-a)^2 - (2*(x-a)*j.mean + j.second))/j.second := by
    unfold next
    simp only [eq, ← mul_div_assoc, ← Finset.sum_div, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsum : ∑ i, j.p i * (2*(x-a)*j.x i) = 2*(x-a)*j.mean := by
      rw [mean, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    simp only [mul_sub] at hsum
    simp only [hsum, ← Finset.sum_mul, j.total, one_mul]
    rfl
  rw [e]
  dsimp only [w]
  rw [← le_sub_iff_add_le', div_sub_one hs.ne']
  apply div_le_div_of_nonneg_right _ hs.le
  linarith only [le_max_left (c-(x-a)^2) 0, ha.2.2]

theorem positive_work (hl : 0 < l) (hs : 0 < j.second) :
    (∫ x, j.additional l (j.elapsed l) x) = l := by
  obtain ⟨w,⟨D,hD⟩,h⟩ := j.barrier hl hs
  have hi : Integrable ((Ioo 0 l).indicator (fun _ => D)) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const.mpr (Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)))
  have hu : Integrable (j.elapsed l) := by
    apply hi.mono' h.measurable.aestronglyMeasurable
    apply Filter.eventually_of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (h.bounds x).1, Set.indicator]
    split
    · exact (h.bounds x).2.trans (hD x)
    exact (h.outside _ ‹_›).le
  exact j.lifetime hl hu h.outside h.inside


/-- The increase in truncated lifetime is the probability of still being inside.
The other two terms are the masses already absorbed at the respective ends. -/
def other (x : ℝ) := 1-base x

theorem partition (l : ℝ) (n : ℕ) (x : ℝ) :
    j.trunc l 0 base n x + j.trunc l 0 other n x +
      (j.trunc l 1 (fun _ => 0) (n+1) x - j.trunc l 1 (fun _ => 0) n x) = 1 := by
  induction n generalizing x with
  | zero =>
    by_cases h : x ∈ Ioo 0 l
    · simp [trunc,h,next]
    simp [trunc,h,other]
  | succ n ih =>
    by_cases h : x ∈ Ioo 0 l
    · let a := j.trunc l 0 base n
      let b := j.trunc l 0 other n
      let c := j.trunc l 1 (fun _ => 0) (n+1)
      let d := j.trunc l 1 (fun _ => 0) n
      have e : j.next a x + j.next b x + (j.next c x - j.next d x) = 1 := by
        unfold next
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Eq.trans ?_ j.total
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_add, ← mul_sub, ← mul_add, show a (x+j.x i) + b (x+j.x i) +
          (c (x+j.x i) - d (x+j.x i)) = 1 from ih _, mul_one]
      dsimp only [a,b,c,d] at e
      simp only [trunc,if_pos h,zero_add] at e ⊢
      linarith only [e]
    simp [trunc,h,other]

theorem termination (hl : 0 < l) (hs : 0 < j.second) (x : ℝ) :
    j.leftExit l x + j.value l 0 other x = 1 := by
  obtain ⟨_,_,h⟩ := j.barrier hl hs
  have ho : j.Solution l 0 other (fun _ => 1) := by
    apply j.exit_solution
    · exact measurable_const.sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)
    intro y
    unfold other base
    split <;> norm_num
  have ha := ((j.left_solution l).limit x).add (ho.limit x)
  have hb := ((h.limit x).comp (tendsto_add_atTop_nat 1)).sub (h.limit x)
  have ht := ha.add hb
  simp only [Function.comp_def, j.partition, sub_self, add_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- First take the exterior expectation at each finite horizon. This avoids
assigning any finite lifetime to an interior path under the all-zero law. -/
def extraWork (l x : ℝ) := ⨆ n, j.additional l (j.trunc l 1 (fun _ => 0) n) x

theorem extra_eq (hl : 0 < l) (hs : 0 < j.second) :
    j.extraWork l = j.additional l (j.elapsed l) := by
  obtain ⟨w,_,h⟩ := j.barrier hl hs
  funext x
  by_cases hx : x ∈ Ioo 0 l
  · simp [extraWork, additional, hx]
  have hn : Tendsto (fun n => j.next (j.trunc l 1 (fun _ => 0) n) x) atTop
      (𝓝 (j.next (j.elapsed l) x)) :=
    tendsto_finset_sum _ fun i _ => tendsto_const_nhds.mul (h.limit (x+j.x i))
  have hm : Monotone (fun n => j.next (j.trunc l 1 (fun _ => 0) n) x) :=
    fun _ _ hab => j.next_mono (fun y => h.monotone y hab) x
  have hb : BddAbove (range fun n => j.next (j.trunc l 1 (fun _ => 0) n) x) := by
    refine ⟨j.next w x, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact j.next_mono (h.dominated n) x
  simp only [extraWork, additional, if_neg hx]
  exact tendsto_nhds_unique (tendsto_atTop_ciSup hm hb) hn

theorem zero_work (hs : j.second ≤ 0) (l : ℝ) : j.extraWork l = fun _ => 0 := by
  have hn (i : A) (_ : i ∈ Finset.univ) : 0 ≤ j.p i * j.x i^2 :=
    mul_nonneg (j.nonneg i) (sq_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp
    (le_antisymm hs (Finset.sum_nonneg hn))
  funext x
  have he (n : ℕ) : j.additional l (j.trunc l 1 (fun _ => 0) n) x = 0 := by
    rw [additional]
    split
    · rfl
    next hx =>
      apply Finset.sum_eq_zero
      intro i hi
      rcases mul_eq_zero.mp (hz i hi) with hp|ht
      · rw [hp,zero_mul]
      have hx0 : j.x i = 0 := by nlinarith
      rw [hx0,add_zero]
      cases n <;> simp [trunc, hx]
  simp [extraWork, he]

/-- Equation (4) from the finite jump law and positive real length alone. -/
theorem interval (hl : 0 < l) :
    (∫ x, j.signed l (j.leftExit l) x) = j.mean ∧
    |j.mean| ≤ (∫ x, |j.signed l (j.leftExit l) x|) ∧
    (∫ x, |j.signed l (j.leftExit l) x|) ≤ |j.mean| + j.variance/l ∧
    (∫ x, j.extraWork l x) ≤ l := by
  obtain ⟨hv,he⟩ := j.exit_data hl
  obtain ⟨hn,ha,hb⟩ := j.transmission hl hv he
  refine ⟨hn,ha,hb,?_⟩
  rcases le_or_lt j.second 0 with hs|hs
  · rw [j.zero_work hs l, integral_zero]
    exact hl.le
  rw [j.extra_eq hl hs, j.positive_work hl hs]

#print axioms Passage.Jump.construct
#print axioms Passage.Jump.barrier
#print axioms Passage.Jump.termination
#print axioms Passage.Jump.interval

/-! A converse estimate for any centered law of bounded displacement.
Shifting the ramp left by m places its whole remainder in v = 1. -/

theorem shifted {m : ℝ} (hm : 0 ≤ m) (hv : Boundary l v) :
    Boundary (l+m) (fun x => v (x-m)) where
  measurable := hv.measurable.comp (measurable_id.sub measurable_const)
  bounds _ := hv.bounds _
  left x hx := hv.left _ (by linarith)
  right x hx := hv.right _ (by linarith)

theorem exact_charge {m : ℝ} (hm : 0 ≤ m) (hv : Boundary l v) {t : ℝ} (ht : t ≤ m) :
    (∫ x, ramp x * (v (x+t-m)-v (x-m))) =
      t^2/2 + (-t)*(∫ x, step x * v (x-m)) := by
  have hv' := shifted hm hv
  have h := (dual hv' t).2
  refine h.trans ?_
  have eq (x : ℝ) : (ramp (x-t)-ramp x)*v (x-m) =
      wedge (-t) x + (-t)*(step x*v (x-m)) := by
    rw [wedge, ← sub_eq_add_neg]
    rcases le_or_lt x m with hx|hx
    · rw [hv.left _ (by linarith)]
      ring
    rw [step, if_pos (by linarith : 0 < x), ramp, ramp,
      max_eq_left (by linarith : 0 ≤ x-t), max_eq_left (by linarith : 0 ≤ x)]
    ring
  simp only [eq]
  rw [integral_add (wedge_area _).1 ((step_int hv').1.const_mul _),
    integral_mul_left, (wedge_area _).2, neg_sq]

theorem shifted_charge {m : ℝ} (hm : 0 ≤ m) (ht : ∀ i, j.x i ≤ m)
    (hv : Boundary l v) (hg : j.mean = 0) :
    Integrable (fun x => ramp (x+m) * j.delta v x) ∧
    (∫ x, ramp (x+m) * j.delta v x) = j.variance/2 := by
  let w := fun x => v (x-m)
  have hw : Boundary (l+m) w := shifted hm hv
  have eq : (fun x => ramp (x+m) * j.delta v x) =
      fun x => ramp (x+m) * j.delta w (x+m) := by
    funext x
    simp only [delta, w, add_sub_cancel_right, show ∀ t, x+m+t-m = x+t by intro t; ring]
  rw [eq]
  refine ⟨(j.charge hw hg.ge).1.comp_add_right m, ?_⟩
  rw [integral_add_right_eq_self (fun x => ramp x * j.delta w x) m]
  have hi (i : A) (_ : i ∈ Finset.univ) := (dual hw (j.x i)).1.const_mul (j.p i)
  have he : (fun x => ramp x * j.delta w x) = fun x =>
      ∑ i, j.p i * (ramp x * (w (x+j.x i)-w x)) := by
    funext x
    rw [delta, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he, integral_finset_sum _ hi]
  have hcharge (i : A) := exact_charge hm hv (ht i)
  simp only [integral_mul_left, w, hcharge]
  simp only [mul_add,
    Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div, ← mul_assoc,
    ← Finset.sum_mul, mul_neg, Finset.sum_neg_distrib, variance, hg, sub_zero]
  unfold mean at hg
  rw [hg]
  ring

/-- The leading coefficient of variance is forced even for a fixed centered
law as l grows. The jump magnitude is bounded by m. -/
theorem centered_lower {m : ℝ} (hm : 0 ≤ m) (ht : ∀ i, j.x i ≤ m)
    (hl : 0 < l) (hg : j.mean = 0) (hb : ∀ i, -m ≤ j.x i) :
    j.variance ≤ (l+2*m)*(∫ x, |j.signed l (j.leftExit l) x|) := by
  obtain ⟨hv,he⟩ := j.exit_data hl
  let v := j.leftExit l
  have point (x : ℝ) :
      2 * (ramp (x+m) * j.delta v x) ≤ (l+2*m) * (|j.delta v x| + j.delta v x) := by
    rcases le_or_lt x (l+m) with hx|hx
    · have hr : ramp (x+m) ≤ l+2*m := max_le (by linarith) (by linarith)
      rcases le_total 0 (j.delta v x) with h|h
      · rw [abs_of_nonneg h]
        linarith only [mul_le_mul_of_nonneg_right hr h]
      rw [abs_of_nonpos h]
      linarith only [mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ ramp (x+m) from le_max_right ..) h]
    have hz : j.delta v x = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      dsimp only [v]
      rw [hv.right _ (by linarith [hb i]), hv.right x (by linarith), sub_zero, mul_zero]
    simp [hz]
  have hd := (j.delta_int hv).1
  have hs : Integrable (fun x => |j.delta v x| + j.delta v x) := hd.abs.add hd
  have ha := j.shifted_charge hm ht hv hg
  have hh := integral_mono (ha.1.const_mul 2) (hs.const_mul (l+2*m)) point
  dsimp only [v] at hh
  rw [integral_mul_left, integral_mul_left, integral_add hd.abs hd, ha.2,
    (j.delta_int hv).2, hg, neg_zero, add_zero] at hh
  rw [j.signed_eq hv he]
  simp only [abs_neg]
  linarith only [hh]

theorem sharp {m C : ℝ} (hm : 0 ≤ m) (ht : ∀ i, |j.x i| ≤ m)
    (hg : j.mean = 0) (hv : 0 < j.variance)
    (hC : ∀ l : ℝ, 0 < l →
      (∫ x, |j.signed l (j.leftExit l) x|) ≤ C*j.variance/l) : 1 ≤ C := by
  by_contra hc
  have hc := not_le.mp hc
  let l := 1 + 2*m/(1-C)
  have hl : 0 < l := by dsimp only [l]; have := sub_pos.mpr hc; positivity
  have hh := j.centered_lower hm (fun i => (abs_le.mp (ht i)).2) hl hg
    (fun i => (abs_le.mp (ht i)).1)
  have h := hh.trans (mul_le_mul_of_nonneg_left (hC l hl) (by positivity))
  rw [← mul_div_assoc, le_div_iff hl] at h
  have h1 : l ≤ (l+2*m)*C := by
    apply le_of_mul_le_mul_right _ hv
    linarith only [h]
  have he : l*(1-C) = 1-C+2*m := by
    dsimp only [l]
    rw [add_mul, one_mul, div_mul_cancel₀ _ (sub_pos.mpr hc).ne']
  linarith only [h1, he, hc, mul_le_mul_of_nonneg_left hc.le hm]

#print axioms Passage.Jump.centered_lower
#print axioms Passage.Jump.sharp
end Jump
end Passage
