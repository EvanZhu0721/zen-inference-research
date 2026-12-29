import Mathlib.Topology.Instances.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.NormNum

/-!
# Finite envelopes for adaptive reporting

Theorem A, (2) implies (1), in section 1 of the adaptive review.
The reduced calculation uses three numbers per plane. The last section
derives these numbers from the full terminal state and the original forms.
-/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace LeanPlanes

variable {J Z H : Type*}

/-- A plane after fixing the incoming vector. In the application,
`base = a · p`, `A = ∑ i, a i`, and `c = A + B`. -/
structure Plane where
  base : ℝ
  A : ℝ
  c : ℝ
  nonneg : 0 ≤ A
  le_c : A ≤ c

/-- The slopes are indexed by likelihood, so tied records always agree. -/
structure Rates where
  A : ℝ → ℝ
  c : ℝ → ℝ

def Rates.slope (b : Rates) (t : ℝ) := b.c t - t * b.A t

def Rates.cost (b : Rates) (t q k : ℝ) := b.c t * q - b.A t * k

def Plane.slope (p : Plane) (t : ℝ) := p.c - t * p.A

def Plane.line (p : Plane) (t u : ℝ) := t * p.base + p.slope t * u

/-- `q` is the total new read mass and `k` its suffix-weighted version. -/
def Plane.eval (p : Plane) (t v q k : ℝ) :=
  p.line t v - (p.c * q - p.A * k)

/-- Only the unread-supported records are needed. The weights need not
sum to one. `onPath h z` says that prefix h occurs in record z. -/
structure Experiment (Z H : Type*) where
  w : Z → ℝ
  T : Z → ℝ
  onPath : H → Z → Bool
  r : H → Z → ℝ
  weight : ∀ z, 0 ≤ w z
  likelihood : ∀ z, 0 ≤ T z

namespace Experiment

variable (e : Experiment Z H)

def Ordered (b : Rates) : Prop :=
  ∀ z y, e.T z ≤ e.T y → b.c (e.T z) ≤ b.c (e.T y)

def Allowed (b : Rates) : Prop :=
  (∀ z, 0 ≤ b.A (e.T z) ∧ b.A (e.T z) ≤ b.c (e.T z)) ∧ e.Ordered b

variable [Fintype Z]

def D (b : Rates) := ∑ z, e.w z * b.slope (e.T z)

def loss (b : Rates) (h : H) :=
  ∑ z, e.w z * (if e.onPath h z then b.c (e.T z) - e.r h z * b.A (e.T z) else 0)

/-- Equation (2). No quantification over optimizers or supporting forms. -/
def Test : Prop :=
  ∀ b : Rates, e.Allowed b → 0 ≤ e.D b → ∀ h, 0 ≤ e.loss b h

def MassBound : Prop := (∑ z, e.w z * e.T z) ≤ ∑ z, e.w z

end Experiment

section Envelope

variable [Fintype J] [Nonempty J] (f : J → Plane)

def value (t u : ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => (f j).line t u)

def payoff (t v q k : ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => (f j).eval t v q k)

def Active (t u : ℝ) (j : J) : Prop := value f t u = (f j).line t u

theorem value_le (t u : ℝ) (j : J) : value f t u ≤ (f j).line t u :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem active_exists (t u : ℝ) : ∃ j, Active f t u j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => (f j).line t u)
  exact ⟨j, hj⟩

theorem line_continuous (t : ℝ) (j : J) : Continuous ((f j).line t) :=
  continuous_const.add (continuous_const.mul continuous_id)

theorem value_continuous (t : ℝ) : Continuous (value f t) :=
  Continuous.finset_inf'_apply (f := fun j => (f j).line t)
    Finset.univ_nonempty (fun j _ => line_continuous f t j)

/-- For positive reservation, two active lines at ordered likelihoods
have ordered intercepts. No sign assumption on the slopes in likelihood. -/
theorem intercept_order {s t u : ℝ} {i j : J} (hs : 0 ≤ s) (hst : s < t)
    (hu : 0 < u) (hi : Active f s u i) (hj : Active f t u j) :
    (f i).c ≤ (f j).c := by
  have h₁ := (show (f i).line s u ≤ (f j).line s u from
    hi.symm.trans_le (value_le f s u j))
  have h₂ := (show (f j).line t u ≤ (f i).line t u from
    hj.symm.trans_le (value_le f t u i))
  unfold Plane.line Plane.slope at h₁ h₂
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr hst) hu)
  linarith only [mul_le_mul_of_nonneg_left h₁ (hs.trans hst.le),
    mul_le_mul_of_nonneg_left h₂ hs]

/-- Choose the largest active slope for direction -1 and the smallest
for direction +1. The selection is made once per likelihood class. -/
def Extreme (t u dir : ℝ) (i : J) : Prop :=
  Active f t u i ∧ ∀ j, Active f t u j →
    dir * (f i).slope t ≤ dir * (f j).slope t

theorem extreme_exists (t u dir : ℝ) : ∃ i, Extreme f t u dir i := by
  classical
  obtain ⟨j, hj⟩ := active_exists f t u
  let s := Finset.univ.filter (Active f t u)
  have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨i, hi, hm⟩ := s.exists_min_image (fun k => dir * (f k).slope t) hs
  exact ⟨i, (Finset.mem_filter.mp hi).2, fun k hk =>
    hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩

theorem line_step (p : Plane) (t u dir x : ℝ) :
    p.line t (u + dir * x) = p.line t u + dir * p.slope t * x := by
  unfold Plane.line
  ring

/-- Exact local selection on one side. A tied rival loses by slope.
Every strict gap persists, and there are only finitely many rivals. -/
theorem extreme_stable {t u dir : ℝ} {i : J} (hi : Extreme f t u dir i) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, Active f t (u + dir * x) i := by
  have step : Continuous (fun x : ℝ => u + dir * x) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have all : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ j,
      (f i).line t (u + dir * x) ≤ (f j).line t (u + dir * x) := by
    apply eventually_all.mpr
    intro j
    by_cases hj : Active f t u j
    · apply (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).mono
      intro x hx
      rw [line_step, line_step, ← hi.1, ← hj]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (hi.2 j hj)
        (le_of_lt (show 0 < x from hx))) _
    · have gap : (f i).line t u < (f j).line t u :=
        hi.1.symm.trans_lt (lt_of_le_of_ne (value_le f t u j) hj)
      have hlt := ((line_continuous f t i).comp step).continuousAt.eventually_lt
        ((line_continuous f t j).comp step).continuousAt
        (x₀ := (0 : ℝ)) (by simpa only [Function.comp_apply, mul_zero, add_zero] using gap)
      exact (hlt.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  exact all.mono fun x hx => le_antisymm (value_le f t _ i)
    (Finset.le_inf' _ _ fun j _ => hx j)

end Envelope

section Support

variable [Fintype J] [Nonempty J] (e : Experiment Z H) (f : J → Plane)

def rates (pick : ℝ → J) : Rates where
  A t := (f (pick t)).A
  c t := (f (pick t)).c

/-- The same inequality must hold for every deviation from u. -/
def Supports (u : ℝ) (b : Rates) : Prop :=
  ∀ z v q k, payoff f (e.T z) v q k ≤
    value f (e.T z) u + b.slope (e.T z) * (v - u) - b.cost (e.T z) q k

theorem active_supports {pick : ℝ → J} {u : ℝ}
    (ha : ∀ z, Active f (e.T z) u (pick (e.T z))) :
    Supports e f u (rates f pick) := by
  intro z v q k
  let t := e.T z
  apply le_trans (b := (f (pick t)).eval t v q k)
    (Finset.inf'_le _ (Finset.mem_univ (pick t)))
  rw [ha z]
  dsimp [Plane.eval, Plane.line, Plane.slope, Rates.slope, Rates.cost, rates, t]
  exact le_of_eq (by ring)

theorem active_allowed {pick : ℝ → J} {u : ℝ} (hu : 0 < u)
    (ha : ∀ z, Active f (e.T z) u (pick (e.T z))) :
    e.Allowed (rates f pick) := by
  refine ⟨fun z => ⟨(f _).nonneg, (f _).le_c⟩, ?_⟩
  intro z y h
  rcases h.eq_or_lt with hty | hty
  · rw [hty]
  · exact intercept_order f (e.likelihood z) hty hu (ha z) (ha y)

variable [Fintype Z]

def bundle (u : ℝ) := ∑ z, e.w z * value f (e.T z) u

theorem bundle_max {U : ℝ} (hU : 0 ≤ U) :
    ∃ u ∈ Set.Icc 0 U, IsMaxOn (bundle e f) (Set.Icc 0 U) u := by
  have hc : Continuous (bundle e f) :=
    continuous_finset_sum Finset.univ fun z _ =>
      continuous_const.mul (value_continuous f (e.T z))
  exact isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hU⟩ hc.continuousOn

theorem common_step {pick : ℝ → J} {u dir : ℝ}
    (hp : ∀ t, Extreme f t u dir (pick t)) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ z, Active f (e.T z) (u + dir * x) (pick (e.T z)) :=
  eventually_all.mpr fun z => extreme_stable f (hp (e.T z))

theorem bundle_affine {pick : ℝ → J} {u dir : ℝ}
    (hp : ∀ t, Extreme f t u dir (pick t)) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, bundle e f (u + dir * x) =
      bundle e f u + dir * e.D (rates f pick) * x := by
  apply (common_step e f hp).mono
  intro x hx
  unfold bundle Experiment.D
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [hx z, line_step, (hp (e.T z)).1]
  dsimp [Rates.slope, rates, Plane.slope]
  ring

/-- Derivative with respect to the positive step x in u + dir * x.
For dir = -1 this is the negative of the usual left derivative in u. -/
theorem bundle_directional {pick : ℝ → J} {u dir : ℝ}
    (hp : ∀ t, Extreme f t u dir (pick t)) :
    HasDerivWithinAt (fun x => bundle e f (u + dir * x))
      (dir * e.D (rates f pick)) (Set.Ioi 0) 0 := by
  have hd := ((hasDerivWithinAt_id (0 : ℝ) (Set.Ioi 0)).const_mul
    (dir * e.D (rates f pick))).const_add (bundle e f u)
  rw [mul_one] at hd
  exact hd.congr_of_eventuallyEq (bundle_affine e f hp) (by simp)

/-- The sign follows already from one positive step in the affine
neighborhood. The same step certifies intercept order even when u = 0. -/
theorem directional_support {u U dir : ℝ}
    (hm : IsMaxOn (bundle e f) (Set.Icc 0 U) u)
    (feas : ∀ᶠ x : ℝ in 𝓝[>] 0, u + dir * x ∈ Set.Ioc 0 U) :
    ∃ b, e.Allowed b ∧ Supports e f u b ∧ dir * e.D b ≤ 0 := by
  choose pick hp using fun t => extreme_exists f t u dir
  obtain ⟨x, hx, hxU, act, aff⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi 0)).and
    (feas.and ((common_step e f hp).and (bundle_affine e f hp)))).exists
  refine ⟨rates f pick, active_allowed e f hxU.1 act,
    active_supports e f (fun z => (hp (e.T z)).1), ?_⟩
  have h : bundle e f (u + dir * x) ≤ bundle e f u := hm ⟨hxU.1.le, hxU.2⟩
  rw [aff] at h
  apply le_of_mul_le_mul_right _ (show 0 < x from hx)
  linarith only [h]

end Support

section Endpoints

variable [Fintype J] [Nonempty J] [Fintype Z] (e : Experiment Z H) (f : J → Plane)

/-- At zero, one plane minimizing the base works for every class,
including t = 0. Its constant rates give a nonnegative mean slope.
This avoids any need for an extra assumption V(P,0) = 0. -/
theorem zero_support (mass : e.MassBound) :
    ∃ b, e.Allowed b ∧ Supports e f 0 b ∧ 0 ≤ e.D b := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun j => (f j).base)
    Finset.univ_nonempty
  let pick : ℝ → J := fun _ => i
  have ha : ∀ z, Active f (e.T z) 0 (pick (e.T z)) := by
    intro z
    refine le_antisymm (value_le f _ _ _) (Finset.le_inf' _ _ ?_)
    intro j hj
    simpa only [pick, Plane.line, mul_zero, add_zero] using
      mul_le_mul_of_nonneg_left (hi j hj) (e.likelihood z)
  refine ⟨rates f pick, ⟨fun _ => ⟨(f i).nonneg, (f i).le_c⟩, fun _ _ _ => le_rfl⟩,
    active_supports e f ha, ?_⟩
  have hw : 0 ≤ ∑ z, e.w z := Finset.sum_nonneg fun z _ => e.weight z
  have h := (mul_le_mul_of_nonneg_right mass (f i).nonneg).trans
    (mul_le_mul_of_nonneg_left (f i).le_c hw)
  dsimp [Experiment.D, Rates.slope, rates, pick]
  simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
  exact sub_nonneg.mpr h

theorem left_support {u U : ℝ} (hu : u ∈ Set.Icc 0 U)
    (hm : IsMaxOn (bundle e f) (Set.Icc 0 U) u) (mass : e.MassBound) :
    ∃ b, e.Allowed b ∧ Supports e f u b ∧ 0 ≤ e.D b := by
  rcases hu.1.eq_or_lt with h | h
  · rw [← h]
    exact zero_support e f mass
  have feas : ∀ᶠ x : ℝ in 𝓝[>] 0, u + (-1) * x ∈ Set.Ioc 0 U := by
    apply ((eventually_mem_nhdsWithin (s := Set.Ioi 0)).and
      ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds)).mono
    intro x hx
    have hx0 : 0 < x := hx.1
    exact ⟨by linarith only [hx.2], by linarith only [hx0, hu.2]⟩
  obtain ⟨b, ha, hs, hd⟩ := directional_support e f hm feas
  exact ⟨b, ha, hs, by linarith only [hd]⟩

theorem right_support {u U : ℝ} (hu : u ∈ Set.Ico 0 U)
    (hm : IsMaxOn (bundle e f) (Set.Icc 0 U) u) :
    ∃ b, e.Allowed b ∧ Supports e f u b ∧ e.D b ≤ 0 := by
  have feas : ∀ᶠ x : ℝ in 𝓝[>] 0, u + 1 * x ∈ Set.Ioc 0 U := by
    apply ((eventually_mem_nhdsWithin (s := Set.Ioi 0)).and
      ((eventually_lt_nhds (sub_pos.mpr hu.2)).filter_mono nhdsWithin_le_nhds)).mono
    intro x hx
    have hx0 : 0 < x := hx.1
    exact ⟨by linarith only [hu.1, hx0], by linarith only [hx.2]⟩
  obtain ⟨b, ha, hs, hd⟩ := directional_support e f hm feas
  exact ⟨b, ha, hs, by simpa only [one_mul] using hd⟩

end Endpoints

section Interpolation

/-- One scalar, shared across both arrays, all classes and all prefixes. -/
def mix (θ : ℝ) (l r : Rates) : Rates where
  A t := θ * l.A t + (1 - θ) * r.A t
  c t := θ * l.c t + (1 - θ) * r.c t

variable (e : Experiment Z H) {θ : ℝ} {l r : Rates}

theorem mix_allowed (hw : θ ∈ Set.Icc 0 1) (hl : e.Allowed l) (hr : e.Allowed r) :
    e.Allowed (mix θ l r) := by
  have h := sub_nonneg.mpr hw.2
  constructor
  · intro z
    exact ⟨add_nonneg (mul_nonneg hw.1 (hl.1 z).1) (mul_nonneg h (hr.1 z).1),
      add_le_add (mul_le_mul_of_nonneg_left (hl.1 z).2 hw.1)
        (mul_le_mul_of_nonneg_left (hr.1 z).2 h)⟩
  · intro z y hzy
    exact add_le_add (mul_le_mul_of_nonneg_left (hl.2 z y hzy) hw.1)
      (mul_le_mul_of_nonneg_left (hr.2 z y hzy) h)

theorem mix_supports [Fintype J] [Nonempty J] (f : J → Plane) {u : ℝ}
    (hw : θ ∈ Set.Icc 0 1) (hl : Supports e f u l) (hr : Supports e f u r) :
    Supports e f u (mix θ l r) := by
  intro z v q k
  have h₁ := mul_le_mul_of_nonneg_left (hl z v q k) hw.1
  have h₂ := mul_le_mul_of_nonneg_left (hr z v q k) (sub_nonneg.mpr hw.2)
  dsimp only [Rates.slope, Rates.cost, mix] at *
  linarith only [h₁, h₂]

theorem mix_D [Fintype Z] : e.D (mix θ l r) = θ * e.D l + (1 - θ) * e.D r := by
  unfold Experiment.D
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only [Rates.slope, mix]
  ring

theorem balance {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, θ * x + (1 - θ) * y = 0 := by
  rcases (hy.trans hx).eq_or_lt with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith only [hx, hy, h]⟩
  have hp := sub_pos.mpr h
  refine ⟨-y / (x - y), ⟨div_nonneg (neg_nonneg.mpr hy) hp.le,
    (div_le_one hp).mpr (by linarith only [hx])⟩, ?_⟩
  linarith only [div_mul_cancel₀ (-y) hp.ne']

variable [Fintype J] [Nonempty J] [Fintype Z] (f : J → Plane)

/-- At every maximum below the cap we can set the *average* slope
to zero. Neither of the two one-sided derivatives has to vanish. -/
theorem balanced_support {u U : ℝ} (hu : u ∈ Set.Ico 0 U)
    (hm : IsMaxOn (bundle e f) (Set.Icc 0 U) u) (mass : e.MassBound) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∃ l r : Rates,
      e.Allowed (mix θ l r) ∧ Supports e f u (mix θ l r) ∧ e.D (mix θ l r) = 0 ∧
      0 ≤ e.D l ∧ e.D r ≤ 0 ∧ Supports e f u l ∧ Supports e f u r ∧
      e.Allowed l ∧ e.Allowed r := by
  obtain ⟨a, hal, hsl, hdl⟩ := left_support e f ⟨hu.1, hu.2.le⟩ hm mass
  obtain ⟨b, har, hsr, hdr⟩ := right_support e f hu hm
  obtain ⟨w, hw, hwD⟩ := balance hdl hdr
  exact ⟨w, hw, a, b, mix_allowed e hw hal har, mix_supports e f hw hsl hsr,
    (mix_D e).trans hwD, hdl, hdr, hsl, hsr, hal, har⟩

theorem supporting_rates {u U : ℝ} (hu : u ∈ Set.Icc 0 U)
    (hm : IsMaxOn (bundle e f) (Set.Icc 0 U) u) (mass : e.MassBound) :
    ∃ b, e.Allowed b ∧ Supports e f u b ∧ 0 ≤ e.D b ∧ (u = U ∨ e.D b = 0) := by
  rcases hu.2.eq_or_lt with he | he
  · obtain ⟨b, ha, hs, hd⟩ := left_support e f hu hm mass
    exact ⟨b, ha, hs, hd, Or.inl he⟩
  · obtain ⟨w, _, a, b, ha, hs, hd, _⟩ := balanced_support e f ⟨hu.1, he⟩ hm mass
    exact ⟨mix w a b, ha, hs, hd.ge, Or.inr hd⟩

end Interpolation

namespace Experiment

variable (e : Experiment Z H) [Fintype H]

def spent (d : H → ℝ) (z : Z) :=
  ∑ h, if e.onPath h z then d h else 0

def paid (d : H → ℝ) (z : Z) :=
  ∑ h, if e.onPath h z then e.r h z * d h else 0

theorem cost_per_record (b : Rates) (d : H → ℝ) (z : Z) :
    b.cost (e.T z) (e.spent d z) (e.paid d z) =
      ∑ h, (if e.onPath h z then b.c (e.T z) - e.r h z * b.A (e.T z) else 0) * d h := by
  unfold Rates.cost spent paid
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  cases e.onPath h z <;> simp
  ring

/-- Fubini for prefix costs. The same d h is charged across all its
descendants. In particular d cannot vary with the unseen suffix. -/
theorem sum_cost [Fintype Z] (b : Rates) (d : H → ℝ) :
    (∑ z, e.w z * b.cost (e.T z) (e.spent d z) (e.paid d z)) =
      ∑ h, e.loss b h * d h := by
  simp only [cost_per_record, Finset.mul_sum, loss, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

end Experiment

section Comparison

variable [Fintype J] [Nonempty J] [Fintype Z] [Fintype H]
  (e : Experiment Z H) (f : J → Plane)

def score (v : ℝ) (d : H → ℝ) :=
  ∑ z, e.w z * payoff f (e.T z) v (e.spent d z) (e.paid d z)

theorem score_zero (v : ℝ) : score e f v 0 = bundle e f v := by
  simp [score, payoff, Plane.eval, Experiment.spent, Experiment.paid, bundle, value]

/-- Equation (4) holds simultaneously for all read directions and
reservations, even without imposing any feasibility constraints. -/
theorem gain_bound {u : ℝ} {b : Rates} (hs : Supports e f u b)
    (v : ℝ) (d : H → ℝ) :
    score e f v d - bundle e f u ≤
      e.D b * (v - u) - ∑ h, e.loss b h * d h := by
  rw [sub_le_iff_le_add, ← e.sum_cost b d]
  unfold score bundle Experiment.D
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  have h := mul_le_mul_of_nonneg_left (hs z v (e.spent d z) (e.paid d z)) (e.weight z)
  linarith only [h]

theorem no_gain {u U : ℝ} (hu : u ∈ Set.Icc 0 U)
    (hm : IsMaxOn (bundle e f) (Set.Icc 0 U) u) (mass : e.MassBound) (test : e.Test)
    {v : ℝ} (hv : v ≤ U) {d : H → ℝ} (hd : ∀ h, 0 ≤ d h) :
    score e f v d ≤ bundle e f u := by
  obtain ⟨b, ha, hs, hn, hc⟩ := supporting_rates e f hu hm mass
  have loss : 0 ≤ ∑ h, e.loss b h * d h :=
    Finset.sum_nonneg fun h _ => mul_nonneg (test b ha hn h) (hd h)
  have change : e.D b * (v - u) ≤ 0 := by
    rcases hc with cap | flat
    · exact mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr (cap ▸ hv))
    · rw [flat, zero_mul]
  exact sub_nonpos.mp ((gain_bound e f hs v d).trans (sub_nonpos.mpr (change.trans loss)))

/-- Every bundled maximum dominates every allowed history policy.
The statement also holds for the algebraic extension off the feasible set. -/
theorem envelope_dominance {U : ℝ} (hU : 0 ≤ U) (mass : e.MassBound)
    (test : e.Test) :
    ∃ u ∈ Set.Icc 0 U, ∀ v ≤ U, ∀ d : H → ℝ, (∀ h, 0 ≤ d h) →
      score e f v d ≤ score e f u 0 := by
  obtain ⟨u, hu, hm⟩ := bundle_max e f hU
  refine ⟨u, hu, fun v hv d hd => ?_⟩
  rw [score_zero]
  exact no_gain e f hu hm mass test hv hd

end Comparison

section States

variable {I : Type*}

/-- Original common family of nonnegative forms a · P + B S. -/
structure Forms (I J : Type*) where
  a : J → I → ℝ
  B : J → ℝ
  a_nonneg : ∀ j i, 0 ≤ a j i
  B_nonneg : ∀ j, 0 ≤ B j

namespace Experiment

variable (e : Experiment Z H) [Fintype H]

/-- Equation (1), before collecting coefficients. -/
def P (p : I → ℝ) (v : ℝ) (d : H → ℝ) (z : Z) (i : I) :=
  e.T z * (p i - v) +
    (v + ∑ h, if e.onPath h z then (e.r h z - 1) * d h else 0)

def S (v : ℝ) (d : H → ℝ) (z : Z) := v - e.spent d z

def Feasible (U v : ℝ) (d : H → ℝ) : Prop :=
  v ∈ Set.Icc 0 U ∧ (∀ h, 0 ≤ d h) ∧ ∀ z, e.spent d z ≤ v

theorem feasible_zero {U v : ℝ} (hv : v ∈ Set.Icc 0 U) : e.Feasible U v 0 := by
  refine ⟨hv, fun _ => le_rfl, fun z => ?_⟩
  simpa [spent] using hv.1

theorem state_split (p : I → ℝ) (v : ℝ) (d : H → ℝ) (z : Z) (i : I) :
    e.P p v d z i = e.T z * (p i - v) + (e.S v d z + e.paid d z) := by
  have h : (∑ h, if e.onPath h z then (e.r h z - 1) * d h else 0) =
      e.paid d z - e.spent d z := by
    unfold paid spent
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    cases e.onPath h z <;> simp [sub_mul]
  unfold P S
  rw [h]
  ring

theorem physical {p : I → ℝ} {U v : ℝ} {d : H → ℝ} (cap : ∀ i, U ≤ p i)
    (suffix : ∀ h z, e.onPath h z → 0 ≤ e.r h z) (hd : e.Feasible U v d) (z : Z) :
    0 ≤ e.S v d z ∧ ∀ i, e.S v d z ≤ e.P p v d z i := by
  have hk : 0 ≤ e.paid d z := by
    apply Finset.sum_nonneg
    intro h _
    by_cases hh : e.onPath h z
    · rw [if_pos hh]
      exact mul_nonneg (suffix h z hh) (hd.2.1 h)
    · rw [if_neg hh]
  refine ⟨sub_nonneg.mpr (hd.2.2 z), fun i => ?_⟩
  rw [state_split]
  exact (le_add_of_nonneg_right hk).trans (le_add_of_nonneg_left
    (mul_nonneg (e.likelihood z) (sub_nonneg.mpr (hd.1.2.trans (cap i)))))

/-- Expected survival for a common continuation V and a history policy. -/
def survival [Fintype Z] (V : (I → ℝ) → ℝ → ℝ) (p : I → ℝ) (v : ℝ) (d : H → ℝ) :=
  ∑ z, e.w z * V (e.P p v d z) (e.S v d z)

end Experiment

namespace Forms

variable [Fintype I] (F : Forms I J)

def form (j : J) (P : I → ℝ) (S : ℝ) :=
  (∑ i, F.a j i * P i) + F.B j * S

def project (p : I → ℝ) (j : J) : Plane where
  base := ∑ i, F.a j i * p i
  A := ∑ i, F.a j i
  c := (∑ i, F.a j i) + F.B j
  nonneg := Finset.sum_nonneg fun i _ => F.a_nonneg j i
  le_c := le_add_of_nonneg_right (F.B_nonneg j)

/-- The sole hypothesis on the continuation. No constraint on V off
the physical domain, no differentiability or uniqueness hypothesis. -/
def Represents [Fintype J] [Nonempty J] (V : (I → ℝ) → ℝ → ℝ) : Prop :=
  ∀ P S, 0 ≤ S → (∀ i, S ≤ P i) →
    V P S = Finset.univ.inf' Finset.univ_nonempty (fun j => F.form j P S)

variable [Fintype H] (e : Experiment Z H)

/-- Projecting each original plane is an identity for arbitrary real
policy coordinates. No optimization or probability argument occurs here. -/
theorem project_eval (p : I → ℝ) (v : ℝ) (d : H → ℝ) (z : Z) (j : J) :
    F.form j (e.P p v d z) (e.S v d z) =
    (F.project p j).eval (e.T z) v (e.spent d z) (e.paid d z) := by
  have h : (∑ i, F.a j i * e.P p v d z i) =
      e.T z * (∑ i, F.a j i * p i) +
        (∑ i, F.a j i) * (e.S v d z + e.paid d z - e.T z * v) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Experiment.state_split]
    ring
  unfold form
  rw [h]
  dsimp only [project, Plane.eval, Plane.line, Plane.slope, Experiment.S]
  ring

variable [Fintype J] [Nonempty J] [Fintype Z]

theorem survival_eq_score {V : (I → ℝ) → ℝ → ℝ} (repr : F.Represents V)
    {p : I → ℝ} {U v : ℝ} {d : H → ℝ} (cap : ∀ i, U ≤ p i)
    (suffix : ∀ h z, e.onPath h z → 0 ≤ e.r h z) (hd : e.Feasible U v d) :
    e.survival V p v d = score e (F.project p) v d := by
  apply Finset.sum_congr rfl
  intro z _
  obtain ⟨hs, hp⟩ := e.physical cap suffix hd z
  rw [repr _ _ hs hp]
  simp only [project_eval, payoff]

/-- Theorem A, (2) implies (1), for a common finite envelope.
One feasible bundled policy dominates all feasible history policies. -/
theorem policy_dominance {V : (I → ℝ) → ℝ → ℝ} (repr : F.Represents V)
    {p : I → ℝ} {U : ℝ} (hU : 0 ≤ U) (cap : ∀ i, U ≤ p i)
    (suffix : ∀ h z, e.onPath h z → 0 ≤ e.r h z)
    (mass : e.MassBound) (test : e.Test) :
    ∃ u, e.Feasible U u 0 ∧ ∀ v d, e.Feasible U v d →
      e.survival V p v d ≤ e.survival V p u 0 := by
  obtain ⟨u, hu, bound⟩ := envelope_dominance e (F.project p) hU mass test
  have hz := e.feasible_zero hu
  refine ⟨u, hz, fun v d hd => ?_⟩
  rw [F.survival_eq_score e repr cap suffix hd, F.survival_eq_score e repr cap suffix hz]
  exact bound v hd.1.2 d hd.2.1

end Forms

end States

section Tangent

variable [Fintype J] [Nonempty J] [Fintype Z] [Fintype H]
  (e : Experiment Z H) (f : J → Plane) {u : ℝ} {b : Rates}

theorem bundle_tangent (hs : Supports e f u b) (v : ℝ) :
    bundle e f v - bundle e f u ≤ e.D b * (v - u) := by
  simpa only [score_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] using
    gain_bound e f hs v 0

/-- A check on the temptation to differentiate through an arbitrary tie.
If the derivative exists, every supporting collection must give it. -/
theorem deriv_eq_D (hs : Supports e f u b) (hd : DifferentiableAt ℝ (bundle e f) u) :
    deriv (bundle e f) u = e.D b := by
  have hm : IsLocalMax (fun v => bundle e f v - e.D b * v) u := by
    apply Filter.eventually_of_forall
    intro v
    change bundle e f v - e.D b * v ≤ bundle e f u - e.D b * u
    linarith only [bundle_tangent e f hs v]
  have h := hd.hasDerivAt.sub ((hasDerivAt_id' u).const_mul (e.D b))
  rw [mul_one] at h
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero h)

end Tangent

/-! ## A strict interior maximum where every pure selection fails to balance

Two equiprobable records have likelihoods 0 and 2. The three planes
give min(S, P_false / 4, P_true / 2) at incoming masses (1/2, 1/8).
The single prefix has suffix likelihood T itself, so the test holds.
-/
namespace Kink

def experiment : Experiment Bool Unit where
  w _ := 1 / 2
  T z := if z then 2 else 0
  onPath _ _ := true
  r _ z := if z then 2 else 0
  weight _ := by norm_num
  likelihood z := by cases z <;> norm_num

def family : Forms Bool (Option Bool) where
  a j i := if j = some i then (if i then 1 / 2 else 1 / 4) else 0
  B j := if j = none then 1 else 0
  a_nonneg j i := by
    cases i <;> cases j with
    | none => norm_num
    | some b => cases b <;> norm_num
  B_nonneg j := by cases j <;> norm_num

def incoming (i : Bool) : ℝ := if i then 1/8 else 1/2

def planes := family.project incoming

theorem interior :
    (1/12 : ℝ) ∈ Set.Ioo 0 (1/8) ∧ (∀ i, incoming i ∈ Set.Icc (1/8) 1) ∧
    (∀ h z, experiment.onPath h z → 0 ≤ experiment.r h z) := by
  refine ⟨by norm_num [Set.mem_Ioo], ?_, ?_⟩
  · intro i
    cases i <;> norm_num [incoming, Set.mem_Icc]
  · intro h z _
    cases z <;> norm_num [experiment]

theorem passes : experiment.MassBound ∧ experiment.Test := by
  constructor
  · norm_num [Experiment.MassBound, experiment, Fintype.sum_bool]
  · intro b _ hd _
    simpa only [Experiment.loss, Experiment.D, experiment, Rates.slope, if_true] using hd

/-- All and only the minimizers at the two records. -/
theorem ties (j : Option Bool) :
    (Active planes 0 (1/12) j ↔ j = some false) ∧
    (Active planes 2 (1/12) j ↔ j = none ∨ j = some true) := by
  have check (t y : ℝ) (i : Option Bool) (hi : (planes i).line t (1/12) = y)
      (hj : ∀ k, y ≤ (planes k).line t (1/12)) : value planes t (1/12) = y :=
    le_antisymm ((value_le planes _ _ i).trans_eq hi) (Finset.le_inf' _ _ (fun k _ => hj k))
  have h₀ : value planes 0 (1/12) = 1/48 := by
    apply check _ _ (some false)
    · norm_num [planes, incoming, family, Forms.project, Fintype.sum_bool, Plane.line, Plane.slope]
    · rintro (_ | (_ | _)) <;>
        norm_num [planes, incoming, family, Forms.project, Fintype.sum_bool, Plane.line, Plane.slope]
  have h₂ : value planes 2 (1/12) = 1/12 := by
    apply check _ _ none
    · norm_num [planes, incoming, family, Forms.project, Fintype.sum_bool, Plane.line, Plane.slope]
    · rintro (_ | (_ | _)) <;>
        norm_num [planes, incoming, family, Forms.project, Fintype.sum_bool, Plane.line, Plane.slope]
  unfold Active
  rw [h₀, h₂]
  rcases j with (_ | (_ | _)) <;>
    norm_num [planes, incoming, family, Forms.project, Fintype.sum_bool, Plane.line, Plane.slope]

def pick (j : Option Bool) (t : ℝ) := if t = 0 then some false else j

theorem supports (j : Option Bool) (hj : j = none ∨ j = some true) :
    Supports experiment planes (1/12) (rates planes (pick j)) := by
  apply active_supports
  intro z
  cases z
  · simpa [experiment, pick] using (ties (some false)).1.mpr rfl
  · simpa [experiment, pick] using (ties j).2.mpr hj

theorem pure_slopes (p : ℝ → Option Bool) :
    experiment.D (rates planes p) =
      1/2 * ((planes (p 2)).c - 2 * (planes (p 2)).A) + 1/2 * (planes (p 0)).c := by
  norm_num [Experiment.D, experiment, Fintype.sum_bool, Rates.slope, rates]

theorem active_slopes (p : ℝ → Option Bool)
    (ha : ∀ z, Active planes (experiment.T z) (1/12) (p (experiment.T z))) :
    experiment.D (rates planes p) = 5/8 ∨ experiment.D (rates planes p) = -1/8 := by
  have h₀ : p 0 = some false := (ties _).1.mp (ha false)
  have h₂ : p 2 = none ∨ p 2 = some true := (ties _).2.mp (ha true)
  rw [pure_slopes, h₀]
  rcases h₂ with h | h <;> rw [h] <;>
    norm_num [planes, incoming, family, Forms.project, Fintype.sum_bool]

theorem no_pure_balance (p : ℝ → Option Bool)
    (ha : ∀ z, Active planes (experiment.T z) (1/12) (p (experiment.T z))) :
    experiment.D (rates planes p) ≠ 0 := by
  rcases active_slopes p ha with h | h <;> rw [h] <;> norm_num

theorem strict_kink :
    (∀ v : ℝ, v ≠ 1/12 → bundle experiment planes v < bundle experiment planes (1/12)) ∧
    ¬ DifferentiableAt ℝ (bundle experiment planes) (1/12) ∧
    (∀ θ, experiment.D (mix θ (rates planes (pick none)) (rates planes (pick (some true)))) = 0
      ↔ θ = 1/6) := by
  have hl := supports none (Or.inl rfl)
  have hr := supports (some true) (Or.inr rfl)
  have dl : experiment.D (rates planes (pick none)) = 5/8 := by
    rw [pure_slopes]
    norm_num [pick, planes, incoming, family, Forms.project, Fintype.sum_bool]
  have dr : experiment.D (rates planes (pick (some true))) = -1/8 := by
    rw [pure_slopes]
    norm_num [pick, planes, incoming, family, Forms.project, Fintype.sum_bool]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rcases lt_or_gt_of_ne hv with h | h
    · have h₁ := bundle_tangent experiment planes hl v
      rw [dl] at h₁
      linarith only [h, h₁]
    · have h₂ := bundle_tangent experiment planes hr v
      rw [dr] at h₂
      linarith only [h, h₂]
  · intro hd
    have he := (deriv_eq_D experiment planes hl hd).symm.trans (deriv_eq_D experiment planes hr hd)
    linarith only [dl, dr, he]
  · intro θ
    rw [mix_D, dl, dr]
    constructor <;> intro h <;> linarith only [h]

end Kink

#print axioms intercept_order
#print axioms extreme_stable
#print axioms bundle_directional
#print axioms directional_support
#print axioms zero_support
#print axioms left_support
#print axioms right_support
#print axioms balanced_support
#print axioms supporting_rates
#print axioms Experiment.sum_cost
#print axioms gain_bound
#print axioms envelope_dominance
#print axioms Experiment.physical
#print axioms Forms.project_eval
#print axioms Forms.policy_dominance

#print axioms Kink.interior
#print axioms Kink.passes
#print axioms Kink.no_pure_balance
#print axioms Kink.strict_kink

end LeanPlanes
