import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First exit of a noisy sign walk

`t` is the signed mean of one fresh reply. The walk starts at zero and
is killed *after* its first visit to either boundary. Thus the slice at
time n includes first hits at n and has total mass P(T ≥ n).
-/

noncomputable section
open Filter Topology
namespace RealStop

def up (t : ℝ) : ℝ := (1 + t) / 2
def down (t : ℝ) : ℝ := (1 - t) / 2

/-- Both reply probabilities are positive. -/
def Valid (t : ℝ) : Prop := -1 < t ∧ t < 1

variable {t : ℝ} {k n : ℕ} {x : ℤ}

theorem Valid.up_pos (h : Valid t) : 0 < up t := by
  unfold up
  linarith [h.1]

theorem Valid.down_pos (h : Valid t) : 0 < down t := by
  unfold down
  linarith [h.2]

theorem valid_of_pos (ht : 0 < t) (ht' : t < 1) : Valid t := by
  exact ⟨by linarith, ht'⟩

/-- The boundary guard is checked before buying the next reply. -/
def step (t : ℝ) (k : ℕ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  if x = k ∨ x = -(k : ℤ) then 0
  else up t * f (x + 1) + down t * f (x - 1)

/-- Unnormalized expectation of f at time n with no hit strictly before n. -/
def walk (t : ℝ) (k : ℕ) : ℕ → ℤ → (ℤ → ℝ) → ℝ
  | 0, x, f => f x
  | n+1, x, f => walk t k n x (step t k f)

/-- Equivalent recursion by the first reply. -/
theorem walk_first (t : ℝ) (k n : ℕ) (x : ℤ) (f : ℤ → ℝ) :
    walk t k (n+1) x f =
      if x = k ∨ x = -(k : ℤ) then 0
      else up t * walk t k n (x+1) f + down t * walk t k n (x-1) f := by
  induction n generalizing f with
  | zero => rfl
  | succ _ ih => exact ih (step t k f)

theorem walk_lin (t : ℝ) (k n : ℕ) (x : ℤ) (a b : ℝ) (f g : ℤ → ℝ) :
    walk t k n x (fun y => a * f y + b * g y) =
      a * walk t k n x f + b * walk t k n x g := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [walk_first, walk_first t k n x f, walk_first t k n x g]
    split
    · simp
    · rw [ih, ih]
      ring

theorem walk_sub (t : ℝ) (k n : ℕ) (x : ℤ) (f g : ℤ → ℝ) :
    walk t k n x (fun y => f y - g y) = walk t k n x f - walk t k n x g := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using walk_lin t k n x 1 (-1) f g

theorem walk_scale (t : ℝ) (k n : ℕ) (x : ℤ) (a : ℝ) (f : ℤ → ℝ) :
    walk t k n x (fun y => a * f y) = a * walk t k n x f := by
  simpa only [zero_mul, add_zero] using walk_lin t k n x a 0 f f

def InBand (k : ℕ) (x : ℤ) : Prop := -(k : ℤ) ≤ x ∧ x ≤ k

theorem origin (k : ℕ) : InBand k 0 := by unfold InBand; omega

/-- Inequalities need only hold on the reachable closed interval. -/
theorem walk_mono (h : Valid t) (hx : InBand k x) (n : ℕ) {f g : ℤ → ℝ}
    (hle : ∀ y, InBand k y → f y ≤ g y) :
    walk t k n x f ≤ walk t k n x g := by
  induction n generalizing x with
  | zero => exact hle x hx
  | succ n ih =>
    rw [walk_first, walk_first t k n x g]
    split
    · exact le_rfl
    · unfold InBand at hx
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih (by unfold InBand; omega)) h.up_pos.le)
        (mul_le_mul_of_nonneg_left (ih (by unfold InBand; omega)) h.down_pos.le)

theorem walk_nonneg (h : Valid t) (hx : InBand k x) (n : ℕ) {f : ℤ → ℝ}
    (hf : ∀ y, InBand k y → 0 ≤ f y) :
    0 ≤ walk t k n x f := by
  have hz : walk t k n x (fun _ => 0) = 0 := by
    simpa only [zero_mul] using walk_scale t k n x 0 f
  exact hz ▸ walk_mono h hx n (f := fun _ => 0) hf

/-- Terminal weight for the positive sign, including the independent fair
coin at k = 0. The negative sign has weight `gate k (-x)`. -/
def gate (k : ℕ) (x : ℤ) : ℝ :=
  if x = k then (if k = 0 then 1 / 2 else 1) else 0

def upper (t : ℝ) (k n : ℕ) := walk t k n 0 (gate k)
def lower (t : ℝ) (k n : ℕ) := walk t k n 0 (fun x => gate k (-x))
def stopped (t : ℝ) (k n : ℕ) := upper t k n + lower t k n
def tail (t : ℝ) (k n : ℕ) := walk t k n 0 (fun _ => 1)
def position (t : ℝ) (k n : ℕ) := walk t k n 0 (fun x => (x : ℝ))

theorem gate_nonneg (k : ℕ) (x : ℤ) : 0 ≤ gate k x := by
  unfold gate
  split_ifs <;> norm_num

theorem upper_nonneg (h : Valid t) (k n : ℕ) : 0 ≤ upper t k n :=
  walk_nonneg h (origin k) n (fun y _ => gate_nonneg k y)

theorem lower_nonneg (h : Valid t) (k n : ℕ) : 0 ≤ lower t k n :=
  walk_nonneg h (origin k) n (fun y _ => gate_nonneg k (-y))

theorem stopped_nonneg (h : Valid t) (k n : ℕ) : 0 ≤ stopped t k n :=
  add_nonneg (upper_nonneg h k n) (lower_nonneg h k n)

theorem tail_nonneg (h : Valid t) (k n : ℕ) : 0 ≤ tail t k n :=
  walk_nonneg h (origin k) n (fun _ _ => zero_le_one)

/-! ## Conservation at a finite cutoff -/

/-- A space-time harmonic payoff loses exactly its first-hit component at
the next step. The two weights add to one even for coincident boundaries. -/
theorem boundary_loss (t : ℝ) (k : ℕ) (f g : ℤ → ℝ)
    (harm : ∀ x, f x = up t * g (x+1) + down t * g (x-1)) :
    (fun x => f x - step t k g x) =
      fun x => f k * gate k x + f (-(k : ℤ)) * gate k (-x) := by
  funext x
  by_cases hk : k = 0
  · subst k
    by_cases hx : x = 0
    · subst x
      simp [step, gate]
      ring
    · simp [step, gate, hx, harm x]
  · have hne : -(k : ℤ) ≠ (k : ℤ) := by omega
    by_cases hu : x = k
    · simp [step, gate, hk, hne, hu]
    · by_cases hd : x = -(k : ℤ)
      · simp [step, gate, hk, hne, hd]
      · have hl : -x ≠ (k : ℤ) := by omega
        simp [step, gate, hu, hd, hl, harm x]

/-- Exact finite accounting, with the still unresolved slice left in place. -/
theorem balance (t : ℝ) (k N : ℕ) (F : ℕ → ℤ → ℝ)
    (harm : ∀ n x, F n x = up t * F (n+1) (x+1) + down t * F (n+1) (x-1)) :
    (∑ n ∈ Finset.range N,
      (F n k * upper t k n + F n (-(k : ℤ)) * lower t k n)) =
    F 0 0 - walk t k N 0 (F N) := by
  induction N with
  | zero => simp [walk]
  | succ N ih =>
    have loss := congrArg (walk t k N 0) (boundary_loss t k (F N) (F (N+1)) (harm N))
    rw [walk_sub, walk_lin] at loss
    rw [Finset.sum_range_succ, ih]
    unfold upper lower
    rw [← loss, walk]
    ring

theorem mass_cut (t : ℝ) (k N : ℕ) :
    (∑ n ∈ Finset.range N, stopped t k n) = 1 - tail t k N := by
  simpa only [one_mul, stopped, tail] using
    balance t k N (fun _ _ => 1) (by intros; unfold up down; ring)

/-- Finite drift identity, including the time-weighted tail term. -/
theorem drift_cut (t : ℝ) (k N : ℕ) :
    (∑ n ∈ Finset.range N,
      ((k : ℝ) * (upper t k n - lower t k n) - t * (n * stopped t k n))) =
    t * N * tail t k N - position t k N := by
  have h := balance t k N (fun n x => (x : ℝ) - t * n) (by
    intros
    unfold up down
    push_cast
    ring)
  have hc : walk t k N 0 (fun _ => t * N) = t * N * tail t k N := by
    simpa only [mul_one, tail] using walk_scale t k N 0 (t * N) (fun _ => 1)
  rw [walk_sub, hc] at h
  push_cast at h
  calc
    _ = ∑ n ∈ Finset.range N,
        (((k : ℝ) - t * n) * upper t k n +
          (-(k : ℝ) - t * n) * lower t k n) := by
      apply Finset.sum_congr rfl
      intro n _
      unfold stopped
      ring
    _ = _ := by rw [h]; unfold position; ring

/-! ## A geometric bound from positive drift -/

theorem InBand.real (hx : InBand k x) :
    -(k : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ k := by
  constructor
  · exact_mod_cast hx.1
  · exact_mod_cast hx.2

/-- A bounded positive test function. At an interior point one step
reduces its conditional expectation by t. -/
def potential (k : ℕ) (x : ℤ) : ℝ := k + 1 - (x : ℝ)
def rate (t : ℝ) (k : ℕ) : ℝ := 1 - t / (2 * k + 1)

theorem rate_bounds (ht : 0 < t) (ht' : t < 1) (k : ℕ) :
    0 ≤ rate t k ∧ rate t k < 1 := by
  have hd : 0 < 2 * (k : ℝ) + 1 := by positivity
  unfold rate
  constructor
  · apply sub_nonneg.mpr
    rw [div_le_iff hd]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · exact sub_lt_self _ (div_pos ht hd)

theorem potential_bounds (hx : InBand k x) :
    1 ≤ potential k x ∧ potential k x ≤ 2 * k + 1 := by
  unfold potential
  constructor <;> linarith [hx.real.1, hx.real.2]

theorem potential_step (ht : 0 < t) (ht' : t < 1) (hx : InBand k x) :
    step t k (potential k) x ≤ rate t k * potential k x := by
  obtain ⟨hlo, hhi⟩ := potential_bounds hx
  unfold step
  split
  · exact mul_nonneg (rate_bounds ht ht' k).1 (zero_le_one.trans hlo)
  · have hd : 0 < 2 * (k : ℝ) + 1 := by positivity
    have hpay : t / (2 * k + 1) * potential k x ≤ t := by
      calc
        _ ≤ t / (2 * k + 1) * (2 * k + 1) :=
          mul_le_mul_of_nonneg_left hhi (div_pos ht hd).le
        _ = t := div_mul_cancel₀ _ hd.ne'
    calc
      _ = potential k x - t := by unfold potential up down; push_cast; ring
      _ ≤ _ := by unfold rate; linarith

/-- Reusable estimate for a killed walk with a positive test function. -/
theorem walk_geometric (h : Valid t) (hx : InBand k x) (n : ℕ)
    (V : ℤ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ y, InBand k y → step t k V y ≤ r * V y) :
    walk t k n x V ≤ r ^ n * V x := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk]
    calc
      _ ≤ walk t k n x (fun y => r * V y) := walk_mono h hx n hstep
      _ = r * walk t k n x V := walk_scale t k n x r V
      _ ≤ r * (r ^ n * V x) := mul_le_mul_of_nonneg_left ih hr
      _ = _ := by rw [pow_succ']; ring

theorem tail_bound (ht : 0 < t) (ht' : t < 1) (k n : ℕ) :
    tail t k n ≤ rate t k ^ n * (k + 1) := by
  have h := valid_of_pos ht ht'
  calc
    _ ≤ walk t k n 0 (potential k) :=
      walk_mono h (origin k) n (fun _ hy => (potential_bounds hy).1)
    _ ≤ rate t k ^ n * potential k 0 :=
      walk_geometric h (origin k) n _ (rate_bounds ht ht' k).1
        (fun _ hy => potential_step ht ht' hy)
    _ = _ := by simp [potential]

theorem tail_zero (ht : 0 < t) (ht' : t < 1) (k : ℕ) :
    Tendsto (tail t k) atTop (𝓝 0) := by
  obtain ⟨hr, hr'⟩ := rate_bounds ht ht' k
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const ((k : ℝ) + 1)
  rw [zero_mul] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (tail_nonneg (valid_of_pos ht ht') k) (tail_bound ht ht' k)

theorem weighted_tail_zero (ht : 0 < t) (ht' : t < 1) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * tail t k n) atTop (𝓝 0) := by
  obtain ⟨hr, hr'⟩ := rate_bounds ht ht' k
  have hu := (tendsto_self_mul_const_pow_of_lt_one hr hr').mul_const ((k : ℝ) + 1)
  rw [zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro n
    exact mul_nonneg (Nat.cast_nonneg n) (tail_nonneg (valid_of_pos ht ht') k n)
  · intro n
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (tail_bound ht ht' k n) (Nat.cast_nonneg (α := ℝ) n)

theorem position_bounds (h : Valid t) (k n : ℕ) :
    -(k : ℝ) * tail t k n ≤ position t k n ∧ position t k n ≤ k * tail t k n := by
  have hc (a : ℝ) : walk t k n 0 (fun _ => a) = a * tail t k n := by
    simpa only [mul_one, tail] using walk_scale t k n 0 a (fun _ => 1)
  rw [← hc, ← hc]
  exact ⟨walk_mono h (origin k) n (fun _ hy => hy.real.1),
    walk_mono h (origin k) n (fun _ hy => hy.real.2)⟩

theorem position_zero (ht : 0 < t) (ht' : t < 1) (k : ℕ) :
    Tendsto (position t k) atTop (𝓝 0) := by
  have lo := (tail_zero ht ht' k).const_mul (-(k : ℝ))
  have hi := (tail_zero ht ht' k).const_mul (k : ℝ)
  rw [mul_zero] at lo hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    (fun n => (position_bounds (valid_of_pos ht ht') k n).1)
    (fun n => (position_bounds (valid_of_pos ht ht') k n).2)

/-- All probability belongs to finite first hits. -/
theorem stopped_hasSum (ht : 0 < t) (ht' : t < 1) (k : ℕ) :
    HasSum (stopped t k) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (stopped_nonneg (valid_of_pos ht ht') k)]
  simp_rw [mass_cut]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tail_zero ht ht' k)

/-! ## Reflection on each time slice -/

/-- Reflection with a change of weights. The specializations r = 1 and
r = down / up compare opposite inputs and opposite exits respectively. -/
theorem reflect_walk (t u r : ℝ) (hr : r ≠ 0)
    (hp : up t * r = down u) (hq : down t = up u * r)
    (k n : ℕ) (x : ℤ) (f g : ℤ → ℝ)
    (hfg : ∀ y, f y = r ^ y * g (-y)) :
    walk t k n x f = r ^ x * walk u k n (-x) g := by
  induction n generalizing x with
  | zero => exact hfg x
  | succ n ih =>
    rw [walk_first, walk_first u]
    have he : (-x = (k : ℤ) ∨ -x = -(k : ℤ)) ↔
        (x = (k : ℤ) ∨ x = -(k : ℤ)) := by omega
    simp only [he]
    split
    · simp
    · rw [ih, ih, show -(x+1) = -x-1 by omega, show -(x-1) = -x+1 by omega,
          zpow_add₀ hr, zpow_sub₀ hr, zpow_one, ← hp, hq]
      field_simp
      ring

/-- Even conditional on the stopping time, the error odds are fixed.
There is no division by a possibly zero slice mass. -/
theorem slice_odds (h : Valid t) (k n : ℕ) :
    lower t k n = (down t / up t) ^ k * upper t k n := by
  let r := down t / up t
  have hr : 0 < r := div_pos h.down_pos h.up_pos
  have hp : up t * r = down t := mul_div_cancel₀ _ h.up_pos.ne'
  have hrw := reflect_walk t t r hr.ne' hp hp.symm k n 0
    (fun y => r ^ k * gate k y) (fun y => gate k (-y)) (by
      intro y
      simp only [neg_neg]
      by_cases hy : y = k
      · rw [hy, zpow_natCast]
      · simp [gate, hy])
  rw [walk_scale, neg_zero, zpow_zero, one_mul] at hrw
  exact hrw.symm

theorem flip_walk (t : ℝ) (k n : ℕ) (f : ℤ → ℝ) :
    walk (-t) k n 0 f = walk t k n 0 (fun y => f (-y)) := by
  simpa only [one_zpow, one_mul, neg_zero] using
    reflect_walk (-t) t 1 one_ne_zero (by unfold up down; ring)
      (by unfold up down; ring) k n 0 f (fun y => f (-y)) (by simp)

theorem flip_upper (t : ℝ) (k n : ℕ) : upper (-t) k n = lower t k n :=
  flip_walk t k n (gate k)

theorem flip_lower (t : ℝ) (k n : ℕ) : lower (-t) k n = upper t k n := by
  simpa only [neg_neg, upper, lower] using flip_walk t k n (fun y => gate k (-y))

theorem flip_stopped (t : ℝ) (k : ℕ) : stopped (-t) k = stopped t k := by
  funext n
  rw [stopped, stopped, flip_upper, flip_lower, add_comm]

theorem flip_tail (t : ℝ) (k : ℕ) : tail (-t) k = tail t k := by
  funext n
  exact flip_walk t k n (fun _ => 1)

/-! ## Identification with the reliability in §1 -/

/-- The real inverse hyperbolic tangent on (-1,1), in logarithmic form. -/
def delta (t : ℝ) : ℝ := Real.log ((1+t)/(1-t)) / 2

def reliability (t : ℝ) (k : ℕ) : ℝ := Real.tanh (k * delta t)

theorem tanh_odds (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-x - x)) / (1 + Real.exp (-x - x)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    div_div_div_cancel_right _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_sub]
  have hx := (Real.exp_pos x).ne'
  conv_rhs =>
    rw [← div_self hx, ← sub_div, ← add_div, div_div_div_cancel_right _ hx]

theorem reliability_odds (h : Valid t) (k : ℕ) :
    reliability t k =
      (1 - (down t / up t) ^ k) / (1 + (down t / up t) ^ k) := by
  have hratio : 0 < (1+t)/(1-t) := div_pos (by linarith [h.1]) (by linarith [h.2])
  have he : Real.exp (-(k * delta t) - k * delta t) = (down t / up t) ^ k := by
    rw [show -(k * delta t) - k * delta t =
        (k : ℝ) * (-Real.log ((1+t)/(1-t))) by unfold delta; ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log hratio, inv_div]
    unfold down up
    rw [div_div_div_cancel_right _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [reliability, tanh_odds, he]

theorem reliability_zero (t : ℝ) : reliability t 0 = 0 := by
  simp [reliability]

/-- In particular, the log formula used for delta inverts tanh. -/
theorem tanh_delta (h : Valid t) : Real.tanh (delta t) = t := by
  have he := reliability_odds h 1
  simp only [reliability, Nat.cast_one, one_mul, pow_one] at he
  rw [he]
  have hu := h.up_pos.ne'
  conv_lhs =>
    rw [← div_self hu, ← sub_div, ← add_div, div_div_div_cancel_right _ hu]
  rw [show up t + down t = 1 by unfold up down; ring, div_one]
  unfold up down
  ring

/-- The signed first-hit mass factors for every n, even at impossible times. -/
theorem slice_mean (h : Valid t) (k n : ℕ) :
    upper t k n - lower t k n = reliability t k * stopped t k n := by
  rw [stopped, reliability_odds h, slice_odds h]
  let o := (down t / up t) ^ k
  have ho : 0 ≤ o := pow_nonneg (div_pos h.down_pos h.up_pos).le k
  have hd : 1 + o ≠ 0 := by linarith
  change upper t k n - o * upper t k n =
    (1 - o) / (1 + o) * (upper t k n + o * upper t k n)
  rw [show upper t k n + o * upper t k n = (1 + o) * upper t k n by ring,
    ← mul_assoc, div_mul_cancel₀ _ hd]
  ring

/-! ## Expected number of replies -/

/-- Exact cost of completed paths, before passing to the limit. -/
theorem cost_cut (h : Valid t) (k N : ℕ) :
    t * (∑ n ∈ Finset.range N, (n : ℝ) * stopped t k n) =
      k * reliability t k * (1 - tail t k N) -
        t * N * tail t k N + position t k N := by
  have hd := drift_cut t k N
  simp_rw [slice_mean h, ← mul_assoc (k : ℝ)] at hd
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mass_cut] at hd
  linarith

/-- Convergence of the actual first moment, with no integrability hypothesis. -/
theorem cost_hasSum (ht : 0 < t) (ht' : t < 1) (k : ℕ) :
    HasSum (fun n : ℕ => (n : ℝ) * stopped t k n) (k * reliability t k / t) := by
  have h := valid_of_pos ht ht'
  have hw : Tendsto (fun n : ℕ => t * n * tail t k n) atTop (𝓝 0) := by
    simpa only [← mul_assoc, mul_zero] using (weighted_tail_zero ht ht' k).const_mul t
  have hm := (tendsto_const_nhds (x := (1 : ℝ))).sub (tail_zero ht ht' k)
  have hc := (((hm.const_mul (k * reliability t k)).sub hw).add
    (position_zero ht ht' k)).div_const t
  simp only [sub_zero, mul_one, add_zero] at hc
  refine (hasSum_iff_tendsto_nat_of_nonneg
    (fun n => mul_nonneg (Nat.cast_nonneg n) (stopped_nonneg h k n)) _).mpr ?_
  refine hc.congr' (eventually_of_forall (fun N => ?_))
  exact (div_eq_iff ht.ne').mpr ((cost_cut h k N).symm.trans (mul_comm t _))

/-! ## The contract for a fixed table sign -/

variable {a : ℝ}

theorem Valid.input (h : Valid t) (ha : a = 1 ∨ a = -1) : Valid (a * t) := by
  rcases ha with rfl | rfl
  · rwa [one_mul]
  · rw [neg_one_mul]
    constructor <;> linarith [h.1, h.2]

/-- The sign of the unknown label changes the bias of the raw replies.
Reflection leaves the full stopping-time law unchanged. -/
theorem input_stopped (ha : a = 1 ∨ a = -1) (t : ℝ) (k : ℕ) :
    stopped (a * t) k = stopped t k := by
  rcases ha with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, flip_stopped]

theorem input_tail (ha : a = 1 ∨ a = -1) (t : ℝ) (k : ℕ) :
    tail (a * t) k = tail t k := by
  rcases ha with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, flip_tail]

/-- Joint law of the exact request count and the returned sign.
The two right factors are identical for both possible table signs. -/
theorem input_slice (h : Valid t) (ha : a = 1 ∨ a = -1) (k n : ℕ) :
    upper (a * t) k n = (1 + a * reliability t k) / 2 * stopped t k n ∧
    lower (a * t) k n = (1 - a * reliability t k) / 2 * stopped t k n := by
  have hs := slice_mean h k n
  unfold stopped at hs ⊢
  rcases ha with rfl | rfl
  · rw [one_mul]
    constructor <;> linarith
  · rw [neg_one_mul, flip_upper, flip_lower]
    constructor <;> linarith

/-- Section 1. All series refer to the raw chain of mean a*t. A sign is
returned immediately by a fair coin when k = 0. -/
theorem threshold (ht : 0 < t) (ht' : t < 1) (ha : a = 1 ∨ a = -1) (k : ℕ) :
    HasSum (stopped (a * t) k) 1 ∧
    HasSum (upper (a * t) k) ((1 + a * reliability t k) / 2) ∧
    HasSum (lower (a * t) k) ((1 - a * reliability t k) / 2) ∧
    HasSum (fun n => upper (a * t) k n - lower (a * t) k n) (a * reliability t k) ∧
    HasSum (fun n : ℕ => (n : ℝ) * stopped (a * t) k n) (k * reliability t k / t) := by
  have hs := stopped_hasSum ht ht' k
  have hj := input_slice (valid_of_pos ht ht') ha k
  have hu := hs.mul_left ((1 + a * reliability t k) / 2)
  have hl := hs.mul_left ((1 - a * reliability t k) / 2)
  rw [mul_one] at hu hl
  have h₁ : HasSum (upper (a * t) k) _ := hu.congr_fun (fun n => (hj n).1)
  have h₂ : HasSum (lower (a * t) k) _ := hl.congr_fun (fun n => (hj n).2)
  rw [input_stopped ha]
  refine ⟨hs, h₁, h₂, ?_, cost_hasSum ht ht' k⟩
  have hd := h₁.sub h₂
  rwa [show (1 + a * reliability t k) / 2 - (1 - a * reliability t k) / 2 =
    a * reliability t k by ring] at hd

/-- Equivalent hitting probabilities expressed using the raw one-step
probabilities. The orientation has not been changed to the true sign. -/
theorem hit_powers (ht : 0 < t) (ht' : t < 1) (ha : a = 1 ∨ a = -1) (k : ℕ) :
    HasSum (upper (a * t) k)
      (up (a * t) ^ k / (up (a * t) ^ k + down (a * t) ^ k)) ∧
    HasSum (lower (a * t) k)
      (down (a * t) ^ k / (up (a * t) ^ k + down (a * t) ^ k)) := by
  have h := (valid_of_pos ht ht').input ha
  have hu := pow_pos h.up_pos k
  have hd := pow_pos h.down_pos k
  have he (n : ℕ) : up (a * t) ^ k * lower (a * t) k n =
      down (a * t) ^ k * upper (a * t) k n := by
    rw [slice_odds h, div_pow, ← mul_assoc, mul_div_cancel₀ _ hu.ne']
  have hm := (threshold ht ht' ha k).1
  have scaled (v : ℝ) := (hm.mul_left v).div_const (up (a * t) ^ k + down (a * t) ^ k)
  simp only [mul_one] at scaled
  constructor
  · apply (scaled (up (a * t) ^ k)).congr_fun
    intro n
    apply (eq_div_iff (add_pos hu hd).ne').mpr
    unfold stopped
    linarith [he n]
  · apply (scaled (down (a * t) ^ k)).congr_fun
    intro n
    apply (eq_div_iff (add_pos hu hd).ne').mpr
    unfold stopped
    linarith [he n]

/-! ## Audit of the path semantics

The independent description below never invokes the transition operator.
It checks *every* proper prefix sum of a given word, then applies f to the
ordinary sum of all its letters. The bridge theorem works for any payoff.
-/

section Words
open scoped Classical

/-- The first letter is drawn before the remaining n replies. -/
def prepend (b : Bool) (w : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cons (α := fun _ => Bool) b w

theorem sum_words (F : (Fin (n+1) → Bool) → ℝ) :
    (∑ w, F w) = (∑ w : Fin n → Bool, F (prepend true w)) +
      ∑ w : Fin n → Bool, F (prepend false w) := by
  rw [← (Equiv.piFinSucc n Bool).symm.sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [Equiv.piFinSucc, Equiv.piFinSuccAbove, Fin.insertNth_zero', prepend]

def jump (b : Bool) : ℤ := if b then 1 else -1

def wordMass (t : ℝ) (w : Fin n → Bool) : ℝ :=
  ∏ i, if w i then up t else down t

theorem wordMass_prepend (t : ℝ) (b : Bool) (w : Fin n → Bool) :
    wordMass t (prepend b w) = (if b then up t else down t) * wordMass t w := by
  simp only [wordMass, Fin.prod_univ_succ, prepend, Fin.cons_zero, Fin.cons_succ]

theorem wordMass_total (t : ℝ) (n : ℕ) : ∑ w : Fin n → Bool, wordMass t w = 1 := by
  induction n with
  | zero => simp [wordMass]
  | succ n ih =>
    rw [sum_words]
    simp only [wordMass_prepend, if_true, Bool.false_eq_true, if_false, ← Finset.mul_sum, ih]
    unfold up down
    ring

/-- Sum of the letters strictly before index i. -/
def before (w : Fin n → Bool) (i : Fin n) : ℤ :=
  ∑ j : Fin n, if j < i then jump (w j) else 0

def clear (k : ℕ) (x : ℤ) (w : Fin n → Bool) : Prop :=
  ∀ i : Fin n, ¬ (x + before w i = k ∨ x + before w i = -(k : ℤ))

theorem clear_prepend (k : ℕ) (x : ℤ) (b : Bool) (w : Fin n → Bool) :
    clear k x (prepend b w) ↔
      ¬ (x = k ∨ x = -(k : ℤ)) ∧ clear k (x + jump b) w := by
  unfold clear
  rw [Fin.forall_fin_succ]
  simp [before, Fin.sum_univ_succ, prepend, add_assoc]

def wordPay (k : ℕ) (x : ℤ) (f : ℤ → ℝ) (w : Fin n → Bool) : ℝ :=
  if clear k x w then f (x + ∑ i, jump (w i)) else 0

theorem wordPay_prepend (k : ℕ) (x : ℤ) (f : ℤ → ℝ) (b : Bool) (w : Fin n → Bool) :
    wordPay k x f (prepend b w) =
      if x = k ∨ x = -(k : ℤ) then 0 else wordPay k (x + jump b) f w := by
  unfold wordPay
  rw [if_congr (clear_prepend k x b w) rfl rfl]
  by_cases hx : x = k ∨ x = -(k : ℤ)
  · simp [hx]
  · simp [hx, Fin.sum_univ_succ, prepend, add_assoc]

theorem wordMass_pos (h : Valid t) (w : Fin n → Bool) : 0 < wordMass t w := by
  apply Finset.prod_pos
  intro i _
  split
  · exact h.up_pos
  · exact h.down_pos

/-- Equality with an explicit sum over all length-n independent reply strings. -/
theorem walk_words (t : ℝ) (k n : ℕ) (x : ℤ) (f : ℤ → ℝ) :
    walk t k n x f =
      ∑ w : Fin n → Bool, wordMass t w * wordPay k x f w := by
  induction n generalizing x with
  | zero => simp [walk, wordMass, wordPay, clear]
  | succ n ih =>
    rw [walk_first, sum_words]
    by_cases hx : x = k ∨ x = -(k : ℤ)
    · simp [wordPay_prepend, hx]
    · simp only [wordMass_prepend, wordPay_prepend, hx, if_false, if_true,
        Bool.false_eq_true, jump, ← sub_eq_add_neg, mul_assoc, ← Finset.mul_sum, ih]

end Words

/-! ## Endpoint cases and a limitation of the expected-cost contract -/

theorem immediate_coin (t : ℝ) (n : ℕ) :
    upper t 0 n = (if n = 0 then 1 / 2 else 0) ∧
    lower t 0 n = (if n = 0 then 1 / 2 else 0) := by
  cases n with
  | zero => simp [upper, lower, walk, gate]
  | succ n => simp [upper, lower, walk_first]

theorem one_reply (t : ℝ) : upper t 1 1 = up t ∧ lower t 1 1 = down t := by
  norm_num [upper, lower, walk, step, gate]

/-- Alternating between zero and one gives a surviving word at any length. -/
theorem tail_pos (h : Valid t) (hk : 2 ≤ k) (n : ℕ) : 0 < tail t k n := by
  have both : 0 < walk t k n 0 (fun _ => 1) ∧ 0 < walk t k n 1 (fun _ => 1) := by
    induction n with
    | zero => exact ⟨zero_lt_one, zero_lt_one⟩
    | succ n ih =>
      have hn (x : ℤ) (hx : InBand k x) : 0 ≤ walk t k n x (fun _ => 1) :=
        walk_nonneg h hx n (fun _ _ => zero_le_one)
      constructor
      · rw [walk_first, if_neg (by omega)]
        exact add_pos_of_pos_of_nonneg (mul_pos h.up_pos ih.2)
          (mul_nonneg h.down_pos.le (hn _ (by unfold InBand; omega)))
      · rw [walk_first, if_neg (by omega)]
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg h.up_pos.le (hn _ (by unfold InBand; omega))) (mul_pos h.down_pos ih.1)
  exact both.1

/-- No deterministic finite deadline captures the whole first-hit law
when k ≥ 2, even though the proved first moment is finite. -/
theorem finite_cut_shortfall (h : Valid t) (ha : a = 1 ∨ a = -1) (hk : 2 ≤ k) (N : ℕ) :
    (∑ n ∈ Finset.range N, stopped (a * t) k n) < 1 := by
  rw [mass_cut, input_tail ha]
  exact sub_lt_self _ (tail_pos h hk N)

end RealStop

#print axioms RealStop.walk_words
#print axioms RealStop.wordMass_total
#print axioms RealStop.balance
#print axioms RealStop.tail_bound
#print axioms RealStop.weighted_tail_zero
#print axioms RealStop.slice_odds
#print axioms RealStop.tanh_delta
#print axioms RealStop.input_slice
#print axioms RealStop.cost_hasSum
#print axioms RealStop.threshold
#print axioms RealStop.hit_powers
#print axioms RealStop.finite_cut_shortfall
