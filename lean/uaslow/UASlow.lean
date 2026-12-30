import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Selected answers in a finite stopped experiment

Finite weighted versions of §§2–3 of `derivations/slow-answers.md`.
A transcript may include private randomness. Freshness is required only on
live prefixes. All tilts are exponential tilts of the same one-step source.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace UASlow
variable {Ω X : Type*} [Fintype Ω] [Fintype X]

/-- Integration against possibly unnormalised weights. -/
def E (w f : Ω → ℝ) : ℝ := ∑ i, w i * f i

theorem E_mono {w f g : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    E w f ≤ E w g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem E_add (w f g : Ω → ℝ) :
    E w (fun i => f i + g i) = E w f + E w g := by
  simp [E, mul_add, sum_add_distrib]

theorem E_sub (w f g : Ω → ℝ) :
    E w (fun i => f i - g i) = E w f - E w g := by
  simp [E, mul_sub, sum_sub_distrib]

theorem E_scale (w : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    E w (fun i => c * f i) = c * E w f := by
  simp [E, mul_sum, mul_left_comm c]

theorem E_const (w : Ω → ℝ) (c : ℝ) :
    E w (fun _ => c) = (∑ i, w i) * c := by simp [E, sum_mul]

theorem abs_E_le {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (f : Ω → ℝ) :
    |E w f| ≤ E w (fun i => |f i|) := by
  unfold E
  simpa only [abs_mul, abs_of_nonneg (hw _)] using
    (abs_sum_le_sum_abs (fun i => w i * f i) univ)

/-- The single observation is represented by its centered value. -/
structure Source (X : Type*) [Fintype X] where
  p : X → ℝ
  y : X → ℝ
  nn : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1
  center : E p y = 0
  bound : ∀ i, |y i| ≤ 2

namespace Source
variable (D : Source X)

def v := E D.p (fun i => D.y i ^ 2)
def Z (s : ℝ) := E D.p (fun i => exp (s * D.y i))
def psi (s : ℝ) := log (D.Z s)
def num (s : ℝ) := E D.p (fun i => D.y i * exp (s * D.y i))
def shift (s : ℝ) := D.num s / D.Z s

theorem v_nn : 0 ≤ D.v :=
  sum_nonneg fun i _ => mul_nonneg (D.nn i) (sq_nonneg _)

theorem one_le_Z (s : ℝ) : 1 ≤ D.Z s := by
  have h := E_mono D.nn (fun i => add_one_le_exp (s * D.y i))
  rw [E_add, E_scale, D.center, E_const, D.mass] at h
  simpa [Z] using h

theorem Z_pos (s : ℝ) : 0 < D.Z s := lt_of_lt_of_le zero_lt_one (D.one_le_Z s)

theorem small {s : ℝ} (hs : |s| ≤ 1 / 2) (i : X) : |s * D.y i| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul hs (D.bound i) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem Z_upper {s : ℝ} (hs : |s| ≤ 1 / 2) : D.Z s - 1 ≤ s ^ 2 * D.v := by
  have h := E_mono D.nn (f := fun i => exp (s * D.y i) - 1 - s * D.y i)
    (g := fun i => s ^ 2 * D.y i ^ 2) fun i => by
      dsimp only
      rw [← mul_pow]
      exact (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (D.small hs i))
  rw [E_sub, E_sub, E_const, D.mass, E_scale, D.center, E_scale] at h
  simpa [v, Z] using h

theorem psi_bounds {s : ℝ} (hs : |s| ≤ 1 / 2) :
    0 ≤ D.psi s ∧ D.psi s ≤ s ^ 2 * D.v :=
  ⟨log_nonneg (D.one_le_Z s), (log_le_sub_one_of_pos (D.Z_pos s)).trans (D.Z_upper hs)⟩

theorem shift_zero : D.shift 0 = 0 := by
  simp [shift, num, D.center]

/-- The elementary exponential remainder gives a constant 2 in place of e. -/
theorem shift_abs {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |D.shift s| ≤ 2 * |s| * D.v := by
  have h := E_mono D.nn (f := fun i => |D.y i * (exp (s * D.y i) - 1)|)
    (g := fun i => 2 * |s| * D.y i ^ 2) fun i => by
      dsimp only
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_left (abs_exp_sub_one_le (D.small hs i)) (abs_nonneg _)).trans
      rw [abs_mul, ← sq_abs (D.y i)]
      exact le_of_eq (by ring)
  have H := (abs_E_le D.nn _).trans h
  simp_rw [mul_sub, mul_one] at H
  rw [E_sub, D.center, sub_zero, E_scale] at H
  rw [shift, abs_div, abs_of_pos (D.Z_pos s)]
  exact (div_le_self (abs_nonneg _) (D.one_le_Z s)).trans H

/-- A one-sided quadratic error for the tilted mean, for either sign of s. -/
theorem shift_upper {s : ℝ} (hs : |s| ≤ 1 / 2) :
    D.shift s ≤ s * D.v + s ^ 2 * (2 * D.v + D.v ^ 2) := by
  have h := E_mono D.nn
    (f := fun i => D.y i * exp (s * D.y i) - D.y i - s * D.y i ^ 2)
    (g := fun i => (2 * s ^ 2) * D.y i ^ 2) fun i => by
      dsimp only
      have a := mul_le_mul (D.bound i) (abs_exp_sub_one_sub_id_le (D.small hs i))
        (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at a
      linarith only [(le_abs_self _).trans a]
  rw [E_sub, E_sub, D.center, E_scale, E_scale] at h
  change D.num s - 0 - s * D.v ≤ 2 * s ^ 2 * D.v at h
  have lo : -D.shift s ≤ D.v :=
    (neg_le_abs _).trans ((D.shift_abs hs).trans
      (mul_le_of_le_one_left D.v_nn (by linarith only [hs])))
  have a := mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr (D.one_le_Z s))
  have b := mul_le_mul_of_nonneg_right (D.Z_upper hs) D.v_nn
  have c : D.shift s * D.Z s = D.num s := div_mul_cancel₀ _ (D.Z_pos s).ne'
  linarith only [a, b, c, h]

/-- Mean of the raw input μ + y after reweighting one observation. -/
def tiltedMean (μ s : ℝ) :=
  E D.p (fun i => (exp (s * D.y i) / D.Z s) * (μ + D.y i))

theorem tiltedMean_eq (μ s : ℝ) : D.tiltedMean μ s = μ + D.shift s := by
  have he : D.tiltedMean μ s =
      E D.p (fun i => (D.Z s)⁻¹ * (μ * exp (s * D.y i) + D.y i * exp (s * D.y i))) := by
    unfold tiltedMean
    congr 1
    funext i
    ring
  rw [he, E_scale, E_add, E_scale, ← Source.Z, ← Source.num, mul_add,
    mul_left_comm, inv_mul_cancel (D.Z_pos s).ne', mul_one, shift, div_eq_inv_mul]

end Source

/-- A finite experiment, with live steps t < stop before a fixed horizon.
No law for unused draws is needed. -/
structure Walk (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nn : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  horizon : ℕ
  stop : Ω → ℕ
  draw : ℕ → Ω → ℝ

namespace Walk
variable (W : Walk Ω) (D : Source X)

def prefixSum (t : ℕ) (i : Ω) :=
  ∑ k ∈ range t, if k < W.stop i then W.draw k i else 0

def count (t : ℕ) (i : Ω) : ℝ := ↑(min t (W.stop i))
def S := W.prefixSum W.horizon
def N := W.count W.horizon

/-- On live paths, the new centered observation has law D independently
of the partial sum. This follows from predictable reading of iid samples. -/
def Fresh : Prop :=
  ∀ t < W.horizon, ∀ f g : ℝ → ℝ,
    E W.w (fun i => if t < W.stop i then f (W.prefixSum t i) * g (W.draw t i) else 0) =
    E W.w (fun i => if t < W.stop i then f (W.prefixSum t i) else 0) *
      E D.p (fun x => g (D.y x))

theorem N_nn (i : Ω) : 0 ≤ W.N i := Nat.cast_nonneg _

theorem advance {i : Ω} {t : ℕ} (h : t < W.stop i) :
    W.prefixSum (t+1) i = W.prefixSum t i + W.draw t i ∧
    W.count t i = t ∧ W.count (t+1) i = (t : ℝ) + 1 := by
  have ht : t + 1 ≤ W.stop i := h
  simp only [prefixSum, sum_range_succ, if_pos h, count, min_eq_left h.le, min_eq_left ht,
    Nat.cast_add, Nat.cast_one, and_self]

theorem held {i : Ω} {t : ℕ} (h : ¬ t < W.stop i) :
    W.prefixSum (t+1) i = W.prefixSum t i ∧ W.count (t+1) i = W.count t i := by
  have a := le_of_not_gt h
  simp [prefixSum, sum_range_succ, h, count, min_eq_right a,
    min_eq_right (a.trans (Nat.le_succ t))]

theorem centered_step (hf : W.Fresh D) {t : ℕ} (ht : t < W.horizon)
    (f g : ℝ → ℝ) (hg : E D.p (fun x => g (D.y x)) = 0) :
    E W.w (fun i => if t < W.stop i then f (W.prefixSum t i) * g (W.draw t i) else 0) = 0 := by
  rw [hf t ht f g, hg, mul_zero]

/-- Finite telescoping of a process with zero mean increments. -/
theorem telescope (F : ℕ → Ω → ℝ)
    (hz : ∀ t < W.horizon, E W.w (fun i => F (t+1) i - F t i) = 0) :
    E W.w (F W.horizon) = E W.w (F 0) := by
  suffices ∀ t ≤ W.horizon, E W.w (F t) = E W.w (F 0) from this _ le_rfl
  intro t
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    intro ht
    have h := hz t ht
    rw [E_sub, sub_eq_zero] at h
    exact h.trans (ih (Nat.le_of_succ_le ht))

theorem stopped_center (hf : W.Fresh D) : E W.w W.S = 0 := by
  have H := W.telescope W.prefixSum (by
    intro t ht
    convert W.centered_step D hf ht (fun _ => 1) id D.center using 2
    funext i
    by_cases h : t < W.stop i
    · simp [h, (W.advance h).1]
    · simp [h, (W.held h).1])
  simpa [S, prefixSum, E] using H

/-- Wald's second identity, including the contribution of the random cost. -/
theorem stopped_second (hf : W.Fresh D) :
    E W.w (fun i => W.S i ^ 2) = D.v * E W.w W.N := by
  let F := fun t i => W.prefixSum t i ^ 2 - D.v * W.count t i
  have hz : E D.p (fun i => D.y i ^ 2 - D.v) = 0 := by
    rw [E_sub, E_const, D.mass, one_mul, ← Source.v, sub_self]
  have H := W.telescope F (by
    intro t ht
    have a := W.centered_step D hf ht (fun z => 2 * z) id D.center
    have b := W.centered_step D hf ht (fun _ => 1) (fun z => z ^ 2 - D.v) hz
    have step := congrArg₂ (· + ·) a b
    dsimp only at step
    rw [← E_add, zero_add] at step
    convert step using 2
    funext i
    by_cases h : t < W.stop i
    · obtain ⟨r, u, l⟩ := W.advance h
      simp only [F, r, u, l, if_pos h, id]
      ring
    · simp [F, h, (W.held h).1, (W.held h).2])
  have h0 : E W.w (F 0) = 0 := by simp [F, prefixSum, count, E]
  rw [h0] at H
  dsimp only [F] at H
  rw [E_sub, E_scale, sub_eq_zero] at H
  exact H

def R (s : ℝ) (i : Ω) := exp (s * W.S i - W.N i * D.psi s)

/-- Pathwise product of the one-observation likelihoods up to stopping. -/
theorem likelihood_product (s : ℝ) (i : Ω) :
    W.R D s i = ∏ t ∈ range W.horizon,
      if t < W.stop i then exp (s * W.draw t i) / D.Z s else 1 := by
  suffices ∀ n : ℕ, exp (s * W.prefixSum n i - W.count n i * D.psi s) =
      ∏ t ∈ range n, if t < W.stop i then exp (s * W.draw t i) / D.Z s else 1 from
    this W.horizon
  intro n
  induction n with
  | zero => simp [prefixSum, count]
  | succ t ih =>
    rw [prod_range_succ, ← ih]
    by_cases h : t < W.stop i
    · obtain ⟨r, u, l⟩ := W.advance h
      rw [if_pos h, r, u, l,
        show s * (W.prefixSum t i + W.draw t i) - (↑t + 1) * D.psi s =
          (s * W.prefixSum t i - ↑t * D.psi s) + (s * W.draw t i - D.psi s) by ring,
        exp_add, exp_sub (s * W.draw t i), Source.psi, exp_log (D.Z_pos s)]
    · rw [if_neg h, mul_one, (W.held h).1, (W.held h).2]

/-- Normalization of the stopped likelihood, derived step by step. -/
theorem normalized (hf : W.Fresh D) (s : ℝ) : E W.w (W.R D s) = 1 := by
  let F := fun t i => exp (s * W.prefixSum t i - W.count t i * D.psi s)
  have hz : E D.p (fun x => exp (s * D.y x - D.psi s) - 1) = 0 := by
    simp_rw [exp_sub, Source.psi, exp_log (D.Z_pos s), div_eq_inv_mul]
    rw [E_sub, E_scale, E_const, D.mass, ← Source.Z, inv_mul_cancel (D.Z_pos s).ne']
    norm_num
  have H := W.telescope F (by
    intro t ht
    convert W.centered_step D hf ht (fun z => exp (s * z - (t : ℝ) * D.psi s))
      (fun z => exp (s * z - D.psi s) - 1) hz using 2
    funext i
    by_cases h : t < W.stop i
    · obtain ⟨r, u, l⟩ := W.advance h
      simp only [F, r, u, l, if_pos h, mul_sub, mul_one, ← exp_add]
      congr 2
      ring
    · simp [F, h, (W.held h).1, (W.held h).2])
  have h0 : E W.w (F 0) = 1 := by simp [F, count, prefixSum, E, W.mass]
  exact H.trans h0

end Walk

/-- A linear term dominated by a quadratic on a right neighborhood. -/
theorem slope_nonpos {a K : ℝ}
    (h : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → s * a ≤ s ^ 2 * K) : a ≤ 0 := by
  by_contra! ha
  have hp : 0 < |K| + 1 := by positivity
  let s := min (1/2 : ℝ) (a / (|K| + 1))
  have hs : 0 < s := lt_min (by norm_num) (div_pos ha hp)
  have hu : s * (|K| + 1) ≤ a := (le_div_iff hp).mp (min_le_right _ _)
  have hc : s * K < a :=
    (mul_lt_mul_of_pos_left (lt_add_of_le_of_pos (le_abs_self K) zero_lt_one) hs).trans_le hu
  linarith only [mul_lt_mul_of_pos_left hc hs, h s hs (min_le_left _ _)]

/-- Use the same one-sided estimate with positive and negative arguments. -/
theorem two_sided {a K : ℝ}
    (h : ∀ s : ℝ, |s| ≤ 1 / 2 → s * a ≤ s ^ 2 * K) : a = 0 := by
  apply le_antisymm
  · exact slope_nonpos (K := K) fun s hs hu => h s (by rwa [abs_of_pos hs])
  · apply neg_nonpos.mp
    apply slope_nonpos (K := K)
    intro s hs hu
    have hn := h (-s) (by rwa [abs_neg, abs_of_pos hs])
    linarith only [hn]

/-- A pointwise trit condition, separate from its two output guarantees. -/
def Trit (J : Ω → ℝ) : Prop := ∀ i, J i = -1 ∨ J i = 0 ∨ J i = 1

namespace Walk
variable (W : Walk Ω) (D : Source X) (J : Ω → ℝ) (μ ε : ℝ)

/-- The output mean on the tilted law agrees with the one-step mean there. -/
def Exact : Prop :=
  ∀ s : ℝ, |s| ≤ 1 / 2 →
    E W.w (fun i => W.R D s i * J i) = D.tiltedMean μ s

/-- For a trit, absolute value is the nonzero indicator. -/
def Rare : Prop :=
  ∀ s : ℝ, |s| ≤ 1 / 2 →
    E W.w (fun i => W.R D s i * |J i|) ≤ |D.tiltedMean μ s| + ε

theorem R_zero (i : Ω) : W.R D 0 i = 1 := by
  simp [R, Source.psi, Source.Z, E, D.mass]

theorem base_mean (he : W.Exact D J μ) : E W.w J = μ := by
  simpa only [W.R_zero, one_mul, D.tiltedMean_eq, D.shift_zero, add_zero] using he 0 (by norm_num)

/-- Linearize only the exponential lower bound, preserving the nonnegative
factor 1 + J. This inequality has the same direction for both signs of s. -/
theorem score_reduction (hf : W.Fresh D) (hj : ∀ i, -1 ≤ J i)
    (he : W.Exact D J μ) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    s * E W.w (fun i => J i * W.S i) -
      D.psi s * E W.w (fun i => W.N i * (1 + J i)) ≤ D.shift s := by
  have h := E_mono W.nn
    (f := fun i => s * (W.S i + J i * W.S i) - D.psi s * (W.N i * (1 + J i)))
    (g := fun i => (W.R D s i + W.R D s i * J i) - (1 + J i)) fun i => by
      dsimp only [R]
      have hj' : 0 ≤ 1 + J i := by linarith only [hj i]
      linarith only [mul_le_mul_of_nonneg_right
        (add_one_le_exp (s * W.S i - W.N i * D.psi s)) hj']
  rw [E_sub, E_scale, E_add, W.stopped_center D hf, zero_add, E_scale,
      E_sub, E_add, W.normalized D hf, he s hs, D.tiltedMean_eq, E_add, E_const, W.mass,
      W.base_mean D J μ he] at h
  linarith only [h]

/-- Equation (4). No rare-answer guarantee or positive variance is required. -/
theorem score (hf : W.Fresh D) (hj : ∀ i, -1 ≤ J i) (he : W.Exact D J μ) :
    E W.w (fun i => J i * W.S i) = D.v := by
  let B := E W.w (fun i => W.N i * (1 + J i))
  have hb : 0 ≤ B := sum_nonneg fun i _ => mul_nonneg (W.nn i)
    (mul_nonneg (W.N_nn i) (by linarith only [hj i]))
  apply sub_eq_zero.mp
  apply two_sided (K := 2 * D.v + D.v ^ 2 + D.v * B)
  intro s hs
  have h := W.score_reduction D J μ hf hj he hs
  have a := mul_le_mul_of_nonneg_right (D.psi_bounds hs).2 hb
  dsimp only [B] at a ⊢
  linarith only [h, a, D.shift_upper hs]

end Walk

/-! ## Unnormalised entropy and the small-mass bound -/

/-- A supporting line to the exponential at log b, integrated with any
nonnegative weights. There is no normalization condition on exp z. -/
theorem entropy_tangent {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (z : Ω → ℝ)
    {b : ℝ} (hb : 0 < b) :
    E w z - (∑ i, w i) * log b + (∑ i, w i) ≤ b⁻¹ * E w (fun i => exp (z i)) := by
  have h := E_mono hw (f := fun i => z i - log b + 1)
    (g := fun i => b⁻¹ * exp (z i)) fun i => by
      simpa only [exp_sub, exp_log hb, div_eq_inv_mul] using add_one_le_exp (z i - log b)
  rw [E_add, E_sub, E_const, E_const, mul_one, E_scale] at h
  exact h

/-- Weighted log budget, including zero total weight. -/
theorem weighted_entropy {w z : Ω → ℝ} {M : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hM : 0 < M) (h : E w (fun i => exp (z i)) ≤ M) :
    E w z ≤ (∑ i, w i) * log (M / ∑ i, w i) := by
  let q := ∑ i, w i
  have hq : 0 ≤ q := sum_nonneg fun i _ => hw i
  rcases hq.eq_or_lt with h0 | hp
  · have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hw i)).mp h0.symm
    have hz' : ∀ i, w i = 0 := fun i => hz i (mem_univ _)
    simp [E, hz']
  · have hb := div_pos hM hp
    have a := (entropy_tangent hw z hb).trans (mul_le_mul_of_nonneg_left h (inv_pos.mpr hb).le)
    have hc : (M / q)⁻¹ * M = q := by rw [inv_div, div_mul_cancel₀ _ hM.ne']
    rw [hc] at a
    dsimp only [q] at a
    linarith only [a]

/-- For q in [0,Q], a bound M ≤ Q exp(c), c ≥ 1, pays for the
entire logarithmic term. The tangent is taken at c. -/
theorem log_budget {q Q M c : ℝ} (hq : 0 ≤ q) (hu : q ≤ Q) (hM : 0 < M)
    (hc : 1 ≤ c) (hb : M ≤ Q * exp c) : q * log (M / q) ≤ Q * c := by
  rcases hq.eq_or_lt with h0 | hp
  · rw [← h0, zero_mul]
    exact mul_nonneg (hq.trans hu) (zero_le_one.trans hc)
  have a := add_one_le_exp (log (M / q) - c)
  rw [exp_sub, exp_log (div_pos hM hp)] at a
  have b := mul_le_mul_of_nonneg_right a hp.le
  rw [div_right_comm, div_mul_cancel₀ _ hp.ne'] at b
  have d := (div_le_iff (exp_pos c)).mpr hb
  linarith only [b, d, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hc)]

theorem exp_six : (142 : ℝ) ≤ exp 6 := by
  have h := pow_le_pow_left (by norm_num : (0 : ℝ) ≤ 3 / 8 + 1)
    (add_one_le_exp (3 / 8)) 16
  rw [← exp_nat_mul] at h
  norm_num at h
  exact le_trans (by norm_num) h

/-- Constants used in (5), with a little slack. -/
theorem small_budget {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) (hu : q ≤ 5 * ε) :
    q * log (710 * ε / q) ≤ 30 * ε := by
  have a : 710 * ε ≤ 5 * ε * exp 6 := by
    linarith only [mul_le_mul_of_nonneg_left exp_six hε.le]
  linarith only [log_budget hq hu (by positivity : 0 < 710 * ε) (by norm_num) a]

/-! ## Restricting to selected answers -/

def part (w : Ω → ℝ) (A : Ω → Prop) (i : Ω) := if A i then w i else 0

theorem part_nn {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Ω → Prop) (i : Ω) :
    0 ≤ part w A i := by
  by_cases h : A i <;> simp [part, h, hw i]

theorem part_le {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Ω → Prop) (i : Ω) :
    part w A i ≤ w i := by
  by_cases h : A i <;> simp [part, h, hw i]

theorem part_mono {w f g : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) {A : Ω → Prop}
    (h : ∀ i, A i → f i ≤ g i) : E (part w A) f ≤ E (part w A) g := by
  apply sum_le_sum
  intro i _
  by_cases hi : A i
  · exact mul_le_mul_of_nonneg_left (h i hi) (part_nn hw A i)
  · simp [part, hi]

namespace Walk
variable (W : Walk Ω) (D : Source X) (J : Ω → ℝ) (μ ε : ℝ)

def prob (A : Ω → Prop) := ∑ i, part W.w A i
def work (A : Ω → Prop) := E (part W.w A) W.N
def signed (A : Ω → Prop) := E (part W.w A) (fun i => J i * W.S i)
def selectedLog (l : ℝ) (i : Ω) := l * J i * W.S i - W.N i * D.psi (l * J i)

theorem prob_nn (A : Ω → Prop) : 0 ≤ W.prob A :=
  sum_nonneg fun i _ => part_nn W.nn A i

theorem prob_bound (hj : Trit J) (hr : W.Rare D J μ ε) (hm : |μ| ≤ 4 * ε)
    {A : Ω → Prop} (ha : ∀ i, A i → J i ≠ 0) : W.prob A ≤ 5 * ε := by
  have h : W.prob A ≤ E W.w (fun i => |J i|) := by
    apply sum_le_sum
    intro i _
    by_cases a : A i
    · have u : |J i| = 1 := by
        rcases hj i with t | t | t
        · simp [t]
        · exact (ha i a t).elim
        · simp [t]
      simp [part, a, u]
    · simp [part, a, mul_nonneg (W.nn i) (abs_nonneg _)]
  have r := hr 0 (by norm_num)
  simp only [W.R_zero, one_mul, D.tiltedMean_eq, D.shift_zero, add_zero] at r
  linarith only [r, h, hm]

/-- Probability of a specific answer under a fixed tilt. -/
def hit (s j : ℝ) := E W.w (fun i => if J i = j then W.R D s i else 0)

theorem hit_le {j : ℝ} (hj : |j| = 1) (s : ℝ) :
    W.hit D J s j ≤ E W.w (fun i => W.R D s i * |J i|) := by
  apply E_mono W.nn
  intro i
  by_cases h : J i = j
  · simp [h, hj]
  · simp [h, mul_nonneg (show 0 ≤ W.R D s i from (exp_pos _).le) (abs_nonneg _)]

/-- Dominate the selected mass by the two sign-specific probabilities. -/
theorem selected_mass (hj : Trit J) {A : Ω → Prop} (ha : ∀ i, A i → J i ≠ 0)
    (l : ℝ) :
    E (part W.w A) (fun i => exp (W.selectedLog D J l i)) ≤
      W.hit D J l 1 + W.hit D J (-l) (-1) := by
  unfold hit
  rw [← E_add]
  apply sum_le_sum
  intro i _
  have a : 0 ≤ W.R D l i := (exp_pos _).le
  have b : 0 ≤ W.R D (-l) i := (exp_pos _).le
  by_cases hi : A i
  · rw [part, if_pos hi]
    apply mul_le_mul_of_nonneg_left _ (W.nn i)
    rcases hj i with t | t | t
    · norm_num [selectedLog, t, R]
    · exact (ha i hi t).elim
    · norm_num [selectedLog, t, R]
  · rw [part, if_neg hi, zero_mul]
    apply mul_nonneg (W.nn i)
    dsimp only
    apply add_nonneg <;> split <;> first | assumption | exact le_rfl

theorem tilted_rare (hr : W.Rare D J μ ε) (hm : |μ| ≤ 4 * ε)
    {s : ℝ} (hs : |s| ≤ 1 / 2) (hsv : |s| * D.v = 128 * ε) :
    E W.w (fun i => W.R D s i * |J i|) ≤ 261 * ε := by
  have h := hr s hs
  rw [D.tiltedMean_eq] at h
  linarith only [h, abs_add μ (D.shift s), D.shift_abs hs, hm, hsv]

/-- At l v = 128 ε the stronger one-step estimate even gives 522 ε. -/
theorem two_hits (hr : W.Rare D J μ ε) (hm : |μ| ≤ 4 * ε)
    {l : ℝ} (hl : 0 < l) (hu : l ≤ 1 / 2) (hv : l * D.v = 128 * ε) :
    W.hit D J l 1 + W.hit D J (-l) (-1) ≤ 522 * ε := by
  have p := W.tilted_rare D J μ ε hr hm (s := l)
    (by rwa [abs_of_pos hl]) (by rwa [abs_of_pos hl])
  have n := W.tilted_rare D J μ ε hr hm (s := -l)
    (by rwa [abs_neg, abs_of_pos hl]) (by rwa [abs_neg, abs_of_pos hl])
  have a := (W.hit_le D J (j := 1) (by norm_num) l).trans p
  have b := (W.hit_le D J (j := -1) (by norm_num) (-l)).trans n
  linarith only [a, b]

theorem selected_lower (hj : Trit J) {l : ℝ} (hl : 0 < l) (hu : l ≤ 1 / 2) (i : Ω) :
    l * (J i * W.S i) - (l ^ 2 * D.v) * W.N i ≤ W.selectedLog D J l i := by
  have hψ : D.psi (l * J i) ≤ l ^ 2 * D.v := by
    rcases hj i with t | t | t
    · rw [t, mul_neg_one, ← neg_sq l]
      exact (D.psi_bounds (s := -l) (by rwa [abs_neg, abs_of_pos hl])).2
    · rw [t, mul_zero]
      have h := (D.psi_bounds (s := 0) (by norm_num)).2
      linarith only [h, mul_nonneg (sq_nonneg l) D.v_nn]
    · rw [t, mul_one]
      exact (D.psi_bounds (s := l) (by rwa [abs_of_pos hl])).2
  dsimp only [selectedLog]
  linarith only [mul_le_mul_of_nonneg_left hψ (W.N_nn i)]

/-- First inequality of (5), for any positive envelope M of the selected
likelihood mass. Selection of nonzero answers enters via that envelope. -/
theorem entropy_core (hj : Trit J) {A : Ω → Prop}
    {l M : ℝ} (hl : 0 < l) (hu : l ≤ 1 / 2) (hM : 0 < M)
    (hb : E (part W.w A) (fun i => exp (W.selectedLog D J l i)) ≤ M) :
    W.signed J A ≤ l * D.v * W.work A + W.prob A / l * log (M / W.prob A) := by
  have h := E_mono (part_nn W.nn A) (W.selected_lower D J hj hl hu)
  have a := h.trans (weighted_entropy (part_nn W.nn A) hM hb)
  rw [E_sub, E_scale, E_scale] at a
  change l * W.signed J A - l ^ 2 * D.v * W.work A ≤ W.prob A * log (M / W.prob A) at a
  apply le_of_mul_le_mul_left _ hl
  rw [mul_add, ← mul_assoc l (W.prob A / l), mul_div_cancel₀ _ hl.ne']
  linarith only [a]

/-- Both inequalities in (5), with the original numerical constants. -/
theorem selected_budget (hj : Trit J) (hr : W.Rare D J μ ε)
    (hm : |μ| ≤ 4 * ε) (hε : 0 < ε) {A : Ω → Prop} (ha : ∀ i, A i → J i ≠ 0)
    {l : ℝ} (hl : 0 < l) (hu : l ≤ 1 / 2) (hv : l * D.v = 128 * ε) :
    W.signed J A ≤ l * D.v * W.work A + W.prob A / l * log (710 * ε / W.prob A) ∧
    l * D.v * W.work A + W.prob A / l * log (710 * ε / W.prob A) ≤
      l * D.v * W.work A + D.v / 4 := by
  have hb := (W.selected_mass D J hj ha l).trans (W.two_hits D J μ ε hr hm hl hu hv)
  refine ⟨W.entropy_core D J hj hl hu (by positivity) (by linarith only [hb, hε]), ?_⟩
  have h := small_budget hε (W.prob_nn A) (W.prob_bound D J μ ε hj hr hm ha)
  apply add_le_add_left
  rw [div_mul_eq_mul_div]
  apply (div_le_iff hl).mpr
  linarith only [h, hv, hε]

theorem tilt_choice (hε : 0 < ε) (hv : 256 * ε ≤ D.v) :
    0 < 128 * ε / D.v ∧ 128 * ε / D.v ≤ 1 / 2 ∧ (128 * ε / D.v) * D.v = 128 * ε := by
  have hp : 0 < D.v := by linarith only [hε, hv]
  exact ⟨by positivity, (div_le_iff hp).mpr (by linarith only [hv]), div_mul_cancel₀ _ hp.ne'⟩

theorem signed_all : W.signed J (fun i => J i ≠ 0) = E W.w (fun i => J i * W.S i) := by
  apply sum_congr rfl
  intro i _
  by_cases h : J i = 0 <;> simp [part, h]

theorem trit_lower (hj : Trit J) (i : Ω) : -1 ≤ J i := by
  rcases hj i with h | h | h <;> rw [h] <;> norm_num

/-- A normalization stress test. Even though every fixed tilt integrates
to one, choosing the sign after observing the output increases the total
mass strictly above one for all sufficiently small positive tilts. -/
theorem selected_excess (hf : W.Fresh D) (hj : Trit J) (he : W.Exact D J μ)
    (hv : 0 < D.v) {l : ℝ} (hl : 0 < l) (hu : l ≤ 1 / 2) (hc : l * E W.w W.N < 1) :
    1 < E W.w (fun i => W.R D (l * J i) i) := by
  have h := E_mono W.nn (f := fun i => l * (J i * W.S i) - (l ^ 2 * D.v) * W.N i + 1)
    (g := fun i => W.R D (l * J i) i) fun i =>
      (add_le_add_right (W.selected_lower D J hj hl hu i) 1).trans
        (add_one_le_exp (W.selectedLog D J l i))
  rw [E_add, E_sub, E_scale, E_scale, E_const, W.mass,
      W.score D J μ hf (trit_lower J hj) he] at h
  linarith only [h, mul_lt_mul_of_pos_left hc (mul_pos hl hv)]

/-- Mean work charged to the whole nonzero event. -/
theorem charged_mean (hf : W.Fresh D) (hj : Trit J) (he : W.Exact D J μ)
    (hr : W.Rare D J μ ε) (hm : |μ| ≤ 4 * ε) (hε : 0 < ε) (hv : 256 * ε ≤ D.v) :
    3 / (4 * (128 * ε / D.v)) ≤ W.work (fun i => J i ≠ 0) := by
  obtain ⟨hl, hu, heq⟩ := tilt_choice D ε hε hv
  obtain ⟨a, b⟩ := W.selected_budget D J μ ε hj hr hm hε
    (A := fun i => J i ≠ 0) (fun _ hi => hi) hl hu heq
  have h := a.trans b
  rw [W.signed_all, W.score D J μ hf (trit_lower J hj) he] at h
  have hp : 0 < D.v := by linarith only [hv, hε]
  apply (div_le_iff (by positivity : 0 < 4 * (128 * ε / D.v))).mpr
  apply le_of_mul_le_mul_left _ hp
  linarith only [h]

end Walk

/-! ## A second-moment certificate for a strict tail -/

/-- Weighted Cauchy–Schwarz for a single real observable. -/
theorem weighted_CS {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (f : Ω → ℝ) :
    E w f ^ 2 ≤ (∑ i, w i) * E w (fun i => f i ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => √(w i)) (fun i => √(w i) * f i)
  simp only [← mul_assoc, ← sq, mul_pow, sq_sqrt (hw _)] at h
  exact h

namespace Walk
variable (W : Walk Ω) (D : Source X) (J : Ω → ℝ) (μ ε : ℝ)

def fast (t : ℝ) (i : Ω) : Prop := J i ≠ 0 ∧ W.N i ≤ t
def slow (t : ℝ) (i : Ω) : Prop := J i ≠ 0 ∧ t < W.N i

theorem split_score (t : ℝ) :
    W.signed J (W.fast J t) + W.signed J (W.slow J t) = E W.w (fun i => J i * W.S i) := by
  unfold signed E
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : J i = 0
  · simp [h]
  rcases le_or_gt (W.N i) t with a | a
  · simp [part, fast, slow, h, a, not_lt.mpr a]
  · simp [part, fast, slow, h, a, not_le.mpr a]

theorem event_CS (hj : Trit J) (A : Ω → Prop) :
    W.signed J A ^ 2 ≤ W.prob A * E W.w (fun i => W.S i ^ 2) := by
  refine (weighted_CS (part_nn W.nn A) (fun i => J i * W.S i)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (W.prob_nn A)
  apply sum_le_sum
  intro i _
  apply mul_le_mul (part_le W.nn A i) _ (sq_nonneg _) (W.nn i)
  rcases hj i with t | t | t <;> simp [t, sq_nonneg]

/-- A score of at least v/2 on any event forces the probability–cost product. -/
theorem event_product (hf : W.Fresh D) (hj : Trit J) (hv : 0 < D.v)
    {A : Ω → Prop} (hs : D.v / 2 ≤ W.signed J A) :
    D.v / 4 ≤ W.prob A * E W.w W.N := by
  have h := W.event_CS J hj A
  rw [W.stopped_second D hf] at h
  apply le_of_mul_le_mul_left _ hv
  linarith only [h, mul_self_le_mul_self (half_pos hv).le hs]

theorem fast_work (hr : W.Rare D J μ ε) (hj : Trit J) (hm : |μ| ≤ 4 * ε)
    {t : ℝ} (ht : 0 ≤ t) : W.work (W.fast J t) ≤ 5 * ε * t := by
  have h := part_mono W.nn (A := W.fast J t) (f := W.N) (g := fun _ => t)
    (fun _ hi => hi.2)
  rw [E_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (W.prob_bound D J μ ε hj hr hm (A := W.fast J t) (fun _ hi => hi.1)) ht)

/-- Uniform score cap on the early nonzero event, at any admissible cutoff. -/
theorem fast_score (hj : Trit J) (hr : W.Rare D J μ ε)
    (hm : |μ| ≤ 4 * ε) (hε : 0 < ε) (hv : 256 * ε ≤ D.v)
    {t : ℝ} (ht : 0 ≤ t) (hcut : 4096 * ε ^ 2 * t ≤ D.v) :
    W.signed J (W.fast J t) ≤ 13 / 32 * D.v := by
  obtain ⟨hl, hu, heq⟩ := tilt_choice D ε hε hv
  obtain ⟨a, b⟩ := W.selected_budget D J μ ε hj hr hm hε
    (A := W.fast J t) (fun _ hi => hi.1) hl hu heq
  have h := a.trans b
  rw [heq] at h
  have w := W.fast_work D J μ ε hr hj hm ht
  linarith only [h, hcut, mul_le_mul_of_nonneg_left w hε.le]

/-- Equation (6), for arbitrary finite sources and finite fresh walks.
The mean bound needed later to convert the product into a probability
lower bound is not used. -/
theorem tail_product (hf : W.Fresh D) (hj : Trit J) (he : W.Exact D J μ)
    (hr : W.Rare D J μ ε) (hm : |μ| ≤ 4 * ε) (hε : 0 < ε) (hv : 256 * ε ≤ D.v) :
    D.v / 4 ≤ W.prob (W.slow J (D.v / (4096 * ε ^ 2))) * E W.w W.N := by
  have hp : 0 < D.v := by linarith only [hv, hε]
  let t := D.v / (4096 * ε ^ 2)
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hcut : 4096 * ε ^ 2 * t ≤ D.v :=
    (mul_div_cancel₀ _ (by positivity : 4096 * ε ^ 2 ≠ 0)).le
  have hfast := W.fast_score D J μ ε hj hr hm hε hv ht hcut
  have htotal := (W.split_score J t).trans (W.score D J μ hf (trit_lower J hj) he)
  apply W.event_product D J hf hj hp
  change D.v / 2 ≤ W.signed J (W.slow J t)
  linarith only [htotal, hfast, hp]

end Walk

/-! ## The real moment consequence of (5) -/

theorem E_div (w f : Ω → ℝ) (c : ℝ) :
    E w (fun i => f i / c) = E w f / c := by
  simp only [div_eq_inv_mul, E_scale]

/-- A weighted moment bound from an upper mass Q and a lower first
moment a. Integrate Bernoulli's inequality at the scale a/Q. -/
theorem moment_of_mass {w f : Ω → ℝ} {Q a p : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, 0 ≤ f i) (hQ : 0 < Q) (ha : 0 < a) (hp : 1 ≤ p)
    (hu : (∑ i, w i) ≤ Q) (hl : a ≤ E w f) :
    a ^ p * Q ^ (1 - p) ≤ E w (fun i => f i ^ p) := by
  let b := a / Q
  have hb : 0 < b := div_pos ha hQ
  have h := E_mono hw (f := fun i => 1 + p * (f i / b - 1))
    (g := fun i => f i ^ p / b ^ p) fun i => by
      have h0 := div_nonneg (hf i) hb.le
      have h1 := one_add_mul_self_le_rpow_one_add
        (show -1 ≤ f i / b - 1 by linarith only [h0]) hp
      rw [show 1 + (f i / b - 1) = f i / b by ring, div_rpow (hf i) hb.le] at h1
      exact h1
  rw [E_add, E_const, mul_one, E_scale, E_sub, E_div, E_const, mul_one, E_div] at h
  have ht : Q ≤ E w f / b := (le_div_iff hb).mpr
    ((mul_div_cancel₀ a hQ.ne').le.trans hl)
  have hq : Q ≤ E w (fun i => f i ^ p) / b ^ p := by
    linarith only [h, ht, mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (hu.trans ht))]
  have H := (le_div_iff (rpow_pos_of_pos hb p)).mp hq
  dsimp only [b] at H
  rw [div_rpow ha.le hQ.le] at H
  rw [rpow_sub hQ, rpow_one]
  exact le_trans (le_of_eq (by ring)) H

/-- The explicit nonzero-answer moment bound in §3 for every real p ≥ 1. -/
theorem Walk.charged_moment (W : Walk Ω) (D : Source X) (J : Ω → ℝ) (μ ε p : ℝ)
    (hf : W.Fresh D) (hj : Trit J) (he : W.Exact D J μ) (hr : W.Rare D J μ ε)
    (hm : |μ| ≤ 4 * ε) (hε : 0 < ε) (hv : 256 * ε ≤ D.v) (hp : 1 ≤ p) :
    (3 / (4 * (128 * ε / D.v))) ^ p * (5 * ε) ^ (1 - p) ≤
      E (part W.w (fun i => J i ≠ 0)) (fun i => W.N i ^ p) := by
  have hpos : 0 < D.v := by linarith only [hv, hε]
  exact moment_of_mass (part_nn W.nn _) W.N_nn (by positivity) (by positivity) hp
    (W.prob_bound D J μ ε hj hr hm (fun _ hi => hi)) (W.charged_mean D J μ ε hf hj he hr hm hε hv)

/-! ## Conversion to the scales in (2) and (3), near zero -/

/-- The scale T_* of §1. Its first argument will be max |μ| ε. -/
def Tstar (d ε v : ℝ) := (1 + log (d / ε)) * (1 / d + v / d ^ 2)

/-- The log tangent at one pays for the change from d to ε. -/
theorem scale_bound {d ε v : ℝ} (hε : 0 < ε) (hd : ε ≤ d) (hv : d ≤ v) :
    0 < Tstar d ε v ∧ ε * (d * Tstar d ε v) ≤ 2 * v := by
  have hd0 := hε.trans_le hd
  have hv0 := hd0.trans_le hv
  have hl := log_nonneg ((one_le_div hε).mpr hd)
  have hu : ε * (1 + log (d / ε)) ≤ d := by
    have h := log_le_sub_one_of_pos (div_pos hd0 hε)
    rw [mul_comm, ← le_div_iff hε]
    linarith only [h]
  constructor
  · unfold Tstar
    positivity
  · calc
      _ = ε * (1 + log (d / ε)) * (d * (1 / d + v / d ^ 2)) := by unfold Tstar; ring
      _ ≤ d * (d * (1 / d + v / d ^ 2)) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = d + v := by field_simp; ring
      _ ≤ 2 * v := by linarith only [hv]

/-- Equation (2) in the small-mean, large-variance regime. -/
theorem Walk.near_moment (W : Walk Ω) (D : Source X) (J : Ω → ℝ) (μ ε p : ℝ)
    (hf : W.Fresh D) (hj : Trit J) (he : W.Exact D J μ) (hr : W.Rare D J μ ε)
    (hm : |μ| ≤ 4 * ε) (hε : 0 < ε) (hv : 256 * ε ≤ D.v) (hp : 1 ≤ p) :
    let d := max |μ| ε
    (3 / 1024 : ℝ) ^ p * 5 ^ (1 - p) * d * (Tstar d ε D.v) ^ p ≤
      E (part W.w (fun i => J i ≠ 0)) (fun i => W.N i ^ p) := by
  let d := max |μ| ε
  have hd : ε ≤ d := le_max_right _ _
  have hd0 := hε.trans_le hd
  have hdv : d ≤ D.v := max_le (by linarith only [hm, hε, hv]) (by linarith only [hε, hv])
  have hv0 := hd0.trans_le hdv
  obtain ⟨ht, hu⟩ := scale_bound hε hd hdv
  have a : 3 / 1024 * d * Tstar d ε D.v ≤ W.work (fun i => J i ≠ 0) := by
    apply le_trans _ (W.charged_mean D J μ ε hf hj he hr hm hε hv)
    rw [show 3 / (4 * (128 * ε / D.v)) = 3 * D.v / (512 * ε) by field_simp; ring]
    apply (le_div_iff (by positivity : 0 < 512 * ε)).mpr
    linarith only [hu]
  have b : W.prob (fun i => J i ≠ 0) ≤ 5 * d :=
    (W.prob_bound D J μ ε hj hr hm (fun _ hi => hi)).trans (by linarith only [hd])
  have h := moment_of_mass (part_nn W.nn _) W.N_nn (by positivity) (by positivity) hp b a
  rw [mul_rpow (by positivity) ht.le, mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 1024) hd0.le,
    mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hd0.le] at h
  have heq : d ^ p * d ^ (1 - p) = d := by rw [← rpow_add hd0, add_sub_cancel, rpow_one]
  dsimp only
  refine le_trans (le_of_eq ?_) h
  change (3 / 1024 : ℝ) ^ p * 5 ^ (1 - p) * d * Tstar d ε D.v ^ p = _
  conv_lhs => arg 1; arg 2; rw [← heq]
  ring

/-- Equation (3) in the same regime, with a strict cutoff and explicit constants. -/
theorem Walk.near_tail (W : Walk Ω) (D : Source X) (J : Ω → ℝ) (μ ε C : ℝ)
    (hf : W.Fresh D) (hj : Trit J) (he : W.Exact D J μ) (hr : W.Rare D J μ ε)
    (hm : |μ| ≤ 4 * ε) (hε : 0 < ε) (hv : 256 * ε ≤ D.v) (hC : 0 < C)
    (hc : E W.w W.N ≤ C * max |μ| ε * Tstar (max |μ| ε) ε D.v) :
    let d := max |μ| ε
    d / (32 * C) ≤ W.prob (W.slow J (Tstar d ε D.v / 8192)) := by
  let d := max |μ| ε
  have hd : ε ≤ d := le_max_right _ _
  have hdu : d ≤ 4 * ε := max_le hm (by linarith only [hε])
  have hdv : d ≤ D.v := by linarith only [hdu, hv, hε]
  have hv0 := (hε.trans_le hd).trans_le hdv
  obtain ⟨ht, hu⟩ := scale_bound hε hd hdv
  let t := D.v / (4096 * ε ^ 2)
  have hcut : Tstar d ε D.v / 8192 ≤ t := by
    apply (le_div_iff (by positivity : 0 < 4096 * ε ^ 2)).mpr
    linarith only [hu, mul_le_mul_of_nonneg_left hd (mul_pos hε ht).le]
  have hq := W.prob_nn (W.slow J t)
  have hprob : d / (32 * C) ≤ W.prob (W.slow J t) := by
    have h6 := W.tail_product D J μ ε hf hj he hr hm hε hv
    change D.v / 4 ≤ W.prob (W.slow J t) * E W.w W.N at h6
    change E W.w W.N ≤ C * d * Tstar d ε D.v at hc
    have cost : ε * E W.w W.N ≤ 2 * C * D.v := by
      linarith only [mul_le_mul_of_nonneg_left hc hε.le, mul_le_mul_of_nonneg_left hu hC.le]
    apply (div_le_iff (by positivity : 0 < 32 * C)).mpr
    apply le_of_mul_le_mul_left _ hv0
    linarith only [mul_le_mul_of_nonneg_left h6 hε.le, mul_le_mul_of_nonneg_left cost hq,
      mul_le_mul_of_nonneg_left hdu hv0.le]
  apply hprob.trans
  apply sum_le_sum
  intro i _
  by_cases h : W.slow J t i
  · have a : W.slow J (Tstar d ε D.v / 8192) i := ⟨h.1, hcut.trans_lt h.2⟩
    simp only [part, if_pos h, if_pos a, le_refl]
  · rw [part, if_neg h]
    exact part_nn W.nn _ i

end UASlow

#print axioms UASlow.Source.psi_bounds
#print axioms UASlow.Source.shift_abs
#print axioms UASlow.Source.shift_upper
#print axioms UASlow.Source.tiltedMean_eq
#print axioms UASlow.Walk.likelihood_product
#print axioms UASlow.Walk.normalized
#print axioms UASlow.Walk.stopped_center
#print axioms UASlow.Walk.stopped_second
#print axioms UASlow.two_sided
#print axioms UASlow.Walk.score_reduction
#print axioms UASlow.Walk.score
#print axioms UASlow.weighted_entropy
#print axioms UASlow.log_budget
#print axioms UASlow.Walk.two_hits
#print axioms UASlow.Walk.selected_mass
#print axioms UASlow.Walk.entropy_core
#print axioms UASlow.Walk.selected_budget
#print axioms UASlow.Walk.selected_excess
#print axioms UASlow.Walk.charged_mean
#print axioms UASlow.weighted_CS
#print axioms UASlow.Walk.fast_score
#print axioms UASlow.Walk.tail_product
#print axioms UASlow.moment_of_mass
#print axioms UASlow.Walk.charged_moment
#print axioms UASlow.Walk.near_moment
#print axioms UASlow.Walk.near_tail
