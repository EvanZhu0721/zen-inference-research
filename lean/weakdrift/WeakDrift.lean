import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# One conditional weak call

Rows and letters are arbitrary finite types. All sums are over the entire type.
The scalar estimates are independent of the stochastic interpretation.

* `smoothMax_drift` starts from a raw table and any vector of past log ratios.
* `Tree.answer_rival_bound` and `Tree.fixed_rival_bound` handle finite stopping.
* `Counterexample.reference_only_fails` tests the all-pairs hypothesis.
-/

noncomputable section
open Real
open scoped BigOperators
namespace WeakDrift

/-! ### Scalar slack of the chord -/

def beta (ρ : ℝ) := tanh (ρ / 2)
def J (ρ : ℝ) := ρ * beta ρ
def alpha (ρ : ℝ) := beta ρ / ρ

theorem beta_eq (ρ : ℝ) : beta ρ = (exp ρ - 1) / (exp ρ + 1) := by
  have he : exp ρ = exp (ρ / 2) * exp (ρ / 2) := by rw [← exp_add, add_halves]
  rw [beta, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg, he]
  field_simp

theorem beta_pos {ρ : ℝ} (hr : 0 < ρ) : 0 < beta ρ := by
  rw [beta_eq]
  exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr hr)) (by positivity)

theorem beta_lt_one (ρ : ℝ) : beta ρ < 1 := by
  rw [beta_eq, div_lt_iff (by positivity : 0 < exp ρ + 1)]
  linarith

theorem alpha_pos {ρ : ℝ} (hr : 0 < ρ) : 0 < alpha ρ := div_pos (beta_pos hr) hr

private theorem sinh_pos_of_pos {ρ : ℝ} (hr : 0 < ρ) : 0 < sinh ρ := by
  rw [sinh_eq]
  exact half_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith)))

private theorem endpoints {ρ : ℝ} (hr : 0 < ρ) :
    ρ - beta ρ * ρ = ρ / sinh ρ * (1 - exp (-ρ)) ∧
    -ρ - beta ρ * ρ = ρ / sinh ρ * (1 - exp ρ) := by
  have hp := sinh_pos_of_pos hr
  rw [beta_eq]
  constructor <;> field_simp <;> rw [sinh_eq, exp_neg] <;> field_simp <;> ring

/-- A secant inequality obtained by adding two supporting tangents. -/
private theorem exp_segment (y : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (1 - exp y) ≤ 1 - exp (t * y) := by
  have tangent (a z : ℝ) : (a - z + 1) * exp z ≤ exp a := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (a - z)) (exp_pos z).le
    rwa [← exp_add, sub_add_cancel] at h
  have h₀ := mul_le_mul_of_nonneg_left (tangent 0 (t * y)) (sub_nonneg.mpr ht')
  have h₁ := mul_le_mul_of_nonneg_left (tangent y (t * y)) ht
  rw [exp_zero] at h₀
  linarith only [h₀, h₁]

/-- The gap under the exponential chord pays at least a linear penalty. -/
theorem chord_slack {ρ x : ℝ} (hr : 0 < ρ) (hx : |x| ≤ ρ) :
    x + beta ρ * (ρ - |x|) ≤ J ρ + ρ / sinh ρ * (1 - exp (-x)) := by
  obtain ⟨ep, en⟩ := endpoints hr
  have hc := (div_pos hr (sinh_pos_of_pos hr)).le
  unfold J
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    have hseg := exp_segment (-ρ) (div_nonneg h hr.le)
      ((div_le_one hr).mpr (abs_le.mp hx).2)
    rw [mul_neg, div_mul_cancel₀ _ hr.ne'] at hseg
    have key := mul_le_mul_of_nonneg_left hseg hc
    rw [mul_left_comm, ← ep, mul_sub, div_mul_cancel₀ _ hr.ne',
      mul_left_comm (x / ρ), div_mul_cancel₀ _ hr.ne'] at key
    linarith only [key]
  · rw [abs_of_nonpos h]
    have hseg := exp_segment ρ (div_nonneg (neg_nonneg.mpr h) hr.le)
      ((div_le_one hr).mpr ((neg_le_abs x).trans hx))
    rw [div_mul_cancel₀ _ hr.ne'] at hseg
    have key := mul_le_mul_of_nonneg_left hseg hc
    rw [mul_left_comm, ← en, mul_sub, mul_neg, div_mul_cancel₀ _ hr.ne',
      mul_left_comm (-x / ρ), div_mul_cancel₀ _ hr.ne'] at key
    linarith only [key]

/-! ### Finite means and the variance estimate -/

/-- Finite probability weights, with zero weights allowed. -/
structure Law (ι : Type*) [Fintype ι] where
  p : ι → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Law

variable (w : Law ι)

def mean (f : ι → ℝ) : ℝ := ∑ i, w.p i * f i

theorem mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : w.mean f ≤ w.mean g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)

theorem pos {f : ι → ℝ} (h : ∀ i, 0 < f i) : 0 < w.mean f := by
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (w.total ▸ one_ne_zero :
    ∑ i, w.p i ≠ 0)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (w.nonneg j) (h j).le)
    ⟨i, hi, mul_pos (lt_of_le_of_ne (w.nonneg i) (Ne.symm hn)) (h i)⟩

theorem const (c : ℝ) : w.mean (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, w.total, one_mul]

theorem add (f g : ι → ℝ) :
    w.mean (fun i => f i + g i) = w.mean f + w.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem sub (f g : ι → ℝ) :
    w.mean (fun i => f i - g i) = w.mean f - w.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem scale (c : ℝ) (f : ι → ℝ) :
    w.mean (fun i => c * f i) = c * w.mean f := by
  simp only [mean, Finset.mul_sum, mul_left_comm c]

theorem mul_const (f : ι → ℝ) (c : ℝ) :
    w.mean (fun i => f i * c) = w.mean f * c := by
  simp only [mean, Finset.sum_mul, mul_assoc]

theorem swap (v : Law κ) (f : ι → κ → ℝ) :
    w.mean (fun i => v.mean (f i)) = v.mean (fun k => w.mean (fun i => f i k)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem mean_sum (f : ι → κ → ℝ) :
    w.mean (fun i => ∑ k, f i k) = ∑ k, w.mean (fun i => f i k) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

end Law

/-- The diameter and both distances to zero are needed in this estimate. -/
theorem pair_sq_le {a b ρ : ℝ} (ha : |a| ≤ ρ) (hb : |b| ≤ ρ) (hd : |a - b| ≤ ρ) :
    (a - b) ^ 2 ≤ ρ * ((ρ - |a|) + (ρ - |b|)) := by
  -- In the opposite-sign cases the diameter bounds |a| + |b|.
  have h : |a - b| ≤ (ρ - |a|) + (ρ - |b|) := by
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
    obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
      rcases le_total 0 b with k | k
      · rw [abs_of_nonneg k, abs_le]; constructor <;> linarith
      · rw [abs_of_nonpos k, abs_le]; constructor <;> linarith
    · rw [abs_of_nonpos h]
      rcases le_total 0 b with k | k
      · rw [abs_of_nonneg k, abs_le]; constructor <;> linarith
      · rw [abs_of_nonpos k, abs_le]; constructor <;> linarith
  rw [← sq_abs, sq]
  exact mul_le_mul hd h (abs_nonneg _) ((abs_nonneg _).trans hd)

namespace Law

variable (w : Law ι)

def variance (x : ι → ℝ) := w.mean fun j => (x j - w.mean x) ^ 2

/-- Twice the variance is the mean squared difference of independent copies. -/
theorem pair_identity (x : ι → ℝ) :
    w.mean (fun j => w.mean (fun k => (x j - x k) ^ 2)) = 2 * w.variance x := by
  have expand (a b : ℝ) : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by ring
  simp only [variance, expand, add, sub, scale, mul_const, const]
  ring

theorem variance_le {x : ι → ℝ} {ρ : ℝ}
    (hx : ∀ j, |x j| ≤ ρ) (hd : ∀ j k, |x j - x k| ≤ ρ) :
    w.variance x ≤ ρ * w.mean (fun j => ρ - |x j|) := by
  have h := w.mono fun j => w.mono fun k => pair_sq_le (hx j) (hx k) (hd j k)
  rw [pair_identity] at h
  simp only [scale, add, sub, const] at h ⊢
  linarith only [h]

theorem centered_le {x : ι → ℝ} {ρ : ℝ} (hd : ∀ j k, |x j - x k| ≤ ρ) (j : ι) :
    |x j - w.mean x| ≤ ρ := by
  have h₁ := w.mono fun k => (abs_le.mp (hd j k)).1
  have h₂ := w.mono fun k => (abs_le.mp (hd j k)).2
  rw [const, sub, const] at h₁
  rw [sub, const, const] at h₂
  exact abs_le.mpr ⟨h₁, h₂⟩

/-- A quadratic bound for the log moment generating function at a bounded scale. -/
theorem log_mgf_le {x : ι → ℝ} {a : ℝ} (ha : 0 < a)
    (hz : ∀ j, |a * (x j - w.mean x)| ≤ 1) :
    log (w.mean (fun j => exp (a * x j))) / a ≤ w.mean x + a * w.variance x := by
  let z (j : ι) := a * (x j - w.mean x)
  have hm : w.mean z = 0 := by
    dsimp only [z]
    rw [scale, sub, const, sub_self, mul_zero]
  have hv : w.mean (fun j => z j ^ 2) = a ^ 2 * w.variance x := by
    simp only [z, mul_pow, scale, variance]
  have hq : ∀ j, exp (z j) - 1 - z j ≤ z j ^ 2 :=
    fun j => (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (hz j))
  have he := w.mono hq
  rw [sub, sub, const, hm, hv, sub_zero] at he
  have hp : 0 < w.mean (fun j => exp (a * x j)) := w.pos fun _ => exp_pos _
  have heq : w.mean (fun j => exp (z j)) =
      w.mean (fun j => exp (a * x j)) / exp (a * w.mean x) := by
    simp only [z, mul_sub, exp_sub, div_eq_mul_inv, mul_const]
  have hl := (log_le_sub_one_of_pos (w.pos (f := fun j => exp (z j))
    (fun _ => exp_pos _))).trans he
  rw [heq, log_div hp.ne' (exp_pos _).ne', log_exp] at hl
  rw [div_le_iff ha]
  linarith only [hl]

/-- Pointwise certificate, before taking the expectation over the next letter. -/
theorem pointwise {x : ι → ℝ} {ρ : ℝ} (hr : 0 < ρ)
    (hx : ∀ j, |x j| ≤ ρ) (hd : ∀ j k, |x j - x k| ≤ ρ) :
    log (w.mean (fun j => exp (alpha ρ * x j))) / alpha ρ ≤
      w.mean (fun j => J ρ + ρ / sinh ρ * (1 - exp (-x j))) := by
  have ha := alpha_pos hr
  have heq : alpha ρ * ρ = beta ρ := div_mul_cancel₀ _ hr.ne'
  have hz (j : ι) : |alpha ρ * (x j - w.mean x)| ≤ 1 := by
    rw [abs_mul, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (w.centered_le hd j) ha.le).trans
      (heq.le.trans (beta_lt_one ρ).le)
  refine (w.log_mgf_le ha hz).trans ?_
  have hv := mul_le_mul_of_nonneg_left (w.variance_le hx hd) ha.le
  rw [← mul_assoc, heq] at hv
  refine (add_le_add_left hv (w.mean x)).trans ?_
  rw [← scale, ← add]
  exact w.mono fun j => chord_slack hr (hx j)

end Law

/-- Conditional control for any weights chosen before the letter is observed. -/
theorem weighted_drift {ρ : ℝ} (hr : 0 < ρ) (w : Law ι) (μ : Law κ)
    (x : κ → ι → ℝ) (hx : ∀ y j, |x y j| ≤ ρ) (hd : ∀ y j k, |x y j - x y k| ≤ ρ)
    (hm : ∀ j, μ.mean (fun y => exp (-x y j)) = 1) :
    μ.mean (fun y => log (w.mean (fun j => exp (alpha ρ * x y j))) / alpha ρ) ≤
      J ρ := by
  let c (y : κ) (j : ι) := J ρ + ρ / sinh ρ * (1 - exp (-x y j))
  have hc (j : ι) : μ.mean (fun y => c y j) = J ρ := by
    dsimp only [c]
    rw [Law.add, Law.const, Law.scale, Law.sub, Law.const, hm, sub_self, mul_zero, add_zero]
  calc
    _ ≤ μ.mean (fun y => w.mean (c y)) := μ.mono fun y => w.pointwise hr (hx y) (hd y)
    _ = w.mean (fun j => μ.mean (fun y => c y j)) := μ.swap w c
    _ = J ρ := by simp only [hc, Law.const]

/-! ### The exact potential increment -/

/-- Exponential partition sum over rivals. -/
def Z (a : ℝ) (L : ι → ℝ) := ∑ j, exp (a * L j)

/-- Smooth maximum normalized to vanish at the all-zero vector. -/
def V (a : ℝ) (L : ι → ℝ) := log (Z a L / (Fintype.card ι : ℝ)) / a

section Potential

variable [Nonempty ι]

theorem Z_pos (a : ℝ) (L : ι → ℝ) : 0 < Z a L :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

def tilt (a : ℝ) (L : ι → ℝ) : Law ι where
  p j := exp (a * L j) / Z a L
  nonneg j := (div_pos (exp_pos _) (Z_pos a L)).le
  total := by
    rw [← Finset.sum_div]
    exact div_self (Z_pos a L).ne'

theorem V_increment (a : ℝ) (L x : ι → ℝ) :
    V a (fun j => L j + x j) - V a L =
      log ((tilt a L).mean fun j => exp (a * x j)) / a := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := ι)).ne'
  have ht : (tilt a L).mean (fun j => exp (a * x j)) =
      Z a (fun j => L j + x j) / Z a L := by
    simp only [Law.mean, tilt, Z, Finset.sum_div, mul_add, exp_add, div_mul_eq_mul_div]
  rw [ht, V, V, ← sub_div, log_div (Z_pos _ _).ne' hc, log_div (Z_pos _ _).ne' hc,
      log_div (Z_pos _ _).ne' (Z_pos _ _).ne', sub_sub_sub_cancel_right]

theorem potential_drift {ρ : ℝ} (hr : 0 < ρ) (L : ι → ℝ) (μ : Law κ)
    (x : κ → ι → ℝ) (hx : ∀ y j, |x y j| ≤ ρ) (hd : ∀ y j k, |x y j - x y k| ≤ ρ)
    (hm : ∀ j, μ.mean (fun y => exp (-x y j)) = 1) :
    μ.mean (fun y => V (alpha ρ) (fun j => L j + x y j) - V (alpha ρ) L) ≤ J ρ := by
  simp only [V_increment]
  exact weighted_drift hr (tilt (alpha ρ) L) μ x hx hd hm

end Potential

theorem V_zero [Nonempty ι] (a : ℝ) : V a (fun _ : ι => 0) = 0 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := ι)).ne'
  simp [V, Z, hc]

/-- A single coordinate already lower bounds the normalized smooth maximum
up to the logarithmic penalty. -/
theorem coordinate_le {a : ℝ} (ha : 0 < a) (L : ι → ℝ) (j : ι) :
    L j - log (Fintype.card ι) / a ≤ V a L := by
  letI : Nonempty ι := ⟨j⟩
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := ι)).ne'
  have hz : exp (a * L j) ≤ Z a L :=
    Finset.single_le_sum (f := fun k => exp (a * L k))
      (fun _ _ => (exp_pos _).le) (Finset.mem_univ j)
  have h := log_le_log (exp_pos _) hz
  rw [log_exp] at h
  rw [V, log_div (Z_pos _ _).ne' hc, le_div_iff ha, sub_mul,
    div_mul_cancel₀ _ ha.ne', mul_comm (L j)]
  exact sub_le_sub_right h _

/-! ### From stochastic tables to conditional drift -/

/-- A single conditional probability table after removing common zero columns.
The upper ratio bound is imposed for every ordered pair of rows. -/
structure Call (ρ : ℝ) (I K : Type*) [Fintype K] where
  row : I → Law K
  positive : ∀ i y, 0 < (row i).p y
  cap : ∀ j k y, (row j).p y ≤ exp ρ * (row k).p y

namespace Call

variable {ρ : ℝ} (C : Call ρ ι κ)

def step (i : ι) (y : κ) (j : ι) := log ((C.row i).p y / (C.row j).p y)

theorem step_swap (i j : ι) (y : κ) : C.step i y j = -C.step j y i := by
  rw [step, step, log_div (C.positive i y).ne' (C.positive j y).ne',
    log_div (C.positive j y).ne' (C.positive i y).ne', neg_sub]

theorem step_le (i j : ι) (y : κ) : C.step i y j ≤ ρ :=
  (log_le_iff_le_exp (div_pos (C.positive i y) (C.positive j y))).mpr
    ((div_le_iff (C.positive j y)).mpr (C.cap i j y))

theorem step_abs (i : ι) (y : κ) (j : ι) : |C.step i y j| ≤ ρ := by
  refine abs_le.mpr ⟨?_, C.step_le i j y⟩
  rw [C.step_swap i j]
  exact neg_le_neg (C.step_le j i y)

theorem diameter (i : ι) (y : κ) (j k : ι) : |C.step i y j - C.step i y k| ≤ ρ := by
  have h : C.step i y j - C.step i y k = C.step k y j := by
    simp only [step, log_div (C.positive _ _).ne' (C.positive _ _).ne']
    ring
  rw [h]
  exact C.step_abs k y j

theorem change_row (i j : ι) (y : κ) :
    (C.row i).p y * exp (-C.step i y j) = (C.row j).p y := by
  rw [C.step_swap, neg_neg, step, exp_log (div_pos (C.positive j y) (C.positive i y)),
    mul_div_cancel₀ _ (C.positive i y).ne']

theorem exp_mean (i j : ι) :
    (C.row i).mean (fun y => exp (-C.step i y j)) = 1 := by
  simp only [Law.mean, C.change_row, (C.row j).total]

/-- One fixed rival needs only the scalar chord estimate. -/
theorem kl_le (hr : 0 < ρ) (i j : ι) :
    (C.row i).mean (fun y => C.step i y j) ≤ J ρ := by
  have h := (C.row i).mono fun y =>
    (le_add_of_nonneg_right (mul_nonneg (beta_pos hr).le
      (sub_nonneg.mpr (C.step_abs i y j)))).trans (chord_slack hr (C.step_abs i y j))
  rwa [Law.add, Law.const, Law.scale, Law.sub, Law.const, C.exp_mean, sub_self, mul_zero,
    add_zero] at h

/-- One call, conditional on an arbitrary history with current log ratios L. -/
theorem drift (hr : 0 < ρ) (i : ι) (L : ι → ℝ) :
    (C.row i).mean (fun y =>
      V (alpha ρ) (fun j => L j + C.step i y j) - V (alpha ρ) L) ≤ J ρ := by
  letI : Nonempty ι := ⟨i⟩
  exact potential_drift hr L (C.row i) (C.step i) (C.step_abs i) (C.diameter i)
    (C.exp_mean i)

end Call

/-- Main theorem in terms of the raw stochastic matrix. No martingale,
KL, diameter, positivity of partition sums or drift bound is assumed. -/
theorem smoothMax_drift {ρ : ℝ} (hr : 0 < ρ) (p : ι → κ → ℝ)
    (hp : ∀ j y, 0 < p j y) (hs : ∀ j, ∑ y, p j y = 1)
    (hc : ∀ j k y, p j y ≤ exp ρ * p k y) (i : ι) (L : ι → ℝ) :
    (∑ y, p i y * (V (alpha ρ) (fun j => L j + log (p i y / p j y)) -
      V (alpha ρ) L)) ≤ J ρ := by
  let C : Call ρ ι κ :=
    ⟨fun j => ⟨p j, fun y => (hp j y).le, hs j⟩, hp, hc⟩
  exact C.drift hr i L

/-! ### Finite public trees -/

/-- Public finite decision trees. The arity, table, stopping decision and
decoded answer may all vary with the observed prefix. -/
inductive Tree (ρ : ℝ) (I Y : Type*) where
  | leaf (y : Y)
  | ask {n : ℕ} (C : Call ρ I (Fin n)) (next : Fin n → Tree ρ I Y)

namespace Tree

variable {ρ : ℝ} {Y : Type*}

def cost (i : ι) : Tree ρ ι Y → ℝ
  | .leaf _ => 0
  | .ask C next => 1 + (C.row i).mean (fun z => cost i (next z))

/-- Expected terminal payoff, with accumulated log ratios initially L. -/
def payoff (i : ι) (f : Y → (ι → ℝ) → ℝ) : Tree ρ ι Y → (ι → ℝ) → ℝ
  | .leaf y, L => f y L
  | .ask C next, L => (C.row i).mean fun z =>
      payoff i f (next z) (fun j => L j + C.step i z j)

/-- Add a one-call bound along any adaptive finite tree. -/
theorem payoff_le (T : Tree ρ ι Y) (i : ι) (F : (ι → ℝ) → ℝ) (L : ι → ℝ)
    (h : ∀ {n : ℕ} (C : Call ρ ι (Fin n)) (D : ι → ℝ),
      (C.row i).mean (fun z => F (fun j => D j + C.step i z j) - F D) ≤ J ρ) :
    T.payoff i (fun _ D => F D) L ≤ F L + J ρ * T.cost i := by
  induction T generalizing L with
  | leaf => simp [payoff, cost]
  | ask C next ih =>
    rw [payoff, cost]
    refine ((C.row i).mono fun z => ih z (fun j => L j + C.step i z j)).trans ?_
    have hd := h C L
    rw [Law.sub, Law.const] at hd
    rw [Law.add, Law.scale]
    linarith only [hd]

theorem potential_bound (T : Tree ρ ι Y) (hr : 0 < ρ) (i : ι) (L : ι → ℝ) :
    T.payoff i (fun _ D => V (alpha ρ) D) L ≤ V (alpha ρ) L + J ρ * T.cost i :=
  T.payoff_le i (V (alpha ρ)) L (fun C D => C.drift hr i D)

variable [DecidableEq Y] [Fintype Y]

/-- Probability of an answer, summing all leaves that decode to it. -/
def prob (i : ι) (y : Y) : Tree ρ ι Y → ℝ
  | .leaf b => if y = b then 1 else 0
  | .ask C next => (C.row i).mean fun z => prob i y (next z)

theorem prob_total (T : Tree ρ ι Y) (i : ι) : ∑ y, T.prob i y = 1 := by
  induction T with
  | leaf => simp [prob]
  | ask C next ih =>
    simp only [prob]
    rw [← Law.mean_sum]
    simp only [ih, Law.const]

/-- Changing rows in a continuation transports its likelihood factor. -/
private theorem transport (C : Call ρ ι κ) (i j : ι) (b l : ℝ) (g : κ → ℝ) :
    (C.row i).mean (fun z => g z * exp (b - (l + C.step i z j))) =
      (C.row j).mean g * exp (b - l) := by
  simp only [Law.mean, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [show b - (l + C.step i z j) = b - l + -C.step i z j by ring,
    exp_add, ← C.change_row i j z]
  ring

/-- A terminal lower bound for any answer-dependent rival and any test
function b. The same rival must be used for all leaves with that answer. -/
theorem terminal_bound (T : Tree ρ ι Y) (i : ι) (r : Y → ι) (b : Y → ℝ) (L : ι → ℝ)
    (F : (ι → ℝ) → ℝ) (c : ℝ) (dom : ∀ y (D : ι → ℝ), D (r y) - c ≤ F D) :
    (∑ y, (T.prob i y * (b y + 1 - c) -
      T.prob (r y) y * exp (b y - L (r y)))) ≤ T.payoff i (fun _ D => F D) L := by
  induction T generalizing L with
  | leaf y =>
    simp only [payoff, prob, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact le_trans (by linarith only [add_one_le_exp (b y - L (r y))])
      (dom y L)
  | ask C next ih =>
    rw [payoff]
    refine le_trans ?_ ((C.row i).mono fun z => ih z (fun j => L j + C.step i z j))
    rw [Law.mean_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro y _
    rw [prob, prob, Law.sub, Law.mul_const, transport]

/-- Choose the terminal test to be the log ratio of answer probabilities. -/
theorem selector_le_payoff (T : Tree ρ ι Y) (hp : ∀ j y, 0 < T.prob j y) (i : ι)
    (r : Y → ι) (F : (ι → ℝ) → ℝ) (c : ℝ) (dom : ∀ y (D : ι → ℝ), D (r y) - c ≤ F D) :
    (∑ y, T.prob i y * log (T.prob i y / T.prob (r y) y)) - c ≤
      T.payoff i (fun _ D => F D) (fun _ => 0) := by
  let b (y : Y) := log (T.prob i y / T.prob (r y) y)
  have key := T.terminal_bound i r b (fun _ => 0) F c dom
  have cancel (y : Y) : T.prob (r y) y * exp (b y - 0) = T.prob i y := by
    dsimp only [b]
    rw [sub_zero,
      exp_log (div_pos (hp i y) (hp (r y) y)), mul_div_cancel₀ _ (hp (r y) y).ne']
  simp only [cancel, mul_sub, mul_add, mul_one, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, T.prob_total, one_mul] at key
  change (∑ y, T.prob i y * b y) - c ≤ _
  linarith only [key]

/-- The fixed-rival KL lower bound has no smoothing penalty. -/
theorem fixed_rival_bound (T : Tree ρ ι Y) (hr : 0 < ρ)
    (hp : ∀ j y, 0 < T.prob j y) (i j : ι) :
    (∑ y, T.prob i y * log (T.prob i y / T.prob j y)) ≤ J ρ * T.cost i := by
  have lo := T.selector_le_payoff hp i (fun _ => j) (fun D => D j) 0
    (fun _ _ => (sub_zero _).le)
  have hi := T.payoff_le i (fun D => D j) (fun _ => 0) (fun C D => by
    simpa only [add_sub_cancel_left] using C.kl_le hr i j)
  simpa only [sub_zero, zero_add] using lo.trans hi

/-- Select the rival after decoding the answer. Different transcripts
with the same answer need not have the same likelihood ratios. -/
theorem selector_bound (T : Tree ρ ι Y) (hr : 0 < ρ)
    (hp : ∀ j y, 0 < T.prob j y) (i : ι) (r : Y → ι) :
    (∑ y, T.prob i y * log (T.prob i y / T.prob (r y) y)) -
      log (Fintype.card ι) / alpha ρ ≤ J ρ * T.cost i := by
  letI : Nonempty ι := ⟨i⟩
  refine (T.selector_le_payoff hp i r (V (alpha ρ)) _
    (fun y D => coordinate_le (alpha_pos hr) D (r y))).trans ?_
  simpa only [V_zero, zero_add] using T.potential_bound hr i (fun _ => 0)

/-- Finite-tree version of the lower estimate with the maximum inside
the expectation. Positivity refers to the final answer laws. -/
theorem answer_rival_bound [Nonempty ι] (T : Tree ρ ι Y) (hr : 0 < ρ)
    (hp : ∀ j y, 0 < T.prob j y) (i : ι) :
    (∑ y, T.prob i y * Finset.univ.sup' Finset.univ_nonempty
      (fun j => log (T.prob i y / T.prob j y))) -
      log (Fintype.card ι) / alpha ρ ≤ J ρ * T.cost i := by
  have h (y : Y) := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j => log (T.prob i y / T.prob j y))
  choose r _ he using h
  simp only [he]
  exact T.selector_bound hr hp i r

end Tree

/-! ### Failure under a bound relative only to one row -/

/-- A test for strict failure of a proposed upper bound on V. -/
theorem lt_V [Nonempty ι] {a t : ℝ} (ha : 0 < a) (x : ι → ℝ)
    (h : (Fintype.card ι : ℝ) < ∑ j, exp (a * x j - t * a)) : t < V a x := by
  have hc : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast (Fintype.card_pos (α := ι))
  rw [V, lt_div_iff ha, lt_log_iff_exp_lt (div_pos (Z_pos _ _) hc), lt_div_iff hc, mul_comm]
  simp only [exp_sub, ← Finset.sum_div] at h
  exact (lt_div_iff (exp_pos _)).mp h

namespace Counterexample

/-- The reference row is uniform. Each rival doubles one entry and halves the rest. -/
def p : Option (Fin 3) → Fin 3 → ℝ
  | none, _ => 1 / 3
  | some j, y => if j = y then 2 / 3 else 1 / 6

private theorem sum_spike (y : Fin 3) (a b : ℝ) :
    (∑ j : Fin 3, if j = y then a else b) = a + 2 * b := by
  have split_term (j : Fin 3) : (if j = y then a else b) =
      (if j = y then a - b else 0) + b := by split <;> ring
  simp only [split_term, Finset.sum_add_distrib]
  simp
  ring

-- Four tangent factors suffice to separate the exact moment from 4.
private theorem fourth {x : ℝ} (hx : -4 ≤ x) : (x / 4 + 1) ^ 4 ≤ exp x := by
  have h := pow_le_pow_left (by linarith : 0 ≤ x / 4 + 1) (add_one_le_exp _) 4
  rw [← exp_nat_mul, show (↑(4 : ℕ) : ℝ) * (x / 4) = x by push_cast; ring] at h
  exact h

private theorem moment (y : Fin 3) :
    4 < ∑ j, exp (alpha (log 2) * log (p none y / p j y) - J (log 2) * alpha (log 2)) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hb : beta (log 2) = 1 / 3 := by rw [beta_eq, exp_log (by norm_num)]; norm_num
  -- After centering at J, the four exponents are -1/9, -4/9, 2/9 and 2/9.
  have h₁ : alpha (log 2) * log 2 = 1 / 3 := by rw [alpha, div_mul_cancel₀ _ hl.ne', hb]
  have h₂ : J (log 2) * alpha (log 2) = 1 / 9 := by
    rw [J, mul_comm _ (beta _), mul_assoc, mul_comm (log 2), h₁, hb]
    norm_num
  have term (j : Fin 3) :
      exp (alpha (log 2) * log (p none y / p (some j) y) - 1 / 9) =
        if j = y then exp (-4 / 9) else exp (2 / 9) := by
    by_cases e : j = y
    · simp only [p, if_pos e, show (1 / 3 : ℝ) / (2 / 3) = 2⁻¹ by norm_num,
        log_inv, mul_neg, h₁]
      norm_num
    · simp only [p, if_neg e, show (1 / 3 : ℝ) / (1 / 6) = 2 by norm_num, h₁]
      norm_num
  simp only [h₂, Fintype.sum_option, term, sum_spike]
  rw [div_self (by norm_num [p] : p none y ≠ 0), log_one, mul_zero, zero_sub, ← neg_div]
  linarith only [fourth (show (-4 : ℝ) ≤ -1 / 9 by norm_num),
    fourth (show (-4 : ℝ) ≤ -4 / 9 by norm_num), fourth (show (-4 : ℝ) ≤ 2 / 9 by norm_num)]

/-- Bounding only the two ratios involving the reference row does not suffice,
even with the self-coordinate included, on the very first call. -/
theorem reference_only_fails :
    0 < log 2 ∧
    (∀ j y, 0 < p j y) ∧ (∀ j, ∑ y, p j y = 1) ∧
    (∀ j y, p j y ≤ exp (log 2) * p none y ∧ p none y ≤ exp (log 2) * p j y) ∧
    (∃ j k y, exp (log 2) * p k y < p j y) ∧
    J (log 2) < ∑ y, p none y *
      (V (alpha (log 2)) (fun j => log (p none y / p j y)) -
        V (alpha (log 2)) (fun _ : Option (Fin 3) => 0)) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨hl, ?_, ?_, ?_, ⟨some 0, some 1, 0, ?_⟩, ?_⟩
  · rintro (_ | j) y
    · norm_num [p]
    · by_cases h : j = y <;> norm_num [p, h]
  · rintro (_ | j)
    · norm_num [p]
    · have he (y : Fin 3) : p (some j) y = (if y = j then 2 / 3 else 1 / 6) := by
        simp only [p, eq_comm]
      simp only [he, sum_spike]
      norm_num
  · rintro (_ | j) y <;> rw [exp_log (by norm_num : (0 : ℝ) < 2)]
    · norm_num [p]
    · by_cases h : j = y <;> norm_num [p, h]
  · rw [exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num [p]
  · have h (y : Fin 3) : J (log 2) <
        V (alpha (log 2)) (fun j => log (p none y / p j y)) := by
      apply lt_V (alpha_pos hl)
      simpa using moment y
    calc
      _ = ∑ y : Fin 3, p none y * J (log 2) := by simp [p]
      _ < _ := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro y _
        rw [V_zero, sub_zero]
        exact mul_lt_mul_of_pos_left (h y) (by norm_num [p])

end Counterexample

end WeakDrift

#print axioms WeakDrift.Law.pointwise
#print axioms WeakDrift.weighted_drift
#print axioms WeakDrift.potential_drift
#print axioms WeakDrift.smoothMax_drift
#print axioms WeakDrift.Counterexample.reference_only_fails
#print axioms WeakDrift.Tree.potential_bound
#print axioms WeakDrift.Tree.fixed_rival_bound
#print axioms WeakDrift.Tree.answer_rival_bound
