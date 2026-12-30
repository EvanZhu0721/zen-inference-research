import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Conditional sign walk in §3 of Two Arrivals

The interior is 1, ..., m. The barriers are 0 and m+1. A fresh positive sign
moves right. The saved sign chooses the starting cell and is *not* a step.
All probabilities here are conditional on activation and on a fixed width.
-/

noncomputable section
open Filter
open scoped Topology

namespace UASign

/-- Conditional sign probabilities, shared by the saved sign and every new step. -/
structure Law where
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  total : a + b = 1

namespace Law
variable (p : Law)

def drift : ℝ := p.a - p.b

/-- Product weights on all length-n words. True means a positive sign. -/
def average : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => p.a * average n (fun w => f (true :: w)) +
              p.b * average n (fun w => f (false :: w))

lemma average_const (n : ℕ) (c : ℝ) : p.average n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [average, ih, ← add_mul, p.total, one_mul]

lemma average_shift (n : ℕ) (c : ℝ) (f : List Bool → ℝ) :
    p.average n (fun w => c + f w) = c + p.average n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [average, average, ih, ih]
    linear_combination c * p.total

end Law

inductive Metric
  | right | left | steps

def Metric.edge : Metric → ℕ → ℝ
  | .right, 0 => 0
  | .right, _ + 1 => 1
  | .left, 0 => 1
  | .left, _ + 1 => 0
  | .steps, _ => 0

def Metric.rate : Metric → ℝ
  | .steps => 1
  | _ => 0

/-- Read a finite sign word until absorption or exhaustion. At an interior
cutoff neither exit is credited. Steps count only consumed signs. -/
def observe (m : ℕ) (q : Metric) : List Bool → ℕ → ℝ
  | [], i => if 0 < i ∧ i ≤ m then 0 else q.edge i
  | s :: w, i => if 0 < i ∧ i ≤ m then
      q.rate + observe m q w (if s then i+1 else i-1)
    else q.edge i

namespace Law
variable (p : Law)

def trial (m : ℕ) (q : Metric) (n i : ℕ) : ℝ :=
  p.average n (fun w => observe m q w i)

lemma trial_edge (m : ℕ) (q : Metric) (n i : ℕ) (hi : ¬ (0 < i ∧ i ≤ m)) :
    p.trial m q n i = q.edge i := by
  have he : ∀ w, observe m q w i = q.edge i := by
    intro w
    cases w <;> simp only [observe, if_neg hi]
  unfold trial
  simp only [he, average_const]

lemma trial_zero (m : ℕ) (q : Metric) (i : ℕ) (hi : 0 < i ∧ i ≤ m) :
    p.trial m q 0 i = 0 := by
  simp only [trial, average, observe, if_pos hi]

lemma trial_succ (m : ℕ) (q : Metric) (n i : ℕ) (hi : 0 < i ∧ i ≤ m) :
    p.trial m q (n+1) i = q.rate +
      p.a * p.trial m q n (i+1) + p.b * p.trial m q n (i-1) := by
  unfold trial
  rw [average]
  simp only [observe, if_pos hi, ↓reduceIte, Bool.false_eq_true, average_shift]
  linear_combination q.rate * p.total

lemma trial_mono (m : ℕ) (q : Metric) (i : ℕ) :
    Monotone (fun n => p.trial m q n i) := by
  apply monotone_nat_of_le_succ
  intro n
  dsimp only
  induction n generalizing i with
  | zero =>
    by_cases hi : 0 < i ∧ i ≤ m
    · rw [p.trial_zero m q i hi, p.trial_succ m q 0 i hi]
      have h : ∀ j, 0 ≤ p.trial m q 0 j := by
        intro j
        by_cases hj : 0 < j ∧ j ≤ m
        · rw [p.trial_zero m q j hj]
        · rw [p.trial_edge m q 0 j hj]
          cases q <;> cases j <;> simp [Metric.edge]
      have hr : 0 ≤ q.rate := by cases q <;> simp [Metric.rate]
      exact add_nonneg (add_nonneg hr (mul_nonneg p.ha (h _))) (mul_nonneg p.hb (h _))
    · rw [p.trial_edge m q 0 i hi, p.trial_edge m q 1 i hi]
  | succ n ih =>
    by_cases hi : 0 < i ∧ i ≤ m
    · rw [p.trial_succ m q (n+1) i hi, p.trial_succ m q n i hi]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) p.ha))
        (mul_le_mul_of_nonneg_left (ih _) p.hb)
    · rw [p.trial_edge m q (n+1) i hi, p.trial_edge m q (n+2) i hi]

/- Square the distance from the barrier opposite the drift. Its conditional
increase is at least one, even at zero drift. This single bound works for
both exit indicators and the truncated duration. -/
private def pivot (m : ℕ) : ℝ := if p.b ≤ p.a then 0 else (m : ℝ) + 1

private def budget (m i : ℕ) : ℝ :=
  1 + ((m : ℝ) + 1)^2 - ((i : ℝ) - p.pivot m)^2

private lemma budget_one (m i : ℕ) (hi : i ≤ m+1) : 1 ≤ p.budget m i := by
  have h : (i : ℝ) ≤ m + 1 := by exact_mod_cast hi
  unfold budget pivot
  split
  · nlinarith
  · nlinarith

private lemma budget_drop (m i : ℕ) (hi : 0 < i ∧ i ≤ m) :
    1 + p.a * p.budget m (i+1) + p.b * p.budget m (i-1) ≤ p.budget m i := by
  have hd : 0 ≤ (p.a - p.b) * ((i : ℝ) - p.pivot m) := by
    unfold pivot
    split
    · rename_i h
      exact mul_nonneg (sub_nonneg.mpr h) (by simp)
    · rename_i h
      have he : (i : ℝ) ≤ m := by exact_mod_cast hi.2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have he : 1 + p.a * p.budget m (i+1) + p.b * p.budget m (i-1) =
      p.budget m i - 2 * ((p.a - p.b) * ((i : ℝ) - p.pivot m)) := by
    unfold budget
    rw [Nat.cast_add, Nat.cast_sub hi.1, Nat.cast_one]
    linear_combination ((m + 1 : ℝ)^2 - (i - p.pivot m : ℝ)^2) * p.total
  linarith only [he, hd]

lemma trial_bounded (m : ℕ) (q : Metric) (i : ℕ) (hi : i ≤ m+1) :
    BddAbove (Set.range (fun n => p.trial m q n i)) := by
  refine ⟨p.budget m i, ?_⟩
  rintro _ ⟨n, rfl⟩
  change p.trial m q n i ≤ p.budget m i
  induction n generalizing i with
  | zero =>
    apply le_trans _ (p.budget_one m i hi)
    by_cases h : 0 < i ∧ i ≤ m
    · rw [p.trial_zero m q i h]
      exact zero_le_one
    · rw [p.trial_edge m q 0 i h]
      cases q <;> cases i <;> simp [Metric.edge]
  | succ n ih =>
    by_cases h : 0 < i ∧ i ≤ m
    · rw [p.trial_succ m q n i h]
      have hr : q.rate ≤ 1 := by cases q <;> simp [Metric.rate]
      apply le_trans _ (p.budget_drop m i h)
      exact add_le_add (add_le_add hr (mul_le_mul_of_nonneg_left (ih (i+1) (by omega)) p.ha))
        (mul_le_mul_of_nonneg_left (ih (i-1) (by omega)) p.hb)
    · rw [p.trial_edge m q (n+1) i h]
      apply le_trans _ (p.budget_one m i hi)
      cases q <;> cases i <;> simp [Metric.edge]

/-- Infinite-horizon value defined solely from finite words. -/
def value (m : ℕ) (q : Metric) (i : ℕ) : ℝ := ⨆ n, p.trial m q n i

theorem trial_tendsto (m : ℕ) (q : Metric) (i : ℕ) (hi : i ≤ m+1) :
    Tendsto (fun n => p.trial m q n i) atTop (𝓝 (p.value m q i)) :=
  tendsto_atTop_ciSup (p.trial_mono m q i) (p.trial_bounded m q i hi)

lemma value_edge (m : ℕ) (q : Metric) (i : ℕ) (hi : ¬ (0 < i ∧ i ≤ m)) :
    p.value m q i = q.edge i := by
  simp only [value, p.trial_edge m q _ i hi, ciSup_const]

/-- The first-step equation follows by taking limits in the word calculation. -/
theorem value_rec (m : ℕ) (q : Metric) (i : ℕ) (hi : i < m) :
    p.value m q (i+1) = q.rate +
      p.a * p.value m q (i+2) + p.b * p.value m q i := by
  have hl := (p.trial_tendsto m q (i+1) (by omega)).comp (tendsto_add_atTop_nat 1)
  have hr := ((tendsto_const_nhds (x := q.rate)).add
    ((p.trial_tendsto m q (i+2) (by omega)).const_mul p.a)).add
    ((p.trial_tendsto m q i (by omega)).const_mul p.b)
  apply tendsto_nhds_unique hl
  apply hr.congr'
  apply eventually_of_forall
  intro n
  exact (p.trial_succ m q n (i+1) ⟨by omega, hi⟩).symm

/-! ## Finite interval algebra -/

/-- Interior first-step equations with constant running reward r. -/
def Rec (m : ℕ) (r : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ i, i < m → f (i+1) = r + p.a * f (i+2) + p.b * f i

lemma value_solves (m : ℕ) (q : Metric) :
    p.Rec m q.rate (p.value m q) := p.value_rec m q

/-- The current loses exactly r per interior cell. -/
theorem current {m : ℕ} {r : ℝ} {f : ℕ → ℝ} (h : p.Rec m r f) :
    p.a * f (m+1) - p.b * f m = p.a * f 1 - p.b * f 0 - m * r := by
  induction m with
  | zero => simp
  | succ n ih =>
    have he := ih (fun i hi => h i (by omega))
    rw [Nat.cast_succ]
    linear_combination he - h n (by omega) - f (n+1) * p.total

/-- S_m = a^m + a^(m-1)b + ... + b^m. No ratios at a=b or at the endpoints. -/
def denom : ℕ → ℝ
  | 0 => 1
  | n+1 => p.a * denom n + p.b^(n+1)

lemma denom_flip (n : ℕ) : p.denom (n+1) = p.a^(n+1) + p.b * p.denom n := by
  induction n with
  | zero => simp [denom, add_comm]
  | succ n ih =>
    rw [denom, pow_succ p.a (n+1), pow_succ p.b (n+1)]
    have he : p.denom (n+1) = p.a * p.denom n + p.b^(n+1) := by rw [denom]
    linear_combination p.a * ih - p.b * he

lemma denom_bounds (n : ℕ) : p.a^n ≤ p.denom n ∧ p.b^n ≤ p.denom n := by
  induction n with
  | zero => simp [denom]
  | succ n ih =>
    have h : 0 ≤ p.denom n := (pow_nonneg p.ha _).trans ih.1
    constructor
    · rw [p.denom_flip]
      exact le_add_of_nonneg_right (mul_nonneg p.hb h)
    · rw [denom]
      exact le_add_of_nonneg_left (mul_nonneg p.ha h)

lemma denom_pos (m : ℕ) : 0 < p.denom m := by
  rcases lt_or_ge 0 p.a with h | h
  · exact (pow_pos h m).trans_le (p.denom_bounds m).1
  · have hb : 0 < p.b := by linarith [p.total]
    exact (pow_pos hb m).trans_le (p.denom_bounds m).2

/-- Solve for the last increment without dividing by either step probability. -/
theorem last_difference {m : ℕ} {f : ℕ → ℝ} (h : p.Rec m 0 f) :
    p.denom m * (f (m+1) - f m) = p.b^m * (f (m+1) - f 0) := by
  induction m with
  | zero => simp [denom]
  | succ n ih =>
    have he := ih (fun i hi => h i (by omega))
    have hd : p.a * (f (n+2) - f (n+1)) = p.b * (f (n+1) - f n) := by
      linear_combination - h n (by omega) - f (n+1) * p.total
    rw [denom, pow_succ]
    linear_combination p.denom n * hd + p.b * he

/-- Interpolation from the two boundary values for any solution and any cell.
Multiplying by S_n lets the induction cross deterministic biases as well. -/
theorem interpolate {m : ℕ} {f : ℕ → ℝ} (h : p.Rec m 0 f) (i : ℕ) (hi : i ≤ m) :
    p.denom m * (f (i+1) - f 0) =
      p.a^(m-i) * p.denom i * (f (m+1) - f 0) := by
  induction m with
  | zero =>
    have : i = 0 := by omega
    simp [this]
  | succ n ih =>
    by_cases he : i = n+1
    · simp [he]
    have hin : i ≤ n := by omega
    have hi' := ih (fun j hj => h j (by omega)) hin
    have hstep : p.denom (n+1) * (f (n+1) - f 0) =
        p.a * p.denom n * (f (n+2) - f 0) := by
      have hd := p.last_difference h
      rw [denom] at hd ⊢
      linear_combination -hd
    apply mul_left_cancel₀ (p.denom_pos n).ne'
    rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]
    linear_combination p.denom (n+1) * hi' + (p.a^(n-i) * p.denom i) * hstep

/-- Both exit probabilities at each positive cell, including the upper boundary. -/
theorem exits (m i : ℕ) (hi : i ≤ m) :
    p.value m .right (i+1) = p.a^(m-i) * p.denom i / p.denom m ∧
    p.value m .left (i+1) = 1 - p.a^(m-i) * p.denom i / p.denom m := by
  have hr := p.interpolate (m := m) (f := p.value m .right) (p.value_solves m .right) i hi
  have hl := p.interpolate (m := m) (f := p.value m .left) (p.value_solves m .left) i hi
  simp only [p.value_edge m _ 0 (by omega), p.value_edge m _ (m+1) (by omega),
    Metric.edge, sub_zero, mul_one, zero_sub, mul_neg, neg_mul] at hr hl
  constructor
  · rw [eq_div_iff (p.denom_pos m).ne', mul_comm]
    exact hr
  · have h : 1 - p.value m .left (i+1) = p.a^(m-i) * p.denom i / p.denom m := by
      rw [eq_div_iff (p.denom_pos m).ne']
      linear_combination -hl
    linarith only [h]

theorem absorption (m i : ℕ) (hi : i ≤ m+1) :
    p.value m .right i + p.value m .left i = 1 := by
  cases i with
  | zero => simp [p.value_edge m _ 0 (by omega), Metric.edge]
  | succ i =>
    rw [(p.exits m i (by omega)).1, (p.exits m i (by omega)).2]
    ring

/-! ## Saved-sign experiment -/

/-- Pass probabilities for forced + and − entries, even if one has zero mass. -/
theorem pass_rates (m : ℕ) :
    p.value m .right 1 = p.a^m / p.denom m ∧
    p.value m .left m = p.b^m / p.denom m := by
  constructor
  · simpa [denom] using (p.exits m 0 (Nat.zero_le _)).1
  · have h := p.last_difference (m := m) (f := p.value m .left) (p.value_solves m .left)
    rw [p.value_edge m .left (m+1) (by omega), p.value_edge m .left 0 (by omega),
      Metric.edge, Metric.edge] at h
    rw [eq_div_iff (p.denom_pos m).ne']
    linear_combination -h

/-- Joint mass of a saved + and a right exit. -/
def plus (m : ℕ) : ℝ := p.a * p.value m .right 1

/-- Joint mass of a saved − and a left exit. -/
def minus (m : ℕ) : ℝ := p.b * p.value m .left m

def excess (m : ℕ) : ℝ := p.plus m + p.minus m - |p.drift|

def further (m : ℕ) : ℝ :=
  p.a * p.value m .steps 1 + p.b * p.value m .steps m

theorem fluxes (m : ℕ) :
    p.plus m = p.a^(m+1) / p.denom m ∧ p.minus m = p.b^(m+1) / p.denom m := by
  unfold plus minus
  rw [(p.pass_rates m).1, (p.pass_rates m).2, pow_succ', pow_succ',
    mul_div_assoc, mul_div_assoc]
  exact ⟨rfl, rfl⟩

/-- Net flux is the conditional sign mean. This uses current conservation,
independently of the explicit denominator formula. -/
theorem flux_difference (m : ℕ) : p.plus m - p.minus m = p.drift := by
  have hc := p.current (p.value_solves m .right)
  rw [p.value_edge m .right (m+1) (by omega), p.value_edge m .right 0 (by omega),
    Metric.edge, Metric.edge, Metric.rate] at hc
  unfold plus minus drift
  linear_combination -hc - p.b * p.absorption m m (by omega)

/-- The average over the saved sign pays *exactly* one extra sign per cell. -/
theorem further_eq (m : ℕ) : p.further m = (m : ℝ) := by
  have hc := p.current (p.value_solves m .steps)
  rw [p.value_edge m .steps (m+1) (by omega), p.value_edge m .steps 0 (by omega),
    Metric.edge, Metric.edge, Metric.rate] at hc
  unfold further
  linear_combination -hc

theorem excess_twice_reverse (m : ℕ) :
    p.excess m = 2 * min (p.plus m) (p.minus m) := by
  unfold excess
  rw [← p.flux_difference m]
  rcases le_total (p.plus m) (p.minus m) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

lemma min_quotients (m n : ℕ) :
    min (p.a^n / p.denom m) (p.b^n / p.denom m) = (min p.a p.b)^n / p.denom m := by
  rcases le_total p.a p.b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right
      (pow_le_pow_left p.ha h n) (p.denom_pos m).le)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right
      (pow_le_pow_left p.hb h n) (p.denom_pos m).le)]

/-- The conditional pass rate against the drift, before weighting the entry. -/
def reversePass (m : ℕ) : ℝ := min (p.value m .right 1) (p.value m .left m)

theorem reverse_exact (m : ℕ) :
    p.reversePass m = (min p.a p.b)^m / p.denom m := by
  rw [reversePass, (p.pass_rates m).1, (p.pass_rates m).2, p.min_quotients]

theorem excess_exact (m : ℕ) :
    p.excess m = 2 * (min p.a p.b)^(m+1) / p.denom m := by
  rw [p.excess_twice_reverse, (p.fluxes m).1, (p.fluxes m).2, p.min_quotients, mul_div_assoc]

lemma min_mass : 2 * min p.a p.b = 1 - |p.drift| := by
  unfold drift
  rcases le_total p.a p.b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [p.total]
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [p.total]

lemma max_mass : 2 * max p.a p.b = 1 + |p.drift| := by
  unfold drift
  rcases le_total p.a p.b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [p.total]
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [p.total]

lemma denom_min (m : ℕ) :
    ((m : ℝ) + 1) * (min p.a p.b)^m ≤ p.denom m := by
  induction m with
  | zero => simp [denom]
  | succ n ih =>
    have hs := le_min p.ha p.hb
    rw [Nat.cast_succ, denom]
    calc
      _ = min p.a p.b * (((n : ℝ) + 1) * (min p.a p.b)^n) + (min p.a p.b)^(n+1) := by
        rw [pow_succ]
        ring
      _ ≤ _ := add_le_add
        (mul_le_mul (min_le_left _ _) ih
          (mul_nonneg (by positivity) (pow_nonneg hs _)) p.ha)
        (pow_le_pow_left hs (min_le_right _ _) _)

theorem excess_factor (m : ℕ) :
    p.excess m = (1 - |p.drift|) * p.reversePass m := by
  rw [p.excess_exact, p.reverse_exact, ← p.min_mass, pow_succ', ← mul_assoc, mul_div_assoc]

theorem reverse_uniform (m : ℕ) : p.reversePass m ≤ 1 / ((m : ℝ) + 1) := by
  have hw : 0 < (m : ℝ) + 1 := by positivity
  rw [p.reverse_exact, div_le_div_iff (p.denom_pos m) hw, one_mul, mul_comm]
  exact p.denom_min m

lemma excess_le_reverse (m : ℕ) : p.excess m ≤ p.reversePass m := by
  have hr : 0 ≤ p.reversePass m := by
    rw [p.reverse_exact]
    exact div_nonneg (pow_nonneg (le_min p.ha p.hb) _) (p.denom_pos m).le
  rw [p.excess_factor]
  exact mul_le_of_le_one_left hr (sub_le_self _ (abs_nonneg _))

/-- Sharp uniform bound, attained by a fair sign. -/
theorem excess_sharp (m : ℕ) : p.excess m ≤ 1 / ((m : ℝ) + 1) :=
  (p.excess_le_reverse m).trans (p.reverse_uniform m)

lemma denom_fair (h : p.a = p.b) (m : ℕ) : p.denom m = ((m : ℝ) + 1) * p.a^m := by
  induction m with
  | zero => simp [denom]
  | succ n ih =>
    rw [denom, ih, ← h, Nat.cast_succ, pow_succ]
    ring

/-- The two forced entries have equal pass probability in a fair walk. -/
theorem fair_pass (h : p.a = p.b) (m : ℕ) :
    p.value m .right 1 = 1 / ((m : ℝ) + 1) ∧ p.value m .left m = 1 / ((m : ℝ) + 1) := by
  rw [(p.pass_rates m).1, (p.pass_rates m).2, ← h]
  have hw : 0 < (m : ℝ) + 1 := by positivity
  have he : p.a^m / p.denom m = 1 / ((m : ℝ) + 1) := by
    rw [div_eq_div_iff (p.denom_pos m).ne' hw.ne', p.denom_fair h]
    ring
  exact ⟨he, he⟩

theorem fair_attains (h : p.a = p.b) (m : ℕ) : p.excess m = 1 / ((m : ℝ) + 1) := by
  unfold excess plus minus drift
  rw [(p.fair_pass h m).1, (p.fair_pass h m).2, ← add_mul, p.total, h,
    sub_self, abs_zero, sub_zero, one_mul]

lemma denom_max (m : ℕ) : (max p.a p.b)^m ≤ p.denom m := by
  rcases le_total p.a p.b with h | h
  · rw [max_eq_right h]
    exact (p.denom_bounds m).2
  · rw [max_eq_left h]
    exact (p.denom_bounds m).1

/-- Conditional geometric bound for either direction of the drift. -/
theorem reverse_geometric (m : ℕ) :
    p.reversePass m ≤ ((1 - |p.drift|) / (1 + |p.drift|))^m := by
  let c := (1 - |p.drift|) / (1 + |p.drift|)
  have hs := le_min p.ha p.hb
  have hc : 0 ≤ c := by
    dsimp only [c]
    rw [← p.min_mass]
    exact div_nonneg (mul_nonneg (by norm_num) hs) (by positivity)
  have hratio : min p.a p.b = c * max p.a p.b := by
    have he : c * (1 + |p.drift|) = 1 - |p.drift| :=
      div_mul_cancel₀ _ (by positivity : 1 + |p.drift| ≠ 0)
    rw [← p.max_mass, ← p.min_mass] at he
    linarith only [he]
  rw [p.reverse_exact, div_le_iff (p.denom_pos m), hratio, mul_pow]
  exact mul_le_mul_of_nonneg_left (p.denom_max m) (pow_nonneg hc m)

/-- The prefactor accounts for the saved minority sign and the factor two. -/
theorem excess_geometric (m : ℕ) :
    p.excess m ≤ (1 - |p.drift|) * ((1 - |p.drift|) / (1 + |p.drift|))^m := by
  rw [p.excess_factor]
  apply mul_le_mul_of_nonneg_left (p.reverse_geometric m)
  rw [← p.min_mass]
  exact mul_nonneg (by norm_num) (le_min p.ha p.hb)

/-- Exact zero error for a deterministic sign. -/
theorem deterministic (m : ℕ) (h : |p.drift| = 1) : p.excess m = 0 := by
  have hz : min p.a p.b = 0 := by linarith [p.min_mass]
  rw [p.excess_exact, hz, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div]

theorem reverse_strong (m : ℕ) (h : 1 / 4 ≤ |p.drift|) :
    p.reversePass m ≤ (3 / 5 : ℝ)^m := by
  have hs : 0 ≤ 1 - |p.drift| := by
    rw [← p.min_mass]
    exact mul_nonneg (by norm_num) (le_min p.ha p.hb)
  have hd : 0 < 1 + |p.drift| := by positivity
  have hr : (1 - |p.drift|) / (1 + |p.drift|) ≤ 3 / 5 := by
    rw [div_le_iff hd]
    linarith
  have hn := div_nonneg hs hd.le
  exact (p.reverse_geometric m).trans (pow_le_pow_left hn hr m)

theorem excess_strong (m : ℕ) (h : 1 / 4 ≤ |p.drift|) :
    p.excess m ≤ (3 / 5 : ℝ)^m :=
  (p.excess_le_reverse m).trans (p.reverse_strong m h)

/-- Equation (6) and its strong-drift refinement. Width zero has no 1/m claim. -/
theorem section_three (m : ℕ) (hm : 0 < m) :
    p.plus m - p.minus m = p.drift ∧
    p.excess m ≤ 1 / (m : ℝ) ∧
    p.further m = (m : ℝ) ∧
    (1 / 4 ≤ |p.drift| → p.excess m ≤ (3 / 5 : ℝ)^m) := by
  refine ⟨p.flux_difference m, ?_, p.further_eq m, p.excess_strong m⟩
  exact le_trans (p.excess_sharp m)
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr hm) (le_add_of_nonneg_right zero_le_one))

/-! ## From a saved sign and a finite suffix to the three statistics -/

end Law

lemma observe_binary (q : Metric) (hq : q.rate = 0) (m : ℕ) (w : List Bool) (i : ℕ) :
    observe m q w i = 0 ∨ observe m q w i = 1 := by
  have edge : ∀ j, q.edge j = 0 ∨ q.edge j = 1 := by
    intro j
    cases q <;> cases j <;> simp [Metric.edge]
  induction w generalizing i with
  | nil =>
    by_cases hi : 0 < i ∧ i ≤ m
    · simp only [observe, if_pos hi, true_or]
    · simpa only [observe, if_neg hi] using edge i
  | cons s w ih =>
    by_cases hi : 0 < i ∧ i ≤ m
    · simp only [observe, if_pos hi, hq, zero_add]
      apply ih
    · simpa only [observe, if_neg hi] using edge i

/-- The first letter is the saved sign. An unresolved prefix pays zero. -/
def output (m : ℕ) : List Bool → ℝ
  | [] => 0
  | true :: w => observe m .right w 1
  | false :: w => -observe m .left w m

def spent (m : ℕ) : List Bool → ℝ
  | [] => 0
  | true :: w => observe m .steps w 1
  | false :: w => observe m .steps w m

theorem output_range (m : ℕ) (w : List Bool) :
    output m w = -1 ∨ output m w = 0 ∨ output m w = 1 := by
  cases w with
  | nil => simp [output]
  | cons s w =>
    cases s with
    | true => exact Or.inr (observe_binary .right rfl m w 1)
    | false =>
      rw [output]
      rcases observe_binary .left rfl m w m with h | h <;> simp [h]

namespace Law
variable (p : Law)

lemma average_neg (n : ℕ) (f : List Bool → ℝ) :
    p.average n (fun w => -f w) = -p.average n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [average, average, ih, ih]
    ring

/-- Expectations on length-(n+1) product words, with exactly one saved sign.
No unbounded stopping rule is assumed in any of the three limits. -/
theorem word_limits (m : ℕ) :
    Tendsto (fun n => p.average (n+1) (output m)) atTop (𝓝 p.drift) ∧
    Tendsto (fun n => p.average (n+1) (fun w => |output m w|)) atTop
      (𝓝 (|p.drift| + p.excess m)) ∧
    Tendsto (fun n => p.average (n+1) (spent m)) atTop (𝓝 (m : ℝ)) := by
  have hr := (p.trial_tendsto m .right 1 (by omega)).const_mul p.a
  have hl := (p.trial_tendsto m .left m (by omega)).const_mul p.b
  have he : |p.drift| + p.excess m = p.plus m + p.minus m := by unfold excess; ring
  rw [he, ← p.flux_difference m, ← p.further_eq m]
  refine ⟨(hr.sub hl).congr' ?_, (hr.add hl).congr' ?_, ?_⟩
  · apply eventually_of_forall
    intro n
    simp only [average, output, average_neg, trial, mul_neg, sub_eq_add_neg]
  · have ha (q : Metric) (hq : q.rate = 0) (w : List Bool) (i : ℕ) :
        |observe m q w i| = observe m q w i := by
      rcases observe_binary q hq m w i with h | h <;> simp [h]
    apply eventually_of_forall
    intro n
    simp only [average, output, abs_neg, ha .right rfl, ha .left rfl, trial]
  · have h₁ := (p.trial_tendsto m .steps 1 (by omega)).const_mul p.a
    have h₂ := (p.trial_tendsto m .steps m (by omega)).const_mul p.b
    apply (h₁.add h₂).congr'
    apply eventually_of_forall
    intro n
    rfl

/-- Any common width mixture preserves the original difference in mark masses.
For the probability interpretation, ρ is the activation probability and π
is the nonnegative conditional width law. The identity is linear in both. -/
theorem activated_mean (ρ : ℝ) {π : ℕ → ℝ} (hπ : HasSum π 1) :
    HasSum (fun m => π m * (ρ * p.plus m - ρ * p.minus m)) (ρ * p.a - ρ * p.b) := by
  simp_rw [← mul_sub, p.flux_difference]
  simpa only [one_mul, drift] using hπ.mul_right (ρ * p.drift)

/-- Counterexample family. With fair signs, let the saved + select u and
the saved − select v. Any unequal widths introduce bias. -/
theorem sign_dependent_width (h : p.a = p.b) (u v : ℕ) :
    p.plus u - p.minus v = p.drift ↔ u = v := by
  have ha : 0 < p.a := by linarith [p.total]
  have hu : 0 < (u : ℝ) + 1 := by positivity
  have hv : 0 < (v : ℝ) + 1 := by positivity
  rw [plus, minus, (p.fair_pass h u).1, (p.fair_pass h v).2, drift,
    ← h, sub_self, sub_eq_zero, mul_right_inj' ha.ne', div_eq_div_iff hu.ne' hv.ne',
    one_mul, one_mul, add_left_inj, Nat.cast_inj, eq_comm]

end Law
end UASign

/- Dependency audit for the results used in the report. -/
#print axioms UASign.Law.trial_tendsto
#print axioms UASign.Law.value_rec
#print axioms UASign.Law.current
#print axioms UASign.Law.last_difference
#print axioms UASign.Law.interpolate
#print axioms UASign.Law.exits
#print axioms UASign.Law.absorption
#print axioms UASign.Law.pass_rates
#print axioms UASign.Law.fluxes
#print axioms UASign.Law.flux_difference
#print axioms UASign.Law.further_eq
#print axioms UASign.Law.excess_twice_reverse
#print axioms UASign.Law.reverse_exact
#print axioms UASign.Law.excess_exact
#print axioms UASign.Law.excess_factor
#print axioms UASign.Law.reverse_uniform
#print axioms UASign.Law.excess_sharp
#print axioms UASign.Law.fair_pass
#print axioms UASign.Law.fair_attains
#print axioms UASign.Law.reverse_geometric
#print axioms UASign.Law.excess_geometric
#print axioms UASign.Law.deterministic
#print axioms UASign.Law.reverse_strong
#print axioms UASign.Law.excess_strong
#print axioms UASign.Law.section_three
#print axioms UASign.output_range
#print axioms UASign.Law.word_limits
#print axioms UASign.Law.activated_mean
#print axioms UASign.Law.sign_dependent_width
