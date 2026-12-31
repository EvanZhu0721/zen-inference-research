import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Restoring a two-tick clock

Chapter 5, equations (6b), (7a), (7b). The input is the observed answer.
One row-stochastic kernel must serve both hidden records. Its output is a
pair. We minimize the larger of the two joint total variation errors,
first over kernels supported on the received answer, then over all kernels.
-/

namespace TimeTV

noncomputable section

open Finset
open scoped BigOperators

section Finite

variable {X Y T : Type*} [Fintype X] [Fintype Y] [Fintype T]

def Law (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def Stochastic (K : X → Y → ℝ) : Prop := ∀ x, Law (K x)

def push (p : X → ℝ) (K : X → Y → ℝ) (y : Y) : ℝ := ∑ x, p x * K x y

def marginal (q : X × T → ℝ) (x : X) : ℝ := ∑ t, q (x, t)

def tv (p q : X → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

theorem Law.push {p : X → ℝ} {K : X → Y → ℝ} (hp : Law p) (hK : Stochastic K) :
    Law (TimeTV.push p K) := by
  refine ⟨fun y => sum_nonneg (fun x _ => mul_nonneg (hp.1 x) ((hK x).1 y)), ?_⟩
  unfold TimeTV.push
  rw [sum_comm]
  simp only [← mul_sum, fun x => (hK x).2, mul_one, hp.2]

theorem Law.marginal {q : X × T → ℝ} (hq : Law q) : Law (TimeTV.marginal q) := by
  refine ⟨fun x => sum_nonneg (fun t _ => hq.1 (x, t)), ?_⟩
  unfold TimeTV.marginal
  rw [← Fintype.sum_prod_type, hq.2]

/-- On probability laws, a single atom can witness a full TV lower bound.
The complementary atoms must absorb the opposite signed difference. -/
theorem atom_le_tv {p q : X → ℝ} (hp : Law p) (hq : Law q) (x : X) :
    |p x - q x| ≤ tv p q := by
  classical
  have balance : ∑ z ∈ univ.erase x, (p z - q z) = -(p x - q x) := by
    have h := add_sum_erase univ (fun z => p z - q z) (mem_univ x)
    have total : ∑ z, (p z - q z) = 0 := by rw [sum_sub_distrib, hp.2, hq.2, sub_self]
    rw [total] at h
    exact eq_neg_of_add_eq_zero_right h
  have h := abs_sum_le_sum_abs (fun z => p z - q z) (univ.erase x)
  rw [balance, abs_neg] at h
  unfold tv
  rw [← add_sum_erase univ (fun z => |p z - q z|) (mem_univ x)]
  linarith only [h]

/-- A pointwise likelihood bound is preserved by every common channel.
Any excess at a target atom therefore bounds the worst error from below. -/
theorem weighted_atom_bound {p₀ p₁ : X → ℝ} {q₀ q₁ : Y → ℝ}
    (hp₀ : Law p₀) (hp₁ : Law p₁) (hq₀ : Law q₀) (hq₁ : Law q₁)
    {w : ℝ} (hw : 0 ≤ w) (dom : ∀ x, p₀ x ≤ w * p₁ x)
    {K : X → Y → ℝ} (hK : Stochastic K) (y : Y) :
    q₀ y - w * q₁ y ≤ (1 + w) * max (tv (push p₀ K) q₀) (tv (push p₁ K) q₁) := by
  have hd : push p₀ K y ≤ w * push p₁ K y := by
    unfold push
    rw [mul_sum]
    refine sum_le_sum (fun x _ => ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (dom x) ((hK x).1 y)
  have h₀ := (neg_le_abs _).trans (atom_le_tv (hp₀.push hK) hq₀ y)
  have h₁ := (le_abs_self _).trans (atom_le_tv (hp₁.push hK) hq₁ y)
  have h₀' := h₀.trans (le_max_left _ (tv (push p₁ K) q₁))
  have h₁' := h₁.trans (le_max_right (tv (push p₀ K) q₀) _)
  linarith only [hd, h₀', mul_le_mul_of_nonneg_left h₁' hw]

/-- The simulator has to return the answer it was given, on every input. -/
def Keeps (K : X → X × T → ℝ) : Prop := ∀ x y t, x ≠ y → K x (y, t) = 0

theorem push_kept {K : X → X × T → ℝ} (hk : Keeps K) (p : X → ℝ) (y : X) (t : T) :
    push p K (y, t) = p y * K y (y, t) := by
  unfold push
  refine sum_eq_single_of_mem y (mem_univ y) (fun x _ hxy => ?_)
  rw [hk x y t hxy, mul_zero]

theorem marginal_kept {K : X → X × T → ℝ} (hK : Stochastic K) (hk : Keeps K)
    (p : X → ℝ) : marginal (push p K) = p := by
  funext y
  have mass : ∑ t, K y (y, t) = 1 := by
    have h := (hK y).2
    rw [Fintype.sum_prod_type, sum_eq_single_of_mem y (mem_univ y)] at h
    · exact h
    · intro x _ hxy
      exact sum_eq_zero fun t _ => hk y x t (Ne.symm hxy)
  simp only [marginal, push_kept hk, ← mul_sum, mass, mul_one]

/-- With equal answer marginals the two signed errors at each answer
cancel, so a single tick per answer gives the entire joint TV. -/
theorem tv_two_ticks {p q : X × Fin 2 → ℝ} (h : marginal p = marginal q) :
    tv p q = ∑ x, |p (x, 0) - q (x, 0)| := by
  unfold tv
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl (fun x _ => ?_)
  have hx := congrFun h x
  simp only [marginal, Fin.sum_univ_two] at hx
  have opposite : p (x, 1) - q (x, 1) = -(p (x, 0) - q (x, 0)) := by
    linarith only [hx]
  rw [Fin.sum_univ_two, opposite, abs_neg]
  linarith

/-- A single conditional clock probability r must serve both rows.
The smaller answer mass times the conditional gap is unavoidable. -/
theorem shared_clock_bound {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (u v r : ℝ) :
    b * |u - v| ≤ |a * r - a * u| + |b * r - b * v| := by
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hb,
    abs_of_nonneg (hb.trans hba)]
  have h : |u - v| ≤ |r - u| + |r - v| := by
    rw [abs_sub_comm r u]
    exact abs_sub_le u r v
  calc
    _ ≤ b * (|r - u| + |r - v|) := mul_le_mul_of_nonneg_left h hb
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hba (abs_nonneg _)) le_rfl

end Finite

/-! ## The conditional table for H = 1

Answers 0,1,2,3 mean 00,01,10,11. Tick indices 0,1 mean one and two ticks.
Each innermost vector is one cell of the printed table. -/

abbrev Record := Fin 2
abbrev Answer := Fin 4
abbrev Report := Answer × Fin 2
abbrev Simulator := Answer → Report → ℝ

def tickets : Record → Answer → Fin 2 → ℝ :=
  ![![![6, 18], ![9, 3], ![9, 3], ![3, 3]],
    ![![3, 3], ![9, 3], ![9, 3], ![6, 18]]]

def J (i : Record) (z : Report) : ℝ := tickets i z.1 z.2 / 54

def A (i : Record) : Answer → ℝ := marginal (J i)

theorem joint_law (i : Record) : Law (J i) := by
  constructor
  · rintro ⟨y, t⟩
    fin_cases i <;> fin_cases y <;> fin_cases t <;> norm_num [J, tickets]
  · fin_cases i <;>
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two, J, tickets]

theorem answer_law (i : Record) : Law (A i) := (joint_law i).marginal

def rowError (K : Simulator) (i : Record) : ℝ := tv (push (A i) K) (J i)

def worst (K : Simulator) : ℝ := max (rowError K 0) (rowError K 1)

/-- Equation (6b) on the ticket scale at 00. The weighted answer
masses tie, while the common mass of the two tick cells is smaller. -/
theorem tie_00 :
    54 * A 0 0 = 24 ∧ 54 * (4 * A 1 0) = 24 ∧
    54 * (∑ t, min (J 0 (0, t)) (4 * J 1 (0, t))) = 18 := by
  norm_num [A, marginal, Fin.sum_univ_two, J, tickets, min_def]

/-- In the two-tick cell at 00 the target breaks the factor-four bound
by 6/54. A simulator can absorb at most five times its worst error. -/
theorem unrestricted_lower {K : Simulator} (hK : Stochastic K) : 1 / 45 ≤ worst K := by
  have dom : ∀ y, A 0 y ≤ 4 * A 1 y := by
    intro y
    fin_cases y <;> norm_num [A, marginal, Fin.sum_univ_two, J, tickets]
  have h := weighted_atom_bound (answer_law 0) (answer_law 1) (joint_law 0) (joint_law 1)
    (by norm_num : (0 : ℝ) ≤ 4) dom hK (0, 1)
  change J 0 (0, 1) - 4 * J 1 (0, 1) ≤ (1 + 4) * worst K at h
  norm_num [J, tickets] at h
  linarith only [h]

theorem conditional_gap :
    tv (fun t => J 0 (0, t) / A 0 0) (fun t => J 1 (0, t) / A 1 0) = 1 / 4 := by
  norm_num [tv, A, marginal, Fin.sum_univ_two, J, tickets]

/-- Contribution of one answer to joint TV when the answer is retained. -/
def tickError (K : Simulator) (i : Record) (y : Answer) : ℝ :=
  |A i y * K y (y, 0) - J i (y, 0)|

theorem kept_row {K : Simulator} (hK : Stochastic K) (hk : Keeps K) (i : Record) :
    rowError K i = ∑ y, tickError K i y := by
  have hm : marginal (push (A i) K) = marginal (J i) := marginal_kept hK hk (A i)
  rw [rowError, tv_two_ticks hm]
  simp only [push_kept hk, tickError]

/-- Each equal-bit answer costs at least 1/36 across the two rows.
Both contributions count before taking the average over records. -/
theorem kept_lower {K : Simulator} (hK : Stochastic K) (hk : Keeps K) :
    1 / 36 ≤ worst K := by
  have column (r : ℝ) :
      1 / 36 ≤ |(24 / 54) * r - 6 / 54| + |(6 / 54) * r - 3 / 54| := by
    have h := shared_clock_bound (a := 24 / 54) (b := 6 / 54)
      (by norm_num) (by norm_num) (1 / 4) (1 / 2) r
    norm_num at h ⊢
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h
    norm_num at h
    exact h
  have h00 : 1 / 36 ≤ tickError K 0 0 + tickError K 1 0 := by
    have h := column (K 0 (0, 0))
    norm_num [tickError, A, marginal, Fin.sum_univ_two, J, tickets] at h ⊢
    exact h
  have h11 : 1 / 36 ≤ tickError K 1 3 + tickError K 0 3 := by
    have h := column (K 3 (3, 0))
    norm_num [tickError, A, marginal, Fin.sum_univ_two, J, tickets] at h ⊢
    exact h
  have ends (i : Record) : tickError K i 0 + tickError K i 3 ≤ rowError K i := by
    rw [kept_row hK hk, Fin.sum_univ_four]
    exact add_le_add ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _))) le_rfl
  have h₀ : rowError K 0 ≤ worst K := le_max_left _ _
  have h₁ : rowError K 1 ≤ worst K := le_max_right _ _
  linarith only [h00, h11, ends 0, ends 1, h₀, h₁]

/-! ## Attaining kernels

On equal bits, emit the same answer in one or two ticks with probabilities
r and 3r. Send the remaining mass to the other equal pair in one tick.
On unequal bits, use the observed answer and its common clock law. -/

def route (r : ℝ) : Answer → Answer → Fin 2 → ℝ :=
  ![![![r, 3 * r], ![0, 0], ![0, 0], ![1 - 4 * r, 0]],
    ![![0, 0], ![3 / 4, 1 / 4], ![0, 0], ![0, 0]],
    ![![0, 0], ![0, 0], ![3 / 4, 1 / 4], ![0, 0]],
    ![![1 - 4 * r, 0], ![0, 0], ![0, 0], ![r, 3 * r]]]

def restore (r : ℝ) (x : Answer) (z : Report) : ℝ := route r x z.1 z.2

theorem restore_stochastic {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1 / 4) :
    Stochastic (restore r) := by
  intro x
  constructor
  · rintro ⟨y, t⟩
    fin_cases x <;> fin_cases y <;> fin_cases t <;>
      norm_num [restore, route] <;> linarith only [lo, hi]
  · fin_cases x <;>
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two, restore, route] <;>
      linarith

def keepClock : Simulator := restore (1 / 4)
def simulate : Simulator := restore (7 / 30)

theorem keepClock_keeps : Keeps keepClock := by
  intro x y t h
  fin_cases x <;> fin_cases y <;> fin_cases t <;> norm_num [keepClock, restore, route] at h ⊢

theorem keepClock_rows (i : Record) : rowError keepClock i = 1 / 36 := by
  fin_cases i <;> norm_num [rowError, tv, push, A, marginal, J, tickets,
    keepClock, restore, route, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]

theorem simulate_rows (i : Record) : rowError simulate i = 1 / 45 := by
  fin_cases i <;> norm_num [rowError, tv, push, A, marginal, J, tickets,
    simulate, restore, route, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]

/-! ## Exact minima in the sense of (7a)

Membership of the proposed value in each image supplies attainment.
The other half of each statement quantifies over the entire feasible set. -/

theorem kept_minimum :
    IsLeast (worst '' {K | Stochastic K ∧ Keeps K}) (1 / 36) := by
  constructor
  · refine ⟨keepClock, ⟨?_, keepClock_keeps⟩, ?_⟩
    · exact restore_stochastic (by norm_num) le_rfl
    · rw [worst, keepClock_rows, keepClock_rows, max_self]
  · rintro _ ⟨K, ⟨hK, hk⟩, rfl⟩
    exact kept_lower hK hk

theorem deficiency :
    IsLeast (worst '' {K | Stochastic K}) (1 / 45) := by
  constructor
  · refine ⟨simulate, ?_, ?_⟩
    · exact restore_stochastic (by norm_num) (by norm_num)
    · rw [worst, simulate_rows, simulate_rows, max_self]
  · rintro _ ⟨K, hK, rfl⟩
    exact unrestricted_lower hK

/-- At the unrestricted optimum, every feasible simulator must sometimes
change the answer. This is the positive-error distinction after (7b). -/
theorem must_change {K : Simulator} (hK : Stochastic K) (h : worst K ≤ 1 / 45) :
    ¬ Keeps K := by
  intro hk
  linarith only [kept_lower hK hk, h]

#print axioms tie_00
#print axioms conditional_gap
#print axioms kept_minimum
#print axioms deficiency
#print axioms must_change

end

end TimeTV
