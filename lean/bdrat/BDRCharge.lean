import BDRMix

/-! Costs are charged on the branches actually visited. No independence
between a block's own cost and its own step bit is used. -/
noncomputable section
open FCSum Finset
namespace BDRat

variable {Ω : Type*} [Fintype Ω] {P : Law Ω} {a b : Tape Ω} {K L : ℕ}
  {n C : ℝ}

def Tape.expense (a : Tape Ω) (L : ℕ) (R : ℕ → Ω → ℝ) (w : Ω) :=
  ∑ j ∈ range L, ind (a.post j w).isSome * R j w

theorem Tape.expense_le (a : Tape Ω) {R : ℕ → Ω → ℝ}
    (hr : ∀ j < L, ∀ w, R j w ≤ n) (w : Ω) :
    a.expense L R w ≤ n * a.steps L w := by
  unfold expense steps
  rw [mul_sum]
  exact sum_le_sum fun j hj => by
    rw [mul_comm n]
    exact mul_le_mul_of_nonneg_left (hr j (mem_range.mp hj) w) (ind_range _).1

theorem Tape.expense_mean {R : ℕ → Ω → ℝ} {m : ℝ}
    (hi : ∀ j < L, Fresh P (a.post j) (R j))
    (hm : ∀ j < L, P.E (R j) = m) :
    P.E (a.expense L R) = m * P.E (a.steps L) := by
  have e (j : ℕ) (hj : j < L) :
      P.E (fun w => ind (a.post j w).isSome * R j w) =
        m * P.E (fun w => ind (a.post j w).isSome) := by
    rw [← hm j hj]
    exact fresh_factor (hi j hj) (fun _ _ t => by rw [t])
  unfold Law.E expense steps
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := univ)]
  exact sum_congr rfl fun j hj => by
    simpa only [Law.E, mul_sum] using e j (mem_range.mp hj)

/-- If fallback is used, the first walk has necessarily paid all its steps. -/
theorem Tape.full_steps (a : Tape Ω) (L : ℕ) (w : Ω)
    (h : a.survives L w = true) : a.steps L w = (L:ℝ) := by
  have e (j : ℕ) (hj : j < L) : ind (a.post j w).isSome = 1 := by
    cases ht : a.post j w with
    | some d => rfl
    | none =>
      have hd : a.live (j+1) w = none := by
        change move _ (a.post j w) = none
        rw [ht, move]
      have he := (a.dead w hd hj).1
      simp [survives, he] at h
  unfold steps
  rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => e i (mem_range.mp hi))]
  simp

structure Charges (Ω : Type*) where
  first : ℕ → Ω → ℝ
  second : ℕ → Ω → ℝ
  sample : Ω → ℝ
  fallback : Ω → ℝ

namespace Charges

variable (c : Charges Ω)

/-- A deadline 2K+1 for the first walk and 2K for the second.
Success at the last gate needs no additional p-coin. -/
def total (a b : Tape Ω) (K : ℕ) (w : Ω) :=
  a.expense (2*K+1) c.first w + b.expense (2*K) c.second w +
    ind (b.success (2*K+1) w) * c.sample w +
    ind (a.survives (2*K+1) w) * c.fallback w

structure Bounded (n C : ℝ) (K : ℕ) : Prop where
  first : ∀ j < 2*K+1, ∀ w, 0 ≤ c.first j w ∧ c.first j w ≤ n
  second : ∀ j < 2*K, ∀ w, 0 ≤ c.second j w ∧ c.second j w ≤ n
  sample : ∀ w, 0 ≤ c.sample w ∧ c.sample w ≤ n
  fallback : ∀ w, 0 ≤ c.fallback w ∧ c.fallback w ≤ n*C*K

/-- Optional assumptions for an equality, unnecessary for the bounds below. -/
structure FreshCosts (P : Law Ω) (a b : Tape Ω) (K : ℕ) (m : ℝ) : Prop where
  first : ∀ j < 2*K+1, Fresh P (a.post j) (c.first j)
  second : ∀ j < 2*K, Fresh P (b.post j) (c.second j)
  sample : Fresh P (b.success (2*K+1)) c.sample
  fallback : Fresh P (a.survives (2*K+1)) c.fallback
  meanA : ∀ j < 2*K+1, P.E (c.first j) = m
  meanB : ∀ j < 2*K, P.E (c.second j) = m
  meanY : P.E c.sample = m

variable {c} {m : ℝ}

theorem exact_cost (h : c.FreshCosts P a b K m) :
    P.E (c.total a b K) =
      m * (P.E (a.steps (2*K+1)) + P.E (b.steps (2*K)) + b.won P (2*K+1)) +
      P.E c.fallback * a.alive P (2*K+1) := by
  unfold total
  rw [P.add, P.add, P.add, Tape.expense_mean h.first h.meanA,
    Tape.expense_mean h.second h.meanB, gated h.sample, h.meanY, gated h.fallback]
  unfold Tape.won Tape.alive
  ring

theorem Bounded.nonneg (h : c.Bounded n C K) (a b : Tape Ω) (w : Ω) :
    0 ≤ c.total a b K w := by
  unfold total Tape.expense
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact sum_nonneg fun j hj =>
      mul_nonneg (ind_range _).1 (h.first j (mem_range.mp hj) w).1
  · exact sum_nonneg fun j hj =>
      mul_nonneg (ind_range _).1 (h.second j (mem_range.mp hj) w).1
  · exact mul_nonneg (ind_range _).1 (h.sample w).1
  · exact mul_nonneg (ind_range _).1 (h.fallback w).1

theorem Bounded.upper (h : c.Bounded n C K) (a b : Tape Ω) (w : Ω) :
    c.total a b K w ≤ n * a.steps (2*K+1) w + n * b.steps (2*K) w + n +
      ind (a.survives (2*K+1) w) * (n*C*K) := by
  refine add_le_add (add_le_add (add_le_add
    (a.expense_le (fun j hj x => (h.first j hj x).2) w)
    (b.expense_le (fun j hj x => (h.second j hj x).2) w)) ?_)
    (mul_le_mul_of_nonneg_left (h.fallback w).2 (ind_range _).1)
  exact (mul_le_of_le_one_left (h.sample w).1 (ind_range _).2).trans (h.sample w).2

theorem Bounded.cap (h : c.Bounded n C K) (hn : 0 ≤ n) (hc : 0 ≤ C)
    (a b : Tape Ω) (w : Ω) :
    c.total a b K w ≤ n * ((4+C)*K+2) := by
  have ha := mul_le_mul_of_nonneg_left (a.steps_le (2*K+1) w) hn
  have hb := mul_le_mul_of_nonneg_left (b.steps_le (2*K) w) hn
  have he := mul_le_of_le_one_left (show 0 ≤ n*C*K by positivity)
    (ind_range (a.survives (2*K+1) w)).2
  push_cast at ha hb
  linarith only [h.upper a b w, ha, hb, he]

/-- The same two walk lengths also cover the entire rare fallback charge. -/
theorem Bounded.by_steps (h : c.Bounded n C K) (hn : 0 ≤ n) (hc : 0 ≤ C)
    (a b : Tape Ω) (w : Ω) :
    c.total a b K w ≤ n * ((1+C)*a.steps (2*K+1) w + b.steps (2*K) w + 1) := by
  have he : ind (a.survives (2*K+1) w) * (n*C*K) ≤ n*C*a.steps (2*K+1) w := by
    cases e : a.survives (2*K+1) w with
    | false =>
      simp only [ind, Bool.false_eq_true, if_false, zero_mul]
      exact mul_nonneg (mul_nonneg hn hc) (a.steps_nonneg _ _)
    | true =>
      rw [a.full_steps _ _ e, show ind true = 1 by rfl, one_mul]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hn hc)
      exact Nat.cast_le.mpr (by omega)
  linarith only [h.upper a b w, he]

#print axioms exact_cost
#print axioms Bounded.cap
#print axioms Bounded.by_steps
end Charges
end BDRat
