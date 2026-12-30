import BDRCharge
import Mathlib.Data.Real.Archimedean

/-! The cost tail uses two events, including when the fallback is expensive. -/
noncomputable section
open FCSum
namespace BDRat

variable {Ω : Type*} [Fintype Ω] {P : Law Ω} {a b : Tape Ω}
  {K : ℕ} {n C p : ℝ} {c : Charges Ω}

def above (T : Ω → ℝ) (z : ℝ) (w : Ω) : ℝ := if z < T w then 1 else 0

theorem above_mono (T : Ω → ℝ) {x z : ℝ} (h : x ≤ z) (w : Ω) :
    above T z w ≤ above T x w := by
  unfold above
  split
  · rename_i e
    rw [if_pos (h.trans_lt e)]
  · split <;> norm_num

namespace Charges.Bounded

theorem under_limit (h : c.Bounded n C K) (hn : 0 ≤ n) (hc : 0 ≤ C)
    {w : Ω} {j : ℕ} (ea : a.steps (2*K+1) w ≤ j) (eb : b.steps (2*K) w ≤ j) :
    c.total a b K w ≤ n * (1+(2+C)*j) := by
  apply (h.by_steps hn hc a b w).trans
  apply mul_le_mul_of_nonneg_left _ hn
  linarith only [mul_le_mul_of_nonneg_left ea (show 0 ≤ 1+C by linarith), eb]

theorem two_events (h : c.Bounded n C K) (hn : 0 ≤ n) (hc : 0 ≤ C)
    (a b : Tape Ω) (j : ℕ) (w : Ω) :
    above (c.total a b K) (n * (1+(2+C)*j)) w ≤
      ind (a.survives j w) + ind (b.survives j w) := by
  unfold above
  split
  · rename_i he
    rcases lt_or_ge (j:ℝ) (a.steps (2*K+1) w) with e | e
    · rw [a.long_run _ _ _ e, show ind true = 1 by rfl]
      exact le_add_of_nonneg_right (ind_range _).1
    rcases lt_or_ge (j:ℝ) (b.steps (2*K) w) with f | f
    · rw [b.long_run _ _ _ f, show ind true = 1 by rfl]
      exact le_add_of_nonneg_left (ind_range _).1
    exact (he.not_le (h.under_limit hn hc e f)).elim
  · exact add_nonneg (ind_range _).1 (ind_range _).1

variable (h : c.Bounded n C K) (hn : 0 ≤ n) (hc : 0 ≤ C)
  (ha : a.Plain P (2*K+1) p) (hb : b.Fair P (2*K+1) p Tape.rate) (hp : 7/8 ≤ p)

theorem tail_nat (j : ℕ) :
    P.E (above (c.total a b K) (n * (1+(2+C)*j))) ≤ 2*(2/3:ℝ)^j := by
  by_cases hj : j ≤ 2*K+1
  · apply (P.mono (h.two_events hn hc a b j)).trans
    rw [P.add, two_mul]
    exact add_le_add (ha.survival hp hj) (hb.survival hp hj)
  · apply P.upper
    intro w
    have ea := (a.steps_le (2*K+1) w).trans (Nat.cast_le.mpr (le_of_not_ge hj))
    have eb := (b.steps_le (2*K) w).trans (Nat.cast_le.mpr (by omega : 2*K ≤ j))
    rw [above, if_neg (not_lt.mpr (h.under_limit hn hc ea eb))]
    positivity

theorem expected :
    P.E (c.total a b K) ≤ n * (7+3*C) := by
  apply (P.mono (h.by_steps hn hc a b)).trans
  rw [P.scale, P.add, P.add, P.scale, P.const]
  apply mul_le_mul_of_nonneg_left _ hn
  have ea : P.E (a.steps (2*K+1)) ≤ 3 := by
    refine (ha.expected_steps hp le_rfl).trans ?_
    linarith only [show 0 ≤ (2/3:ℝ)^(2*K+1) by positivity]
  have eb : P.E (b.steps (2*K)) ≤ 3 := by
    refine (hb.expected_steps hp (Nat.le_succ _)).trans ?_
    linarith only [show 0 ≤ (2/3:ℝ)^(2*K) by positivity]
  linarith only [mul_le_mul_of_nonneg_left ea (show 0 ≤ 1+C by linarith), eb]

/-- Uniform in K. No lower bound on the real threshold is needed. -/
theorem tail (z : ℝ) :
    P.E (above (c.total a b K) (n*z)) ≤
      (2*Real.exp (1/2)) * Real.exp (-z / (3*(2+C))) := by
  have hd : 0 < 2+C := by linarith
  rw [mul_assoc, ← Real.exp_add]
  by_cases hz : 1 ≤ z
  · let j := ⌊(z-1)/(2+C)⌋₊
    have lo : (j:ℝ)*(2+C) ≤ z-1 :=
      (le_div_iff hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hz) hd.le))
    have hi : z-1 < ((j:ℝ)+1)*(2+C) :=
      (div_lt_iff hd).mp (Nat.lt_floor_add_one _)
    have he : n * (1+(2+C)*j) ≤ n*z :=
      mul_le_mul_of_nonneg_left (by linarith only [lo]) hn
    refine ((P.mono (above_mono _ he)).trans (h.tail_nat hn hc ha hb hp j)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (Tape.decay j).trans (Real.exp_le_exp.mpr ?_)
    rw [← sub_le_iff_le_add', le_div_iff (by positivity : 0 < 3*(2+C))]
    linarith only [hi, hc]
  · have e : 0 ≤ 1/2 + -z / (3*(2+C)) := by
      rw [add_comm, ← neg_le_iff_add_nonneg, le_div_iff (by positivity : 0 < 3*(2+C))]
      linarith
    have e' := Real.exp_le_exp_of_le e
    rw [Real.exp_zero] at e'
    apply P.upper
    intro w
    unfold above
    split <;> linarith only [e']

end Charges.Bounded

/-- Unit charges count the blocks, including Y, separately from fallback. -/
def blocks (Ω : Type*) : Charges Ω :=
  ⟨fun _ _ => 1, fun _ _ => 1, fun _ => 1, fun _ => 0⟩

theorem blocks_bounded (Ω : Type*) (K : ℕ) : (blocks Ω).Bounded 1 0 K := by
  constructor <;> intros <;> norm_num [blocks]

theorem block_cost (ha : a.Plain P (2*K+1) p)
    (hb : b.Fair P (2*K+1) p Tape.rate) (hp : 7/8 ≤ p) :
    (∀ w, (blocks Ω).total a b K w ≤ 4*(K:ℝ)+2) ∧
    P.E ((blocks Ω).total a b K) ≤ 7 ∧
    ∀ j : ℕ, P.E (above ((blocks Ω).total a b K) (1+2*j)) ≤ 2*(2/3:ℝ)^j := by
  have h := blocks_bounded Ω K
  refine ⟨fun w => ?_, ?_, fun j => ?_⟩
  · simpa using h.cap zero_le_one le_rfl a b w
  · simpa using h.expected zero_le_one le_rfl ha hb hp
  · simpa using h.tail_nat zero_le_one le_rfl ha hb hp j

#print axioms Tape.Fair.exp_survival
#print axioms Charges.Bounded.tail_nat
#print axioms Charges.Bounded.expected
#print axioms Charges.Bounded.tail
#print axioms block_cost
end BDRat
