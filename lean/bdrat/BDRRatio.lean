import BDRWalk
import Mathlib.Tactic.LinearCombination

/-!
A direct comparison of two killed walks. Adjacent depth masses suffice
to recover the required normalization without a counting formula.
-/
noncomputable section
open FCSum
namespace BDRat.Tape

/-- At a visit to zero, j = 2i gives the gate in (5). -/
def rate (j : ℕ) : ℝ := (j + 4 : ℝ) / (j + 16)

theorem rate_even (i : ℕ) : rate (2*i) = ((i:ℝ)+2) / (i+8) := by
  unfold rate
  push_cast
  field_simp
  ring

theorem rate_range (j : ℕ) : 0 ≤ rate j ∧ rate j ≤ 1 := by
  unfold rate
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

variable {Ω : Type*} [Fintype Ω] {P : Law Ω} {N j : ℕ}
  {a b : Tape Ω} {p : ℝ} {r : ℕ → ℝ}

abbrev Plain (a : Tape Ω) (P : Law Ω) (N : ℕ) (p : ℝ) :=
  a.Fair P N p (fun _ => 0)

theorem parity (w : Ω) {d : ℕ} (e : a.live j w = some d) : (j+d) % 2 = 0 := by
  induction j generalizing d with
  | zero =>
    simp [live] at e
    omega
  | succ j ih =>
    rw [live, pass] at e
    split at e
    · simp [move] at e
    · cases hs : a.live j w with
      | none => simp [hs, move] at e
      | some k =>
        have h := ih hs
        simp only [hs, move] at e
        split at e
        · split at e
          · contradiction
          · simp at e; omega
        · simp at e; omega

/-- A gate away from an even visit to zero has no effect. -/
theorem win_time (w : Ω) (h : a.wins j w = true) :
    ∃ i, j = 2*i ∧ rate j = ((i:ℝ)+2)/(i+8) := by
  simp [wins, accepts] at h
  have h0 := parity w h.1
  have he : j = 2*(j/2) := by omega
  exact ⟨j/2, he, (congrArg rate he).trans (rate_even _)⟩

theorem plain_left (ha : a.Plain P N p) (hj : j < N) (d : ℕ) :
    a.left P j d = a.mass P j d := by
  cases d with
  | zero => simp [left_zero, ha.gain_eq hj]
  | succ d => exact a.left_pos P j d

theorem plain_step (ha : a.Plain P N p) (hj : j < N) (d : ℕ) :
    a.mass P (j+1) (d+1) = (1-p) * a.mass P j d + p * a.mass P j (d+2) := by
  rw [ha.interior hj, plain_left ha hj]

/-- Adjacent depths of the same parity. All coefficients remain finite at p = 1. -/
theorem adjacent (ha : a.Plain P N p) (hj : j ≤ N) (d : ℕ) :
    ((d:ℝ)+1)*(j+d+4)*p*a.mass P j (d+2) =
    (d+3:ℝ)*((j:ℝ)-d)*(1-p)*a.mass P j d := by
  induction j generalizing d with
  | zero => cases d <;> simp [mass_zero]
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    cases d with
    | zero =>
      rw [plain_step ha hj 1, ha.boundary hj]
      have h := ih hj' 1
      push_cast at h ⊢
      linear_combination (p / 2) * h
    | succ d =>
      apply mul_left_cancel₀ (show (d:ℝ)+3 ≠ 0 by positivity)
      rw [plain_step ha hj (d+2), plain_step ha hj d]
      have h := ih hj' d
      have k := ih hj' (d+2)
      push_cast at k ⊢
      linear_combination (1-p)*((d:ℝ)+4)*h + p*((d:ℝ)+2)*k

theorem certain_step (h : a.Fair P N 1 r) (hj : j+1 ≤ N) (d : ℕ) :
    a.mass P (j+1) d = 0 := by
  induction j generalizing d with
  | zero => cases d <;> simp [h.boundary (j:=0) hj, h.interior (j:=0) hj, mass_zero]
  | succ j ih =>
    cases d with
    | zero => rw [h.boundary hj, ih (Nat.le_of_succ_le hj), mul_zero]
    | succ d => rw [h.interior hj, ih (Nat.le_of_succ_le hj)]; ring

/-- Before testing the gate, one boundary mass is still present. -/
def Shift (P : Law Ω) (a b : Tape Ω) (p : ℝ) (j : ℕ) : Prop :=
  ∀ d, 4*(1-p)*b.mass P j d + p*a.mass P j (d+2) =
    (if d = 0 then (4:ℝ) else 3)*(1-p)*a.mass P j d

theorem quarter (ha : a.Plain P N p) (hb : b.Fair P N p rate) (hj : j < N)
    (hs : Shift P a b p j) : 4 * b.gain P j = a.mass P j 0 := by
  rw [hb.gain_eq hj]
  by_cases e : p = 1
  · subst p
    cases j with
    | zero => norm_num [mass_zero, rate]
    | succ j => rw [certain_step ha hj.le, certain_step hb hj.le]; ring
  have q := sub_ne_zero.mpr (Ne.symm e)
  have h := hs 0
  have k := adjacent ha hj.le 0
  norm_num at h k
  unfold rate
  apply mul_left_cancel₀ q
  field_simp
  linear_combination ((j:ℝ)+4)*h - k

theorem shift_next (ha : a.Plain P N p) (hb : b.Fair P N p rate) (hj : j < N)
    (hs : Shift P a b p j) : Shift P a b p (j+1) := by
  have ht (d : ℕ) : 4*(1-p)*b.left P j d + p*a.mass P j (d+2) =
      3*(1-p)*a.mass P j d := by
    cases d with
    | zero =>
      rw [left_zero]
      have h := hs 0
      rw [if_pos rfl] at h
      linear_combination h - (1-p) * (quarter ha hb hj hs)
    | succ d =>
      rw [left_pos]
      simpa using hs (d+1)
  intro d
  cases d with
  | zero =>
    rw [if_pos rfl, ha.boundary hj, hb.boundary hj, plain_step ha hj 1]
    have h := ht 1
    rw [left_pos b P j 0] at h
    linear_combination p*h
  | succ d =>
    rw [if_neg (Nat.succ_ne_zero _), hb.interior hj, plain_step ha hj (d+2),
      plain_step ha hj d]
    have h := ht (d+2)
    rw [left_pos b P j (d+1)] at h
    linear_combination (1-p)*(ht d) + p*h

/-- A and B can overlap. Only their marginal probabilities enter the identity.
No independence between the two tapes is needed. -/
theorem balance (ha : a.Plain P N p) (hb : b.Fair P N p rate) (hj : j ≤ N) :
    a.alive P j + 4*p*b.won P j = 1 := by
  suffices Shift P a b p j ∧ a.alive P j + 4*p*b.won P j = 1 from this.2
  induction j with
  | zero =>
    refine ⟨?_, by simp [alive_zero, won_zero]⟩
    intro d
    cases d <;> simp [mass_zero]
  | succ j ih =>
    obtain ⟨hs, he⟩ := ih (Nat.le_of_succ_le hj)
    refine ⟨shift_next ha hb hj hs, ?_⟩
    rw [ha.alive_succ hj, plain_left ha hj, ha.gain_eq hj, won_succ]
    linear_combination he + p*(quarter ha hb hj hs)

theorem prob_B (ha : a.Plain P N p) (hb : b.Fair P N p rate) (hp : 0 < p) :
    b.won P N = (1 - a.alive P N)/(4*p) := by
  apply (eq_div_iff (by positivity)).mpr
  linarith only [balance ha hb (le_refl N)]

#print axioms win_time
#print axioms adjacent
#print axioms balance
#print axioms prob_B
end BDRat.Tape
