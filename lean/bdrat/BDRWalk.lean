import StoppedScore
import Mathlib.Data.Complex.Exponential

/-!
Finite walks on a common probability space. A live state stores minus the displacement.
A gate is tested before a step, even at time zero. The last gate need not incur a step.
-/
noncomputable section
open FCSum Finset
namespace BDRat

variable {Ω : Type*} [Fintype Ω] {P : Law Ω}

/-- Indicator of a Boolean observation. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

theorem ind_range (b : Bool) : 0 ≤ ind b ∧ ind b ≤ 1 := by
  cases b <;> norm_num [ind]

/-- Ordinary event independence from a real-valued observation, also on null fibres. -/
theorem fresh_factor {α : Type*} {h : Ω → α} {X W : Ω → ℝ}
    (hi : Fresh P h X) (hw : Known h W) :
    P.E (fun w => W w * X w) = P.E X * P.E W :=
  (hi.moments rfl (le_refl _)).weighted hw

structure Tape (Ω : Type*) where
  up : ℕ → Ω → Bool
  gate : ℕ → Ω → Bool

namespace Tape
variable (a : Tape Ω)

def accepts (b : Bool) (s : Option ℕ) : Bool := s == some 0 && b

def pass (b : Bool) (s : Option ℕ) : Option ℕ :=
  if accepts b s then none else s

def move (b : Bool) : Option ℕ → Option ℕ
  | none => none
  | some d => if b then (if d = 0 then none else some (d - 1)) else some (d + 1)

def live : ℕ → Ω → Option ℕ
  | 0, _ => some 0
  | j+1, w => move (a.up j w) (pass (a.gate j w) (live j w))

def post (j : ℕ) (w : Ω) := pass (a.gate j w) (a.live j w)

def wins (j : ℕ) (w : Ω) := accepts (a.gate j w) (a.live j w)

def success : ℕ → Ω → Bool
  | 0, _ => false
  | j+1, w => success j w || a.wins j w

def survives (j : ℕ) (w : Ω) := (a.live j w).isSome

/-- Number of p-coins actually used with a step limit L. -/
def steps (L : ℕ) (w : Ω) : ℝ :=
  ∑ j ∈ range L, ind (a.post j w).isSome

/-- The step bit is fresh relative to the state after testing the gate.
The gate bit is fresh relative to the state before the test. -/
structure Fair (P : Law Ω) (N : ℕ) (p : ℝ) (r : ℕ → ℝ) : Prop where
  upFresh : ∀ j < N, Fresh P (a.post j) (fun w => ind (a.up j w))
  upMean : ∀ j < N, P.E (fun w => ind (a.up j w)) = p
  gateFresh : ∀ j < N, Fresh P (a.live j) (fun w => ind (a.gate j w))
  gateMean : ∀ j < N, P.E (fun w => ind (a.gate j w)) = r j

def obs (f : ℕ → ℝ) : Option ℕ → ℝ
  | none => 0
  | some d => f d

def test (k : ℕ) (d : ℕ) : ℝ := if d = k then 1 else 0

def mass (P : Law Ω) (j k : ℕ) := P.E (fun w => obs (test k) (a.live j w))
def left (P : Law Ω) (j k : ℕ) := P.E (fun w => obs (test k) (a.post j w))
def gain (P : Law Ω) (j : ℕ) := P.E (fun w => ind (a.wins j w))
def alive (P : Law Ω) (j : ℕ) := P.E (fun w => ind (a.survives j w))
def won (P : Law Ω) (j : ℕ) := P.E (fun w => ind (a.success j w))

theorem mass_zero (P : Law Ω) (k : ℕ) :
    a.mass P 0 k = if k = 0 then 1 else 0 := by
  simp [mass, live, obs, test, P.const, eq_comm]

theorem won_zero (P : Law Ω) : a.won P 0 = 0 := by
  simp [won, success, ind, P.const]

theorem alive_zero (P : Law Ω) : a.alive P 0 = 1 := by
  simp [alive, survives, live, ind, P.const]

theorem success_dead (j : ℕ) (w : Ω) (h : a.success j w = true) :
    a.live j w = none := by
  induction j with
  | zero => simp [success] at h
  | succ j ih =>
    rw [success, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [live, ih h, pass, accepts, move]
    · change accepts _ _ = true at h
      simp [live, pass, h, move]

theorem won_succ (P : Law Ω) (j : ℕ) :
    a.won P (j+1) = a.won P j + a.gain P j := by
  unfold won gain
  rw [← P.add]
  congr 1
  funext w
  cases h : a.success j w with
  | true => simp [success, h, wins, a.success_dead j w h, accepts, ind]
  | false => simp [success, h, ind]

/-- Removing a winning path only affects the boundary state. -/
theorem after_gate (P : Law Ω) (j : ℕ) (f : ℕ → ℝ) :
    P.E (fun w => obs f (a.post j w)) =
      P.E (fun w => obs f (a.live j w)) - f 0 * a.gain P j := by
  unfold gain
  rw [← P.scale, ← P.sub]
  congr 1
  funext w
  unfold post pass wins
  cases a.live j w with
  | none => simp [accepts, ind]
  | some d =>
    cases d <;> cases a.gate j w <;> simp [accepts, ind, obs]

theorem left_zero (P : Law Ω) (j : ℕ) :
    a.left P j 0 = a.mass P j 0 - a.gain P j := by
  simp [left, mass, after_gate, test]

theorem left_pos (P : Law Ω) (j d : ℕ) :
    a.left P j (d+1) = a.mass P j (d+1) := by
  simp [left, mass, after_gate, test]

def rise (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => f k

variable {a} {N j : ℕ} {p : ℝ} {r : ℕ → ℝ}

theorem Fair.gain_eq (h : a.Fair P N p r) (hj : j < N) :
    a.gain P j = r j * a.mass P j 0 := by
  have hw : Known (a.live j) (fun w => obs (test 0) (a.live j w)) :=
    fun _ _ e => congrArg _ e
  unfold gain mass
  rw [← h.gateMean j hj, ← fresh_factor (h.gateFresh j hj) hw]
  congr 1
  funext w
  unfold wins
  cases a.live j w with
  | none => simp [accepts, obs, ind]
  | some d =>
    cases d <;> cases a.gate j w <;> simp [accepts, obs, ind, test]

theorem Fair.next (h : a.Fair P N p r) (hj : j < N) (f : ℕ → ℝ) :
    P.E (fun w => obs f (a.live (j+1) w)) =
      p * P.E (fun w => obs (rise f) (a.post j w)) +
      (1-p) * P.E (fun w => obs (fun d => f (d+1)) (a.post j w)) := by
  let u := fun w => obs (rise f) (a.post j w)
  let v := fun w => obs (fun d => f (d+1)) (a.post j w)
  have e : (fun w => obs f (a.live (j+1) w)) =
      fun w => (u w - v w) * ind (a.up j w) + v w := by
    funext w
    change obs f (move (a.up j w) (a.post j w)) = _
    dsimp only [u, v]
    cases a.post j w with
    | none => simp [obs, move]
    | some d =>
      cases d <;> cases a.up j w <;> simp [obs, move, rise, ind]
  have hw : Known (a.post j) (fun w => u w - v w) := by
    intro x y eq
    simp only [u, v, eq]
  rw [e, P.add, fresh_factor (h.upFresh j hj) hw, h.upMean j hj, P.sub]
  dsimp only [u, v]
  ring

theorem Fair.boundary (h : a.Fair P N p r) (hj : j < N) :
    a.mass P (j+1) 0 = p * a.mass P j 1 := by
  have e : rise (test 0) = test 1 := by
    funext d
    cases d <;> simp [rise, test]
  have z : (fun d => test 0 (d+1)) = fun _ => 0 := by simp [test]
  have oz : ∀ s, obs (fun _ => 0) s = 0 := by intro s; cases s <;> rfl
  unfold mass
  rw [h.next hj, e, z]
  simp only [oz, P.const, mul_zero, add_zero]
  exact congrArg (p * ·) (a.left_pos P j 0)

theorem Fair.interior (h : a.Fair P N p r) (hj : j < N) (d : ℕ) :
    a.mass P (j+1) (d+1) = (1-p) * a.left P j d + p * a.mass P j (d+2) := by
  have e : rise (test (d+1)) = test (d+2) := by
    funext k
    cases k <;> simp [rise, test]
  have z : (fun k => test (d+1) (k+1)) = test d := by funext k; simp [test]
  unfold mass
  rw [h.next hj, e, z, add_comm]
  exact congrArg ((1-p) * a.left P j d + p * ·) (a.left_pos P j (d+1))

theorem Fair.alive_succ (h : a.Fair P N p r) (hj : j < N) :
    a.alive P (j+1) = a.alive P j - a.gain P j - p * a.left P j 0 := by
  let one : ℕ → ℝ := fun _ => 1
  have e : ∀ s, obs one s = ind s.isSome := by intro s; cases s <;> rfl
  have u : (fun w => obs (rise one) (a.post j w)) =
      fun w => obs one (a.post j w) - obs (test 0) (a.post j w) := by
    funext w
    cases a.post j w with
    | none => simp [obs]
    | some d => cases d <;> simp [obs, rise, one, test]
  change P.E (fun w => ind (a.live (j+1) w).isSome) = _
  simp only [← e]
  rw [h.next hj, u, P.sub]
  change _ + (1-p) * P.E (fun w => obs one (a.post j w)) = _
  rw [a.after_gate P j one]
  simp only [e, alive, survives, left]
  dsimp only [one]
  ring

/-! An exponential bound from a one-step calculation, without a concentration lemma. -/

def potential (d : ℕ) : ℝ := 3 ^ d

theorem covers (s : Option ℕ) :
    ind s.isSome ≤ obs potential s := by
  cases s with
  | none => exact le_rfl
  | some d => exact one_le_pow_of_one_le (by norm_num : (1:ℝ) ≤ 3) _

theorem pass_le (b : Bool) (s : Option ℕ) : obs potential (pass b s) ≤ obs potential s := by
  unfold pass
  split
  · exact (ind_range _).1.trans (covers s)
  · exact le_rfl

theorem contraction (hp : 7/8 ≤ p) (s : Option ℕ) :
    p * obs (rise potential) s + (1-p) * obs (fun d => potential (d+1)) s ≤
      (2/3) * obs potential s := by
  cases s with
  | none => simp [obs]
  | some d =>
    cases d with
    | zero => norm_num [obs, rise, potential]; linarith
    | succ d =>
      simp only [obs, rise, potential, pow_succ]
      have hb : 0 ≤ (3:ℝ)^d := by positivity
      linarith only [hb, mul_le_mul_of_nonneg_right hp hb]

theorem Fair.moment (h : a.Fair P N p r) (hp : 7/8 ≤ p) (hj : j ≤ N) :
    P.E (fun w => obs potential (a.live j w)) ≤ (2/3 : ℝ)^j := by
  induction j with
  | zero => simp [live, obs, potential, P.const]
  | succ j ih =>
    rw [h.next hj, pow_succ', ← P.scale, ← P.scale, ← P.add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj))
      (by norm_num : (0:ℝ) ≤ 2/3))
    rw [← P.scale]
    exact P.mono fun w => (contraction hp _).trans
      (mul_le_mul_of_nonneg_left (pass_le _ _) (by norm_num))

theorem Fair.survival (h : a.Fair P N p r) (hp : 7/8 ≤ p) (hj : j ≤ N) :
    a.alive P j ≤ (2/3 : ℝ)^j :=
  (P.mono fun _ => covers _).trans (h.moment hp hj)

theorem decay (j : ℕ) : (2/3 : ℝ)^j ≤ Real.exp (-(j : ℝ)/3) := by
  rw [show -(j : ℝ)/3 = (j : ℝ) * (-(1:ℝ)/3) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left (by norm_num) (by linarith only [Real.add_one_le_exp (-(1:ℝ)/3)]) j

theorem Fair.exp_survival (h : a.Fair P N p r) (hp : 7/8 ≤ p) (hj : j ≤ N) :
    a.alive P j ≤ Real.exp (-9 * j / 32) := by
  refine ((h.survival hp hj).trans (decay j)).trans (Real.exp_le_exp.mpr ?_)
  linarith only [Nat.cast_nonneg (α := ℝ) j]

variable (a)

theorem steps_le (L : ℕ) (w : Ω) : a.steps L w ≤ L := by
  calc
    _ ≤ ∑ _j ∈ range L, (1:ℝ) :=
      sum_le_sum fun _ _ => (ind_range _).2
    _ = _ := by simp

theorem steps_nonneg (L : ℕ) (w : Ω) : 0 ≤ a.steps L w :=
  sum_nonneg fun _ _ => (ind_range _).1

theorem dead (w : Ω) (e : a.live j w = none) {L : ℕ} (hl : j ≤ L) :
    a.live L w = none ∧ a.steps L w = a.steps j w := by
  induction L, hl using Nat.le_induction with
  | base => exact ⟨e, rfl⟩
  | succ i _ ih =>
    refine ⟨by simp [live, ih.1, pass, accepts, move], ?_⟩
    rw [steps, sum_range_succ, ← steps, ih.2]
    simp [post, ih.1, pass, accepts, ind]

theorem long_run (L j : ℕ) (w : Ω) (e : (j:ℝ) < a.steps L w) :
    a.survives j w = true := by
  have hl : j < L := Nat.cast_lt.mp (e.trans_le (a.steps_le L w))
  cases hs : a.live j w with
  | none =>
    rw [(a.dead w hs hl.le).2] at e
    exact (e.not_le (a.steps_le j w)).elim
  | some d => simp [survives, hs]

variable {a}

theorem Fair.expected_steps (h : a.Fair P N p r) (hp : 7/8 ≤ p) {L : ℕ} (hl : L ≤ N) :
    P.E (a.steps L) ≤ 3 * (1 - (2/3:ℝ)^L) := by
  induction L with
  | zero =>
    have e : a.steps 0 = fun _ => 0 := by funext _; simp [steps]
    simp [e, P.const]
  | succ i ih =>
    have e : a.steps (i+1) = fun w => a.steps i w + ind (a.post i w).isSome := by
      funext w
      simp only [steps, sum_range_succ]
    have hi : P.E (fun w => ind (a.post i w).isSome) ≤ a.alive P i := by
      apply P.mono
      intro w
      unfold post pass survives
      split
      · exact (ind_range _).1
      · exact le_rfl
    rw [e, P.add, pow_succ]
    have hle := Nat.le_of_succ_le hl
    linarith only [ih hle, hi.trans (h.survival hp hle)]

#print axioms Fair.survival
#print axioms Fair.expected_steps
end Tape
end BDRat
