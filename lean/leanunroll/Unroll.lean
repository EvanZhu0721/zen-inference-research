import Bridge
import Clip

/-!
# From feedback to the exact prefix charge in Chapter 3

The stopped policy uses the clipping rule at each visible history. Its
reward is a sum over leaves. For each fixed leaf, a conserved quantity
over records identifies the reward deficit with the terminal frame.
Finally the frame is unrolled in the switch experiment's coordinates.
-/

open Finset
open LeanClip (Mass State Letter Frame start initial joint unread step source push tracks)
open Switch.Join (node children height row)
noncomputable section

namespace Switch.Global.Unroll

variable {I Y S : Type} [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S]
variable (r : Residual I Y) (T : Tree Y) (C : Join.Channel Y S)

/-! ## Prefix laws and actual report rows -/

lemma expand_mass (i : I) (A : Finset Y) :
    mass (r.p i) A = (1 - r.q) * mass r.B.p A + r.q * mass (r.E i) A := by
  simp only [mass, Residual.p, sum_add_distrib, ← mul_sum]

lemma normalized (i : I) : mass (r.p i) univ = 1 := by
  rw [expand_mass]
  simp only [mass, r.B.total, r.total]
  ring

/-- Depth zero is the dummy root. A cell is always nonempty, even past a leaf. -/
def law (y : Y) (d : ℕ) : Mass I where
  R := (1 - r.q) * mass r.B.p (T.cell y d)
  P i := mass (r.p i) (T.cell y d)
  pos := mul_pos (sub_pos.mpr r.small) (mass_pos r.B ⟨y, T.own y d⟩)
  base i := by
    simp only [expand_mass]
    exact le_add_of_nonneg_right (mul_nonneg r.pos.le (sum_nonneg fun x _ => r.nn i x))

lemma same_law {x y : Y} {d : ℕ} (hx : x ∈ T.cell y d) :
    law r T x d = law r T y d := by
  unfold law
  congr 1 <;> simp only [T.agree y d x hx]

def signal (y : Y) (d : ℕ) (a : S) : Letter where
  α := (row T C C.unread (node T y d)).p a
  β := (row T C C.paid (node T y d)).p a
  ha := (row T C C.unread (node T y d)).nonneg a
  hb := (row T C C.paid (node T y d)).nonneg a

lemma same_signal {x y : Y} {d : ℕ} (hx : x ∈ T.cell y d) (a : S) :
    signal T C x d a = signal T C y d a := by
  simp only [signal, node, T.agree y d x hx]

lemma pad_row (y : Y) (d : ℕ) (h : d = 0 ∨ T.n y < d) (A : Join.Node Y → Row S) :
    row T C A (node T y d) = Join.dummy C.pad := by
  cases d with
  | zero => exact Join.row_root T C A y
  | succ j => rw [Join.row_path, if_neg (by omega)]

variable [Fintype I] [Nonempty I]

def leafR (y : Y) := (1 - r.q) * r.B.p y

lemma stopped_cell (y : Y) (d : ℕ) (h : T.n y < d) : T.cell y d = {y} := by
  cases d with
  | zero => omega
  | succ j => exact past_leaf y (by omega)

lemma end_common (y : Y) (d : ℕ) (h : T.n y < d) : (law r T y d).C = leafR r y := by
  have hc := stopped_cell T y d h
  have hr : (law r T y d).R = leafR r y := by simp [law, leafR, hc, mass]
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := r.hit y
    apply ((law r T y d).Cle i).trans
    simp [law, hc, mass, Residual.p, hi, leafR]
  · rw [← hr]
    exact LeanClip.le_low (law r T y d).base

/-- Sum of terminal b for a fixed leaf and all future records.
The state passed to all children is independent of the chosen child. -/
def survive (y : Y) : ℕ → ℕ → State I → ℝ
  | _, 0, s => s.b
  | d, n+1, s => ∑ a, survive y (d+1) n (step (law r T y d) s (signal T C y d a))

lemma survive_zero (y : Y) (n d : ℕ) (s : State I) (hs : s.b = 0) :
    survive r T C y d n s = 0 := by
  induction n generalizing d s with
  | zero => exact hs
  | succ n ih =>
    rw [survive]
    apply sum_eq_zero
    intro a _
    apply ih
    exact le_antisymm ((LeanClip.cap _ _ _).trans_eq (by rw [hs, mul_zero])) (step _ _ _).nonneg

lemma skip_pad (y : Y) (d n : ℕ) (s : State I) (h : d = 0 ∨ T.n y < d) :
    survive r T C y d (n+1) s = survive r T C y (d+1) n s := by
  rw [survive, sum_eq_single C.pad]
  · have he : signal T C y d C.pad = LeanClip.dummy.w () := by
      simp [signal, pad_row T C y d h, Join.dummy, atom, LeanClip.dummy]
    rw [he, LeanClip.dummy_step]
  · intro a _ ha
    apply survive_zero
    refine le_antisymm ((LeanClip.cap _ _ _).trans_eq ?_) (step _ _ _).nonneg
    simp [signal, pad_row T C y d h, Join.dummy, atom, Ne.symm ha]
  · simp

lemma survive_past (y : Y) (d n : ℕ) (s : State I) (h : T.n y < d) :
    survive r T C y d n s = s.b := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => rw [skip_pad r T C y d n s (.inr h), ih (d+1) (by omega)]

/-! ## Stopped delivery

Only the proof of the reward looks ahead to individual leaves. The unread
allocation at a child is its common mass times the shared next b.
-/

def common (A : Finset Y) := LeanClip.low fun i => mass (r.p i) A

lemma child_bound (y : Y) (d : ℕ) :
    ∑ w ∈ children T (node T y d), common r w.2 ≤ (law r T y d).C := by
  apply LeanClip.le_low
  intro i
  calc
    _ ≤ ∑ w ∈ children T (node T y d), mass (r.p i) w.2 :=
      sum_le_sum fun w _ => LeanClip.low_le (fun k => mass (r.p k) w.2) i
    _ = _ := Join.sum_children T y d _ (r.p i) (fun _ _ => rfl)

lemma supply (y : Y) (d : ℕ) (s : State I) (a : S) :
    ∑ w ∈ children T (node T y d),
      common r w.2 * (step (law r T y d) s (signal T C y d a)).b ≤
      (signal T C y d a).α * unread (law r T y d) s := by
  rw [← sum_mul]
  refine (mul_le_mul (child_bound r T y d) (LeanClip.cap _ _ _)
    (step _ _ _).nonneg (law r T y d).Cpos.le).trans_eq ?_
  unfold unread
  ring

lemma send_eq (y x : Y) (d : ℕ) (s : State I) (a : S) :
    Join.send T C r.p (node T y d) (joint (law r T y d) s) (unread (law r T y d) s) a
        (node T x (d+1)) =
      joint (law r T x (d+1)) (step (law r T y d) s (signal T C y d a)) := by
  funext i
  let u := law r T y d
  let v := law r T x (d+1)
  let w := signal T C y d a
  change (w.α * unread u s + w.β * (joint u s i - unread u s)) * (v.P i / u.P i) =
    v.P i * LeanClip.nextDensity u s.x (unread u s) w i
  rw [LeanClip.density_transition]
  unfold joint
  ring

def reward (A : Finset Y) (d n : ℕ) (s : State I) :=
  ∑ x ∈ A, leafR r x * survive r T C x d n s

lemma closed_reward (y : Y) (d n : ℕ) (s : State I) (h : T.n y < d) :
    reward r T C (T.cell y d) d n s = unread (law r T y d) s := by
  rw [reward, stopped_cell T y d h, sum_singleton, survive_past r T C y d n s h,
    unread, end_common r T y d h]

lemma branch_reward (y : Y) (d n : ℕ) (s : State I) :
    reward r T C (T.cell y d) d (n+1) s =
      ∑ a, ∑ w ∈ children T (node T y d),
        reward r T C w.2 (d+1) n (step (law r T y d) s (signal T C y d a)) := by
  unfold reward
  simp only [survive, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  let t := step (law r T y d) s (signal T C y d a)
  rw [Join.sum_children T y d _ (fun x => leafR r x * survive r T C x (d+1) n t)
    (fun _ _ => rfl)]
  apply sum_congr rfl
  intro x hx
  rw [same_law r T hx, same_signal T C hx]

/-- Every clipped continuation realizes the indicated stopped reward,
including histories of probability zero. -/
theorem clipped_delivery (n d : ℕ) (y : Y) (s : State I) (hd : d+n = height T + 1) :
    Join.Delivery T C r.p (node T y d) (joint (law r T y d) s) (unread (law r T y d) s)
      (reward r T C (T.cell y d) d n s) := by
  induction n generalizing d y s with
  | zero =>
    have h : T.n y < d := by have := Join.height_le T y; omega
    rw [closed_reward r T C y d 0 s h]
    exact .close ((Join.stopped_iff T y d).mpr h) (mul_nonneg (law r T y d).Cpos.le s.nonneg)
      (fun i => (LeanClip.unread_bounds _ _ i).2)
  | succ n ih =>
    by_cases h : T.n y < d
    · rw [closed_reward r T C y d (n+1) s h]
      exact .close ((Join.stopped_iff T y d).mpr h) (mul_nonneg (law r T y d).Cpos.le s.nonneg)
        (fun i => (LeanClip.unread_bounds _ _ i).2)
    let t := fun a => step (law r T y d) s (signal T C y d a)
    rw [branch_reward]
    refine .branch (mt (Join.stopped_iff T y d).mp h)
      (mul_nonneg (law r T y d).Cpos.le s.nonneg) (fun i => (LeanClip.unread_bounds _ _ i).2)
      (fun a w => common r w.2 * (t a).b)
      (fun a w => reward r T C w.2 (d+1) n (t a)) (supply r T C y d s) ?_
    intro a w hw
    obtain ⟨x, _, rfl⟩ := mem_image.mp hw
    change Join.Delivery T C r.p (node T x (d+1))
      (Join.send T C r.p (node T y d) (joint (law r T y d) s)
        (unread (law r T y d) s) a (node T x (d+1))) _ _
    rw [send_eq]
    exact ih (d+1) x (t a) (by omega)

/-- Total terminal unread mass, with the initial deterministic row removed. -/
def kept := ∑ y, leafR r y * survive r T C y 1 (height T) start

lemma has_leaf (B : Base Y) : Nonempty Y := by
  by_contra h
  have hz : ∑ x, B.p x = 0 := sum_eq_zero fun x _ => False.elim (h ⟨x⟩)
  exact zero_ne_one (hz.symm.trans B.total)

theorem root_delivery :
    Join.Delivery T C r.p (Join.root Y) Game.unitP 1 (kept r T C) := by
  let y := Classical.choice (has_leaf r.B)
  have h := clipped_delivery r T C (height T + 1) 0 y start (zero_add _)
  have hp : (law r T y 0).P = Game.unitP := by
    funext i
    change mass (r.p i) (T.cell y 0) = 1
    rw [T.root, normalized]
  have hu : (law r T y 0).C = 1 := by
    unfold Mass.C
    rw [hp]
    exact le_antisymm (LeanClip.low_le _ (Classical.arbitrary I)) (LeanClip.le_low fun _ => le_rfl)
  have hj : joint (law r T y 0) start = Game.unitP := by
    funext i
    simp [joint, hp, start]
  rw [Join.root_eq, hj, unread, hu, show (start : State I).b = 1 from rfl, mul_one,
    reward, T.root] at h
  simp_rw [fun x => skip_pad r T C x 0 (height T) start (.inl rfl)] at h
  exact h

/-- The feedback game is evaluated at a fixed law. Only its P field and
the tree and channel data are needed for feasibility and cost. -/
def fixed : Game I (Join.Node Y) S :=
  Join.game T C r.B (fun _ _ => 0) (fun _ => r.p)

lemma live (n d : ℕ) (y : Y) : (fixed r T C).Live 0 n (node T y d) := by
  induction n generalizing d y with
  | zero =>
    rw [Game.Live]
    exact (law r T y d).positive
  | succ n ih =>
    rw [Game.Live]
    refine ⟨⟨_, Join.child_mem T y d⟩, ?_⟩
    intro w hw
    obtain ⟨x, _, rfl⟩ := mem_image.mp hw
    exact ih (d+1) x

lemma root_live : (fixed r T C).Live 0 (height T + 1) (Join.root Y) := by
  let y := Classical.choice (has_leaf r.B)
  rw [← Join.root_eq T y]
  exact live r T C _ _ y

theorem game_kept :
    1 - kept r T C ∈ (fixed r T C).costs (height T + 1) (Join.root Y) 0 := by
  let y := Classical.choice (has_leaf r.B)
  have h := root_delivery r T C
  rw [← Join.root_eq T y] at h ⊢
  obtain ⟨π, hs, hf, he⟩ :=
    Join.extend_delivery T C r.B (fun _ _ => 0) (fun _ => r.p) (t := 0)
      (zero_add _) (live r T C (height T + 1) 0 y) h
  exact ⟨π, ⟨hs, hf⟩, congrArg (1 - ·) he⟩

lemma opt_le_of_cost {c : ℝ}
    (hc : c ∈ (fixed r T C).costs (height T + 1) (Join.root Y) 0) :
    Join.stopOpt T C r.p ≤ c := by
  letI := has_leaf r.B
  have he : (fixed r T C).optimum (height T + 1) (Join.root Y) 0 = Join.stopOpt T C r.p :=
    Join.opt_eq_stop T C r.B (fun _ _ => 0) (fun _ => r.p) (t := 0) (root_live r T C)
  obtain ⟨π, hπ, rfl⟩ := hc
  rw [← he]
  exact Game.legal.opt_le hπ

/-! ## A balance identity on one fixed path

From here on j counts reports after the dummy. Index j refers to
depth j+1, both for the state before the report and for its letter.
-/

variable (y : Y) (p : ℕ → S)

def letter (j : ℕ) := signal T C y (j+1) (p j)

def state : ℕ → State I
  | 0 => start
  | j+1 => step (law r T y (j+1)) (state j) (letter T C y p j)

def injection (j : ℕ) :=
  source r.q (law r T y (j+1)) (state r T C y p j) (letter T C y p j)

def beta (j : ℕ) := (letter T C y p j).β

def frame := LeanClip.path (R r T y) (beta T C y p) (injection r T C y p)

lemma frame_succ (j : ℕ) :
    frame r T C y p (j+1) =
      push (frame r T C y p j) (R r T y (j+1) / R r T y j)
        (letter T C y p j).β (injection r T C y p j) := by
  unfold frame
  rw [LeanClip.path]
  rfl

lemma follows (j : ℕ) :
    tracks r.q (law r T y (j+1)) (state r T C y p j) (frame r T C y p j) := by
  induction j with
  | zero => exact LeanClip.start_tracks _ _
  | succ j ih =>
    rw [state, frame_succ]
    exact LeanClip.tracks_step r.pos ih _ _

/-- Two completions of one visible history have the same state and frame. -/
lemma consistent {x : Y} {p' : ℕ → S} {d : ℕ} (hx : x ∈ T.cell y (d+1))
    (hp : ∀ k < d, p' k = p k) :
    state r T C x p' d = state r T C y p d ∧
    frame r T C x p' d = frame r T C y p d := by
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hx' := T.shrink y (Nat.le_succ (k+1)) hx
    obtain ⟨hs, hf⟩ := ih hx' (fun j hj => hp j (Nat.lt_succ_of_lt hj))
    have he : letter T C x p' k = letter T C y p k := by
      rw [letter, hp k (Nat.lt_succ_self k), same_signal T C hx']
      rfl
    simp only [state, frame_succ, injection, hs, hf, he, same_law r T hx', R,
      T.agree y _ x hx, T.agree y _ x hx', and_self]

lemma prior (d : ℕ) (a : S) :
    state r T C y (Function.update p d a) d = state r T C y p d ∧
    frame r T C y (Function.update p d a) d = frame r T C y p d := by
  apply consistent r T C y p (T.own y (d+1))
  intro k hk
  simp [hk.ne]

/-- Dividing the frame by the local R eliminates the child ratio.
The two terms on the right use different rows. -/
lemma balance_step {q : ℝ} (hq : 0 < q) {u : Mass I} {s : State I} {B : Frame I}
    (h : tracks q u s B) (v : Mass I) (w : Letter) :
    (step u s w).b + q / v.R * (push B (v.R / u.R) w.β (source q u s w)).G =
      w.α * s.b + w.β * (q / u.R * B.G) := by
  rw [LeanClip.reflected_step hq h, LeanClip.dropMass]
  field_simp [hq.ne', u.pos.ne', v.pos.ne']
  ring

lemma balance_row (d : ℕ) :
    ∑ a : S, ((state r T C y (Function.update p d a) (d+1)).b +
      r.q / R r T y (d+1) * (frame r T C y (Function.update p d a) (d+1)).G) =
    (state r T C y p d).b + r.q / R r T y d * (frame r T C y p d).G := by
  let s := state r T C y p d
  let B := frame r T C y p d
  calc
    _ = ∑ a, ((signal T C y (d+1) a).α * s.b +
          (signal T C y (d+1) a).β * (r.q / R r T y d * B.G)) := by
        apply sum_congr rfl
        intro a _
        obtain ⟨hs, hf⟩ := prior r T C y p d a
        rw [state, frame_succ, injection, hs, hf]
        have he : letter T C y (Function.update p d a) d = signal T C y (d+1) a := by
          simp [letter]
        rw [he]
        exact balance_step r.pos (follows r T C y p d) (law r T y (d+2)) _
    _ = _ := by
        simp only [signal, sum_add_distrib, ← sum_mul, Row.total, one_mul]

/-- The terminal frame summed over future signals, with the past fixed. -/
def future (n d : ℕ) :=
  ∑ z : Fin n → S, (frame r T C y (Join.fill d p z) (d+n)).G

theorem balance (n d : ℕ) :
    survive r T C y (d+1) n (state r T C y p d) +
        r.q / R r T y (d+n) * future r T C y p n d =
      (state r T C y p d).b + r.q / R r T y d * (frame r T C y p d).G := by
  induction n generalizing p d with
  | zero =>
    have he : Join.fill d p (default : Fin 0 → S) = p := by
      funext k
      simp [Join.fill, show ¬ (d ≤ k ∧ k < d+0) by omega]
    rw [future, Fintype.sum_unique, he, survive, Nat.add_zero]
  | succ n ih =>
    rw [survive, future, Join.sum_prepend, show d+(n+1) = d+1+n by omega, mul_sum,
      ← sum_add_distrib, ← balance_row r T C y p d]
    apply sum_congr rfl
    intro a _
    simp_rw [← Join.fill_prepend]
    have h := ih (Function.update p d a) (d+1)
    have hs : state r T C y (Function.update p d a) (d+1) =
        step (law r T y (d+1)) (state r T C y p d) (signal T C y (d+1) a) := by
      rw [state, (prior r T C y p d a).1]
      simp [letter]
    conv_lhs at h => rw [hs]
    exact h

lemma R_pos (j : ℕ) : 0 < R r T y j := (law r T y (j+1)).pos

lemma R_end : R r T y (height T) = leafR r y := by
  simp only [R, Join.terminal, mass, sum_singleton, leafR]

def stream (z : Slot T → S) := Join.fill 0 (fun _ => C.pad) z

lemma stream_at (z : Slot T → S) (j : Slot T) : stream T C z j.val = z j := by
  have h : 0 ≤ j.val ∧ j.val < 0 + height T := ⟨Nat.zero_le _, by rw [zero_add]; exact j.isLt⟩
  rw [stream, Join.fill, dif_pos h]
  rfl

theorem leaf_balance :
    leafR r y * survive r T C y 1 (height T) start +
      r.q * ∑ z : Slot T → S, (frame r T C y (stream T C z) (height T)).G = leafR r y := by
  have h := balance r T C y (fun _ => C.pad) (height T) 0
  rw [zero_add (height T), state, show (frame r T C y (fun _ => C.pad) 0).G = 0 from rfl,
    mul_zero, add_zero] at h
  have he := congrArg (fun b => R r T y (height T) * b) h
  dsimp only at he
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (R_pos r T y (height T)).ne',
    show (start : State I).b = 1 from rfl, mul_one, R_end] at he
  simpa only [future, zero_add, stream] using he

/-! ## Damping, including records with a zero unread prefix -/

def before (j : ℕ) := ∏ l ∈ range j, (letter T C y p l).α

lemma before_succ (j : ℕ) :
    before T C y p (j+1) = (letter T C y p j).α * before T C y p j := by
  rw [before, prod_range_succ, mul_comm]
  rfl

lemma b_le (j : ℕ) : (state r T C y p j).b ≤ before T C y p j := by
  induction j with
  | zero => simp [before, state, start]
  | succ j ih =>
    rw [state, before_succ]
    exact (LeanClip.theta _ _ _ ih).1

def fraction (j : ℕ) := (state r T C y p j).b / before T C y p j

lemma recover_b (j : ℕ) :
    fraction r T C y p j * before T C y p j = (state r T C y p j).b := by
  by_cases h : before T C y p j = 0
  · have hb := le_antisymm ((b_le r T C y p j).trans_eq h) (state r T C y p j).nonneg
    rw [h, mul_zero, hb]
  · exact div_mul_cancel₀ _ h

lemma fraction_bounds (j : ℕ) :
    0 ≤ fraction r T C y p j ∧ fraction r T C y p j ≤ 1 := by
  have hn := (state r T C y p j).nonneg
  have hb := b_le r T C y p j
  exact ⟨div_nonneg hn (hn.trans hb),
    (LeanClip.theta (law r T y (j+1)) _ (letter T C y p j) hb).2.2.1⟩

lemma fraction_anti : Antitone (fraction r T C y p) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [fraction, state, before_succ]
  exact (LeanClip.theta _ _ _ (b_le r T C y p j)).2.1

def damping (z : Slot T → S) := fraction r T C y (stream T C z)

theorem damped : Damped T (damping r T C) := by
  intro x z j _
  exact ⟨fraction_bounds r T C x _ j, fun _ hj _ => fraction_anti r T C x _ hj⟩

/-! ## Adjacent switch laws and the source in the frame -/

variable (z : Slot T → S)

/-- Although indexed by a full output and record, the witness at a real
report uses only the current vertex and the strictly earlier signals. -/
theorem damping_causal {x : Y} {w : Slot T → S} {j : ℕ} (hj : j < T.n y)
    (hx : x ∈ T.cell y (j+1)) (hw : ∀ l : Slot T, l.val < j → w l = z l) :
    damping r T C x w j = damping r T C y z j := by
  have hp (k : ℕ) (hk : k < j) : stream T C w k = stream T C z k := by
    let l : Slot T := ⟨k, hk.trans_le (hj.le.trans (Join.height_le T y))⟩
    exact (stream_at T C w l).trans ((hw l hk).trans (stream_at T C z l).symm)
  have hb : before T C x (stream T C w) j = before T C y (stream T C z) j := by
    unfold before
    apply prod_congr rfl
    intro k hk
    have h := mem_range.mp hk
    have hkx := T.shrink y (Nat.succ_le_succ h.le) hx
    rw [letter, hp k h, same_signal T C hkx]
    rfl
  unfold damping fraction
  rw [hb, (consistent r T C y _ hx hp).1]

/-- The product on the right includes every padded slot. -/
lemma likelihood {k : ℕ} (hk : k ≤ height T) :
    (Join.experiment T C).L y k z =
      before T C y (stream T C z) k * ∏ j ∈ Ico k (height T), beta T C y (stream T C z) j := by
  let p := stream T C z
  let f := fun j => if j < k then (letter T C y p j).α else beta T C y p j
  have h : (Join.experiment T C).L y k z = ∏ j : Slot T, f j.val := by
    simp only [Join.experiment, productLaws]
    apply prod_congr rfl
    intro j _
    simp only [reportRow, Join.rows, f, beta, letter,
      signal, p, stream_at, Join.row_path, Join.dummy]
    split_ifs <;> rfl
  rw [h, Fin.prod_univ_eq_prod_range, ← prod_range_mul_prod_Ico f hk]
  congr 1
  · exact prod_congr rfl fun j hj => if_pos (mem_range.mp hj)
  · exact prod_congr rfl fun j hj => if_neg (not_lt.mpr (mem_Ico.mp hj).1)

lemma likelihood_diff {j : ℕ} (hj : j < height T) :
    (Join.experiment T C).L y (j+1) z - (Join.experiment T C).L y j z =
      before T C y (stream T C z) j *
        ((letter T C y (stream T C z) j).α - (letter T C y (stream T C z) j).β) *
        ∏ l ∈ Ico (j+1) (height T), beta T C y (stream T C z) l := by
  rw [likelihood T C y z hj, likelihood T C y z hj.le, before_succ,
    prod_eq_prod_Ico_succ_bot hj]
  unfold beta
  ring

lemma law_e (j : ℕ) : (law r T y (j+1)).e r.q = e r T y j := by
  funext i
  change (mass (r.p i) (T.cell y (j+1)) - R r T y j) / r.q = mass (r.E i) (T.cell y (j+1))
  rw [expand_mass, R, add_sub_cancel_left, mul_div_cancel_left₀ _ r.pos.ne']

lemma injection_eq (j : ℕ) (i : I) :
    injection r T C y p j i =
      (state r T C y p j).b * ((letter T C y p j).α - (letter T C y p j).β) *
        factor r T y j i := by
  rw [injection, source, Mass.c, law_e]
  rfl

lemma ratio_eq (j : ℕ) : R r T y (height T) / R r T y j = shareFactor r T y j := by
  rw [R_end, leafR, R, mul_div_mul_left _ _ (sub_pos.mpr r.small).ne']
  rfl

lemma summand {j : ℕ} (hj : j < height T) (i : I) :
    R r T y (height T) / R r T y j * injection r T C y (stream T C z) j i *
        (∏ l ∈ Ico (j+1) (height T), beta T C y (stream T C z) l) =
      shareFactor r T y j * term r (Join.experiment T C) (damping r T C) y z i j := by
  rw [ratio_eq, injection_eq, term, damping, likelihood_diff T C y z hj,
    ← recover_b r T C y (stream T C z) j]
  ring

/-! ## Exactly one input for each prefix -/

lemma silent_source (j : ℕ) (hj : T.n y ≤ j) (i : I) :
    injection r T C y p j i = 0 := by
  rw [injection_eq]
  have he : (letter T C y p j).α = (letter T C y p j).β := by
    simp only [letter, signal, Join.row_path, if_neg (not_lt.mpr hj)]
  rw [he, sub_self, mul_zero, zero_mul]

/-- Truncation removes source terms from dummy steps only. Their beta
factors are retained in the suffix of every earlier term. -/
theorem prefix_eq {k : ℕ} (hk : k ≤ height T) (i : I) :
    LeanClip.prefixSum (R r T y) (beta T C y (stream T C z))
        (injection r T C y (stream T C z)) (height T) k i =
      ∑ j ∈ range (min k (T.n y)),
        shareFactor r T y j * term r (Join.experiment T C) (damping r T C) y z i j := by
  unfold LeanClip.prefixSum
  let f := fun j => R r T y (height T) / R r T y j * injection r T C y (stream T C z) j i *
    ∏ l ∈ Ico (j+1) (height T), beta T C y (stream T C z) l
  refine Eq.trans (b := ∑ j ∈ range (min k (T.n y)), f j) ?_ ?_
  · symm
    apply sum_subset (range_mono (min_le_left _ _))
    intro j hj hm
    rw [mem_range] at hj hm
    have hn : T.n y ≤ j := by omega
    simp only [f, silent_source r T C y (stream T C z) j hn i, mul_zero, zero_mul]
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    exact summand r T C y z (by omega) i

/-- Both maxima contain the empty prefix. The order of the two finite
maxima can be swapped without allowing the input to change along a prefix. -/
theorem frame_eq_charge :
    (frame r T C y (stream T C z) (height T)).G =
      chargeAt r (Join.experiment T C) (damping r T C) (shareFactor r T) y z := by
  let b := beta T C y (stream T C z)
  let f := injection r T C y (stream T C z)
  have hb : ∀ j, 0 ≤ b j := fun j => (letter T C y (stream T C z) j).hb
  rw [frame, LeanClip.prefix_max _ _ _ (R_pos r T y) hb, chargeAt]
  apply le_antisymm
  · obtain ⟨k, hk, i, hi⟩ := LeanClip.best_at (R r T y) b f (height T)
    rw [hi, prefix_eq r T C y z hk]
    refine le_trans ?_ (below _ i)
    exact le_sup' (fun m => ∑ j ∈ range m,
      shareFactor r T y j * term r (Join.experiment T C) (damping r T C) y z i j)
      (mem_range.mpr (Nat.lt_succ_of_le (min_le_right k (T.n y))))
  · apply peak_le
    intro i
    apply Finset.sup'_le
    intro k hk
    have hn : k ≤ T.n y := Nat.le_of_lt_succ (mem_range.mp hk)
    have h := hn.trans (Join.height_le T y)
    have he := prefix_eq r T C y z h i
    rw [min_eq_left hn] at he
    rw [← he]
    exact LeanClip.prefix_le_best _ _ _ h i

/-- Exact excess accounting for the policy in (11). -/
theorem cost_eq :
    1 - kept r T C =
      r.q * (1 + charged r (Join.experiment T C) (damping r T C) (shareFactor r T)) := by
  have h : kept r T C +
      r.q * charged r (Join.experiment T C) (damping r T C) (shareFactor r T) =
      1 - r.q := by
    rw [kept, charged, mul_sum, ← sum_add_distrib]
    refine Eq.trans (b := ∑ x, leafR r x) ?_ ?_
    · apply sum_congr rfl
      intro x _
      simp_rw [← frame_eq_charge]
      exact leaf_balance r T C x
    · simp only [leafR, ← mul_sum, r.B.total, mul_one]
  linarith only [h]

/-- The displayed cost belongs to both exact feasible-cost sets. -/
theorem attained :
    let c := r.q * (1 + charged r (Join.experiment T C) (damping r T C) (shareFactor r T))
    c ∈ Join.stopCosts T C r.p ∧ c ∈ (fixed r T C).costs (height T + 1) (Join.root Y) 0 := by
  dsimp only
  rw [← cost_eq]
  exact ⟨⟨_, root_delivery r T C, rfl⟩, game_kept r T C⟩

/-- The upper-bound interface for Chapter 3, with no branching or report
support assumptions. The witness is the ratio b/A along the clipped policy. -/
theorem stop_le_charged :
    ∃ θ, Damped T θ ∧ Join.stopOpt T C r.p ≤
      r.q * (1 + charged r (Join.experiment T C) θ (shareFactor r T)) :=
  ⟨damping r T C, damped r T C, opt_le_of_cost r T C (attained r T C).2⟩

#print axioms root_delivery
#print axioms damping_causal
#print axioms frame_eq_charge
#print axioms cost_eq
#print axioms attained
#print axioms stop_le_charged

end Switch.Global.Unroll
end
