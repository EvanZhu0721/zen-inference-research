import SquareFlow

/-! Finite adaptive queries, with a tape fixed before the input.
Querying an address already known is allowed. Repetitions cost nothing
and reveal no new value. -/

open Finset SquareFlow
noncomputable section
namespace PrivateRead
variable {Q A Y : Type}

inductive Tree (Q A Y : Type) where
  | stop (y : Y)
  | ask (q : Q) (next : A → Tree Q A Y)

def Tree.answer (x : Q → A) : Tree Q A Y → Y
  | .stop y => y
  | .ask q next => (next (x q)).answer x

def Tree.root (y : Y) : Tree Q A Y → ℝ
  | .stop z => hit y z
  | .ask _ _ => 0

def Tree.free : Tree Q A Y → ℝ
  | .stop _ => 1
  | .ask _ _ => 0

def Exact (P : (Q → A) → Y → ℝ) (D : Draw (Tree Q A Y)) : Prop :=
  ∀ x y, D.mean (fun T => hit y (T.answer x)) = P x y

def now (D : Draw (Tree Q A Y)) (y : Y) : ℝ := D.mean (Tree.root y)
def immediate (D : Draw (Tree Q A Y)) : ℝ := D.mean Tree.free

variable [DecidableEq Q]

def Tree.seen (x : Q → A) : Tree Q A Y → Finset Q
  | .stop _ => ∅
  | .ask q next => insert q ((next (x q)).seen x)

def Tree.reads (x : Q → A) (T : Tree Q A Y) : ℕ := (T.seen x).card

def expected (D : Draw (Tree Q A Y)) (x : Q → A) : ℝ :=
  D.mean (fun T => (T.reads x : ℝ))

def tail (D : Draw (Tree Q A Y)) (d : ℕ) (x : Q → A) : ℝ :=
  D.mean (fun T => if d < T.reads x then 1 else 0)

theorem Tree.agree (T : Tree Q A Y) (x z : Q → A)
    (h : ∀ i ∈ T.seen x, x i = z i) :
    T.answer x = T.answer z ∧ T.seen x = T.seen z := by
  induction T with
  | stop y => simp only [Tree.answer, Tree.seen, and_self]
  | ask q next ih =>
    rw [Tree.seen] at h
    obtain ⟨ha,hs⟩ := ih (x q) fun i hi => h i (mem_insert_of_mem hi)
    have he := h q (mem_insert_self _ _)
    rw [Tree.answer, Tree.answer, Tree.seen, Tree.seen, ← he, ha, hs]
    exact ⟨rfl,rfl⟩

end PrivateRead
