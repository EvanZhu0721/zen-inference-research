import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two deadlines with a fair reveal or erasure. The private tape can have any
finite set of outcomes and any real law, independent of the reveal coin.
-/

noncomputable section
open Finset
namespace Deadlines

variable {Ω : Type} [Fintype Ω]

structure Tape (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nn : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

variable {A B : Type} [DecidableEq A] [DecidableEq B]

def Tape.hit (P : Tape Ω) (f : Ω → A) (a : A) : ℝ :=
  ∑ ω, if f ω = a then P.w ω else 0

theorem Tape.nonneg (P : Tape Ω) (f : Ω → A) (a : A) : 0 ≤ P.hit f a := by
  apply sum_nonneg
  intro ω _
  split
  · exact P.nn ω
  · exact le_rfl

theorem Tape.mono (P : Tape Ω) {f : Ω → A} {g : Ω → B} {a : A} {b : B}
    (sub : ∀ ω, 0 < P.w ω → f ω = a → g ω = b) :
    P.hit f a ≤ P.hit g b := by
  apply sum_le_sum
  intro ω _
  rcases (P.nn ω).eq_or_lt with h | h
  · simp [← h]
  by_cases e : f ω = a
  · simp [e, sub ω h e]
  · simp only [if_neg e]
    split
    · exact h.le
    · exact le_rfl

theorem Tape.atom (P : Tape Ω) (f : Ω → A) (ω : Ω) : P.w ω ≤ P.hit f (f ω) := by
  have h := single_le_sum (s := univ)
    (f := fun u => if f u = f ω then P.w u else 0)
    (fun u _ => by dsimp only; split; exact P.nn u; exact le_rfl) (mem_univ ω)
  simpa only [if_pos rfl] using h

theorem Tape.bits (P : Tape Ω) (f : Ω → Bool) :
    P.hit f false + P.hit f true = 1 := by
  rw [Tape.hit, Tape.hit, ← sum_add_distrib, ← P.total]
  apply sum_congr rfl
  intro ω _
  cases f ω <;> simp

abbrev Word := Bool × Bool

def see (i reveal : Bool) : Option Bool := if reveal then some i else none

/-- Stage zero can commit the first bit. By stage one a whole word may
be committed. At stage two the input is available. A word already completed
at zero is represented by the same commitment on every stage-one branch. -/
structure Device (Ω : Type) where
  early : Ω → Option Bool
  done : Option Bool → Ω → Option Word
  out : Bool → Bool → Ω → Word
  keepFirst : ∀ i c ω b, early ω = some b → (out i c ω).1 = b
  keepWord : ∀ i c ω y, done (see i c) ω = some y → out i c ω = y

variable (P : Tape Ω) (D : Device Ω)

def target (i : Bool) (y : Word) : ℝ :=
  if y = (false,i) ∨ y = (true,false) then 1/2 else 0

def Exact : Prop := ∀ i y,
  (P.hit (D.out i false) y + P.hit (D.out i true) y) / 2 = target i y

def earlyMass (b : Bool) := P.hit D.early (some b)
def rate := earlyMass P D false + earlyMass P D true
def late (i : Bool) :=
  (P.hit (D.done none) none + P.hit (D.done (some i)) none) / 2
def first (i c : Bool) (ω : Ω) := (D.out i c ω).1

variable {P D}

/-- Exactness forces the target support on each branch of positive mass. -/
theorem Exact.allowed (e : Exact P D) (i c : Bool) (ω : Ω) (hw : 0 < P.w ω) :
    D.out i c ω = (false,i) ∨ D.out i c ω = (true,false) := by
  by_contra h
  have ht := e i (D.out i c ω)
  rw [target, if_neg h] at ht
  have h1 := P.atom (D.out i c) ω
  have h2 := P.nonneg (D.out i (!c)) (D.out i c ω)
  cases c <;> simp only [Bool.not_false, Bool.not_true] at h2 <;> linarith

theorem Exact.first_mass (e : Exact P D) (i c : Bool) :
    P.hit (first D i c) false = P.hit (D.out i c) (false,i) := by
  apply le_antisymm
  · apply P.mono
    intro ω hw h
    rcases e.allowed i c ω hw with eq | eq
    · exact eq
    · simp [first, eq] at h
  · apply P.mono
    intro ω _ h
    simp [first, h]

/-- With the first bit zero, the erased branch cannot finish before the
input is read. The very same tape would have to give both different tails. -/
theorem Exact.must_wait (e : Exact P D) (i : Bool) (ω : Ω) (hw : 0 < P.w ω)
    (h : first D i false ω = false) : D.done none ω = none := by
  cases d : D.done none ω with
  | none => rfl
  | some y =>
    have hy (j : Bool) : D.out j false ω = y := D.keepWord j false ω y d
    have a := e.allowed false false ω hw
    have b := e.allowed true false ω hw
    rw [hy] at a b
    rw [first, hy] at h
    rcases a with a | a
    · simp [a] at b
    · simp [a] at h

theorem Exact.erase_bound (e : Exact P D) (i : Bool) :
    max (earlyMass P D false) (earlyMass P D true) ≤ P.hit (first D i false) false := by
  apply max_le
  · exact P.mono (fun ω _ h => D.keepFirst i false ω false h)
  · have t := e i (false,i)
    rw [← e.first_mass, ← e.first_mass, target, if_pos (Or.inl rfl)] at t
    have b : earlyMass P D true ≤ P.hit (first D i true) true :=
      P.mono (fun ω _ h => D.keepFirst i true ω true h)
    linarith [P.bits (first D i true)]

theorem Exact.lower (e : Exact P D) (i : Bool) :
    max (earlyMass P D false) (earlyMass P D true) / 2 ≤ late P D i := by
  have sub : P.hit (first D i false) false ≤ P.hit (D.done none) none :=
    P.mono (e.must_wait i)
  unfold late
  linarith [e.erase_bound i, P.nonneg (D.done (some i)) none]

theorem Exact.quarter (e : Exact P D) (i : Bool) : rate P D / 4 ≤ late P D i := by
  unfold rate
  linarith [e.lower i, le_max_left (earlyMass P D false) (earlyMass P D true),
    le_max_right (earlyMass P D false) (earlyMass P D true)]


theorem Exact.cap (e : Exact P D) (b : Bool) : earlyMass P D b ≤ 1/2 := by
  have t := e false (false,false)
  rw [← e.first_mass, ← e.first_mass, target, if_pos (Or.inl rfl)] at t
  have keep (c : Bool) : earlyMass P D b ≤ P.hit (first D false c) b :=
    P.mono (fun ω _ h => D.keepFirst false c ω b h)
  cases b <;> linarith [keep true, keep false, P.bits (first D false true),
    P.bits (first D false false)]

/-! Optimal policy for each separate split a,b of the early rate.
A ticket some (now,b) fixes the first bit b, either now or at stage one.
A ticket none sets the first bit to zero exactly on reveal. -/

abbrev Ticket := Option (Bool × Bool)

def weight (a b : ℝ) : Ticket → ℝ
  | none => 1 - 2 * max a b
  | some (true,false) => a
  | some (true,true) => b
  | some (false,false) => max a b - a
  | some (false,true) => max a b - b

def feasible (a b : ℝ) := 0 ≤ a ∧ a ≤ 1/2 ∧ 0 ≤ b ∧ b ≤ 1/2

def lottery (a b : ℝ) (h : feasible a b) : Tape Ticket where
  w := weight a b
  nn := by
    obtain ⟨ha,ua,hb,ub⟩ := h
    rintro (_ | ⟨now,y⟩)
    · change 0 ≤ 1 - 2 * max a b
      linarith [max_le ua ub]
    · cases now <;> cases y <;> simp only [weight] <;>
        linarith [le_max_left a b, le_max_right a b]
  total := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, weight]
    ring

def pick (c : Bool) : Ticket → Bool
  | none => !c
  | some (_,b) => b

def play (i c : Bool) (t : Ticket) : Word :=
  (pick c t, if pick c t then false else i)

def policy : Device Ticket where
  early t := match t with
    | some (true,b) => some b
    | _ => none
  done x t := match x with
    | some i => some (play i true t)
    | none => if pick false t then some (true,false) else none
  out := play
  keepFirst := by
    rintro i c (_ | ⟨now,y⟩) b
    · simp
    · cases now <;> simp [play, pick]
  keepWord := by
    intro i c t y
    cases c
    · cases h : pick false t <;> simp [see, play, h]
    · simp [see]

theorem exact_policy {a b : ℝ} (h : feasible a b) : Exact (lottery a b h) policy := by
  rintro i ⟨u,v⟩
  unfold Tape.hit
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_prod_type]
  cases i <;> cases u <;> cases v <;>
    simp [target, policy, play, pick, lottery, weight, Fintype.sum_bool] <;> ring

theorem early_policy {a b : ℝ} (h : feasible a b) :
    earlyMass (lottery a b h) policy false = a ∧ earlyMass (lottery a b h) policy true = b := by
  constructor <;>
    simp [earlyMass, Tape.hit, Fintype.sum_option, Fintype.sum_prod_type,
      Fintype.sum_bool, policy, lottery, weight]

theorem late_policy {a b : ℝ} (h : feasible a b) (i : Bool) :
    late (lottery a b h) policy i = max a b / 2 := by
  simp [late, Tape.hit, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
    policy, play, pick, lottery, weight]

theorem split_iff (a b : ℝ) :
    (∃ P : Tape Ticket, Exact P policy ∧ earlyMass P policy false = a ∧
      earlyMass P policy true = b ∧ ∀ i, late P policy i = max a b / 2) ↔ feasible a b := by
  constructor
  · rintro ⟨Q,e,rfl,rfl,_⟩
    exact ⟨Q.nonneg _ _, e.cap false, Q.nonneg _ _, e.cap true⟩
  · intro h
    exact ⟨lottery a b h, exact_policy h, (early_policy h).1, (early_policy h).2,
      late_policy h⟩

theorem achieve (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    ∃ Q : Tape Ticket, Exact Q policy ∧ rate Q policy = r ∧ ∀ i, late Q policy i = r / 4 := by
  have h : feasible (r/2) (r/2) := by
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨Q,e,a,b,t⟩ := (split_iff _ _).mpr h
  refine ⟨Q,e,?_,fun i => ?_⟩
  · rw [rate, a, b]
    ring
  · rw [t, max_self]
    ring

/-- The budget applies on each input, with a single sampler and no prior. -/
theorem budget_iff (r h : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    (∃ (S : Type) (_ : Fintype S) (Q : Tape S) (G : Device S),
      Exact Q G ∧ r ≤ rate Q G ∧ ∀ i, late Q G i ≤ h) ↔ r / 4 ≤ h := by
  constructor
  · rintro ⟨S,inst,Q,G,e,a,b⟩
    linarith [e.quarter false, b false]
  · intro bound
    obtain ⟨Q,e,a,b⟩ := achieve r hr hu
    exact ⟨Ticket,inferInstance,Q,policy,e,a.ge,fun i => (b i).le.trans bound⟩

theorem separate :
    (∃ Q : Tape Ticket, Exact Q policy ∧ rate Q policy = 1) ∧
    (∃ Q : Tape Ticket, Exact Q policy ∧ ∀ i, late Q policy i = 0) ∧
    (∀ {S : Type} [Fintype S] (Q : Tape S) (G : Device S),
      Exact Q G → rate Q G = 1 → ∀ i, 0 < late Q G i) := by
  obtain ⟨Q,e,r,_⟩ := achieve 1 zero_le_one le_rfl
  obtain ⟨R,d,_,t⟩ := achieve 0 le_rfl zero_le_one
  refine ⟨⟨Q,e,r⟩, ⟨R,d,fun i => by simpa using t i⟩, ?_⟩
  intro S inst U G exactG rateG i
  linarith [exactG.quarter i]

#print axioms Exact.must_wait
#print axioms Exact.lower
#print axioms Exact.quarter
#print axioms exact_policy
#print axioms split_iff
#print axioms achieve
#print axioms budget_iff
#print axioms separate
end Deadlines
