import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three physical probes and two outside bits

A Bellman lower bound on *all* finite trees, followed by a kernel calculation
on the original physical rows. No assumption on the order of probes, on the
number of reads, or on independence of replies along a path is used.
-/

namespace ProbeTree

/-- Single bits are padded on the right. -/
abbrev Reply := Bool × Bool

structure Game (R P : Type) where
  target : R → Bool
  weight : R → ℕ
  price : P → ℕ
  observe : P → R → Reply
  actions : List P
  complete : ∀ p, p ∈ actions

/-- A policy sees only the replies to probes it actually pays for. -/
inductive Tree (P : Type) where
  | leaf (z : Bool)
  | ask (p : P) (next : Reply → Tree P)

variable {R P : Type}

def answer (g : Game R P) : Tree P → R → Bool
  | .leaf z, _ => z
  | .ask p next, r => answer g (next (g.observe p r)) r

def bill (g : Game R P) : Tree P → R → ℕ
  | .leaf _, _ => 0
  | .ask p next, r => g.price p + bill g (next (g.observe p r)) r

def Correct (g : Game R P) (d : Tree P) (s : List R) : Prop :=
  ∀ r ∈ s, answer g d r = g.target r

def total (f : R → ℕ) : List R → ℕ :=
  List.rec 0 fun x _ n => f x + n

/-- Unnormalised expected expense on a list of possible physical inputs. -/
def expense (g : Game R P) (s : List R) (d : Tree P) : ℕ :=
  total (fun r => g.weight r * bill g d r) s

def fixed {Z : Type} [BEq Z] (f : R → Z) : List R → Bool
  | [] => true
  | x :: s => s.all fun y => f y == f x

def branches (f : Reply → ℕ) : ℕ :=
  f (false, false) + f (false, true) + f (true, false) + f (true, true)

def part (g : Game R P) (s : List R) (p : P) (o : Reply) : List R :=
  s.filter fun r => g.observe p r == o

def readCost (g : Game R P) (s : List R) (prev : List R → ℕ) (p : P) : ℕ :=
  g.price p * total g.weight s + branches (fun o => prev (part g s p o))

def offer (g : Game R P) (s : List R) (prev : List R → ℕ) (p : P) (best : ℕ) : ℕ :=
  if fixed (g.observe p) s then best else min (readCost g s prev p) best

/-- The fold starts at the price of reading the menu once on every row.
This only clips the lower bound. Its soundness needs no feasibility claim
for the entire menu, even in games with indistinguishable rows. -/
def step (g : Game R P) (prev : List R → ℕ) (s : List R) : ℕ :=
  if fixed g.target s then 0
  else g.actions.foldr (offer g s prev) (total g.price g.actions * total g.weight s)

/-- At depth zero all remaining work is free. Depth counts informative
splits in the bound, independently of the depth of the policy. -/
def bound (g : Game R P) (k : ℕ) : List R → ℕ :=
  Nat.rec (fun _ => 0) (fun _ prev => step g prev) k

private theorem total_cons (f : R → ℕ) (x : R) (s : List R) :
    total f (x :: s) = f x + total f s := rfl

private theorem expense_cons (g : Game R P) (x : R) (s : List R) (d : Tree P) :
    expense g (x :: s) d = g.weight x * bill g d x + expense g s d := rfl

private theorem total_mono {f h : R → ℕ} {s : List R} (hle : ∀ r ∈ s, f r ≤ h r) :
    total f s ≤ total h s := by
  induction s with
  | nil => exact le_rfl
  | cons r s ih =>
    rw [total_cons, total_cons]
    exact Nat.add_le_add (hle r (by simp)) (ih fun x hx => hle x (List.mem_cons_of_mem r hx))

private theorem branches_mono {f h : Reply → ℕ} (hle : ∀ o, f o ≤ h o) :
    branches f ≤ branches h :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hle _) (hle _)) (hle _)) (hle _)

/-- The four reply cells partition the rows, including empty cells. -/
theorem expense_ask (g : Game R P) (s : List R) (p : P) (next : Reply → Tree P) :
    expense g s (.ask p next) =
      g.price p * total g.weight s +
      branches (fun o => expense g (part g s p o) (next o)) := by
  induction s with
  | nil => simp [expense, part, total, branches]
  | cons r s ih =>
    rw [expense_cons, total_cons, ih, bill, Nat.mul_add, Nat.mul_add,
        Nat.mul_comm (g.weight r) (g.price p)]
    rcases ho : g.observe p r with ⟨i, j⟩
    cases i <;> cases j <;>
      simp [branches, part, List.filter_cons, ho, expense_cons] <;> ac_rfl

private theorem fixed_obs (g : Game R P) (s : List R) (p : P)
    (h : fixed (g.observe p) s) : ∃ o, ∀ r ∈ s, g.observe p r = o := by
  cases s with
  | nil => exact ⟨(false, false), by simp⟩
  | cons r s =>
    refine ⟨g.observe p r, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact eq_of_beq (List.all_eq_true.mp h x hx)

private theorem fold_le (g : Game R P) (s : List R) (prev : List R → ℕ)
    (p : P) (h : ¬ fixed (g.observe p) s) (cap : ℕ) (ps : List P) (hp : p ∈ ps) :
    ps.foldr (offer g s prev) cap ≤ readCost g s prev p := by
  induction ps with
  | nil => simp at hp
  | cons z ps ih =>
    rw [List.foldr_cons, offer]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [if_neg h]
      exact min_le_left _ _
    · split
      · exact ih hp
      · exact (min_le_right _ _).trans (ih hp)

private theorem bound_succ (g : Game R P) (s : List R) (k : ℕ) :
    bound g (k + 1) s = step g (bound g k) s := rfl

theorem bound_le_read (g : Game R P) (s : List R) (k : ℕ) (p : P)
    (h : ¬ fixed (g.observe p) s) :
    bound g (k + 1) s ≤ readCost g s (bound g k) p := by
  rw [bound_succ, step]
  split
  · exact Nat.zero_le _
  · exact fold_le g s _ p h _ _ (g.complete p)

/-- A pointwise lower bound on the continuation bills certifies a
forced first read. This includes reads which reveal nothing new. -/
theorem readCost_sound (g : Game R P) (s : List R) (prev : List R → ℕ)
    (p : P) (next : Reply → Tree P) (ok : Correct g (.ask p next) s)
    (ih : ∀ o, Correct g (next o) (part g s p o) →
      prev (part g s p o) ≤ expense g (part g s p o) (next o)) :
    readCost g s prev p ≤ expense g s (.ask p next) := by
  rw [expense_ask]
  apply Nat.add_le_add_left
  apply branches_mono
  intro o
  apply ih o
  intro r hr
  obtain ⟨hs, he⟩ := List.mem_filter.mp hr
  have hh := ok r hs
  rwa [answer, eq_of_beq he] at hh

/-- An admissible lower bound for any budget of informative splits.
Induction is on the physical tree. A known reply can be followed without
decreasing the budget, so repeats cannot defeat the certificate. -/
theorem bound_sound (g : Game R P) (d : Tree P) (s : List R) (k : ℕ)
    (ok : Correct g d s) : bound g k s ≤ expense g s d := by
  induction d generalizing s k with
  | leaf z =>
    have hf : fixed g.target s := by
      cases s with
      | nil => rfl
      | cons r s =>
        apply List.all_eq_true.mpr
        intro x hx
        have hr : z = g.target r := ok r (by simp)
        have hx' : z = g.target x := ok x (List.mem_cons_of_mem r hx)
        exact (beq_iff_eq _ _).mpr (hx'.symm.trans hr)
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [bound_succ, step, if_pos hf]
      exact Nat.zero_le _
  | ask p next ih =>
    by_cases h : fixed (g.observe p) s
    · obtain ⟨o, ho⟩ := fixed_obs g s p h
      refine (ih o s k ?_).trans ?_
      · intro r hr
        have he := ok r hr
        rwa [answer, ho r hr] at he
      · apply total_mono
        intro r hr
        rw [bill, ho r hr]
        exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    · cases k with
      | zero => exact Nat.zero_le _
      | succ k =>
        exact (bound_le_read g s k p h).trans
          (readCost_sound g s _ p next ok fun o => ih o _ k)

/-! ## The uncontracted physical experiment -/

inductive Probe where
  | q | t | w | a | b

inductive Block where
  | A | B

open Probe Block

structure Row where
  x : Bool
  y : Bool
  i : Bool
  a : Bool
  b : Bool
  deriving DecidableEq

def price : Probe → ℕ
  | q => 15
  | t => 16
  | w => 8
  | a => 1536
  | b => 48

/-- Q is the sole difference between the blocks. A dummy false bit
does not carry any information. In particular T never returns X itself. -/
def observe (block : Block) (p : Probe) (r : Row) : Reply :=
  match p with
  | q => (r.y, match block with | A => r.i | B => false)
  | t => (r.y, xor r.x r.i)
  | w => (r.i, false)
  | a => (r.a, false)
  | b => (r.b, false)

def weight (r : Row) : ℕ :=
  (if r.x == r.y then 7 else 1) * (if r.a then 1 else 15) * (if r.b then 15 else 1)

def game (block : Block) : Game Row Probe where
  target := fun r => r.a && (r.x || r.b)
  weight := weight
  price := price
  observe := observe block
  actions := [q, t, w, a, b]
  complete := by intro p; cases p <;> simp

def rows : List Row :=
  [false, true].bind fun x =>
  [false, true].bind fun y =>
  [false, true].bind fun i =>
  [false, true].bind fun a =>
  [false, true].map fun b => ⟨x, y, i, a, b⟩

theorem all_rows (r : Row) : r ∈ rows := by
  have mem (u : Bool) : u ∈ [false, true] := by cases u <;> simp
  simp only [rows, List.mem_bind, List.mem_map]
  exact ⟨r.x, mem _, r.y, mem _, r.i, mem _, r.a, mem _, r.b, mem _, rfl⟩

theorem distinct_rows : rows.Nodup := by decide

theorem mass : total weight rows = 8192 := by rfl

/-- Fair X, conditional Y, fair I and the two independent outside bits. -/
theorem pricing (r : Row) :
    (weight r : ℝ) / total weight rows =
      1/2 * (if r.x = r.y then 7/8 else 1/8) * (1/2) *
        (if r.a then 1/16 else 15/16) * (if r.b then 15/16 else 1/16) := by
  rw [mass, weight]
  simp only [beq_iff_eq]
  split_ifs <;> norm_num

def Exact (block : Block) (d : Tree Probe) : Prop :=
  ∀ r, answer (game block) d r = (game block).target r

noncomputable def mean (block : Block) (d : Tree Probe) : ℝ :=
  (expense (game block) rows d : ℝ) / total weight rows

/-! ## Explicit policies -/

def readBit (p : Probe) : Tree Probe := .ask p fun z => .leaf z.1

/-- Use Y to choose the first outside bit. On a rare outcome the
continuation supplied by the caller must recover X from actual probes. -/
def plan (first : Probe) (finish : Reply → (Bool → Tree Probe) → Tree Probe) :
    Tree Probe :=
  .ask first fun z =>
    if z.1 then
      .ask a fun u =>
        if u.1 then finish z fun x => if x then .leaf true else readBit b
        else .leaf false
    else
      .ask b fun v =>
        if v.1 then readBit a
        else finish z fun x => if x then readBit a else .leaf false

/-- With Q first, A knows I already. B must actually buy W as well as T. -/
def qPlan (block : Block) : Tree Probe :=
  plan q fun z k =>
    .ask t fun j =>
      match block with
      | A => k (xor z.2 j.2)
      | B => .ask w fun i => k (xor i.1 j.2)

/-- A second optimal first move on B. -/
def tPlan : Tree Probe :=
  plan t fun j k => .ask w fun i => k (xor i.1 j.2)

theorem qPlan_exact (block : Block) : Exact block (qPlan block) := by
  rintro ⟨x, y, i, u, v⟩
  cases block <;> cases x <;> cases y <;> cases i <;> cases u <;> cases v <;> rfl

theorem tPlan_exact : Exact B tPlan := by
  rintro ⟨x, y, i, u, v⟩
  cases x <;> cases y <;> cases i <;> cases u <;> cases v <;> rfl

/-- Units of 1/16. Used only on the right of the cost checks. -/
def units : Block → ℕ
  | A => 24547
  | B => 24555

theorem qPlan_bill (block : Block) :
    expense (game block) rows (qPlan block) = units block * 512 := by
  cases block <;> rfl

theorem qPlan_mean (block : Block) : mean block (qPlan block) = (units block : ℝ) / 16 := by
  rw [mean, qPlan_bill, mass]
  cases block <;> norm_num [units]

theorem tPlan_B : Exact B tPlan ∧ mean B tPlan = 24555/16 := by
  have hc : expense (game B) rows tPlan = 12572160 := by rfl
  refine ⟨tPlan_exact, ?_⟩
  rw [mean, hc, mass]
  norm_num

theorem A_feasible : Exact A (qPlan A) ∧ mean A (qPlan A) = 24547/16 :=
  ⟨qPlan_exact A, qPlan_mean A⟩

/-! ## Repricing the same A tree

Record the local and outside charges separately, with the same replies
and control flow. Only the local subtotal gets multiplied by s.
-/

def isLocal : Probe → Bool
  | q | t | w => true
  | a | b => false

def subtotal (localPart : Bool) (d : Tree Probe) : ℕ :=
  expense { game A with
    price := fun p => if isLocal p == localPart then price p else 0 } rows d

noncomputable def scaledMeanA (s : ℝ) (d : Tree Probe) : ℝ :=
  (s * subtotal true d + subtotal false d) / total weight rows

theorem A_subtotals :
    subtotal true (qPlan A) = 16 * 8192 ∧ subtotal false (qPlan A) = 12436992 := by
  constructor <;> rfl

theorem A_scaled (s : ℝ) :
    scaledMeanA s (qPlan A) = 24547/16 + 16 * (s - 1) := by
  rw [scaledMeanA, A_subtotals.1, A_subtotals.2, mass]
  norm_num
  ring

/-! ## Independent lower certificates -/

/-- Unnormalised lower certificates by first probe. Each entry is
checked against the physical recursion before taking the minimum. -/
def firstBill : Probe → ℕ
  | q => 12572160
  | t => 12572160
  | w => 12582912
  | a => 12607104
  | b => 12595200

set_option maxHeartbeats 1800000 in
theorem first_B (p : Probe) :
    readCost (game B) rows (bound (game B) 4) p = firstBill p := by
  cases p <;> rfl

theorem five_B : bound (game B) 5 rows = 12572160 := by
  have ht : fixed (game B).target rows = false := rfl
  have ho (p : Probe) : fixed ((game B).observe p) rows = false := by cases p <;> rfl
  have menu : (game B).actions = [q, t, w, a, b] := rfl
  rw [bound_succ, step, menu]
  simp only [List.foldr_cons, List.foldr_nil, offer, ht, ho, Bool.false_eq_true, if_false, first_B]
  rfl

theorem forced_B (p : Probe) (next : Reply → Tree Probe) (ok : Exact B (.ask p next)) :
    (firstBill p : ℝ) / 8192 ≤ mean B (.ask p next) := by
  have h := readCost_sound (game B) rows (bound (game B) 4) p next
    (fun r _ => ok r) (fun o => bound_sound _ (next o) _ 4)
  rw [first_B] at h
  rw [mean, mass]
  norm_num only [Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

/-- W is cheaper than Q and T, but a W start already loses.
The two outside starts also cost at least 1536. -/
theorem other_starts_B (p : Probe) (next : Reply → Tree Probe)
    (ok : Exact B (.ask p next)) (hq : p ≠ q) (ht : p ≠ t) :
    1536 ≤ mean B (.ask p next) := by
  refine le_trans ?_ (forced_B p next ok)
  cases p <;> first | contradiction | norm_num [firstBill]

set_option maxHeartbeats 1800000 in
theorem five_A : bound (game A) 5 rows = 12568064 := by rfl

theorem mean_lower (block : Block) (d : Tree Probe) (ok : Exact block d) :
    (units block : ℝ) / 16 ≤ mean block d := by
  have h := bound_sound (game block) d rows 5 (fun r _ => ok r)
  have hcast : (bound (game block) 5 rows : ℝ) ≤ expense (game block) rows d :=
    Nat.cast_le.mpr h
  unfold mean
  rw [mass]
  refine le_trans ?_ (div_le_div_of_nonneg_right hcast (by norm_num))
  cases block
  · rw [five_A]
    norm_num [units]
  · rw [five_B]
    norm_num [units]

def attainable (block : Block) : Set ℝ :=
  {c | ∃ d : Tree Probe, Exact block d ∧ mean block d = c}

theorem optimal (block : Block) : IsLeast (attainable block) ((units block : ℝ) / 16) := by
  refine ⟨⟨qPlan block, qPlan_exact block, qPlan_mean block⟩, ?_⟩
  rintro _ ⟨d, ok, rfl⟩
  exact mean_lower block d ok

theorem B_optimal : IsLeast (attainable B) (24555/16) := optimal B

theorem A_optimal : IsLeast (attainable A) (24547/16) := optimal A

/-! ## Private coins

A tape picks a finite tree before the row is observed. The distribution
of tapes is arbitrary and there is no common bound on the tree depths.
The correctness requirement below is almost sure separately for each row.
-/

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

private theorem row_countable : Countable Row := by
  apply Function.Injective.countable (f := fun r : Row => (r.x, r.y, r.i, r.a, r.b))
  rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩
  simp

def TapeExact (block : Block) (d : Ω → Tree Probe) : Prop :=
  ∀ r, ∀ᵐ ω ∂μ, answer (game block) (d ω) r = (game block).target r

theorem simultaneous (block : Block) (d : Ω → Tree Probe) (h : TapeExact μ block d) :
    ∀ᵐ ω ∂μ, Exact block (d ω) := by
  letI := row_countable
  exact ae_all_iff.mpr h

/-- Average over physical rows first, then over the independent tape.
Only measurability of the resulting bill is needed for this expectation.
The nonnegative integral allows an infinite mean. -/
def mixedCosts (block : Block) : Set ℝ≥0∞ :=
  {c | ∃ d : Ω → Tree Probe, TapeExact μ block d ∧
    Measurable (fun ω => mean block (d ω)) ∧
    (∫⁻ ω, ENNReal.ofReal (mean block (d ω)) ∂μ) = c}

variable [IsProbabilityMeasure μ]

theorem mixed_optimal (block : Block) :
    IsLeast (mixedCosts μ block) ((units block : ℝ≥0∞) / 16) := by
  have convertCost : ENNReal.ofReal ((units block : ℝ) / 16) = (units block : ℝ≥0∞) / 16 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [← convertCost]
  constructor
  · refine ⟨fun _ => qPlan block, ?_, measurable_const, ?_⟩
    · exact fun r => Filter.eventually_of_forall fun _ => qPlan_exact block r
    · rw [lintegral_const, measure_univ, mul_one, qPlan_mean]
  · rintro _ ⟨d, ok, _, rfl⟩
    have h : ∀ᵐ ω ∂μ, ENNReal.ofReal ((units block : ℝ) / 16) ≤
        ENNReal.ofReal (mean block (d ω)) :=
      (simultaneous μ block d ok).mono fun ω hw =>
        ENNReal.ofReal_le_ofReal (mean_lower block (d ω) hw)
    have h' := lintegral_mono_ae h
    rwa [lintegral_const, measure_univ, mul_one] at h'

theorem B_mixed_optimal : IsLeast (mixedCosts μ B) (24555/16) := mixed_optimal μ B

theorem A_mixed_optimal : IsLeast (mixedCosts μ A) (24547/16) := mixed_optimal μ A

#print axioms bound_sound
#print axioms all_rows
#print axioms distinct_rows
#print axioms pricing
#print axioms first_B
#print axioms five_B
#print axioms five_A
#print axioms forced_B
#print axioms other_starts_B
#print axioms A_feasible
#print axioms A_scaled
#print axioms B_optimal
#print axioms A_optimal
#print axioms tPlan_B
#print axioms B_mixed_optimal
#print axioms A_mixed_optimal

end ProbeTree
