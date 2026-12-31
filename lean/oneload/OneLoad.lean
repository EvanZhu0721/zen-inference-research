import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One more token

Fix the private tape before varying the two hidden signs. A deterministic reader can
choose either address at each node, including an address already seen. Its leaves
are complete replies. The lower bounds therefore allow the reader to delay H.
-/

namespace OneLoad

noncomputable section

abbrev Input := Bool × Bool
abbrev Reply := Bool × Bool
abbrev Address := Bool

def fetch (x : Input) (d : Address) : Bool := if d then x.2 else x.1

inductive Tree where
  | done (out : Reply)
  | ask (d : Address) (next : Bool → Tree)

structure Run where
  out : Reply
  log : List Address

def run : Tree → Input → Run
  | .done z, _ => ⟨z, []⟩
  | .ask d k, x =>
    let r := run (k (fetch x d)) x
    ⟨r.out, d :: r.log⟩

def bit (v : Bool) : ℝ := if v then 1 else 0

def first (r : Run) : ℝ := bit (!r.log.isEmpty)

def secondVisit (r : Run) : Bool :=
  match r.log with
  | [] => false
  | d :: ds => ds.contains (!d)

def both (r : Run) : ℝ := bit (secondVisit r)

inductive Layout where
  | separate
  | packed

def line : Layout → Address → Bool
  | .separate, d => d
  | .packed, _ => false

/-- Ordered incoming line identifiers. Only misses change the resident set. -/
def fills (l : Layout) (resident : Bool → Bool) : List Address → List Bool
  | [] => []
  | d :: ds =>
    let u := line l d
    if resident u then fills l resident ds
    else u :: fills l (fun v => (v == u) || resident v) ds

def transfers (l : Layout) (r : Run) : List Bool := fills l (fun _ => false) r.log

theorem warm (l : Layout) (resident : Bool → Bool) (ds : List Address)
    (ready : ∀ d, resident (line l d) = true) : fills l resident ds = [] := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [fills, ready, ih]

theorem separate_tail (d : Address) (ds : List Address) :
    fills .separate (fun v => v == d) ds = if ds.contains (!d) then [!d] else [] := by
  induction ds with
  | nil => rfl
  | cons e ds ih =>
    have full := warm .separate (fun v => (v == !d) || (v == d)) ds
      (by intro v; cases v <;> cases d <;> rfl)
    cases e <;> cases d <;> simp at ih full <;> simp [fills, line, ih, full]

/-- With two units, the sole possible later fill is opposite the first. -/
theorem trace_shape (l : Layout) (r : Run) :
    transfers l r = match r.log with
    | [] => []
    | d :: ds =>
      match l with
      | .packed => [false]
      | .separate => if ds.contains (!d) then [d, !d] else [d] := by
  rcases r with ⟨z, _ | ⟨d, ds⟩⟩
  · rfl
  · cases l
    · simp [transfers, fills, line, separate_tail]
      split <;> rfl
    · have h := warm .packed (fun v => !v) ds (fun _ => rfl)
      simp [transfers, fills, line, h]

def bytes (l : Layout) (r : Run) : ℝ := 128 * (transfers l r).length

theorem traffic (l : Layout) (r : Run) :
    bytes l r = 128 * (first r + match l with
      | .separate => both r
      | .packed => 0) := by
  rcases r with ⟨z, _ | ⟨d, ds⟩⟩
  · cases l <;> simp [bytes, trace_shape, first, both, secondVisit, bit]
  · cases l <;> cases h : ds.contains (!d) <;>
      simp at h <;> norm_num [bytes, trace_shape, first, both, secondVisit, bit, h]

/-- Changing an address that was never requested preserves even the request log. -/
theorem replay (t : Tree) (x y : Input) (d : Address)
    (same : fetch x d = fetch y d) (only : (run t x).log.contains (!d) = false) :
    run t x = run t y := by
  induction t with
  | done => rfl
  | ask e k ih =>
    have he : e = d := by
      cases e <;> cases d <;> simp [run, List.contains_cons] at only ⊢
    subst e
    simp [run, List.contains_cons] at only
    simp only [run, ← same, ih (fetch x d) (by simpa using only)]

/-- Compare the chance of a plus in position two on the two constant stores. -/
theorem first_path (t : Tree) (x : Input) :
    bit (run t (true, true)).out.2 - bit (run t (false, false)).out.2 ≤
      first (run t x) := by
  cases t with
  | done => simp [run, first, bit]
  | ask d k =>
    simp only [run, first, List.isEmpty_cons, Bool.not_false, bit, if_true]
    split_ifs <;> norm_num

/-- The cost of a change to *any* Boolean output test when the first read agrees. -/
theorem change_path (d : Address) (k : Bool → Tree) (test : Reply → Bool)
    (x y : Input) (same : fetch x d = fetch y d) :
    bit (test (run (.ask d k) x).out) ≤
      bit (test (run (.ask d k) y).out) + both (run (.ask d k) x) := by
  simp only [run, both, secondVisit]
  cases h : (run (k (fetch x d)) x).log.contains (!d) with
  | false =>
    rw [replay _ x y d same h, same]
    simp [bit]
  | true =>
    simp only [bit, if_true]
    split_ifs <;> norm_num

/-- One diagonal can have excess mass only through paths that read both signs
on that diagonal. This is the lower-bound direction used from Chapter 4. -/
theorem diagonal_path (t : Tree) (test : Reply → Bool) :
    bit (test (run t (false, false)).out) + bit (test (run t (true, true)).out) ≤
    bit (test (run t (false, true)).out) + bit (test (run t (true, false)).out) +
      (both (run t (false, false)) + both (run t (true, true))) := by
  cases t with
  | done => simp [run, both, secondVisit, bit]
  | ask d k =>
    cases d
    · linarith only [change_path false k test (false, false) (false, true) rfl,
        change_path false k test (true, true) (true, false) rfl]
    · linarith only [change_path true k test (false, false) (true, false) rfl,
        change_path true k test (true, true) (false, true) rfl]

/-! ## Random readers

The index set and weights are input independent. Indexing a finite mixture by
private tapes allows duplicate trees and arbitrary real probabilities. -/

def profile (t : Tree) (x : Input) : Reply × Bool × Bool :=
  let r := run t x
  (r.out, !r.log.isEmpty, secondVisit r)

/-- Only finitely many deterministic behaviors matter for the joint law and
the two costs. Arbitrary private randomness can be grouped by this profile. -/
theorem finite_representatives :
    ∃ s : Finset Tree, ∀ t : Tree, ∃ u ∈ s, ∀ x,
      (run u x).out = (run t x).out ∧ first (run u x) = first (run t x) ∧
        both (run u x) = both (run t x) := by
  classical
  letI : Fintype (Set.range profile) := Fintype.ofFinite _
  let rep := fun v : Set.range profile => v.property.choose
  refine ⟨Finset.univ.image rep, fun t => ?_⟩
  let v : Set.range profile := ⟨profile t, t, rfl⟩
  refine ⟨rep v, Finset.mem_image_of_mem rep (Finset.mem_univ v), fun x => ?_⟩
  have e : profile (rep v) x = profile t x := congrFun v.property.choose_spec x
  simp only [profile, Prod.mk.injEq] at e
  exact ⟨e.1, congrArg bit e.2.1, congrArg bit e.2.2⟩

structure Rule where
  Tape : Type
  tickets : Finset Tape
  tree : Tape → Tree
  weight : Tape → ℝ
  nonneg : ∀ u ∈ tickets, 0 ≤ weight u
  total : ∑ u ∈ tickets, weight u = 1

def avg (p : Rule) (x : Input) (f : Run → ℝ) : ℝ :=
  ∑ u ∈ p.tickets, p.weight u * f (run (p.tree u) x)

def cell (z : Reply) (r : Run) : ℝ := bit (r.out == z)

def law (p : Rule) (x : Input) (z : Reply) : ℝ := avg p x (cell z)

/-- Chapter 11 (3), including the probability 1/2 of the first sign. -/
def target (a b : ℝ) (x : Input) (z : Reply) : ℝ :=
  if x.1 = x.2 then (if z.2 = x.1 then (1 + a) / 4 else (1 - a) / 4)
  else (if z.2 = z.1 then (1 + b) / 4 else (1 - b) / 4)

def Exact (p : Rule) (a b : ℝ) : Prop := ∀ x z, law p x z = target a b x z

def plus (r : Run) : ℝ := bit r.out.2

def disagreement (z : Reply) : Bool := z.1 != z.2

def miss (r : Run) : ℝ := bit (disagreement r.out)

theorem avg_add (p : Rule) (x : Input) (f g : Run → ℝ) :
    avg p x (fun r => f r + g r) = avg p x f + avg p x g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem plus_law (p : Rule) (x : Input) :
    avg p x plus = law p x (false, true) + law p x (true, true) := by
  unfold law
  rw [← avg_add]
  have h : plus = fun r => cell (false, true) r + cell (true, true) r := by
    funext r
    rcases r with ⟨⟨_ | _, _ | _⟩, ds⟩ <;> simp [plus, cell, bit]
  rw [h]

theorem miss_law (p : Rule) (x : Input) :
    avg p x miss = law p x (false, true) + law p x (true, false) := by
  unfold law
  rw [← avg_add]
  have h : miss = fun r => cell (false, true) r + cell (true, false) r := by
    funext r
    rcases r with ⟨⟨_ | _, _ | _⟩, ds⟩ <;> simp [miss, disagreement, cell, bit]
  rw [h]

theorem first_bound (p : Rule) (x : Input) :
    avg p (true, true) plus - avg p (false, false) plus ≤ avg p x first := by
  unfold avg plus
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (first_path (p.tree u) x) (p.nonneg u hu)

theorem diagonal_bound (p : Rule) (test : Reply → Bool) :
    let prob := fun x => avg p x (fun r => bit (test r.out))
    prob (false, false) + prob (true, true) ≤
      prob (false, true) + prob (true, false) +
        (avg p (false, false) both + avg p (true, true) both) := by
  simp only [avg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u hu => ?_
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (diagonal_path (p.tree u) test) (p.nonneg u hu)

variable {p : Rule} {a b : ℝ}

theorem Exact.first_lower (h : Exact p a b) (x : Input) : a ≤ avg p x first := by
  have q := first_bound p x
  unfold Exact at h
  simp only [plus_law, h, target] at q
  norm_num at q
  linarith

theorem Exact.both_sum (h : Exact p a b) :
    b ≤ avg p (false, false) both + avg p (true, true) both := by
  have q : avg p (false, false) miss + avg p (true, true) miss ≤
      avg p (false, true) miss + avg p (true, false) miss +
        (avg p (false, false) both + avg p (true, true) both) :=
    diagonal_bound p disagreement
  unfold Exact at h
  simp only [miss_law, h, target] at q
  norm_num at q
  linarith

theorem avg_bytes (p : Rule) (l : Layout) (x : Input) :
    avg p x (bytes l) = 128 * (avg p x first + match l with
      | .separate => avg p x both
      | .packed => 0) := by
  cases l <;> simp only [avg, traffic, add_zero, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_left_comm _ (128 : ℝ)]

/-- The same equal-sign row witnesses the two-read, total-read and separate-byte
bounds. Packing needs only the first-read bound, on every row. -/
theorem Exact.lower (h : Exact p a b) :
    (∀ x, a ≤ avg p x first ∧ 128 * a ≤ avg p x (bytes .packed)) ∧
    ∃ i : Bool, b / 2 ≤ avg p (i, i) both ∧
      a + b / 2 ≤ avg p (i, i) (fun r => first r + both r) ∧
      128 * (a + b / 2) ≤ avg p (i, i) (bytes .separate) := by
  constructor
  · intro x
    refine ⟨h.first_lower x, ?_⟩
    simp only [avg_bytes, add_zero]
    linarith [h.first_lower x]
  · obtain ⟨i, hi⟩ : ∃ i : Bool, b / 2 ≤ avg p (i, i) both := by
      by_cases hc : b / 2 ≤ avg p (true, true) both
      · exact ⟨true, hc⟩
      · exact ⟨false, by linarith [h.both_sum]⟩
    refine ⟨i, hi, ?_, ?_⟩
    · rw [avg_add]
      exact add_le_add (h.first_lower _) hi
    · simp only [avg_bytes]
      linarith [h.first_lower (i, i)]

/-! ## A single family of readers for all 0 ≤ b ≤ a ≤ 1 -/

structure Rates where
  a : ℝ
  b : ℝ
  b0 : 0 ≤ b
  ba : b ≤ a
  a1 : a ≤ 1

/-- H, visit, fresh sign or first address, search. On a skip the fourth bit
is unused. Deleting the last load leaves the same tape and first address. -/
abbrev Tape := Bool × Bool × Bool × Bool

def program (keep : Bool) (u : Tape) : Tree :=
  let (h, visit, d, search) := u
  if visit then
    .ask d fun s =>
      if keep && search && (s != h) then .ask (!d) fun y => .done (h, y)
      else .done (h, s)
  else .done (h, d)

def mass (q : Rates) (u : Tape) : ℝ :=
  let (_, visit, _, search) := u
  if visit then (if search then q.b / 4 else (q.a - q.b) / 4)
  else (1 - q.a) / 8

def reader (q : Rates) (keep : Bool) : Rule where
  Tape := Tape
  tickets := Finset.univ
  tree := program keep
  weight := mass q
  nonneg := by
    rintro ⟨h, v, d, s⟩ _
    simp only [mass]
    split_ifs <;> linarith [q.b0, q.ba, q.a1]
  total := by
    simp [Fintype.sum_prod_type, Fintype.sum_bool, mass]
    ring

theorem sends_first (keep : Bool) (x : Input) (u : Tape) :
    (run (program keep u) x).out.1 = u.1 := by
  rcases u with ⟨h, v, d, s⟩
  cases v <;> simp [program, run]
  split <;> rfl

/-- Complete ordered line identifiers, with cold start and no eviction.
On a fixed store the payload of each identified line is fixed as well. -/
theorem packed_trace (x : Input) (u : Tape) :
    transfers .packed (run (program true u) x) =
    transfers .packed (run (program false u) x) := by
  rcases u with ⟨h, v, d, s⟩
  cases v <;> simp only [trace_shape, program, run, Bool.false_eq_true, if_false, if_true]

/-- Exactly which tapes change the text, although their packed fills agree. -/
theorem changed_reply (x : Input) (u : Tape) :
    (run (program true u) x).out ≠ (run (program false u) x).out ↔
    x.1 ≠ x.2 ∧ secondVisit (run (program true u) x) = true := by
  rcases x with ⟨i, j⟩
  rcases u with ⟨h, v, d, s⟩
  cases i <;> cases j <;> cases h <;> cases v <;> cases d <;> cases s <;> decide

/-- The exact joint law of *both* versions. Deleting the last read sets the
unequal-input correlation parameter to zero. -/
theorem reader_law (q : Rates) (keep : Bool) :
    Exact (reader q keep) q.a (if keep then q.b else 0) := by
  rintro ⟨i, j⟩ ⟨h, y⟩
  cases keep <;> cases i <;> cases j <;> cases h <;> cases y <;>
    simp [law, avg, reader, Fintype.sum_prod_type, Fintype.sum_bool, mass, program,
      run, fetch, cell, bit, target] <;> ring

def token₁ (p : Rule) (x : Input) (h : Bool) : ℝ :=
  law p x (h, false) + law p x (h, true)

def token₂ (p : Rule) (x : Input) (y : Bool) : ℝ :=
  law p x (false, y) + law p x (true, y)

theorem Exact.marginals (ok : Exact p a b) (x : Input) (z : Bool) :
    token₁ p x z = 1 / 2 ∧ token₂ p x z =
      if x.1 = x.2 then (if z = x.1 then (1 + a) / 2 else (1 - a) / 2)
      else 1 / 2 := by
  unfold Exact at ok
  rcases x with ⟨i, j⟩
  cases i <;> cases j <;> cases z <;> constructor <;>
    simp [token₁, token₂, ok, target] <;> ring

theorem same_marginals (q : Rates) (x : Input) (z : Bool) :
    token₁ (reader q true) x z = token₁ (reader q false) x z ∧
    token₂ (reader q true) x z = token₂ (reader q false) x z := by
  have hk := (reader_law q true).marginals x z
  have hd := (reader_law q false).marginals x z
  exact ⟨hk.1.trans hd.1.symm, hk.2.trans hd.2.symm⟩

theorem joint_gap (q : Rates) (x : Input) (h y : Bool) :
    law (reader q true) x (h, y) - law (reader q false) x (h, y) =
      if x.1 = x.2 then 0 else if y = h then q.b / 4 else -(q.b / 4) := by
  rw [reader_law q true x (h, y), reader_law q false x (h, y)]
  simp only [target, if_true, Bool.false_eq_true, if_false]
  split_ifs <;> ring

theorem reader_first (q : Rates) (keep : Bool) (x : Input) :
    avg (reader q keep) x first = q.a := by
  simp [avg, reader, Fintype.sum_prod_type, Fintype.sum_bool, mass, program,
    run, first, bit]
  ring

theorem reader_both (q : Rates) (keep : Bool) (x : Input) :
    avg (reader q keep) x both = if keep then q.b / 2 else 0 := by
  rcases x with ⟨i, j⟩
  cases keep <;> cases i <;> cases j <;>
    simp [avg, reader, Fintype.sum_prod_type, Fintype.sum_bool, mass, program,
      run, fetch, both, secondVisit, bit] <;> ring

theorem reader_cost (q : Rates) (keep : Bool) (x : Input) :
    avg (reader q keep) x (bytes .separate) =
      128 * (q.a + if keep then q.b / 2 else 0) ∧
    avg (reader q keep) x (bytes .packed) = 128 * q.a := by
  simp [avg_bytes, reader_first, reader_both]

/-- Every exact rival pays at least the reader's cost on some constant input,
simultaneously in both layouts. The reader's cost is constant over all inputs. -/
theorem optimal (q : Rates) :
    Exact (reader q true) q.a q.b ∧
    ∀ p, Exact p q.a q.b → ∃ i : Bool, ∀ x l,
      avg (reader q true) x (bytes l) ≤ avg p (i, i) (bytes l) := by
  refine ⟨reader_law q true, ?_⟩
  intro p ok
  obtain ⟨ha, i, _, _, hc⟩ := ok.lower
  refine ⟨i, fun x l => ?_⟩
  cases l
  · rw [(reader_cost q true x).1]
    exact hc
  · rw [(reader_cost q true x).2]
    exact (ha _).2

/-! ## The sixteen equiprobable tapes of the closing example -/

def exampleRates : Rates := ⟨1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num⟩

def exampleRule (keep : Bool) : Rule := reader exampleRates keep

theorem sixteen (keep : Bool) :
    (exampleRule keep).tickets.card = 16 ∧
    ∀ u : Tape, (exampleRule keep).weight u = 1 / 16 := by
  constructor
  · change (Finset.univ : Finset Tape).card = 16
    decide
  · rintro ⟨h, v, d, s⟩
    change mass exampleRates (h, v, d, s) = _
    cases v <;> cases s <;> norm_num [mass, exampleRates]

theorem example_exact : Exact (exampleRule true) (1 / 2) (1 / 4) :=
  reader_law exampleRates true

theorem example_marginals (x : Input) (z : Bool) :
    token₁ (exampleRule true) x z = token₁ (exampleRule false) x z ∧
    token₂ (exampleRule true) x z = token₂ (exampleRule false) x z :=
  same_marginals exampleRates x z

theorem example_failure (x : Input) (unequal : x.1 ≠ x.2) :
    law (exampleRule true) x (true, true) = 5 / 16 ∧
    law (exampleRule false) x (true, true) = 4 / 16 ∧
    law (exampleRule true) x ≠ law (exampleRule false) x := by
  have ht := reader_law exampleRates true x (true, true)
  have hf := reader_law exampleRates false x (true, true)
  norm_num [target, unequal, exampleRates] at ht hf
  unfold exampleRule exampleRates
  refine ⟨ht, ?_, ?_⟩
  · rw [hf]
    norm_num
  · intro he
    have eq := congrFun he (true, true)
    rw [ht, hf] at eq
    norm_num at eq

theorem example_cost (x : Input) :
    avg (exampleRule true) x first = 1 / 2 ∧
    avg (exampleRule true) x both = 1 / 8 ∧
    avg (exampleRule true) x (fun r => first r + both r) = 5 / 8 ∧
    avg (exampleRule true) x (bytes .separate) = 80 ∧
    avg (exampleRule true) x (bytes .packed) = 64 ∧
    avg (exampleRule false) x (bytes .separate) = 64 ∧
    avg (exampleRule false) x (bytes .packed) = 64 := by
  norm_num [exampleRule, avg_add, avg_bytes, reader_first, reader_both, exampleRates]

theorem example_lower (h : Exact p (1 / 2) (1 / 4)) :
    (∀ x, 1 / 2 ≤ avg p x first ∧ 64 ≤ avg p x (bytes .packed)) ∧
    ∃ i : Bool, 1 / 8 ≤ avg p (i, i) both ∧
      5 / 8 ≤ avg p (i, i) (fun r => first r + both r) ∧
      80 ≤ avg p (i, i) (bytes .separate) := by
  have q := h.lower
  norm_num at q ⊢
  exact q

/-! ## Two observable conditioning events from the closing example -/

def skippedCell (z : Reply) (r : Run) : ℝ := if r.log.isEmpty then cell z r else 0

theorem skipped_mass (q : Rates) (keep : Bool) (x : Input) (z : Reply) :
    avg (reader q keep) x (skippedCell z) = (1 - q.a) / 4 := by
  rcases z with ⟨h, y⟩
  cases h <;> cases y <;>
    simp [avg, reader, Fintype.sum_prod_type, Fintype.sum_bool, mass, program, run,
      skippedCell, cell, bit] <;> ring

/-- Conditioning on the skip light changes the continuation after H = plus. -/
theorem skip_light (x : Input) (unequal : x.1 ≠ x.2) :
    let p := exampleRule true
    let g := fun y => avg p x (skippedCell (true, y))
    g false + g true = 1 / 4 ∧ g true / (g false + g true) = 1 / 2 ∧
      law p x (true, true) / token₁ p x true = 5 / 8 := by
  dsimp only
  rw [(example_exact.marginals x true).1, (example_failure x unequal).1]
  norm_num [exampleRule, skipped_mass, exampleRates]

/-- Averaging before pausing matters. On the all-plus input, the second
distinct read has different probabilities in the two first-token groups. -/
theorem paused_plus (h : Bool) :
    let p := exampleRule true
    let x : Input := (true, true)
    token₁ p x h = 1 / 2 ∧
    avg p x (fun r => if r.out.1 = h then both r else 0) / token₁ p x h =
      if h then 0 else 1 / 4 := by
  dsimp only
  rw [(example_exact.marginals _ h).1]
  unfold exampleRule avg reader
  cases h <;> simp [Fintype.sum_prod_type, Fintype.sum_bool, mass, exampleRates,
    program, run, fetch, both, secondVisit, bit]
  norm_num

end

#print axioms traffic
#print axioms replay
#print axioms finite_representatives
#print axioms diagonal_bound
#print axioms Exact.lower
#print axioms sends_first
#print axioms packed_trace
#print axioms changed_reply
#print axioms reader_law
#print axioms same_marginals
#print axioms joint_gap
#print axioms reader_cost
#print axioms optimal
#print axioms sixteen
#print axioms example_exact
#print axioms example_marginals
#print axioms example_failure
#print axioms example_cost
#print axioms example_lower
#print axioms skip_light
#print axioms paused_plus

end OneLoad
