import Init

/-!
# Routing one logical query through recursive slots

All orders are fixed. Positions in a slot are in the evaluator's test order.
A tape records bottom parity replies in demand order. A successful run returns
the unconsumed suffix, so a proof ending in `some (b, [])` charges every reply.
-/

namespace MkRoute

/-- A test reads its guard and then only the selected arm. -/
inductive Expr where
  | bit
  | pair (left right : Expr)
  | test (guard hit miss : Expr)

namespace Expr

/-- Stop at the first positive header. After the last negative header,
the remaining pair needs no additional test. -/
def slots (e : Expr) : Nat → Expr
  | 0 => pair e e
  | n+1 => test e (pair e e) (slots e n)

def decoder : Nat → Expr
  | 0 => bit
  | d+1 => slots (decoder d) 7

/-- Static occurrences of bottom bits in the expanded fixed-order evaluator.
Both arms count, even though at most one of them is run. The last header
has no occurrence because its value is inferred. -/
def sites : Expr → Nat
  | bit => 1
  | pair l r => l.sites + r.sites
  | test h y n => h.sites + y.sites + n.sites

private theorem slot_sites (e : Expr) (n : Nat) :
    (slots e n).sites = (3*n + 2) * e.sites := by
  induction n with
  | zero => simp [slots, sites] <;> omega
  | succ n ih =>
    rw [slots, sites, sites, ih, Nat.mul_succ, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega

theorem decoder_sites (d : Nat) : (decoder d).sites = 23^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [decoder, slot_sites, ih, Nat.pow_succ, Nat.mul_comm]

def run : Expr → List Bool → Option (Bool × List Bool)
  | bit, [] => none
  | bit, x :: xs => some (x, xs)
  | pair l r, xs => do
      let (a, ys) ← l.run xs
      let (b, zs) ← r.run ys
      return (a != b, zs)
  | test h y n, xs => do
      let (a, ys) ← h.run xs
      if a then y.run ys else n.run ys

/-- A completed evaluation cannot be revised by appending more replies. -/
theorem run_append {e : Expr} {xs ys : List Bool} {a : Bool}
    (ok : e.run xs = some (a, ys)) (zs : List Bool) :
    e.run (xs ++ zs) = some (a, ys ++ zs) := by
  induction e generalizing xs ys a with
  | bit =>
    cases xs with
    | nil => simp [run] at ok
    | cons b bs =>
      simp [run] at ok
      simp [run, ok.1, ok.2]
  | pair l r il ir =>
    cases hl : l.run xs with
    | none => simp [run, hl] at ok
    | some p =>
      obtain ⟨b, bs⟩ := p
      cases hr : r.run bs with
      | none => simp [run, hl, hr] at ok
      | some q =>
        obtain ⟨c, cs⟩ := q
        simp [run, hl, hr] at ok
        simp [run, il hl, ir hr, ok.1, ok.2]
  | test h y n ih iy inn =>
    cases hh : h.run xs with
    | none => simp [run, hh] at ok
    | some p =>
      obtain ⟨b, bs⟩ := p
      cases b
      · simp [run, hh] at ok
        simpa [run, ih hh] using inn ok
      · simp [run, hh] at ok
        simpa [run, ih hh] using iy ok

/-- Minimum and maximum possible consumption, obtained by a fold over
the two arms. The guard itself is always charged. -/
def cost (branch : Nat → Nat → Nat) : Expr → Nat
  | bit => 1
  | pair l r => l.cost branch + r.cost branch
  | test h y n => h.cost branch + branch (y.cost branch) (n.cost branch)

theorem run_cost {e : Expr} {xs ys : List Bool} {a : Bool}
    (ok : e.run xs = some (a, ys)) :
    e.cost min + ys.length ≤ xs.length ∧ xs.length ≤ e.cost max + ys.length := by
  induction e generalizing xs ys a with
  | bit =>
    cases xs with
    | nil => simp [run] at ok
    | cons b bs =>
      simp [run] at ok
      simp [cost, ok.2, Nat.add_comm]
  | pair l r il ir =>
    cases hl : l.run xs with
    | none => simp [run, hl] at ok
    | some p =>
      obtain ⟨b, bs⟩ := p
      cases hr : r.run bs with
      | none => simp [run, hl, hr] at ok
      | some q =>
        obtain ⟨c, cs⟩ := q
        have := il hl
        have := ir hr
        simp [run, hl, hr] at ok
        rw [← ok.2, cost, cost]
        omega
  | test h y n ih iy inn =>
    cases hh : h.run xs with
    | none => simp [run, hh] at ok
    | some p =>
      obtain ⟨b, bs⟩ := p
      have := ih hh
      rw [cost, cost]
      cases b
      · simp [run, hh] at ok
        have := inn ok
        omega
      · simp [run, hh] at ok
        have := iy ok
        omega

/-- Use the same header reply at every level. A pair's right operand
carries the desired parity. -/
def emit (hit b : Bool) : Expr → List Bool
  | bit => [b]
  | pair l r => l.emit hit false ++ r.emit hit b
  | test h y n =>
      h.emit hit hit ++ (if hit then y.emit hit b else n.emit hit b)

theorem run_emit (e : Expr) (hit b : Bool) :
    e.run (e.emit hit b) = some (b, []) := by
  induction e generalizing b with
  | bit => rfl
  | pair l r il ir =>
    cases b <;> simp [run, emit, run_append (il false), ir]
  | test h y n ih iy inn =>
    cases hit <;> simp [run, emit, run_append (ih _), iy, inn]

def choose (hit : Bool) (x y : Nat) := if hit then x else y

theorem emit_length (e : Expr) (hit b : Bool) :
    (e.emit hit b).length = e.cost (choose hit) := by
  induction e generalizing b with
  | bit => rfl
  | pair l r il ir => simp [emit, cost, il, ir]
  | test h y n ih iy inn => cases hit <;> simp [emit, cost, choose, ih, iy, inn]

/-- At each slot there are two data evaluations and from one to seven
header evaluations, inclusive. -/
private theorem slots_cost (e : Expr) (n : Nat) :
    (slots e (n+1)).cost min = 3 * e.cost min ∧
    (slots e (n+1)).cost (choose true) = 3 * e.cost (choose true) ∧
    (slots e n).cost max = (n+2) * e.cost max ∧
    (slots e n).cost (choose false) = (n+2) * e.cost (choose false) := by
  induction n with
  | zero => simp [slots, cost, choose] <;> omega
  | succ n ih =>
    obtain ⟨lo, _, hi, slow⟩ := ih
    have mx : 2 * e.cost max ≤ (n + 2) * e.cost max :=
      Nat.mul_le_mul_right _ (by omega)
    constructor
    · rw [slots, cost, cost, lo]
      omega
    constructor
    · rw [slots, cost, cost, choose, if_pos rfl]
      omega
    constructor
    · rw [slots, cost, cost, hi, Nat.succ_mul (n+2)]
      omega
    · rw [slots, cost, choose, if_neg (by decide), slow, Nat.succ_mul (n+2)]
      omega

theorem decoder_cost (d : Nat) :
    (decoder d).cost min = 3^d ∧ (decoder d).cost (choose true) = 3^d ∧
    (decoder d).cost max = 9^d ∧ (decoder d).cost (choose false) = 9^d := by
  induction d with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ d ih =>
    obtain ⟨lo, fast, hi, slow⟩ := ih
    obtain ⟨a, b, _, _⟩ := slots_cost (decoder d) 6
    obtain ⟨_, _, c, f⟩ := slots_cost (decoder d) 7
    simp only [decoder, a, b, c, f, lo, fast, hi, slow, Nat.pow_succ]
    omega

theorem decoder_range {d : Nat} {xs : List Bool} {b : Bool}
    (ok : (decoder d).run xs = some (b, [])) :
    3^d ≤ xs.length ∧ xs.length ≤ 9^d := by
  obtain ⟨lo, _, hi, _⟩ := decoder_cost d
  simpa only [lo, hi, List.length_nil, Nat.add_zero] using run_cost ok

theorem extremes (d : Nat) (b : Bool) :
    let e := decoder d
    e.run (e.emit true b) = some (b, []) ∧ (e.emit true b).length = 3^d ∧
    e.run (e.emit false b) = some (b, []) ∧ (e.emit false b).length = 9^d := by
  obtain ⟨_, fast, _, slow⟩ := decoder_cost d
  exact ⟨run_emit _ _ _, (emit_length ..).trans fast, run_emit _ _ _,
    (emit_length ..).trans slow⟩

/-! ## Completing an open evaluation

A guide is a continuation of the tape, indexed by bottom replies. It
selects headers only, defaulting to a miss if the guide runs out. The
direct policy instead takes the first hit it can still force. Both
policies evaluate untouched children on shortest paths.
-/

theorem run_nil (e : Expr) : e.run [] = none := by
  induction e <;> simp_all [run]

def hint (e : Expr) (xs : List Bool) : Bool × List Bool :=
  (e.run xs).getD (false, [])

/-- Follow just the header choices at this slot, compressing the evaluation
of each child. Stop following the guide at the data pair. -/
def follow : Expr → List Bool → Bool → List Bool
  | bit, _, b => [b]
  | pair l r, _, b => l.emit true false ++ r.emit true b
  | test h y n, guide, b =>
      let p := h.hint guide
      h.emit true p.1 ++ (if p.1 then y.follow p.2 b else n.follow p.2 b)

def span : Expr → Nat
  | bit => 1
  | pair l r => l.cost (choose true) + r.cost (choose true)
  | test h y n => h.cost (choose true) + max y.span n.span

theorem follow_spec (e : Expr) (guide : List Bool) (b : Bool) :
    e.run (e.follow guide b) = some (b, []) ∧ (e.follow guide b).length ≤ e.span := by
  induction e generalizing guide with
  | bit => exact ⟨rfl, Nat.le_refl _⟩
  | pair l r _ _ =>
    exact ⟨run_emit (pair l r) true b, Nat.le_of_eq (emit_length (pair l r) true b)⟩
  | test h y n _ iy inn =>
    cases eq : h.hint guide with
    | mk a rest =>
      cases a
      · obtain ⟨ok, le⟩ := inn rest
        simp [run, follow, eq, run_append (run_emit h true false), ok, span, emit_length]
        omega
      · obtain ⟨ok, le⟩ := iy rest
        simp [run, follow, eq, run_append (run_emit h true true), ok, span, emit_length]
        omega

inductive Policy where
  | guided (tape : List Bool)
  | direct

def aim (h : Expr) (xs : List Bool) : Policy → Bool × List Bool
  | .guided tape => h.hint (xs ++ tape)
  | .direct => (true, [])

/-- Only the currently unfinished child is repaired recursively. If it is
a guard, force the requested header. If the left data bit is already
known, solve the xor equation for the right one. -/
def fill : Expr → List Bool → Policy → Bool → List Bool
  | bit, _, _, b => [b]
  | pair l r, xs, guide, b =>
      match l.run xs with
      | none => l.fill xs guide false ++ r.emit true b
      | some (a, rest) => r.fill rest guide (a != b)
  | test h y n, xs, guide, b =>
      match h.run xs with
      | none =>
          let p := h.aim xs guide
          h.fill xs guide p.1 ++ (if p.1 then y.follow p.2 b else n.follow p.2 b)
      | some (true, rest) => y.fill rest guide b
      | some (false, rest) => n.fill rest guide b

def armCost (y n : Expr) : Policy → Nat
  | .guided _ => max y.span n.span
  | .direct => y.span

/-- A static bound on the number of additional bottom replies. -/
def reserve (guide : Policy) : Expr → Nat
  | bit => 1
  | pair l r => max (l.reserve guide + r.cost (choose true)) (r.reserve guide)
  | test h y n => max (h.reserve guide + armCost y n guide)
      (max (y.reserve guide) (n.reserve guide))

theorem fill_spec {e : Expr} {xs : List Bool} (guide : Policy) (b : Bool)
    (waiting : e.run xs = none) :
    e.run (xs ++ e.fill xs guide b) = some (b, []) ∧
    (e.fill xs guide b).length ≤ e.reserve guide := by
  induction e generalizing xs b with
  | bit =>
    cases xs with
    | nil => exact ⟨rfl, Nat.le_refl _⟩
    | cons => simp [run] at waiting
  | pair l r il ir =>
    cases hl : l.run xs with
    | none =>
      obtain ⟨ok, le⟩ := il false hl
      constructor
      · simp only [fill, hl, ← List.append_assoc]
        rw [run, run_append ok]
        cases b <;> simp [run_emit]
      · simp only [fill, hl, List.length_append, emit_length, reserve]
        omega
    | some p =>
      obtain ⟨a, rest⟩ := p
      have hr : r.run rest = none := by
        cases he : r.run rest with
        | none => rfl
        | some p => simp [run, hl, he] at waiting
      obtain ⟨ok, le⟩ := ir (a != b) hr
      constructor
      · simp [fill, hl, run, run_append hl, ok]
      · simp only [fill, hl, reserve]
        omega
  | test h y n ih iy inn =>
    cases hh : h.run xs with
    | none =>
      cases hp : h.aim xs guide with
      | mk a rest =>
        obtain ⟨ok, le⟩ := ih a hh
        cases a
        · obtain ⟨ok', le'⟩ := n.follow_spec rest b
          constructor
          · simp only [fill, hh, hp, ← List.append_assoc]
            rw [run, run_append ok]
            simpa using ok'
          · have bound : n.span ≤ armCost y n guide := by
              cases guide with
              | direct => simp [aim] at hp
              | guided _ => exact Nat.le_max_right _ _
            simp [fill, hh, hp, reserve]
            omega
        · obtain ⟨ok', le'⟩ := y.follow_spec rest b
          constructor
          · simp only [fill, hh, hp, if_pos, ← List.append_assoc]
            rw [run, run_append ok]
            simpa using ok'
          · have bound : y.span ≤ armCost y n guide := by
              cases guide with
              | direct => exact Nat.le_refl _
              | guided _ => exact Nat.le_max_left _ _
            simp [fill, hh, hp, reserve]
            omega
    | some p =>
      obtain ⟨a, rest⟩ := p
      cases a
      · simp [run, hh] at waiting
        obtain ⟨ok, le⟩ := inn b waiting
        simp [fill, hh, run, run_append hh, ok, reserve]
        omega
      · simp [run, hh] at waiting
        obtain ⟨ok, le⟩ := iy b waiting
        simp [fill, hh, run, run_append hh, ok, reserve]
        omega

/-- In the undecided case the repaired guard really returns the chosen bit. -/
theorem guard_choice {h : Expr} (y n : Expr) {xs : List Bool}
    (waiting : h.run xs = none) (guide : Policy) (b : Bool) :
    let p := h.aim xs guide
    h.run (xs ++ (test h y n).fill xs guide b) =
      some (p.1, if p.1 then y.follow p.2 b else n.follow p.2 b) := by
  dsimp only
  simp only [fill, waiting, ← List.append_assoc]
  rw [run_append (fill_spec guide _ waiting).1]
  rfl

theorem default_miss {e : Expr} {xs : List Bool} (waiting : e.run xs = none) :
    e.aim xs (.guided []) = (false, []) := by
  simp [aim, hint, waiting]

/-- The header decisions at this slot, excluding the internal decisions
of each child. An exhausted guide requests misses for its remaining tests. -/
def headers : Expr → List Bool → List Bool
  | bit, _ | pair .., _ => []
  | test h y n, xs =>
    let p := h.hint xs
    p.1 :: (if p.1 then y.headers p.2 else n.headers p.2)

private theorem observe {h : Expr} {xs rest : List Bool} {a : Bool}
    (ok : h.run xs = some (a, rest)) (y n : Expr) :
    (test h y n).headers xs =
      a :: (if a then y.headers rest else n.headers rest) := by
  simp [headers, hint, ok]

theorem follow_headers (e : Expr) (guide : List Bool) (b : Bool) :
    e.headers (e.follow guide b) = e.headers guide := by
  induction e generalizing guide with
  | bit | pair => rfl
  | test h y n _ iy inn =>
    rw [follow, observe (run_append (run_emit _ _ _) _), headers]
    cases hp : h.hint guide with
    | mk a rest => cases a <;> simp [iy, inn]

/-- On the current slot the entire sequence of logical header decisions
is retained, even when the target bit differs from the guide's output. -/
theorem fill_headers {e : Expr} {xs : List Bool} (waiting : e.run xs = none)
    (guide : List Bool) (b : Bool) :
    e.headers (xs ++ e.fill xs (.guided guide) b) = e.headers (xs ++ guide) := by
  induction e generalizing xs with
  | bit | pair => rfl
  | test h y n _ iy inn =>
    cases hh : h.run xs with
    | none =>
      rw [observe (guard_choice y n hh (.guided guide) b), headers]
      simp only [aim]
      cases hp : h.hint (xs ++ guide) with
      | mk a rest => cases a <;> simp [follow_headers]
    | some p =>
      obtain ⟨a, rest⟩ := p
      rw [observe (run_append hh _), observe (run_append hh _)]
      cases a
      · simp [run, hh] at waiting
        simp [fill, hh, inn waiting]
      · simp [run, hh] at waiting
        simp [fill, hh, iy waiting]

private theorem slots_reserve (e : Expr) (n : Nat) (g : List Bool) :
    (slots e n).span = (n+2) * e.cost (choose true) ∧
    (slots e n).reserve (.guided g) =
      e.reserve (.guided g) + (n+1) * e.cost (choose true) := by
  induction n with
  | zero => simp [slots, reserve, span, Nat.succ_mul] <;> omega
  | succ n ih =>
    obtain ⟨s, r⟩ := ih
    rw [slots, span, reserve, armCost, span, reserve, s, r]
    simp only [Nat.succ_mul]
    have := Nat.zero_le (n * e.cost (choose true))
    omega

/-- One currently open bottom parity, with at most eight further children
per level. Each untouched child is evaluated at its minimum cost. -/
def budget : Nat → Nat
  | 0 => 1
  | d+1 => budget d + 8 * 3^d

theorem decoder_reserve (d : Nat) (g : List Bool) :
    (decoder d).reserve (.guided g) = budget d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [decoder, (slots_reserve _ _ _).2, ih, (decoder_cost _).2.1, budget]

theorem budget_exact (d : Nat) : budget d + 3 = 4 * 3^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [budget, Nat.pow_succ]
    omega

theorem complete {d : Nat} {xs : List Bool}
    (waiting : (decoder d).run xs = none) (guide : List Bool) (b : Bool) :
    let rest := (decoder d).fill xs (.guided guide) b
    (decoder d).run (xs ++ rest) = some (b, []) ∧ rest.length + 3 ≤ 4 * 3^d := by
  obtain ⟨ok, le⟩ := fill_spec (.guided guide) b waiting
  rw [decoder_reserve] at le
  exact ⟨ok, (budget_exact d) ▸ Nat.add_le_add_right le 3⟩

/-- Early termination would leave at least the whole remaining suffix unread. -/
theorem proper_prefix {e : Expr} {p tail : List Bool} {a : Bool}
    (ok : e.run (p ++ tail) = some (a, [])) (ne : tail ≠ []) : e.run p = none := by
  cases hp : e.run p with
  | none => rfl
  | some q =>
    obtain ⟨c, rest⟩ := q
    have eq := (run_append hp tail).symm.trans ok
    simp [ne] at eq

/-- The advertised conclusion holds on every longest run, including ties
where the seventh header is positive. The rest of that run can be the guide. -/
theorem long_prefix {d : Nat} {xs : List Bool} {a : Bool}
    (ok : (decoder d).run xs = some (a, [])) (long : xs.length = 9^d)
    {j : Nat} (lt : j < 9^d) (b : Bool) :
    let p := xs.take j
    let rest := (decoder d).fill p (.guided (xs.drop j)) b
    (decoder d).run (p ++ rest) = some (b, []) ∧
    (decoder d).headers (p ++ rest) = (decoder d).headers xs ∧
    rest.length + 3 ≤ 4 * 3^d := by
  have waiting : (decoder d).run (xs.take j) = none := by
    apply proper_prefix (tail := xs.drop j) (a := a)
    · simpa using ok
    · intro nil
      have := congrArg List.length nil
      rw [List.length_drop, long, List.length_nil] at this
      omega
  obtain ⟨done, bound⟩ := complete waiting (xs.drop j) b
  refine ⟨done, ?_, bound⟩
  simpa only [List.take_append_drop] using fill_headers waiting (xs.drop j) b

/-- Once all bottom replies have been set, even an arbitrarily long
continuation cannot force the opposite bit. -/
theorem no_revision {e : Expr} {xs : List Bool} {a : Bool}
    (ok : e.run xs = some (a, [])) (tail : List Bool) :
    e.run (xs ++ tail) ≠ some (!a, []) := by
  rw [run_append ok]
  cases a <;> simp

theorem waiting_lt {d : Nat} {xs : List Bool}
    (waiting : (decoder d).run xs = none) : xs.length < 9^d := by
  obtain ⟨ok, _⟩ := complete waiting [] false
  have le := (decoder_range ok).2
  have ne : ((decoder d).fill xs (.guided []) false).length ≠ 0 := by
    intro he
    rw [List.length_eq_zero.mp he, List.append_nil, waiting] at ok
    contradiction
  rw [List.length_append] at le
  omega

/-! ## A sharper bound if undecided headers may be changed

Hitting the currently open guard leaves only the pair. If the guard is
already resolved, we can be inside a later test or the pair itself.
-/

private theorem slots_direct (e : Expr) (n : Nat) :
    (slots e (n+1)).reserve .direct =
      e.reserve .direct + 2 * e.cost (choose true) := by
  induction n with
  | zero =>
    simp only [slots, reserve, armCost, span]
    omega
  | succ n ih =>
    rw [slots, reserve, ih]
    simp only [armCost, span, reserve]
    omega

theorem direct_reserve (d : Nat) : (decoder d).reserve .direct = 3^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [decoder, slots_direct _ 6, ih, (decoder_cost _).2.1, Nat.pow_succ]
    omega

theorem complete_direct {d : Nat} {xs : List Bool}
    (waiting : (decoder d).run xs = none) (b : Bool) :
    let rest := (decoder d).fill xs .direct b
    (decoder d).run (xs ++ rest) = some (b, []) ∧ rest.length ≤ 3^d := by
  obtain ⟨ok, le⟩ := fill_spec .direct b waiting
  rw [direct_reserve] at le
  exact ⟨ok, le⟩

/-- The empty prefix alone rules out a smaller uniform bound. -/
theorem uniform_optimum (d m : Nat) :
    (∀ (xs : List Bool), (decoder d).run xs = none → ∀ b : Bool, ∃ rest : List Bool,
      (decoder d).run (xs ++ rest) = some (b, []) ∧ rest.length ≤ m) ↔ 3^d ≤ m := by
  constructor
  · intro feasible
    obtain ⟨rest, ok, le⟩ := feasible [] (run_nil _) false
    rw [List.nil_append] at ok
    exact Nat.le_trans (decoder_range ok).1 le
  · intro le xs waiting b
    obtain ⟨ok, bound⟩ := complete_direct waiting b
    exact ⟨_, ok, Nat.le_trans bound le⟩

/-! ## First shares, stopping, and causality

On II the first share of each pending pair carries the next auxiliary
reply. Until stopping, set the second share equal to the first. All
bottom replies so far are therefore zero. No future reply is needed.
-/

private theorem zeros_emit (e : Expr) :
    e.emit false false = List.replicate (e.cost (choose false)) false := by
  induction e with
  | bit => rfl
  | pair l r il ir => rw [emit, cost, il, ir, List.append_replicate_replicate]
  | test h y n ih _ inn =>
    simp only [emit, cost, choose, ih, inn, Bool.false_eq_true, if_false]
    rw [List.append_replicate_replicate]

theorem zeros_long (d : Nat) :
    (decoder d).run (List.replicate (9^d) false) = some (false, []) := by
  have eq := zeros_emit (decoder d)
  rw [(decoder_cost d).2.2.2] at eq
  rw [← eq, run_emit]

theorem zeros_waiting {d j : Nat} (lt : j < 9^d) :
    (decoder d).run (List.replicate j false) = none := by
  apply proper_prefix (tail := List.replicate (9^d - j) false) (a := false)
  · rw [List.append_replicate_replicate, Nat.add_sub_of_le (Nat.le_of_lt lt)]
    exact zeros_long d
  · intro eq
    have := congrArg List.length eq
    rw [List.length_replicate, List.length_nil] at this
    omega

abbrev Shares := List (Bool × Bool)

def parities (s : Shares) : List Bool := s.map fun p => p.1 != p.2

def mirror (xs : List Bool) : Shares := xs.map fun a => (a, a)

def constants (xs : List Bool) : Shares := xs.map fun a => (false, a)

def finish (last : Bool) : List Bool → Shares
  | [] => []
  | p :: ps => (last, last != p) :: constants ps

/-- `seen` records auxiliary replies obtained while the sampler still
wanted more. `last` is the stopping reply, or a constant at zero probes. -/
def route (d : Nat) (seen : List Bool) (last b : Bool) : Shares :=
  mirror seen ++ finish last
    ((decoder d).fill (List.replicate seen.length false) .direct b)

theorem parities_mirror (xs : List Bool) :
    parities (mirror xs) = List.replicate xs.length false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (a != a) :: parities (mirror xs) = _
    rw [ih, List.length_cons, List.replicate_succ]
    simp

theorem parities_finish (last : Bool) (ps : List Bool) :
    parities (finish last ps) = ps := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    simp [parities, finish, constants, List.map_map, Function.comp_def]

/-- Every pre-stop pair is already fixed and the first stopping share
is still usable. Exactly one second share is selected after that reply.
All later pairs use just the two constant addresses. -/
theorem route_shape {d : Nat} {seen : List Bool} (lt : seen.length < 9^d)
    (last b : Bool) :
    ∃ p ps, route d seen last b =
      mirror seen ++ (last, last != p) :: constants ps := by
  have waiting := zeros_waiting lt
  obtain ⟨ok, _⟩ := complete_direct waiting b
  unfold route
  cases eq : (decoder d).fill (List.replicate seen.length false) .direct b with
  | nil =>
    rw [eq, List.append_nil, waiting] at ok
    contradiction
  | cons p ps => exact ⟨p, ps, rfl⟩

/-- This covers every reply stream, target bit and stopping time in range.
Lengths count bottom parities. Each pair uses two physical probes. -/
theorem route_spec {d : Nat} {seen : List Bool} (lt : seen.length < 9^d)
    (last b : Bool) :
    let s := route d seen last b
    (decoder d).run (parities s) = some (b, []) ∧
      seen.length + 1 ≤ s.length ∧ s.length ≤ seen.length + 3^d := by
  have waiting := zeros_waiting lt
  obtain ⟨ok, le⟩ := complete_direct waiting b
  have eq : parities (route d seen last b) =
      List.replicate seen.length false ++
        (decoder d).fill (List.replicate seen.length false) .direct b := by
    unfold route parities
    rw [List.map_append, ← parities, parities_mirror, ← parities, parities_finish]
  refine ⟨eq.symm ▸ ok, ?_, ?_⟩
  · obtain ⟨p, ps, shape⟩ := route_shape lt last b
    rw [shape]
    simp [mirror]
    omega
  · have lens := congrArg List.length eq
    simp only [parities, List.length_map, List.length_append, List.length_replicate] at lens
    omega

/-- Trace of the first logical query, parametrized by the realized auxiliary
replies. The pre-stop portion is causal by `pre_stop` below. -/
def issue (d : Nat) (replies : List Bool) (b : Bool) : Shares :=
  route d replies.dropLast (replies.getLast?.getD false) b

theorem pre_stop (d : Nat) (past : List Bool) (next : Bool) (future : List Bool)
    (b : Bool) :
    (issue d (past ++ next :: future) b).take past.length = mirror past := by
  unfold issue route
  rw [List.dropLast_append_cons]
  unfold mirror
  rw [List.map_append, List.append_assoc]
  exact (List.length_map (as := past) (f := fun a => (a, a))) ▸
    List.take_left _ _

private theorem firsts_mirror (xs : List Bool) : (mirror xs).map Prod.fst = xs := by
  simp [mirror, List.map_map, Function.comp_def]

private theorem firsts_constants (xs : List Bool) :
    (constants xs).map Prod.fst = List.replicate xs.length false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change false :: (constants xs).map Prod.fst = _
    rw [ih, List.length_cons, List.replicate_succ]

/-- All auxiliary probes occur, in order, as first shares. Every subsequent
first share is constant, including the entire run at zero auxiliary cost. -/
theorem first_shares {d : Nat} {replies : List Bool} (cap : replies.length ≤ 9^d)
    (b : Bool) :
    ∃ m : Nat, (issue d replies b).map Prod.fst = replies ++ List.replicate m false := by
  rcases List.eq_nil_or_concat replies with rfl | ⟨seen, last, rfl⟩
  · have lt : ([] : List Bool).length < 9^d := Nat.pow_pos (by decide)
    obtain ⟨p, ps, eq⟩ := route_shape lt false b
    refine ⟨ps.length + 1, ?_⟩
    change (route d [] false b).map Prod.fst = _
    rw [eq, List.map_append, firsts_mirror, List.map_cons, firsts_constants,
      List.replicate_succ]
  · rw [List.concat_eq_append] at *
    have lt : seen.length < 9^d := by
      simp at cap
      omega
    obtain ⟨p, ps, eq⟩ := route_shape lt last b
    refine ⟨ps.length, ?_⟩
    rw [issue, List.dropLast_concat, List.getLast?_concat]
    change (route d seen last b).map Prod.fst = _
    rw [eq, List.map_append, firsts_mirror, List.map_cons, firsts_constants, List.append_assoc]
    rfl

theorem issue_spec {d : Nat} {replies : List Bool} (cap : replies.length ≤ 9^d)
    (b : Bool) :
    let s := issue d replies b
    (decoder d).run (parities s) = some (b, []) ∧
    replies.length ≤ s.length ∧ s.length ≤ replies.length - 1 + 3^d := by
  have lt : replies.dropLast.length < 9^d := by
    have pos : 0 < 9^d := Nat.pow_pos (by decide)
    rw [List.length_dropLast]
    omega
  obtain ⟨ok, lo, hi⟩ := route_spec lt (replies.getLast?.getD false) b
  rw [List.length_dropLast] at lo hi
  exact ⟨ok, Nat.le_trans (by omega) lo, hi⟩

/-- The last permitted auxiliary probe still leaves control of the output.
No spare bottom parity is needed after it. -/
theorem full_capacity {d : Nat} {replies : List Bool} (eq : replies.length = 9^d)
    (b : Bool) :
    let s := issue d replies b
    (decoder d).run (parities s) = some (b, []) ∧ s.length = replies.length := by
  obtain ⟨ok, lo, _⟩ := issue_spec (Nat.le_of_eq eq) b
  have hi := (decoder_range ok).2
  rw [parities, List.length_map] at hi
  exact ⟨ok, Nat.le_antisymm (eq.symm ▸ hi) lo⟩

/-! ## Continuing down a chosen logical path -/

/-- An adaptive tree after fixing the sampler's coins. A path records the
answers, so the logical query names play no role on type II. -/
inductive Tree (α : Type) where
  | leaf (output : α)
  | query (next : Bool → Tree α)

variable {α : Type}

def walk (e : Expr) : Tree α → List Bool → Option (α × List Bool)
  | .leaf y, tape => some (y, tape)
  | .query k, tape => do
      let (b, rest) ← e.run tape
      walk e (k b) rest

def tailTape (d : Nat) : List Bool → List Bool
  | [] => []
  | b :: bs => (decoder d).emit true b ++ tailTape d bs

theorem tail_length (d : Nat) (bs : List Bool) :
    (tailTape d bs).length = 3^d * bs.length := by
  induction bs with
  | nil => simp [tailTape]
  | cons b bs ih =>
    rw [tailTape, List.length_append, (extremes d b).2.1, ih, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

theorem walk_tail {t : Tree α} {bs : List Bool} {y : α}
    (path : walk bit t bs = some (y, [])) (d : Nat) :
    walk (decoder d) t (tailTape d bs) = some (y, []) := by
  induction t generalizing bs with
  | leaf z =>
    simp [walk] at path
    simp [walk, path.1, path.2, tailTape]
  | query k ih =>
    cases bs with
    | nil => simp [walk, run] at path
    | cons b bs =>
      change walk bit (k b) bs = some (y, []) at path
      rw [tailTape, walk, run_append (run_emit _ _ _)]
      exact ih b path

def serve (d : Nat) (replies : List Bool) (b : Bool) (bs : List Bool) : Shares :=
  issue d replies b ++ constants (tailTape d bs)

/-- For any feasible nonempty path of length K and Q auxiliary replies,
the physical cost is at most 2 ((Q - 1)₊ + 3^d K). -/
theorem path_spec {t : Tree α} {b : Bool} {bs : List Bool} {y : α}
    (path : walk bit t (b :: bs) = some (y, []))
    {d : Nat} {replies : List Bool} (cap : replies.length ≤ 9^d) :
    let s := serve d replies b bs
    walk (decoder d) t (parities s) = some (y, []) ∧
    2 * s.length ≤ 2 * (replies.length - 1 + 3^d * (b :: bs).length) := by
  obtain ⟨ok, _, le⟩ := issue_spec cap b
  constructor
  · cases t with
    | leaf z => simp [walk] at path
    | query k =>
      change walk bit (k b) bs = some (y, []) at path
      have eq : parities (serve d replies b bs) =
          parities (issue d replies b) ++ tailTape d bs := by
        simp [serve, constants, parities, List.map_map, Function.comp_def]
      rw [eq, walk, run_append ok]
      exact walk_tail path d
  · simp only [serve, constants, List.length_append, List.length_map,
      tail_length, List.length_cons, Nat.mul_succ]
    omega

end Expr
end MkRoute

#print axioms MkRoute.Expr.decoder_sites
#print axioms MkRoute.Expr.decoder_range
#print axioms MkRoute.Expr.extremes
#print axioms MkRoute.Expr.fill_spec
#print axioms MkRoute.Expr.fill_headers
#print axioms MkRoute.Expr.budget_exact
#print axioms MkRoute.Expr.complete
#print axioms MkRoute.Expr.long_prefix
#print axioms MkRoute.Expr.no_revision
#print axioms MkRoute.Expr.waiting_lt
#print axioms MkRoute.Expr.complete_direct
#print axioms MkRoute.Expr.uniform_optimum
#print axioms MkRoute.Expr.zeros_long
#print axioms MkRoute.Expr.pre_stop
#print axioms MkRoute.Expr.first_shares
#print axioms MkRoute.Expr.issue_spec
#print axioms MkRoute.Expr.full_capacity
#print axioms MkRoute.Expr.path_spec
