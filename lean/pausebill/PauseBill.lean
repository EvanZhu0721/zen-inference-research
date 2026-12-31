import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One more token, with a choice of when to price it

A tape chooses a deterministic continuation tree after a public sign has
been sent. A query returns exactly the value at its address. For a set of
addresses, the event of ever touching the set is one cold fill when the
set is a cache line. Repeated queries are allowed.
-/

namespace PauseBill
noncomputable section

def bit (b : Bool) : ℝ := if b then 1 else 0

inductive Tree (A V Y : Type) where
  | done (y : Y)
  | ask (d : A) (next : V → Tree A V Y)

variable {A V Y : Type}

def Tree.out : Tree A V Y → (A → V) → Y
  | .done y, _ => y
  | .ask d next, x => (next (x d)).out x

def Tree.touches : Tree A V Y → (A → V) → (A → Bool) → Bool
  | .done _, _, _ => false
  | .ask d next, x, s => s d || (next (x d)).touches x s

def Tree.starts : Tree A V Y → Bool
  | .done _ => false
  | .ask _ _ => true

/-- Until the first query in s, both runs see the same observations.
On a miss the complete output therefore agrees. -/
theorem Tree.replay (t : Tree A V Y) (x z : A → V) (s : A → Bool)
    (agree : ∀ d, s d = false → x d = z d) :
    t.touches x s = t.touches z s ∧ (t.touches x s = false → t.out x = t.out z) := by
  induction t with
  | done y => exact ⟨rfl, fun _ => rfl⟩
  | ask d next ih =>
    cases hd : s d with
    | true => simp [touches, hd]
    | false =>
      simp only [touches, hd, Bool.false_or, out, agree d hd]
      exact ih (z d)

theorem Tree.touches_all (t : Tree A V Y) (x : A → V) :
    t.touches x (fun _ => true) = t.starts := by
  cases t <;> simp [touches, starts]

theorem Tree.touches_none (t : Tree A V Y) (x : A → V) :
    t.touches x (fun _ => false) = false := by
  induction t <;> simp [touches, *]

/-- The law of the private tape can depend on the public history. Neither
its probabilities nor its trees take the hidden store as an argument. -/
structure Reader (A V Y : Type) where
  Tape : Type
  support : Finset Tape
  weight : Tape → ℝ
  nonneg : ∀ u ∈ support, 0 ≤ weight u
  total : ∑ u ∈ support, weight u = 1
  plan : Tape → Tree A V Y

namespace Reader

variable (p : Reader A V Y)

def mean (f : Tree A V Y → ℝ) : ℝ := ∑ u ∈ p.support, p.weight u * f (p.plan u)

def prob (x : A → V) (event : Y → Bool) : ℝ :=
  p.mean fun t => bit (event (t.out x))

def hit (x : A → V) (s : A → Bool) : ℝ :=
  p.mean fun t => bit (t.touches x s)

def first : ℝ := p.mean fun t => bit t.starts

theorem hit_all (x : A → V) : p.hit x (fun _ => true) = p.first := by
  simp only [hit, first, Tree.touches_all]

theorem hit_none (x : A → V) : p.hit x (fun _ => false) = 0 := by
  simp [hit, mean, Tree.touches_none, bit]

theorem hit_invariant (x z : A → V) (s : A → Bool)
    (agree : ∀ d, s d = false → x d = z d) : p.hit x s = p.hit z s := by
  unfold hit mean
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [((p.plan u).replay x z s agree).1]

/-- Any event's change is paid for by visits to the changed set on the
original store. No assumption on the direction of the change is needed. -/
theorem contrast (x z : A → V) (s : A → Bool) (event : Y → Bool)
    (agree : ∀ d, s d = false → x d = z d) :
    |p.prob z event - p.prob x event| ≤ p.hit x s := by
  have one (t : Tree A V Y) :
      |bit (event (t.out z)) - bit (event (t.out x))| ≤ bit (t.touches x s) := by
    cases hs : t.touches x s with
    | false => rw [(t.replay x z s agree).2 hs]; simp [bit]
    | true => cases event (t.out x) <;> cases event (t.out z) <;> norm_num [bit]
  unfold prob hit mean
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (p.nonneg u hu)]
  exact mul_le_mul_of_nonneg_left (one _) (p.nonneg u hu)

end Reader

/-- Chapter 11, equation (3), including the limiting case a = 1. -/
structure Rates where
  a : ℝ
  b : ℝ
  b0 : 0 ≤ b
  ba : b ≤ a
  a1 : a ≤ 1

abbrev Store := Bool → Bool
abbrev Policy := Reader Bool Bool Bool
abbrev Server := Bool → Policy
abbrev Layout := Bool → Bool

def separate : Layout := id
def packed : Layout := fun _ => false
def flat (i : Bool) : Store := fun _ => i
def single (h d : Bool) : Store := fun e => if e = d then h else !h

/-- A cold line is fetched once iff a query lands in its preimage.
The two possible line labels are false and true. -/
def fills (p : Policy) (l : Layout) (x : Store) (u : Bool) : ℝ :=
  p.hit x (fun d => l d == u)

def touch (p : Policy) (x : Store) (d : Bool) : ℝ := fills p separate x d

def bytes (p : Policy) (l : Layout) (x : Store) : ℝ :=
  128 * (fills p l x false + fills p l x true)

theorem bytes_separate (p : Policy) (x : Store) :
    bytes p separate x = 128 * (touch p x false + touch p x true) := rfl

theorem bytes_packed (p : Policy) (x : Store) :
    bytes p packed x = 128 * p.first := by
  change 128 * (p.hit x (fun _ => true) + p.hit x (fun _ => false)) = _
  rw [p.hit_all, p.hit_none, add_zero]

def target (q : Rates) (h : Bool) (x : Store) (y : Bool) : ℝ :=
  if x false = x true then
    if y = x false then (1 + q.a) / 2 else (1 - q.a) / 2
  else
    if y = h then (1 + q.b) / 2 else (1 - q.b) / 2

def mass (p : Policy) (x : Store) (y : Bool) : ℝ :=
  p.prob x (fun z => z == y)

def Exact (q : Rates) (h : Bool) (p : Policy) : Prop :=
  ∀ x y, mass p x y = target q h x y

/-- H is emitted fairly before any query. Each h may select an entirely
different law of private tapes. Independence between H and that tape
is unnecessary. -/
def joint (P : Server) (x : Store) (h y : Bool) : ℝ := mass (P h) x y / 2

def JointExact (q : Rates) (P : Server) : Prop :=
  ∀ x h y, joint P x h y = target q h x y / 2

theorem fair (P : Server) (x : Store) (h : Bool) :
    joint P x h false + joint P x h true = 1 / 2 := by
  unfold joint mass Reader.prob Reader.mean
  rw [← add_div, ← Finset.sum_add_distrib, ← (P h).total]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only
  cases ((P h).plan u).out x <;> simp [bit]

theorem exact_iff (q : Rates) (P : Server) :
    JointExact q P ↔ ∀ h, Exact q h (P h) := by
  constructor
  · intro hj h x y
    have e := hj x h y
    unfold joint at e
    linarith
  · intro hc x h y
    exact congrArg (· / 2) (hc h x y)

variable {p : Policy} {q : Rates} {h : Bool}

/-- Compare the two constant stores. The probability of starting is
independent of x, including when the target change is small near x. -/
theorem Exact.first_lower (ok : Exact q h p) : q.a ≤ p.first := by
  have e := p.contrast (flat (!h)) (flat h) (fun _ => true)
    (fun y => y == h) (by simp)
  change |mass p (flat h) h - mass p (flat (!h)) h| ≤ _ at e
  rw [ok, ok, p.hit_all] at e
  have b := (le_abs_self _).trans e
  cases h <;> simp [target, flat] at b <;> linarith

theorem Exact.shared_lower (ok : Exact q h p) (x : Store) :
    128 * q.a ≤ bytes p packed x := by
  rw [bytes_packed]
  linarith [ok.first_lower]

/-- A hit on the changed address is necessary to change a reply.
At the store opposite h, flipping either coordinate changes the chance
of repeating h from (1-a)/2 to (1+b)/2. -/
theorem Exact.address_lower (ok : Exact q h p) (d : Bool) :
    (q.a + q.b) / 2 ≤ touch p (flat (!h)) d := by
  have agree : ∀ e, (separate e == d) = false → flat (!h) e = single h d e := by
    intro e
    by_cases he : e = d <;> simp [separate, flat, single, he]
  have e := p.contrast (flat (!h)) (single h d) (fun e => separate e == d)
    (fun y => y == h) agree
  change |mass p (single h d) h - mass p (flat (!h)) h| ≤ touch p (flat (!h)) d at e
  rw [ok, ok] at e
  have b := (le_abs_self _).trans e
  cases h <;> cases d <;> simp [target, flat, single] at b ⊢ <;> linarith only [b]

theorem Exact.bad_lower (ok : Exact q h p) :
    128 * (q.a + q.b) ≤ bytes p separate (flat (!h)) := by
  rw [bytes_separate]
  linarith [ok.address_lower false, ok.address_lower true]

theorem packed_le_separate (p : Policy) (x : Store) :
    bytes p packed x ≤ bytes p separate x := by
  have start (t : Tree Bool Bool Bool) :
      bit t.starts ≤ bit (t.touches x (fun d => separate d == false)) +
        bit (t.touches x (fun d => separate d == true)) := by
    cases t with
    | done _ => simp [Tree.starts, Tree.touches, bit]
    | ask d next =>
      cases d <;> simp [Tree.starts, Tree.touches, separate, bit] <;>
        split <;> norm_num
  rw [bytes_packed, bytes_separate]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold Reader.first touch fills Reader.hit Reader.mean
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (start _) (p.nonneg u hu)

theorem Exact.every_lower (ok : Exact q h p) (x : Store) :
    128 * q.a ≤ bytes p separate x :=
  (ok.shared_lower x).trans (packed_le_separate p x)

/-! ## Search, as a concrete mixture of six trees -/

abbrev Ticket := Option Bool × Bool

/-- The second component is the free output or the first address.
The three modes are no read, copy and search. -/
def program (h : Bool) : Ticket → Tree Bool Bool Bool
  | (none, y) => .done y
  | (some false, d) => .ask d fun v => .done v
  | (some true, d) => .ask d fun v =>
      if v = h then .done v else .ask (!d) fun w => .done w

def weight (q : Rates) : Ticket → ℝ
  | (none, _) => (1 - q.a) / 2
  | (some false, _) => (q.a - q.b) / 2
  | (some true, _) => q.b / 2

/-- Only the search mode may change its priority. A fair bit d selects
the first address f d. A constant f is also a valid priority. -/
def guided (q : Rates) (h : Bool) (f : Bool → Bool) : Policy where
  Tape := Ticket
  support := Finset.univ
  weight := weight q
  nonneg := by
    rintro ⟨_ | (_ | _), d⟩ _
    all_goals simp only [weight]; linarith [q.b0, q.ba, q.a1]
  total := by
    simp [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool, weight]
  plan
    | (some true, d) => program h (some true, f d)
    | u => program h u

def search (q : Rates) (h : Bool) : Policy := guided q h id

/-- Integrating the six trees once keeps the policy visible in later proofs. -/
theorem guided_mean (q : Rates) (h : Bool) (order : Bool → Bool)
    (f : Tree Bool Bool Bool → ℝ) :
    (guided q h order).mean f =
      (1 - q.a) / 2 * (f (.done true) + f (.done false)) +
      (q.a - q.b) / 2 *
        (f (program h (some false, true)) + f (program h (some false, false))) +
      q.b / 2 *
        (f (program h (some true, order true)) + f (program h (some true, order false))) := by
  simp [Reader.mean, guided, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool,
    weight, program]
  ring

/-- Both priorities find h whenever it is present. -/
theorem priority_output (h d : Bool) (x : Store) :
    (program h (some true, d)).out x = if x false = h then h else x true := by
  cases d <;> cases h <;> cases hi : x false <;> cases hj : x true <;>
    simp [program, Tree.out, hi, hj]

theorem guided_exact (q : Rates) (h : Bool) (order : Bool → Bool) :
    Exact q h (guided q h order) := by
  intro x y
  unfold mass Reader.prob
  rw [guided_mean]
  simp only [priority_output]
  cases h <;> cases y <;> cases hi : x false <;> cases hj : x true <;>
    simp [program, Tree.out, target, hi, hj, bit] <;> ring

theorem search_exact (q : Rates) (h : Bool) : Exact q h (search q h) :=
  guided_exact q h id

theorem search_joint (q : Rates) : JointExact q (search q) :=
  (exact_iff q _).mpr (search_exact q)

theorem guided_first (q : Rates) (h : Bool) (order : Bool → Bool) :
    (guided q h order).first = q.a := by
  unfold Reader.first
  rw [guided_mean]
  simp [program, Tree.starts, bit]
  ring

theorem search_shared (q : Rates) (h : Bool) (x : Store) :
    bytes (search q h) packed x = 128 * q.a := by
  unfold search
  rw [bytes_packed, guided_first]

/-- An address is either first, or second after a miss at its partner. -/
theorem search_touch (q : Rates) (h : Bool) (x : Store) (d : Bool) :
    touch (search q h) x d =
      q.a / 2 + q.b / 2 * bit (x (!d) != h) := by
  unfold touch fills Reader.hit search
  rw [guided_mean]
  cases d <;> cases h <;> cases hi : x false <;> cases hj : x true <;>
    simp [program, Tree.touches, separate, bit, hi, hj] <;> ring

def count (x : Store) (t : Tree Bool Bool Bool) : ℝ :=
  bit (t.touches x (fun d => separate d == false)) +
  bit (t.touches x (fun d => separate d == true))

theorem bytes_as_mean (p : Policy) (x : Store) :
    bytes p separate x = 128 * p.mean (count x) := by
  simp [bytes, fills, Reader.hit, Reader.mean, count, mul_add, Finset.sum_add_distrib]

theorem count_search (h d : Bool) (x : Store) :
    count x (program h (some true, d)) = 1 + bit (x d != h) := by
  cases d <;> cases h <;> cases hi : x false <;> cases hj : x true <;>
    norm_num [count, program, separate, Tree.touches, hi, hj, bit]

theorem guided_bytes (q : Rates) (h : Bool) (order : Bool → Bool) (x : Store) :
    bytes (guided q h order) separate x = 128 * (q.a + q.b / 2 *
      (bit (x (order true) != h) + bit (x (order false) != h))) := by
  rw [bytes_as_mean, guided_mean, count_search, count_search]
  have zero (y : Bool) : count x (.done y) = 0 := by
    simp [count, Tree.touches, bit]
  have copy (d : Bool) : count x (program h (some false, d)) = 1 := by
    cases d <;> simp [count, program, Tree.touches, separate, bit]
  rw [zero, zero, copy, copy]
  ring

theorem guided_upper (q : Rates) (h : Bool) (order : Bool → Bool) (x : Store) :
    bytes (guided q h order) separate x ≤ 128 * (q.a + q.b) := by
  rw [guided_bytes]
  have le (b : Bool) : bit b ≤ 1 := by cases b <;> norm_num [bit]
  have sum := add_le_add (le (x (order true) != h)) (le (x (order false) != h))
  linarith only [mul_le_mul_of_nonneg_left sum q.b0]

theorem search_bad (q : Rates) (h : Bool) :
    bytes (search q h) separate (flat (!h)) = 128 * (q.a + q.b) := by
  unfold search
  rw [guided_bytes]
  cases h <;> simp [flat, bit] <;> ring

/-! ## Two orders of taking a worst case and an expectation -/

/-- The same fixed store occurs in both terms. -/
def fairBytes (P : Server) (l : Layout) (x : Store) : ℝ :=
  (bytes (P false) l x + bytes (P true) l x) / 2

theorem fair_split (P : Server) (l : Layout) (x : Store) (h : Bool) :
    fairBytes P l x = (bytes (P h) l x + bytes (P (!h)) l x) / 2 := by
  cases h <;> simp [fairBytes, add_comm]

theorem search_average (q : Rates) (x : Store) :
    fairBytes (search q) separate x = 128 * (q.a + q.b / 2) := by
  unfold fairBytes search
  rw [guided_bytes, guided_bytes]
  cases hi : x false <;> cases hj : x true <;> simp [hi, hj, bit] <;> ring

theorem search_average_packed (q : Rates) (x : Store) :
    fairBytes (search q) packed x = 128 * q.a := by
  rw [fairBytes, search_shared, search_shared]
  ring

variable {P : Server}

/-- For either equal store one branch is the expensive branch. The other
still pays for a first visit. The input is fixed before averaging. -/
theorem JointExact.equal_lower (ok : JointExact q P) (i : Bool) :
    128 * (q.a + q.b / 2) ≤ fairBytes P separate (flat i) := by
  have cond := (exact_iff q P).mp ok
  have bad := (cond (!i)).bad_lower
  rw [Bool.not_not] at bad
  rw [fair_split P _ _ i]
  linarith only [bad, (cond i).every_lower (flat i)]

theorem JointExact.shared_lower (ok : JointExact q P) (x : Store) :
    128 * q.a ≤ fairBytes P packed x := by
  have cond := (exact_iff q P).mp ok
  unfold fairBytes
  linarith only [(cond false).shared_lower x, (cond true).shared_lower x]

/-- At a fixed pause we quantify over all continuations for that sign,
without requiring a policy for the other sign. -/
def after (q : Rates) (h : Bool) (l : Layout) : Set ℝ :=
  {c | ∃ p : Policy, Exact q h p ∧ ∀ x, bytes p l x ≤ c}

def whole (q : Rates) (l : Layout) : Set ℝ :=
  {c | ∃ P : Server, JointExact q P ∧ ∀ x, fairBytes P l x ≤ c}

theorem after_separate (q : Rates) (h : Bool) :
    IsLeast (after q h separate) (128 * (q.a + q.b)) := by
  refine ⟨⟨search q h, search_exact q h, guided_upper q h id⟩, ?_⟩
  rintro c ⟨p, ok, bound⟩
  exact ok.bad_lower.trans (bound _)

theorem whole_separate (q : Rates) :
    IsLeast (whole q separate) (128 * (q.a + q.b / 2)) := by
  refine ⟨⟨search q, search_joint q, fun x => (search_average q x).le⟩, ?_⟩
  rintro c ⟨P, ok, bound⟩
  exact (ok.equal_lower false).trans (bound _)

theorem after_packed (q : Rates) (h : Bool) :
    IsLeast (after q h packed) (128 * q.a) := by
  refine ⟨⟨search q h, search_exact q h, fun x => (search_shared q h x).le⟩, ?_⟩
  rintro c ⟨p, ok, bound⟩
  exact (ok.shared_lower (flat h)).trans (bound _)

theorem whole_packed (q : Rates) :
    IsLeast (whole q packed) (128 * q.a) := by
  refine ⟨⟨search q, search_joint q, fun x => (search_average_packed q x).le⟩, ?_⟩
  rintro c ⟨P, ok, bound⟩
  exact (ok.shared_lower (flat false)).trans (bound _)

/-! ## Do the minimizers coincide? -/

/-- Whether d is ever queried can depend only on the other value. -/
theorem touch_partner (p : Policy) (x : Store) (d : Bool) :
    touch p x d = touch p (flat (x (!d))) d := by
  apply p.hit_invariant
  intro e
  cases d <;> cases e <;> simp [flat, separate]

def flip (x : Store) : Store := fun d => !(x d)

/-- The total cost on a complementary pair is independent of the pair,
whether or not the output law is correct. -/
theorem complement_sum (p : Policy) (x : Store) (h : Bool) :
    bytes p separate x + bytes p separate (flip x) =
      bytes p separate (flat h) + bytes p separate (flat (!h)) := by
  have pair (d : Bool) :
      touch p x d + touch p (flip x) d =
        touch p (flat h) d + touch p (flat (!h)) d := by
    rw [touch_partner p x d, touch_partner p (flip x) d]
    simp only [flip]
    cases h <;> cases x (!d) <;> simp [add_comm]
  simp only [bytes_separate]
  linarith only [pair false, pair true]

/-- Even just the optimal fair quote on the two equal stores forces
optimality after either sign. In particular no mixed store can be worse. -/
theorem JointExact.forces_after (ok : JointExact q P)
    (cap : ∀ i, fairBytes P separate (flat i) ≤ 128 * (q.a + q.b / 2)) (h : Bool) :
    (∀ x, bytes (P h) separate x ≤ 128 * (q.a + q.b)) ∧
    bytes (P h) separate (flat h) = 128 * q.a ∧
    bytes (P h) separate (flat (!h)) = 128 * (q.a + q.b) ∧
    ∀ d, touch (P h) (flat (!h)) d = (q.a + q.b) / 2 := by
  have cond := (exact_iff q P).mp ok
  have bills (i : Bool) :
      bytes (P i) separate (flat i) = 128 * q.a ∧
      bytes (P (!i)) separate (flat i) = 128 * (q.a + q.b) := by
    have ub := cap i
    rw [fair_split P _ _ i] at ub
    have lo := (cond i).every_lower (flat i)
    have hi := (cond (!i)).bad_lower
    rw [Bool.not_not] at hi
    constructor <;> linarith only [lo, hi, ub]
  have good := (bills h).1
  have bad := (bills (!h)).2
  rw [Bool.not_not] at bad
  refine ⟨?_, good, bad, ?_⟩
  · intro x
    linarith only [complement_sum (P h) x h, good, bad, (cond h).every_lower (flip x)]
  · intro d
    rw [bytes_separate] at bad
    cases d <;> linarith only [bad, (cond h).address_lower false, (cond h).address_lower true]

/-- The converse fails. Use h itself as the first address in the search
mode. On the fixed store d ↦ !d the first visit in that mode always misses. -/
def signPriority (q : Rates) (h : Bool) : Policy := guided q h (fun _ => h)

theorem converse_fails (q : Rates) (positive : 0 < q.b) :
    JointExact q (signPriority q) ∧
    (∀ h x, bytes (signPriority q h) separate x ≤ 128 * (q.a + q.b)) ∧
    fairBytes (signPriority q) separate Bool.not = 128 * (q.a + q.b) ∧
    128 * (q.a + q.b / 2) < fairBytes (signPriority q) separate Bool.not := by
  have cost : fairBytes (signPriority q) separate Bool.not = 128 * (q.a + q.b) := by
    unfold fairBytes signPriority
    rw [guided_bytes, guided_bytes]
    norm_num [bit]
  refine ⟨(exact_iff q _).mpr (fun h => guided_exact q h (fun _ => h)),
    fun h => guided_upper q h (fun _ => h), cost, ?_⟩
  linarith only [cost, positive]

/-! ## The closing table of Volume I -/

def exampleRates : Rates := ⟨1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num⟩

theorem closing_law (h : Bool) (x : Store) :
    (x false = x true → mass (search exampleRates h) x (x false) = 3 / 4) ∧
    (x false ≠ x true → mass (search exampleRates h) x h = 5 / 8) := by
  constructor <;> intro hx <;> rw [search_exact exampleRates h] <;>
    norm_num [target, exampleRates, hx]

/-- For h = true the witness is (--), and for h = false it is (++). -/
theorem closing_floor (ok : Exact exampleRates h p) :
    (∀ d, 3 / 8 ≤ touch p (flat (!h)) d) ∧
    96 ≤ bytes p separate (flat (!h)) ∧
    ∀ x, 64 ≤ bytes p packed x := by
  have t := ok.address_lower
  have b := ok.bad_lower
  have s := ok.shared_lower
  norm_num [exampleRates] at t b s ⊢
  exact ⟨t, b, s⟩

theorem closing_search (h : Bool) :
    Exact exampleRates h (search exampleRates h) ∧
    bytes (search exampleRates h) separate (flat (!h)) = 96 ∧
    ∀ x, bytes (search exampleRates h) separate x ≤ 96 ∧
      bytes (search exampleRates h) packed x = 64 ∧
      fairBytes (search exampleRates) separate x = 80 ∧
      fairBytes (search exampleRates) packed x = 64 := by
  refine ⟨search_exact _ _, ?_, fun x => ?_⟩
  · rw [search_bad]
    norm_num [exampleRates]
  · rw [search_shared, search_average, search_average_packed]
    have upper := guided_upper exampleRates h id x
    norm_num [exampleRates, search] at upper ⊢
    exact upper

theorem closing_prices (h : Bool) :
    IsLeast (after exampleRates h separate) 96 ∧
    IsLeast (whole exampleRates separate) 80 ∧
    IsLeast (after exampleRates h packed) 64 ∧
    IsLeast (whole exampleRates packed) 64 := by
  have a := after_separate exampleRates h
  have b := whole_separate exampleRates
  have c := after_packed exampleRates h
  have d := whole_packed exampleRates
  norm_num [exampleRates] at a b c d
  exact ⟨a, b, c, d⟩

theorem closing_priority :
    JointExact exampleRates (signPriority exampleRates) ∧
    (∀ h x, bytes (signPriority exampleRates h) separate x ≤ 96) ∧
    fairBytes (signPriority exampleRates) separate Bool.not = 96 := by
  obtain ⟨ok, upper, cost, _⟩ := converse_fails exampleRates (by norm_num [exampleRates])
  norm_num [exampleRates] at upper cost ⊢
  exact ⟨ok, upper, cost⟩

end

#print axioms Tree.replay
#print axioms Reader.contrast
#print axioms fair
#print axioms exact_iff
#print axioms Exact.address_lower
#print axioms Exact.bad_lower
#print axioms search_joint
#print axioms search_touch
#print axioms guided_bytes
#print axioms after_separate
#print axioms whole_separate
#print axioms after_packed
#print axioms whole_packed
#print axioms JointExact.forces_after
#print axioms converse_fails
#print axioms closing_law
#print axioms closing_floor
#print axioms closing_search
#print axioms closing_prices
#print axioms closing_priority

end PauseBill
