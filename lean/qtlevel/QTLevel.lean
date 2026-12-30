import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Three terminal answers suffice, §5

The exact level test, the first departure and the two-star bill.
Game records summarize replies before omega. Ordinary continuations list
purchases in chronological order. D and P have distinct prices but share
one test slot. Levels and stopping conditions use integer arithmetic.
-/

namespace QTLevel

/-- Any multiset of ordinary openings within the pre-crossing budget. -/
theorem count_bound (a b w j : Nat) (h : 24*a + 25*b + 32*w + 54*j ≤ 140) :
    a+b+w+j ≤ 5 := by omega

/-- After counting starred indices as ordinary ones, shift the number of
F purchases down by the number of stars. Relaxing the link between the
indices and this shift introduces precisely one spurious solution. -/
theorem balance (x y w : Nat) (d : Int) (hd : -2 ≤ d) :
    24*(x : Int) + 25*y + 32*w + 54*d = 81 ↔
    (x = 1 ∧ y = 1 ∧ w = 1 ∧ d = 0) ∨
    (x = 0 ∧ y = 5 ∧ w = 2 ∧ d = -2) := by
  constructor
  · intro h
    -- Reduce modulo 8, keeping the quotient to avoid enumerating counts.
    obtain ⟨k, hk⟩ : ∃ k : Int, (y : Int) - 2*d = 1 + 8*k := by
      refine ⟨10 - 3*(x : Int) - 3*y - 4*w - 7*d, ?_⟩
      omega
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with h0 | h1
    · have hz : d = 0 := by omega
      left
      omega
    · have hm : d = -2 := by omega
      right
      omega
  · intro h
    omega

/-- The bits s,t flag stars on A,B. The other four arguments are
unrestricted counts of ordinary A, ordinary B, tests and F purchases.
This is the entire four-row table as a single equivalence. -/
theorem classify (s t a b w j : Nat) (hs : s ≤ 1) (ht : t ≤ 1) :
    24*a + 25*b + 32*w + 54*j = 81 + 30*s + 29*t ↔
    a+s = 1 ∧ b+t = 1 ∧ w = 1 ∧ j = s+t := by
  constructor
  · intro h
    have hb := (balance (a+s) (b+t) w ((j : Int)-s-t) (by omega)).mp (by omega)
    -- The second branch requires both stars and zero A purchases.
    omega
  · intro h
    omega

/-! ## Purchases, game prefixes and ordinary continuations -/

inductive Item where
  | A | B | D | P | F

/-- Counts of positive increments. A test of either kind uses the same slot. -/
structure Counts where
  a : Nat := 0
  b : Nat := 0
  w : Nat := 0
  j : Nat := 0

def Counts.buy (c : Counts) : Item → Counts
  | .A => { c with a := c.a + 1 }
  | .B => { c with b := c.b + 1 }
  | .D | .P => { c with w := c.w + 1 }
  | .F => { c with j := c.j + 1 }

def Counts.plus (c e : Counts) : Counts :=
  ⟨c.a + e.a, c.b + e.b, c.w + e.w, c.j + e.j⟩

def Counts.size (c : Counts) := c.a + c.b + c.w + c.j

def Counts.points (c : Counts) := 24*c.a + 25*c.b + 32*c.w + 54*c.j

def tally : List Item → Counts
  | [] => {}
  | i :: xs => (tally xs).buy i

theorem tally_size (xs : List Item) : (tally xs).size = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases i <;> simp only [tally, Counts.buy, Counts.size, List.length_cons] at * <;> omega

/-- A record before omega. s and t count A-stars and B-stars respectively. -/
structure Record extends Counts where
  s : Nat := 0
  t : Nat := 0

def Record.level (r : Record) : Int := (r.points : Int) - 30*r.s - 29*r.t

def Record.openings (r : Record) := r.size + r.s + r.t

def Record.step (r : Record) (i : Item) : Record :=
  { r with toCounts := r.buy i }

/-- All replies in xs are ordinary. Stars already observed stay in the record. -/
def run (r : Record) (xs : List Item) : Record :=
  { r with toCounts := r.plus (tally xs) }

theorem run_cons (r : Record) (i : Item) (xs : List Item) :
    run r (i :: xs) = run (r.step i) xs := by
  cases i <;> simp [run, Record.step, tally, Counts.buy, Counts.plus,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem run_level (r : Record) (xs : List Item) :
    (run r xs).level = r.level + (tally xs).points := by
  simp only [run, Record.level, Counts.plus, Counts.points]
  omega

/-- The two-star stop is compulsory. At an ordinary complete record all
slots are exhausted, so no separate guard is needed there. -/
def Record.allows (r : Record) (i : Item) : Prop :=
  r.s + r.t < 2 ∧
    match i with
    | .A => r.a + r.s = 0
    | .B => r.b + r.t = 0
    | .D | .P => r.w = 0
    | .F => 0 < r.s + r.t ∧ r.j = 0

/-- Reachability in the reduced game without an omega. The two star
constructors purchase the corresponding index, with no positive increment. -/
inductive Game : Record → Prop where
  | start : Game {}
  | ordinary {r : Record} (i : Item) : Game r → r.allows i → Game (r.step i)
  | starA {r : Record} : Game r → r.allows .A → Game {r with s := r.s + 1}
  | starB {r : Record} : Game r → r.allows .B → Game {r with t := r.t + 1}

def Record.valid (r : Record) : Prop :=
  r.a + r.s ≤ 1 ∧ r.b + r.t ≤ 1 ∧ r.w ≤ 1 ∧ r.j ≤ 1 ∧ r.j ≤ r.s + r.t

theorem Game.valid {r : Record} (h : Game r) : r.valid := by
  induction h with
  | start => simp [Record.valid]
  | ordinary i _ hi ih =>
    cases i <;> simp only [Record.valid, Record.allows, Record.step, Counts.buy] at * <;> omega
  | starA _ hi ih | starB _ hi ih =>
    simp only [Record.valid, Record.allows] at *
    omega

def Record.complete (r : Record) : Prop :=
  r.a + r.s = 1 ∧ r.b + r.t = 1 ∧ r.w = 1 ∧ r.j = r.s + r.t

theorem hit_iff (r : Record) (hs : r.s ≤ 1) (ht : r.t ≤ 1) :
    r.level = 81 ↔ r.complete := by
  unfold Record.level Counts.points Record.complete
  rw [← classify r.s r.t r.a r.b r.w r.j hs ht]
  omega

theorem complete_stop {r : Record} (hc : r.complete) (i : Item) :
    ¬ r.allows i := by
  cases i <;> simp only [Record.complete, Record.allows] at * <;> omega

/-- Every game record. The lower extreme is attained at the bare double star. -/
theorem game_bounds {r : Record} (g : Game r) :
    -59 ≤ r.level ∧ r.level ≤ 81 ∧ r.openings ≤ 4 ∧ r.s ≤ 1 ∧ r.t ≤ 1 := by
  have h := g.valid
  unfold Record.valid at h
  unfold Record.level Record.openings Counts.size Counts.points
  omega

theorem incomplete_bounds {r : Record} (g : Game r) (hs : r.s + r.t < 2)
    (hn : ¬ r.complete) : -30 ≤ r.level ∧ r.level ≤ 80 := by
  obtain ⟨_, hu, _, ha, hb⟩ := game_bounds g
  have hh : r.level ≠ 81 := fun he => hn ((hit_iff r ha hb).mp he)
  unfold Record.level Counts.points at *
  omega

/-- Each star lowers the ordinary increment of its index by 54. -/
theorem deficit (r : Record) :
    81 - r.level =
      24*(1 - ((r.a : Int) + r.s)) + 25*(1 - ((r.b : Int) + r.t)) +
      32*(1 - (r.w : Int)) + 54*((r.s : Int) + r.t - r.j) := by
  unfold Record.level Counts.points
  omega

/-! ## A forbidden purchase cannot be repaired by ordinary replies -/

/-- Checks each choice against the current record, in order. -/
def Inside (r : Record) : List Item → Prop
  | [] => True
  | i :: xs => r.allows i ∧ Inside (r.step i) xs

theorem Inside.game {r : Record} {xs : List Item} (h : Inside r xs) (g : Game r) :
    Game (run r xs) := by
  induction xs generalizing r with
  | nil => exact g
  | cons i xs ih =>
    rw [run_cons]
    exact ih h.2 (.ordinary i g h.1)

/-- No validity assumption on the starting purchase counts. With fewer
than two stars, every ordinary path to the target respects *all* choices. -/
theorem hit_inside {r : Record} {xs : List Item} (hs : r.s + r.t < 2)
    (hit : (run r xs).level = 81) : Inside r xs := by
  induction xs generalizing r with
  | nil => trivial
  | cons i xs ih =>
    rw [run_cons] at hit
    refine ⟨?_, ih (r := r.step i) hs hit⟩
    have hc := (hit_iff (run (r.step i) xs) (show r.s ≤ 1 by omega)
      (show r.t ≤ 1 by omega)).mp hit
    cases i <;> simp only [Record.allows, Record.complete, run,
      Record.step, Counts.plus, Counts.buy] at hc ⊢ <;> omega

/-- In particular this includes a departure after ordinary completion. -/
theorem illegal_miss {r : Record} {i : Item} (hs : r.s + r.t < 2)
    (bad : ¬ r.allows i) (xs : List Item) :
    (run r (i :: xs)).level ≠ 81 := by
  intro hit
  exact bad (hit_inside hs hit).1

theorem double_record {r : Record} (g : Game r) (h : r.s + r.t = 2) :
    r.s = 1 ∧ r.t = 1 ∧ r.a = 0 ∧ r.b = 0 ∧ r.w ≤ 1 ∧ r.j ≤ 1 ∧
    r.level = -59 + 32*(r.w : Int) + 54*r.j := by
  have hv := g.valid
  unfold Record.valid at hv
  unfold Record.level Counts.points
  omega

/-- Exact residual bill at two stars, including necessity and sufficiency. -/
theorem double_hit {r : Record} (g : Game r) (h : r.s + r.t = 2) (xs : List Item) :
    (run r xs).level = 81 ↔
      (tally xs).a = 0 ∧ (tally xs).b = 0 ∧ (tally xs).w = 1 - r.w ∧
      (tally xs).j = 2 - r.j := by
  obtain ⟨hs, ht, ha, hb, hw, hj, _⟩ := double_record g h
  rw [hit_iff (run r xs) (show r.s ≤ 1 from Nat.le_of_eq hs)
    (show r.t ≤ 1 from Nat.le_of_eq ht)]
  simp only [Record.complete, run, Counts.plus]
  omega

theorem double_length {r : Record} {xs : List Item} (g : Game r)
    (h : r.s + r.t = 2) (hit : (run r xs).level = 81) :
    xs.length + r.w + r.j = 3 ∧ 1 ≤ xs.length ∧ xs.length ≤ 3 := by
  have hv := g.valid
  have hc := (double_hit g h xs).mp hit
  have hl := tally_size xs
  unfold Record.valid at hv
  unfold Counts.size at hl
  omega

/-! ## Up to the first crossing, exceptional reply or voluntary stop -/

theorem run_append (r : Record) (xs ys : List Item) :
    run r (xs ++ ys) = run (run r xs) ys := by
  induction xs generalizing r with
  | nil => rfl
  | cons i xs ih => rw [List.cons_append, run_cons, run_cons, ih]

/-- An endpoint test suffices to rule out every earlier crossing. -/
theorem no_earlier_crossing {r : Record} {xs ys : List Item}
    (h : (run r (xs ++ ys)).level ≤ 81) : (run r xs).level ≤ 81 := by
  rw [run_append, run_level] at h
  omega

theorem run_size (r : Record) (xs : List Item) :
    (run r xs).size = r.size + xs.length ∧
    (run r xs).openings = r.openings + xs.length := by
  have hl := tally_size xs
  simp only [Record.openings, run, Counts.plus, Counts.size] at *
  omega

theorem ordinary_gain (r : Record) (xs : List Item) :
    r.level + 24*(xs.length : Int) ≤ (run r xs).level := by
  rw [run_level]
  have hl := tally_size xs
  unfold Counts.size at hl
  unfold Counts.points
  omega

theorem endpoint_floor {r : Record} {xs : List Item} (g : Game r) (hn : xs ≠ []) :
    -35 ≤ (run r xs).level := by
  have hb := (game_bounds g).1
  have hi := ordinary_gain r xs
  cases xs with
  | nil => contradiction
  | cons i xs => rw [List.length_cons] at hi; omega

/-- xs is the ordinary part up to and excluding the last opening when
there is a crossing or exceptional reply. A plain stop uses no extra step. -/
inductive Ending where
  | stop | cross (i : Item) | starA | starB | omega

def Ending.steps : Ending → Nat
  | .stop => 0
  | _ => 1

def Ending.positive : Ending → Nat
  | .cross _ => 1
  | _ => 0

def Segment (r : Record) (xs : List Item) (e : Ending) : Prop :=
  (run r xs).level ≤ 81 ∧
    match e with
    | .cross i => 81 < ((run r xs).step i).level
    | _ => True

theorem before_crossing {r : Record} {xs : List Item} (g : Game r)
    (h : (run r xs).level ≤ 81) :
    (run r xs).points ≤ 140 ∧ (run r xs).size ≤ 5 := by
  have hv := g.valid
  have hs : (run r xs).s ≤ 1 ∧ (run r xs).t ≤ 1 := by
    change r.s ≤ 1 ∧ r.t ≤ 1
    unfold Record.valid at hv
    omega
  unfold Record.level at h
  have hp : (run r xs).points ≤ 140 := by omega
  exact ⟨hp, count_bound _ _ _ _ hp⟩

/-- Includes the possibly exceptional last opening. Even eight suffices
for the prefix and the segment combined, strengthening the bound of ten. -/
theorem segment_bounds {r : Record} {xs : List Item} {e : Ending}
    (g : Game r) (seg : Segment r xs e) :
    xs.length + e.steps ≤ 6 ∧
    r.openings + xs.length + e.steps ≤ 8 ∧
    r.size + xs.length + e.positive ≤ 6 ∧
    (run r xs).s ≤ 1 ∧ (run r xs).t ≤ 1 := by
  have hp := (before_crossing g seg.1).2
  have hn := (run_size r xs).1
  obtain ⟨_, _, _, ha, hb⟩ := game_bounds g
  have he : e.steps ≤ 1 ∧ e.positive ≤ 1 := by
    cases e <;> simp [Ending.steps, Ending.positive]
  unfold Record.openings
  refine ⟨?_, ?_, ?_, ha, hb⟩ <;> omega

/-! ## Sharpness and failure outside the stated domain -/

def both : Record := { s := 1, t := 1 }

theorem game_both : Game both := by
  exact Game.starB (Game.starA Game.start (by simp [Record.allows]))
    (by simp [Record.allows])

/-- Five ordinary A openings reach 61, the sixth crosses at 85. -/
theorem sharp_segment :
    let xs : List Item := [.A, .A, .A, .A, .A]
    Game both ∧ Segment both xs (.cross .A) ∧ xs.length + 1 = 6 ∧
    both.openings + xs.length + 1 = 8 ∧
    ((run both xs).step .A).level = 85 := by
  exact ⟨game_both, ⟨by decide, by decide⟩, rfl, rfl, rfl⟩

theorem hit_after_two_stars :
    Game both ∧ ¬ both.allows .D ∧ (run both [.D, .F, .F]).level = 81 :=
  ⟨game_both, by simp [both, Record.allows], rfl⟩

/-- Buy F illegally at the root, observe an A star, then ordinary B and D. -/
theorem hit_after_new_star :
    let r : Record := {}
    ¬ r.allows .F ∧
      (run {(r.step .F) with s := (r.step .F).s + 1} [.B, .D]).level = 81 :=
  ⟨by simp [Record.allows], rfl⟩

/-! ## Completing an ordinary branch -/

theorem tally_append (xs ys : List Item) :
    tally (xs ++ ys) = (tally xs).plus (tally ys) := by
  induction xs with
  | nil => simp [tally, Counts.plus]
  | cons i xs ih =>
    cases i <;> simp [tally, ih, Counts.plus, Counts.buy, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm]

theorem tally_replicate (n : Nat) (i : Item) :
    tally (List.replicate n i) = match i with
      | .A => {a := n}
      | .B => {b := n}
      | .D | .P => {w := n}
      | .F => {j := n} := by
  induction n with
  | zero => cases i <;> rfl
  | succ n ih => cases i <;> simp [List.replicate_succ, tally, ih, Counts.buy]

def finish (r : Record) : List Item :=
  List.replicate (1 - (r.a + r.s)) .A ++ List.replicate (1 - (r.b + r.t)) .B ++
  List.replicate (1 - r.w) .D ++ List.replicate (r.s + r.t - r.j) .F

/-- The plan hits the target even in the unrestricted two-star continuation. -/
theorem finish_hit {r : Record} (g : Game r) : (run r (finish r)).level = 81 := by
  have hv := g.valid
  unfold Record.valid at hv
  apply (hit_iff (run r (finish r)) (show r.s ≤ 1 by omega)
    (show r.t ≤ 1 by omega)).mpr
  simp [Record.complete, finish, run, tally_append, tally_replicate, Counts.plus]
  omega

/-- Before the two-star stop it is an in-game strategy on ordinary replies. -/
theorem finish_inside {r : Record} (g : Game r) (h : r.s + r.t < 2) :
    Inside r (finish r) := hit_inside h (finish_hit g)

/-! ## Unscaled real prices from §1 -/

/-- Only the bounds on the two index star masses enter the bill estimates. -/
structure Rates where
  eA : ℝ
  eB : ℝ
  loA : 0 ≤ eA
  loB : 0 ≤ eB
  hiA : eA ≤ 1 / 268435456
  hiB : eB ≤ 1 / 268435456

noncomputable def price (e : Rates) : Item → ℝ
  | .A => 24 + 1/20 - 54*e.eA
  | .B => 25 + 1/20 - 54*e.eB
  | .D => 32 + 1/20
  | .P => 32 + 1/20 + (1/20)*(1/2000)
  | .F => 54 + 1/50

noncomputable def bill (e : Rates) : List Item → ℝ
  | [] => 0
  | i :: xs => price e i + bill e xs

/-- The extra 0.03 per test retains the stronger two-star estimate. -/
theorem bill_floor (e : Rates) (xs : List Item) :
    ((tally xs).points : ℝ) + xs.length / 50 + 3*((tally xs).w : ℝ) / 100 ≤
      bill e xs := by
  induction xs with
  | nil => simp [bill, tally, Counts.points]
  | cons i xs ih =>
    unfold Counts.points at ih
    cases i <;>
      simp only [bill, price, tally, Counts.buy, Counts.points, List.length_cons] <;>
      push_cast at ih ⊢ <;> linarith only [ih, e.hiA, e.hiB]

theorem bill_ceiling (e : Rates) (xs : List Item) :
    bill e xs ≤ ((tally xs).points : ℝ) +
      ((tally xs).a + ((tally xs).b : ℝ))/20 +
      2001*((tally xs).w : ℝ)/40000 + ((tally xs).j : ℝ)/50 := by
  induction xs with
  | nil => simp [bill, tally, Counts.points]
  | cons i xs ih =>
    unfold Counts.points at ih
    cases i <;>
      simp only [bill, price, tally, Counts.buy, Counts.points] <;>
      push_cast at ih ⊢ <;> linarith only [ih, e.loA, e.loB]

/-- These are the actual parameters, so the rate assumptions are inhabited. -/
noncomputable def quoted : Rates where
  eA := (1 - 1/2^24) / (2^30 - 1/2^24)
  eB := (1 - 1/2^25) / (2^29 - 1/2^25)
  loA := by norm_num
  loB := by norm_num
  hiA := by norm_num
  hiB := by norm_num

theorem level_bill (e : Rates) (r : Record) (xs : List Item) :
    ((run r xs).level : ℝ) - r.level + xs.length / 50 + 3*((tally xs).w : ℝ) / 100 ≤
      bill e xs := by
  rw [run_level, Int.cast_add, Int.cast_natCast]
  linarith only [bill_floor e xs]

/-- Nonempty ordinary paths pay at least 0.02 more than their gain.
For an illegal first purchase they also miss the unique premium level. -/
theorem departure_bill (e : Rates) {r : Record} {i : Item} (hs : r.s + r.t < 2)
    (bad : ¬ r.allows i) (xs : List Item) :
    (run r (i :: xs)).level ≠ 81 ∧
    ((run r (i :: xs)).level : ℝ) - bill e (i :: xs) ≤ (r.level : ℝ) - 1/50 := by
  refine ⟨illegal_miss hs bad xs, ?_⟩
  have h := level_bill e r (i :: xs)
  have hn : 1 ≤ ((i :: xs).length : ℝ) := by exact_mod_cast Nat.succ_pos xs.length
  linarith only [h, hn, Nat.cast_nonneg (α := ℝ) (tally (i :: xs)).w]

/-- Convert the remaining slots into the exact premium bound in units of
1/40000. This holds for *every* ordinary path to 81 before two stars. -/
theorem premium_slots {r : Record} {xs : List Item}
    (hs : r.s + r.t < 2) (hit : (run r xs).level = 81) :
    2000*((tally xs).a + (tally xs).b) + 2001*(tally xs).w + 800*(tally xs).j ≤ 6001 := by
  have hc := (hit_iff (run r xs) (show r.s ≤ 1 by omega) (show r.t ≤ 1 by omega)).mp hit
  simp only [Record.complete, run, Counts.plus] at hc
  omega

theorem completion_bill (e : Rates) {r : Record} {xs : List Item}
    (hs : r.s + r.t < 2) (hit : (run r xs).level = 81) :
    bill e xs ≤ 81 - (r.level : ℝ) + 6001/40000 := by
  have hh : (r.level : ℝ) + ((tally xs).points : ℝ) = 81 := by
    rw [run_level] at hit
    exact_mod_cast hit
  have hb : 2000*((tally xs).a + ((tally xs).b : ℝ)) + 2001*((tally xs).w : ℝ) +
      800*((tally xs).j : ℝ) ≤ 6001 := by exact_mod_cast premium_slots hs hit
  linarith only [hh, hb, bill_ceiling e xs]

/-- Net of all future prices, the benchmark 81.166 on a two-star hit
leaves at most z + 0.076 + 0.05w + 0.02j. -/
theorem double_bill (e : Rates) {r : Record} {xs : List Item} (g : Game r)
    (hs : r.s + r.t = 2) (hit : (run r xs).level = 81) :
    81 + 166/1000 - bill e xs ≤ (r.level : ℝ) + 76/1000 +
      (r.w : ℝ)/20 + (r.j : ℝ)/50 := by
  have h := level_bill e r xs
  rw [hit] at h
  have hn : (xs.length : ℝ) + r.w + r.j = 3 := by
    exact_mod_cast (double_length g hs hit).1
  have hw : ((tally xs).w : ℝ) + r.w = 1 := by
    have hc := (double_hit g hs xs).mp hit
    have hv := g.valid
    unfold Record.valid at hv
    exact_mod_cast (show (tally xs).w + r.w = 1 by omega)
  push_cast at h
  linarith only [h, hn, hw]

/-- Formula (3), keeping the original constant M symbolic. -/
noncomputable def award (e : Rates) (M : ℝ) (r : Record) : ℝ :=
  -59 + 2*(1/20) - M + (price e .D - 1/200)*r.w + (price e .F - 1/200)*r.j

theorem award_floor (e : Rates) {M : ℝ} (hm : M < 1/1000) {r : Record}
    (g : Game r) (hs : r.s + r.t = 2) :
    (r.level : ℝ) + 99/1000 + 45*(r.w : ℝ)/1000 + 15*(r.j : ℝ)/1000 < award e M r := by
  obtain ⟨_, _, _, _, _, _, hz⟩ := double_record g hs
  have hl : (r.level : ℝ) = -59 + 32*(r.w : ℝ) + 54*r.j := by exact_mod_cast hz
  simp only [award, price]
  linarith only [hl, hm]

theorem double_margin (e : Rates) {M : ℝ} (hm : M < 1/1000) {r : Record}
    {xs : List Item} (g : Game r) (hs : r.s + r.t = 2)
    (hit : (run r xs).level = 81) :
    81 + 166/1000 - bill e xs + 13/1000 < award e M r := by
  obtain ⟨_, _, _, _, hw, hj, _⟩ := double_record g hs
  have hw' : (r.w : ℝ) ≤ 1 := by exact_mod_cast hw
  have hj' : (r.j : ℝ) ≤ 1 := by exact_mod_cast hj
  linarith only [double_bill e g hs hit, award_floor e hm g hs, hw', hj']

/-- There is no requirement that replies be ordinary in this price bound.
The list names the purchases themselves, including any last D on omega. -/
theorem menu_bill (e : Rates) (xs : List Item)
    (ha : (tally xs).a ≤ 1) (hb : (tally xs).b ≤ 1)
    (hw : (tally xs).w ≤ 1) (hj : (tally xs).j ≤ 1) :
    bill e xs < 140 := by
  have ha' : ((tally xs).a : ℝ) ≤ 1 := by exact_mod_cast ha
  have hb' : ((tally xs).b : ℝ) ≤ 1 := by exact_mod_cast hb
  have hw' : ((tally xs).w : ℝ) ≤ 1 := by exact_mod_cast hw
  have hj' : ((tally xs).j : ℝ) ≤ 1 := by exact_mod_cast hj
  have hc := bill_ceiling e xs
  unfold Counts.points at hc
  push_cast at hc
  linarith only [hc, ha', hb', hw', hj']

theorem bill_append (e : Rates) (xs ys : List Item) :
    bill e (xs ++ ys) = bill e xs + bill e ys := by
  induction xs with
  | nil => simp [bill]
  | cons i xs ih => simp [bill, ih, add_assoc]

/-- After crossing, one more opening covers even the global benchmark
83. Its reply and all later replies can be arbitrary. -/
theorem after_crossing (e : Rates) {r : Record} {xs : List Item}
    (h : 81 < (run r xs).level) (i : Item) (ys : List Item) :
    83 - bill e (xs ++ i :: ys) < (r.level : ℝ) - 1/50 := by
  have hz : 82 ≤ ((run r xs).level : ℝ) := by
    exact_mod_cast (show 82 ≤ (run r xs).level by omega)
  have hp : (24 : ℝ) ≤ ((tally (i :: ys)).points : ℝ) := by
    have hn : 24 ≤ (tally (i :: ys)).points := by
      cases i <;> simp only [tally, Counts.buy, Counts.points] <;> omega
    exact_mod_cast hn
  rw [bill_append]
  linarith only [hz, hp, level_bill e r xs, bill_floor e (i :: ys),
    Nat.cast_nonneg (α := ℝ) xs.length, Nat.cast_nonneg (α := ℝ) (tally xs).w,
    Nat.cast_nonneg (α := ℝ) (i :: ys).length,
    Nat.cast_nonneg (α := ℝ) (tally (i :: ys)).w]

theorem bill_replicate (e : Rates) (n : Nat) (i : Item) :
    bill e (List.replicate n i) = (n : ℝ)*price e i := by
  induction n with
  | zero => simp [bill]
  | succ n ih => simp [List.replicate_succ, bill, ih, add_mul, add_comm]

/-- The two-star lower bound on future prices is attained. The witness
uses only D for any missing test, and allows repeated purchases of F. -/
theorem cheapest_double_hit (e : Rates) {r : Record} (g : Game r) (hs : r.s + r.t = 2) :
    let cost := (1 - (r.w : ℝ))*price e .D + (2 - (r.j : ℝ))*price e .F
    (run r (finish r)).level = 81 ∧ bill e (finish r) = cost ∧
      ∀ xs, (run r xs).level = 81 → cost ≤ bill e xs := by
  obtain ⟨ha, hb, h₁, h₂, hw, hj, hz⟩ := double_record g hs
  refine ⟨finish_hit g, ?_, ?_⟩
  · have hj' : r.j ≤ 2 := by omega
    simp only [finish, bill_append, bill_replicate, hs, ha, hb, h₁, h₂,
      Nat.zero_add, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add,
      Nat.cast_sub hw, Nat.cast_sub hj', Nat.cast_one]
    norm_num
  · intro xs hit
    have hl : (r.level : ℝ) = -59 + 32*(r.w : ℝ) + 54*r.j := by exact_mod_cast hz
    simp only [price]
    linarith only [double_bill e g hs hit, hl]

/-! ## The score at a hit

The argument T is the normalized ratio 2^81 λ. At level 81 this is
precisely the product factor. No estimate on the factor is built into H.
-/

noncomputable def f (x : ℝ) : ℝ := -(3/2)*(x-1) + (1/20)*|x-1|

noncomputable def score (M q T : ℝ) : ℝ :=
  max (-59 + 2*(1/20) - M) (81 + 3*(1/20) - M - q*f 0 + f T)

theorem hit_score {M q T : ℝ} (hm : |M| < 1/1000) (hq : 0 ≤ q)
    (ht : |T - 1| ≤ 9/1000) : score M q T ≤ 81 + 166/1000 := by
  have hm' := (abs_lt.mp hm).1
  have ht' := (abs_le.mp ht).1
  have h0 : f 0 = 31/20 := by norm_num [f]
  unfold score
  rw [h0]
  unfold f
  apply max_le <;> linarith only [hm', hq, ht, ht']

/-- The margin applies to the actual score conditional on the factor
envelope, independently of how the ordinary purchases were selected. -/
theorem double_score_margin (e : Rates) {M q T : ℝ} (hm : |M| < 1/1000)
    (hq : 0 ≤ q) (ht : |T - 1| ≤ 9/1000) {r : Record} {xs : List Item}
    (g : Game r) (hs : r.s + r.t = 2) (hit : (run r xs).level = 81) :
    score M q T - bill e xs + 13/1000 < award e M r := by
  linarith only [hit_score hm hq ht, double_margin e (abs_lt.mp hm).2 g hs hit]

/-! ## Kernel dependency checks -/

#print axioms balance
#print axioms classify
#print axioms Game.valid
#print axioms game_bounds
#print axioms incomplete_bounds
#print axioms hit_iff
#print axioms hit_inside
#print axioms illegal_miss
#print axioms double_hit
#print axioms double_length
#print axioms segment_bounds
#print axioms sharp_segment
#print axioms hit_after_two_stars
#print axioms hit_after_new_star
#print axioms finish_hit
#print axioms finish_inside
#print axioms quoted
#print axioms departure_bill
#print axioms completion_bill
#print axioms menu_bill
#print axioms after_crossing
#print axioms double_bill
#print axioms cheapest_double_hit
#print axioms double_score_margin
end QTLevel
