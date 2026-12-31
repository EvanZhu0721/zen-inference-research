import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditional clock gaps for three ordered tosses

The early fair bit H stays visible. Within either branch we count tickets out
of 54. A private message is blank or a bit. One tick means no record opening.
All probabilities of the sampler may be arbitrary reals.
-/

noncomputable section

namespace ClockGap

abbrev Msg := Option Bool
abbrev Triple := Bool × Bool × Bool
abbrev Pair := Bool × Bool

inductive Pos where
  | first | middle | last
  deriving DecidableEq

open Pos

def put : Pos → Pair → Bool → Triple
  | first, (x,y), b => (b,x,y)
  | middle, (x,y), b => (x,b,y)
  | last, (x,y), b => (x,y,b)

def same (i : Bool) : Triple := (i,i,i)
def mix (i : Bool) (p : Pos) := put p (i,i) (!i)
def three (f : Pos → ℝ) := f first + f middle + f last
def mass (f : Triple → ℝ) := ∑ y, f y

theorem mass_split (f : Triple → ℝ) (i : Bool) :
    mass f = f (same i) + f (same (!i)) +
      three (fun p => f (mix i p)) + three (fun p => f (mix (!i) p)) := by
  cases i <;> simp [mass, Fintype.sum_prod_type, Fintype.sum_bool, same, mix, put, three] <;> ring

/-- Message counts are 27 on blank, 18 on the record bit and 9 on its opposite. -/
def send (i : Bool) (f : Msg → ℝ) :=
  27 * f none + 18 * f (some i) + 9 * f (some (!i))

def toss (h i b : Bool) : ℝ :=
  if h then (if i = b then 2/3 else 1/3) else 1/2

def owed (h i : Bool) (y : Triple) :=
  54 * toss h i y.1 * toss h i y.2.1 * toss h i y.2.2

theorem owed_pos (h i : Bool) (y : Triple) : 0 < owed h i y := by
  have hp (b : Bool) : 0 < toss h i b := by cases h <;> cases i <;> cases b <;> norm_num [toss]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (hp _)) (hp _)) (hp _)

theorem owed_same (i : Bool) :
    owed true i (same i) = 16 ∧ owed true (!i) (same i) = 2 := by
  cases i <;> norm_num [owed, toss, same]

theorem owed_mix (i : Bool) (p : Pos) :
    owed true i (mix i p) = 8 ∧ owed true (!i) (mix i p) = 4 := by
  cases i <;> cases p <;> norm_num [owed, toss, mix, put]

theorem owed_mass (h i : Bool) : mass (owed h i) = 54 := by
  rw [mass_split _ i]
  cases h <;> cases i <;> norm_num [three, owed, toss, same, mix, put]

/-- Each message gets a subdistribution of immediate answers, common to both rows. -/
structure Front where
  now : Msg → Triple → ℝ
  nonneg : ∀ m y, 0 ≤ now m y
  budget : ∀ m, mass (now m) ≤ 1

def Front.left (a : Front) (m : Msg) := 1 - mass (a.now m)
def Front.fast (a : Front) (i : Bool) (y : Triple) := send i (fun m => a.now m y)
def Front.cost (a : Front) (i : Bool) := send i a.left

theorem send_nonneg {f : Msg → ℝ} (hf : ∀ m, 0 ≤ f m) (i : Bool) : 0 ≤ send i f := by
  unfold send
  linarith only [hf none, hf (some i), hf (some (!i))]

theorem Front.cost_nonneg (a : Front) (i : Bool) : 0 ≤ a.cost i :=
  send_nonneg (fun m => sub_nonneg.mpr (a.budget m)) i

theorem Front.balance (a : Front) (i : Bool) : a.cost i + mass (a.fast i) = 54 := by
  simp only [cost, fast, left, send, mass, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The delayed entries are joint probabilities of paying and answering y,
given message m on record i. Payment itself must be decided before opening. -/
structure Rule extends Front where
  later : Bool → Msg → Triple → ℝ
  later_nonneg : ∀ i m y, 0 ≤ later i m y
  conserve : ∀ i m, mass (later i m) = toFront.left m

def Rule.slow (k : Rule) (i : Bool) (y : Triple) := send i (fun m => k.later i m y)

def Exact (h : Bool) (k : Rule) : Prop :=
  ∀ i y, k.fast i y + k.slow i y = owed h i y

def Fits (h : Bool) (a : Front) : Prop := ∀ i y, a.fast i y ≤ owed h i y

theorem Exact.fits {h : Bool} {k : Rule} (he : Exact h k) : Fits h k.toFront := by
  intro i y
  rw [← he i y]
  exact le_add_of_nonneg_right (send_nonneg (fun m => k.later_nonneg i m y) i)


/-! ## Lifting unpaid tickets back to a rule on messages -/

def residual (h : Bool) (a : Front) (i : Bool) (y : Triple) :=
  owed h i y - a.fast i y

theorem residual_mass (h : Bool) (a : Front) (i : Bool) :
    mass (residual h a i) = a.cost i := by
  have hm : mass (residual h a i) = mass (owed h i) - mass (a.fast i) :=
    Finset.sum_sub_distrib
  rw [hm, owed_mass]
  linarith only [a.balance i]

/-- After opening, draw from the normalized residual row, independent of the message.
This construction is only used on the branch where both costs are positive. -/
def finish {h : Bool} (a : Front) (hf : Fits h a) (hp : ∀ i, 0 < a.cost i) : Rule where
  toFront := a
  later i m y := a.left m * (residual h a i y / a.cost i)
  later_nonneg i m y := mul_nonneg (sub_nonneg.mpr (a.budget m))
    (div_nonneg (sub_nonneg.mpr (hf i y)) (hp i).le)
  conserve i m := by
    have hm := residual_mass h a i
    unfold mass at *
    rw [← Finset.mul_sum, ← Finset.sum_div, hm, div_self (hp i).ne', mul_one]

theorem finish_exact {h : Bool} (a : Front) (hf : Fits h a) (hp : ∀ i, 0 < a.cost i) :
    Exact h (finish a hf hp) := by
  intro i y
  have hs : (finish a hf hp).slow i y = a.cost i * (residual h a i y / a.cost i) := by
    simp only [Rule.slow, finish, Front.cost, send]
    ring
  rw [hs, mul_div_cancel₀ _ (hp i).ne']
  change a.fast i y + (owed h i y - a.fast i y) = _
  ring

/-! ## The observable clock and deletion conditioning -/

/-- s is a witness for the common conditional one-tick probability.
The factorization for two ticks follows by subtracting from the exact row. -/
structure Clock (h : Bool) (k : Rule) (s : Triple → ℝ) : Prop where
  exactLaw : Exact h k
  factor : ∀ i y, k.fast i y = owed h i y * s y

variable {h : Bool} {k : Rule} {s : Triple → ℝ}

theorem clock_iff :
    Clock h k s ↔ Exact h k ∧ ∀ i y, k.fast i y / owed h i y = s y := by
  simp only [div_eq_iff (owed_pos _ _ _).ne']
  constructor
  · intro c
    exact ⟨c.exactLaw, fun i y => by rw [c.factor, mul_comm]⟩
  · rintro ⟨he, hf⟩
    exact ⟨he, fun i y => by rw [hf, mul_comm]⟩

theorem Clock.bounds (c : Clock h k s) (y : Triple) : 0 ≤ s y ∧ s y ≤ 1 := by
  have hn : 0 ≤ k.fast false y := send_nonneg (fun m => k.nonneg m y) false
  have hu := c.exactLaw.fits false y
  rw [c.factor] at hn hu
  constructor
  · exact nonneg_of_mul_nonneg_right hn (owed_pos _ _ _)
  · exact le_of_mul_le_mul_left (by rwa [mul_one]) (owed_pos h false y)

/-- Conditional short time after retaining the ordered pair v and H. -/
def visible (h : Bool) (k : Rule) (i : Bool) (p : Pos) (v : Pair) :=
  (k.fast i (put p v false) + k.fast i (put p v true)) /
  (owed h i (put p v false) + owed h i (put p v true))

def gap (h : Bool) (k : Rule) (p : Pos) (v : Pair) :=
  |visible h k false p v - visible h k true p v|

theorem completion_ratio (i : Bool) (p : Pos) (v : Pair) :
    owed true i (put p v i) = 2 * owed true i (put p v (!i)) := by
  rcases v with ⟨x,y⟩
  have ha : toss true i i = 2/3 := by cases i <;> norm_num [toss]
  have hb : toss true i (!i) = 1/3 := by cases i <;> norm_num [toss]
  cases p <;> simp only [owed, put, ha, hb] <;> ring

theorem Clock.visible_true (c : Clock true k s) (i : Bool) (p : Pos) (v : Pair) :
    visible true k i p v = (2 * s (put p v i) + s (put p v (!i))) / 3 := by
  unfold visible
  rw [div_eq_iff (add_pos (owed_pos _ _ _) (owed_pos _ _ _)).ne', c.factor, c.factor]
  have hr := completion_ratio i p v
  cases i <;> simp only [Bool.not_false, Bool.not_true] at hr ⊢ <;> rw [hr] <;> ring

theorem Clock.difference (c : Clock true k s) (p : Pos) (v : Pair) :
    visible true k false p v - visible true k true p v =
      (s (put p v false) - s (put p v true)) / 3 := by
  rw [c.visible_true, c.visible_true]
  simp only [Bool.not_false, Bool.not_true]
  ring

theorem Clock.gap_eq (c : Clock true k s) (p : Pos) (v : Pair) :
    gap true k p v = |s (put p v false) - s (put p v true)| / 3 := by
  unfold gap
  rw [c.difference, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]

theorem Clock.fair_gap (c : Clock false k s) (p : Pos) (v : Pair) :
    gap false k p v = 0 := by
  simp only [gap, visible, c.factor, owed, toss, Bool.false_eq_true, ↓reduceIte, sub_self, abs_zero]


/-! ## Recover the six rates from the actual message flows -/

/-- All immediate message flows at a unanimous triple vanish. -/
theorem Clock.unanimous (c : Clock true k s) (i : Bool) :
    s (same i) = 0 ∧ ∀ m, k.now m (same i) = 0 := by
  have hx := c.factor i (same i)
  have hy := c.factor (!i) (same i)
  rw [(owed_same i).1] at hx
  rw [(owed_same i).2] at hy
  simp only [Front.fast, send, Bool.not_not] at hx hy
  have hb := k.nonneg none (same i)
  have hi := k.nonneg (some i) (same i)
  have hj := k.nonneg (some (!i)) (same i)
  have hz : s (same i) = 0 := by linarith only [hx, hy, hb, hi, hj]
  refine ⟨hz, ?_⟩
  have hs (m : Msg) (he : m = none ∨ m = some i ∨ m = some (!i)) :
      k.now m (same i) = 0 := by
    rcases he with rfl | rfl | rfl <;> linarith only [hx, hz, hb, hi, hj]
  intro m
  apply hs
  cases m with
  | none => exact Or.inl rfl
  | some b => cases i <;> cases b <;> simp

/-- At an extreme ratio, the nonmatching messages contribute zero.
The matching message must spend exactly 4s/9 of its own unit budget. -/
theorem Clock.mixed (c : Clock true k s) (i : Bool) (p : Pos) :
    k.now none (mix i p) = 0 ∧ k.now (some (!i)) (mix i p) = 0 ∧
    k.now (some i) (mix i p) = 4 * s (mix i p) / 9 := by
  have hx := c.factor i (mix i p)
  have hy := c.factor (!i) (mix i p)
  rw [(owed_mix i p).1] at hx
  rw [(owed_mix i p).2] at hy
  simp only [Front.fast, send, Bool.not_not] at hx hy
  have hb := k.nonneg none (mix i p)
  have hj := k.nonneg (some (!i)) (mix i p)
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [hx, hy, hb, hj]

abbrev Profile := Bool → Pos → ℝ

def rates (s : Triple → ℝ) : Profile := fun i p => s (mix i p)

structure Feasible (r : Profile) : Prop where
  box : ∀ i p, 0 ≤ r i p ∧ r i p ≤ 1
  cap : ∀ i, three (r i) ≤ 9 / 4

theorem Clock.used (c : Clock true k s) (i : Bool) :
    mass (k.now (some i)) = 4 * three (rates s i) / 9 := by
  have hother (p : Pos) : k.now (some i) (mix (!i) p) = 0 := by
    simpa only [Bool.not_not] using (c.mixed (!i) p).2.1
  rw [mass_split _ i, (c.unanimous i).2, (c.unanimous (!i)).2]
  simp only [three, rates, hother, fun p => (c.mixed i p).2.2]
  ring

theorem Clock.feasible (c : Clock true k s) : Feasible (rates s) where
  box i p := c.bounds (mix i p)
  cap i := by
    have hb := k.budget (some i)
    rw [c.used i] at hb
    linarith only [hb]

/-- Number of saved H = 1 tickets. The two majority sums may differ. -/
def saved (r : Profile) (i : Bool) := 8 * three (r i) + 4 * three (r (!i))

theorem Clock.bill (c : Clock true k s) (i : Bool) :
    k.cost i = 54 - saved (rates s) i := by
  have h1 (p : Pos) : k.fast i (mix i p) = 8 * s (mix i p) := by
    rw [c.factor, (owed_mix i p).1]
  have h2 (p : Pos) : k.fast i (mix (!i) p) = 4 * s (mix (!i) p) := by
    have ht := (owed_mix (!i) p).2
    rw [Bool.not_not] at ht
    rw [c.factor, ht]
  have hz (j : Bool) : k.fast i (same j) = 0 := by rw [c.factor, (c.unanimous j).1, mul_zero]
  have hb := k.toFront.balance i
  rw [mass_split _ i] at hb
  simp only [hz, h1, h2, three] at hb
  unfold saved three rates
  linarith only [hb]

/-! ## Realizing every feasible profile, even asymmetric ones -/

def classify : Triple → Option (Bool × Pos)
  | (true,false,false) => some (false,first)
  | (false,true,false) => some (false,middle)
  | (false,false,true) => some (false,last)
  | (false,true,true) => some (true,first)
  | (true,false,true) => some (true,middle)
  | (true,true,false) => some (true,last)
  | _ => none

def chance (r : Profile) (y : Triple) : ℝ :=
  match classify y with
  | none => 0
  | some (i,p) => r i p

def dispatch (r : Profile) (m : Msg) (y : Triple) : ℝ :=
  match classify y with
  | none => 0
  | some (i,p) => if m = some i then 4 * r i p / 9 else 0

theorem chance_same (r : Profile) (i : Bool) : chance r (same i) = 0 := by cases i <;> rfl
theorem chance_mix (r : Profile) (i : Bool) (p : Pos) : chance r (mix i p) = r i p := by
  cases i <;> cases p <;> rfl

theorem dispatch_same (r : Profile) (m : Msg) (i : Bool) :
    dispatch r m (same i) = 0 := by cases i <;> rfl

theorem dispatch_mix (r : Profile) (m : Msg) (i : Bool) (p : Pos) :
    dispatch r m (mix i p) = if m = some i then 4 * r i p / 9 else 0 := by
  cases i <;> cases p <;> rfl

theorem dispatch_mass (r : Profile) (i : Bool) :
    mass (dispatch r (some i)) = 4 * three (r i) / 9 := by
  rw [mass_split _ i]
  cases i <;> simp [dispatch_same, three, dispatch_mix] <;> ring

def route {r : Profile} (hr : Feasible r) : Front where
  now := dispatch r
  nonneg m y := by
    unfold dispatch
    cases classify y with
    | none => exact le_rfl
    | some a =>
      rcases a with ⟨i,p⟩
      dsimp
      split
      · linarith only [(hr.box i p).1]
      · exact le_rfl
  budget m := by
    cases m with
    | none =>
      rw [mass_split _ false]
      norm_num [dispatch_same, three, dispatch_mix]
    | some i =>
      rw [dispatch_mass]
      linarith only [hr.cap i]

theorem triple_cases {P : Triple → Prop} (hu : ∀ i, P (same i))
    (hm : ∀ i p, P (mix i p)) (y : Triple) : P y := by
  rcases y with ⟨a,b,d⟩
  cases a <;> cases b <;> cases d
  · exact hu false
  · exact hm false last
  · exact hm false middle
  · exact hm true first
  · exact hm false first
  · exact hm true middle
  · exact hm true last
  · exact hu true

variable {r : Profile}

theorem route_factor (hr : Feasible r) (i : Bool) (y : Triple) :
    (route hr).fast i y = owed true i y * chance r y := by
  refine triple_cases (P := fun z => (route hr).fast i z = owed true i z * chance r z) ?_ ?_ y
  · intro j
    simp [Front.fast, send, route, dispatch_same, chance_same]
  · intro j p
    have h : i = j ∨ i = !j := by cases i <;> cases j <;> simp
    rcases h with rfl | rfl
    · rw [(owed_mix i p).1, chance_mix]
      cases i <;> simp [Front.fast, send, route, dispatch_mix] <;> ring
    · rw [(owed_mix j p).2, chance_mix]
      cases j <;> simp [Front.fast, send, route, dispatch_mix] <;> ring

theorem route_fits (hr : Feasible r) : Fits true (route hr) := by
  intro i y
  rw [route_factor]
  have hb : chance r y ≤ 1 := by
    unfold chance
    cases classify y with
    | none => exact zero_le_one
    | some a => exact (hr.box a.1 a.2).2
  exact mul_le_of_le_one_right (owed_pos _ _ _).le hb

theorem route_pos (hr : Feasible r) (i : Bool) : 0 < (route hr).cost i := by
  have hz : mass ((route hr).now none) = 0 := by
    rw [mass_split _ i]
    norm_num [route, three, dispatch_same, dispatch_mix]
  have hn (m : Msg) : 0 ≤ (route hr).left m := sub_nonneg.mpr ((route hr).budget m)
  have hl : (route hr).left none = 1 := by rw [Front.left, hz, sub_zero]
  unfold Front.cost send
  rw [hl]
  linarith only [hn (some i), hn (some (!i))]

def realize (hr : Feasible r) := finish (route hr) (route_fits hr) (route_pos hr)

theorem realized (hr : Feasible r) : Clock true (realize hr) (chance r) :=
  ⟨finish_exact _ (route_fits hr) (route_pos hr), route_factor hr⟩

theorem rates_chance (r : Profile) : rates (chance r) = r :=
  funext fun i => funext fun p => chance_mix r i p

theorem profile_iff (r : Profile) :
    (∃ a t, Clock true a t ∧ rates t = r) ↔ Feasible r := by
  constructor
  · rintro ⟨a,t,c,rfl⟩
    exact c.feasible
  · intro hr
    exact ⟨_, _, realized hr, rates_chance r⟩


/-! ## Exactly which edges does a deletion constrain? -/

/-- For a visible pair (i, !i), the completion by i has its odd bit
at lo p, and the completion by !i has its odd bit at hi p. -/
def lo : Pos → Pos
  | first => last
  | middle => last
  | last => middle

def hi : Pos → Pos
  | first => middle
  | middle => first
  | last => first

theorem Clock.oriented (c : Clock true k s) (p : Pos) (v : Pair) (i : Bool) :
    gap true k p v = |s (put p v i) - s (put p v (!i))| / 3 := by
  rw [c.gap_eq]
  cases i
  · rfl
  · exact congrArg (fun x : ℝ => x / 3)
      (abs_sub_comm (s (put p v false)) (s (put p v true)))

theorem Clock.equal_pair (c : Clock true k s) (p : Pos) (i : Bool) :
    gap true k p (i,i) = rates s i p / 3 := by
  have he : put p (i,i) i = same i := by cases p <;> rfl
  rw [c.oriented p (i,i) i, he, (c.unanimous i).1, zero_sub, abs_neg]
  exact congrArg (fun x : ℝ => x / 3) (abs_of_nonneg (c.bounds (mix i p)).1)

theorem Clock.unequal_pair (c : Clock true k s) (p : Pos) (i : Bool) :
    gap true k p (i,!i) =
      |rates s i (lo p) - rates s (!i) (hi p)| / 3 := by
  rw [c.oriented p (i,!i) i]
  cases i <;> cases p <;> rfl

/-- There is a separate test for each selected deletion, on each visible pair.
A test at an unequal pair links opposite majorities. -/
def Edges (D : Pos → Prop) (e : ℝ) (r : Profile) : Prop :=
  ∀ p, D p → ∀ i, r i p ≤ 3 * e ∧ |r i (lo p) - r (!i) (hi p)| ≤ 3 * e

theorem Clock.tests_iff (c : Clock true k s) (D : Pos → Prop) (e : ℝ) :
    (∀ p, D p → ∀ v, gap true k p v ≤ e) ↔ Edges D e (rates s) := by
  constructor
  · intro ht p hp i
    have he := ht p hp (i,i)
    have hu := ht p hp (i,!i)
    rw [c.equal_pair] at he
    rw [c.unequal_pair] at hu
    exact ⟨by linarith only [he], by linarith only [hu]⟩
  · rintro hb p hp ⟨x,y⟩
    have hxy : y = x ∨ y = !x := by cases x <;> cases y <;> simp
    rcases hxy with hx | hx
    · rw [hx, c.equal_pair]
      linarith only [(hb p hp x).1]
    · rw [hx, c.unequal_pair]
      linarith only [(hb p hp x).2]

/-! ## Both H branches and the overall price -/

abbrev Policy := Bool → Rule

def bill (a : Policy) (i : Bool) := ((a false).cost i + (a true).cost i) / 108

def Pass (D : Pos → Prop) (e : ℝ) (a : Policy) : Prop :=
  (∀ h, ∃ t, Clock h (a h) t) ∧
  (∀ h p, D p → ∀ v, gap h (a h) p v ≤ e)

def Optimum (D : Pos → Prop) (e price : ℝ) : Prop :=
  (∀ a, Pass D e a → ∀ i, price ≤ bill a i) ∧
  ∃ a, Pass D e a ∧ ∀ i, bill a i = price

variable {D : Pos → Prop} {e : ℝ} {a : Policy}

theorem Pass.nonneg (ha : Pass D e a) {p : Pos} (hp : D p) : 0 ≤ e :=
  (abs_nonneg _).trans (ha.2 true p hp (false,false))

/-- The fair branch uses a uniform ordered triple and pays nothing. -/
def idle : Rule where
  now _ _ := 1 / 8
  nonneg _ _ := by norm_num
  budget _ := by rw [mass_split _ false]; norm_num [three]
  later _ _ _ := 0
  later_nonneg _ _ _ := le_rfl
  conserve _ _ := by
    simp only [Front.left]
    rw [mass_split _ false, mass_split (fun _ => (1:ℝ)/8) false]
    norm_num [three]

theorem idle_clock : Clock false idle (fun _ => 1) := by
  constructor
  · intro i y
    norm_num [Front.fast, Rule.slow, send, idle, owed, toss]
  · intro i y
    norm_num [Front.fast, send, idle, owed, toss]

theorem idle_cost (i : Bool) : idle.cost i = 0 := by
  have hm : mass (fun _ : Triple => (1:ℝ)/8) = 1 := by
    rw [mass_split _ false]
    norm_num [three]
  norm_num [Front.cost, send, Front.left, idle, hm]

def plan (hr : Feasible r) : Policy
  | false => idle
  | true => realize hr

theorem plan_pass (hr : Feasible r) (he : 0 ≤ e) (hd : Edges D e r) :
    Pass D e (plan hr) := by
  constructor
  · intro h
    cases h
    · exact ⟨_, idle_clock⟩
    · exact ⟨_, realized hr⟩
  · intro h
    cases h
    · intro p _ v
      change gap false idle p v ≤ e
      rw [idle_clock.fair_gap]
      exact he
    · apply ((realized hr).tests_iff D e).2
      rwa [rates_chance]

theorem plan_bill (hr : Feasible r) (i : Bool) :
    bill (plan hr) i = (54 - saved r i) / 108 := by
  unfold bill
  simp only [plan, idle_cost, (realized hr).bill, rates_chance, zero_add]

theorem Pass.extract (ha : Pass D e a) :
    ∃ r, Feasible r ∧ Edges D e r ∧
      ∀ i, bill a i = ((a false).cost i + (54 - saved r i)) / 108 := by
  obtain ⟨s,c⟩ := ha.1 true
  exact ⟨rates s, c.feasible, (c.tests_iff D e).1 (ha.2 true),
    fun i => by rw [bill, c.bill]⟩

/-- Exact reduction to six variables for upper budgets on the two bills.
No symmetry is imposed, and H = 0 spending can be discarded. -/
theorem budget_iff (D : Pos → Prop) {e : ℝ} (he : 0 ≤ e) (b : Bool → ℝ) :
    (∃ a, Pass D e a ∧ ∀ i, bill a i ≤ b i) ↔
    ∃ r, Feasible r ∧ Edges D e r ∧ ∀ i, (54 - saved r i) / 108 ≤ b i := by
  constructor
  · rintro ⟨a,ha,hb⟩
    obtain ⟨u,hu,hd,hc⟩ := ha.extract
    refine ⟨u,hu,hd,fun i => ?_⟩
    linarith only [hc i, hb i, (a false).toFront.cost_nonneg i]
  · rintro ⟨u,hu,hd,hb⟩
    exact ⟨plan hu, plan_pass hu he hd, fun i => by rw [plan_bill]; exact hb i⟩

/-- A symmetric witness suffices for sharpness once *both* majority sums
have been bounded for *all* profiles. -/
def symm (w : Pos → ℝ) : Profile := fun _ => w

theorem optimal_of {A : ℝ} {w : Pos → ℝ} (he : 0 ≤ e)
    (upper : ∀ u, Feasible u → Edges D e u → ∀ i, three (u i) ≤ A)
    (hw : Feasible (symm w)) (hd : Edges D e (symm w)) (hs : three w = A) :
    Optimum D e (1/2 - A/9) := by
  constructor
  · intro a ha i
    obtain ⟨u,hu,ht,hc⟩ := ha.extract
    rw [hc, saved]
    linarith only [(a false).toFront.cost_nonneg i, upper u hu ht i, upper u hu ht (!i)]
  · refine ⟨plan hw, plan_pass hw he hd, fun i => ?_⟩
    rw [plan_bill, saved]
    simp only [symm, hs]
    ring


/-! ## One deletion and all three deletions -/

def single (p : Pos) : Pos → Prop := fun q => q = p
def every : Pos → Prop := fun _ => True

theorem three_at (w : Pos → ℝ) (p : Pos) :
    three w = w p + w (lo p) + w (hi p) := by
  cases p <;> simp only [three, lo, hi] <;> ring

theorem single_bound (p : Pos) (hr : Feasible r) (hd : Edges (single p) e r) (i : Bool) :
    three (r i) ≤ min (9/4) (2 + 3*e) := by
  refine le_min (hr.cap i) ?_
  rw [three_at _ p]
  linarith only [(hd p rfl i).1, (hr.box i (lo p)).2, (hr.box i (hi p)).2]

theorem every_bound (hr : Feasible r) (hd : Edges every e r) (i : Bool) :
    three (r i) ≤ min (9/4) (9*e) := by
  refine le_min (hr.cap i) ?_
  unfold three
  linarith only [(hd first trivial i).1, (hd middle trivial i).1, (hd last trivial i).1]

def oneRates (p : Pos) (e : ℝ) (q : Pos) : ℝ :=
  if q = p then min (3*e) (1/4) else 1

def allRates (e : ℝ) (_ : Pos) : ℝ := min (3*e) (3/4)

theorem one_sum (p : Pos) (e : ℝ) :
    three (oneRates p e) = min (9/4) (2 + 3*e) := by
  have h : three (oneRates p e) = min (3*e) (1/4) + 1 + 1 := by
    rw [three_at _ p]
    cases p <;> simp [oneRates, lo, hi]
  rw [h]
  rcases le_total (3*e) (1/4) with ht | ht
  · rw [min_eq_left ht, min_eq_right (by linarith only [ht] : 2 + 3*e ≤ 9/4)]
    ring
  · rw [min_eq_right ht, min_eq_left (by linarith only [ht] : 9/4 ≤ 2 + 3*e)]
    norm_num

theorem all_sum (e : ℝ) :
    three (allRates e) = min (9/4) (9*e) := by
  unfold three allRates
  rcases le_total (3*e) (3/4) with ht | ht
  · rw [min_eq_left ht, min_eq_right (by linarith only [ht] : 9*e ≤ 9/4)]
    ring
  · rw [min_eq_right ht, min_eq_left (by linarith only [ht] : 9/4 ≤ 9*e)]
    norm_num

theorem one_feasible (p : Pos) (he : 0 ≤ e) : Feasible (symm (oneRates p e)) where
  box _ q := by
    simp only [symm, oneRates]
    split
    · exact ⟨le_min (by linarith only [he]) (by norm_num),
        (min_le_right _ _).trans (by norm_num)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  cap _ := by rw [symm, one_sum]; exact min_le_left _ _

theorem all_feasible (he : 0 ≤ e) : Feasible (symm (allRates e)) where
  box _ _ := ⟨le_min (by linarith only [he]) (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩
  cap _ := by rw [symm, all_sum]; exact min_le_left _ _

theorem one_edges (p : Pos) (he : 0 ≤ e) : Edges (single p) e (symm (oneRates p e)) := by
  intro q hq i
  change q = p at hq
  subst q
  have hu : oneRates p e (lo p) = oneRates p e (hi p) := by
    cases p <;> simp [oneRates, lo, hi]
  simp only [symm, hu, sub_self, abs_zero]
  exact ⟨by simpa only [oneRates, if_pos rfl] using (min_le_left (3*e) (1/4)),
    by linarith only [he]⟩

theorem all_edges (he : 0 ≤ e) : Edges every e (symm (allRates e)) := by
  intro p _ i
  simp only [symm, allRates, sub_self, abs_zero]
  exact ⟨min_le_left _ _, by linarith only [he]⟩

theorem price_cap (x : ℝ) :
    1/2 - min (9/4) x / 9 = max (1/4) (1/2 - x/9) := by
  rcases le_total (9/4) x with hx | hx
  · rw [min_eq_left hx, max_eq_left (by linarith only [hx] : 1/2 - x/9 ≤ 1/4)]
    norm_num
  · rw [min_eq_right hx, max_eq_right (by linarith only [hx] : 1/4 ≤ 1/2 - x/9)]

/-- First line of the table, for any one fixed position. -/
theorem single_price (p : Pos) (he : 0 ≤ e) :
    Optimum (single p) e (max (1/4) (5/18 - e/3)) := by
  have h := optimal_of he (fun _ hr hd => single_bound p hr hd)
    (one_feasible p he) (one_edges p he) (one_sum p e)
  rwa [price_cap, show 1/2 - (2 + 3*e)/9 = 5/18 - e/3 by ring] at h

/-- Second line. The three pair views are tested separately. -/
theorem every_price (he : 0 ≤ e) :
    Optimum every e (max (1/4) (1/2 - e)) := by
  have h := optimal_of he (fun _ hr hd => every_bound hr hd)
    (all_feasible he) (all_edges he) (all_sum e)
  rwa [price_cap, show 1/2 - 9*e/9 = 1/2 - e by ring] at h

/-- A single row already forces the stated tolerance at the quarter price. -/
theorem single_necessary (p : Pos) (ha : Pass (single p) e a) {i : Bool}
    (hb : bill a i ≤ 1/4) : 1/12 ≤ e := by
  have hl := (single_price p (ha.nonneg (p := p) rfl)).1 a ha i
  linarith only [(le_max_right _ _).trans (hl.trans hb)]

theorem every_necessary (ha : Pass every e a) {i : Bool}
    (hb : bill a i ≤ 1/4) : 1/4 ≤ e := by
  have hl := (every_price (ha.nonneg (p := last) trivial)).1 a ha i
  linarith only [(le_max_right _ _).trans (hl.trans hb)]

theorem single_kink (p : Pos) (e : ℝ) :
    (∃ a, Pass (single p) e a ∧ ∀ i, bill a i = 1/4) ↔ 1/12 ≤ e := by
  constructor
  · rintro ⟨a,ha,hb⟩
    exact single_necessary p ha (hb false).le
  · intro he
    have h := (single_price p (show 0 ≤ e by linarith only [he])).2
    rwa [max_eq_left (by linarith only [he] : 5/18 - e/3 ≤ 1/4)] at h

theorem every_kink (e : ℝ) :
    (∃ a, Pass every e a ∧ ∀ i, bill a i = 1/4) ↔ 1/4 ≤ e := by
  constructor
  · rintro ⟨a,ha,hb⟩
    exact every_necessary ha (hb false).le
  · intro he
    have h := (every_price (show 0 ≤ e by linarith only [he])).2
    rwa [max_eq_left (by linarith only [he] : 1/2 - e ≤ 1/4)] at h


/-! ## What equality forces at the kinks -/

theorem full_use {i : Bool} (c : Clock true (a true) s) (hb : bill a i ≤ 1/4) :
    (a false).cost i = 0 ∧ ∀ j, three (rates s j) = 9/4 := by
  rw [bill, c.bill, saved] at hb
  have hn := (a false).toFront.cost_nonneg i
  have hx := c.feasible.cap i
  have hy := c.feasible.cap (!i)
  constructor
  · linarith only [hb, hn, hx, hy]
  · intro j
    have h : j = i ∨ j = !i := by cases j <;> cases i <;> simp
    rcases h with hj | hj <;> rw [hj] <;> linarith only [hb, hn, hx, hy]

theorem single_forced (p : Pos) {i : Bool} (ha : Pass (single p) (1/12) a)
    (c : Clock true (a true) s) (hb : bill a i ≤ 1/4) :
    rates s = symm (oneRates p (1/12)) := by
  have hd := (c.tests_iff _ _).1 (ha.2 true)
  funext j q
  have hsum := (full_use c hb).2 j
  rw [three_at _ p] at hsum
  have hp := (hd p rfl j).1
  have hl := (c.feasible.box j (lo p)).2
  have hh := (c.feasible.box j (hi p)).2
  have hx : rates s j p = 1/4 := by linarith only [hsum, hp, hl, hh]
  have hy : rates s j (lo p) = 1 := by linarith only [hsum, hp, hl, hh]
  have hz : rates s j (hi p) = 1 := by linarith only [hsum, hp, hl, hh]
  cases p <;> cases q <;> norm_num [symm, oneRates, lo, hi] at hx hy hz ⊢ <;> assumption

theorem every_forced {i : Bool} (ha : Pass every (1/4) a)
    (c : Clock true (a true) s) (hb : bill a i ≤ 1/4) :
    rates s = symm (allRates (1/4)) := by
  have hd := (c.tests_iff _ _).1 (ha.2 true)
  funext j p
  have hsum := (full_use c hb).2 j
  rw [three_at _ p] at hsum
  change rates s j p = min (3*(1/4)) (3/4)
  rw [min_eq_left (by norm_num : (3:ℝ)*(1/4) ≤ 3/4)]
  linarith only [hsum, (hd p trivial j).1, (hd (lo p) trivial j).1, (hd (hi p) trivial j).1]

/-- At the first kink these three numbers hold for *every* optimal rule.
Taking p = last and j = false gives the chapter's 001 and 00. -/
theorem single_tickets (p : Pos) {i : Bool} (ha : Pass (single p) (1/12) a)
    (hb : bill a i ≤ 1/4) (j : Bool) :
    (a true).now (some j) (mix j p) = 1/9 ∧
    visible true (a true) j p (j,j) = 1/12 ∧
    visible true (a true) (!j) p (j,j) = 1/6 := by
  obtain ⟨s,c⟩ := ha.1 true
  have hm : s (put p (j,j) (!j)) = 1/4 := by
    change rates s j p = 1/4
    rw [single_forced p ha c hb]
    norm_num [symm, oneRates]
  have hu : s (put p (j,j) j) = 0 := by
    have h : put p (j,j) j = same j := by cases p <;> rfl
    rw [h, (c.unanimous j).1]
  rw [(c.mixed j p).2.2, c.visible_true, c.visible_true, Bool.not_not]
  norm_num [mix, hm, hu]


/-! ## Stress test: exactly two of the three views

Merely applying the equal-pair bounds would leave the untested position
free to take rate one even at zero tolerance. The cross edge forbids this.
Here p denotes the one position whose deletion is *not* tested.
-/

def both (p : Pos) : Pos → Prop := fun q => q ≠ p

theorem both_missing (p : Pos) (hd : Edges (both p) e r) (i : Bool) :
    r i p ≤ 6*e := by
  cases p
  · have h := (abs_le.mp (hd last (by simp [both]) (!i)).2).1
    simp only [lo, hi, Bool.not_not] at h
    linarith only [h, (hd middle (by simp [both]) (!i)).1]
  · have h := (abs_le.mp (hd last (by simp [both]) i).2).2
    simp only [lo, hi] at h
    linarith only [h, (hd first (by simp [both]) (!i)).1]
  · have h := (abs_le.mp (hd first (by simp [both]) i).2).2
    simp only [lo, hi] at h
    linarith only [h, (hd middle (by simp [both]) (!i)).1]

theorem both_bound (p : Pos) (hr : Feasible r) (hd : Edges (both p) e r) (i : Bool) :
    three (r i) ≤ min (9/4) (min (1 + 6*e) (12*e)) := by
  have hl := (hd (lo p) (by cases p <;> simp [both, lo]) i).1
  have hh := (hd (hi p) (by cases p <;> simp [both, hi]) i).1
  refine le_min (hr.cap i) ?_
  rw [three_at _ p]
  exact le_min (by linarith only [hl, hh, (hr.box i p).2])
    (by linarith only [hl, hh, both_missing p hd i])

def twoLevel (e : ℝ) := min (3*e) (5/8)
def twoRates (p : Pos) (e : ℝ) (q : Pos) :=
  if q = p then min 1 (2 * twoLevel e) else twoLevel e

theorem two_sum (p : Pos) (e : ℝ) :
    three (twoRates p e) = min (9/4) (min (1 + 6*e) (12*e)) := by
  have h : three (twoRates p e) = min 1 (2 * twoLevel e) + twoLevel e + twoLevel e := by
    rw [three_at _ p]
    cases p <;> simp [twoRates, lo, hi]
  rw [h]
  unfold twoLevel
  rcases le_total e (1/6) with he | he
  · rw [min_eq_left (by linarith only [he] : 3*e ≤ 5/8),
        min_eq_right (by linarith only [he] : 2 * (3*e) ≤ 1),
        min_eq_right (by linarith only [he] : 12*e ≤ 1 + 6*e),
        min_eq_right (by linarith only [he] : 12*e ≤ 9/4)]
    ring
  · rw [min_eq_left (by linarith only [he] : 1 + 6*e ≤ 12*e)]
    rcases le_total e (5/24) with ht | ht
    · rw [min_eq_left (by linarith only [ht] : 3*e ≤ 5/8),
          min_eq_left (by linarith only [he] : 1 ≤ 2 * (3*e)),
          min_eq_right (by linarith only [ht] : 1 + 6*e ≤ 9/4)]
      ring
    · rw [min_eq_right (by linarith only [ht] : 5/8 ≤ 3*e),
          min_eq_left (by norm_num : (1:ℝ) ≤ 2 * (5/8)),
          min_eq_left (by linarith only [ht] : 9/4 ≤ 1 + 6*e)]
      norm_num

theorem two_feasible (p : Pos) (he : 0 ≤ e) : Feasible (symm (twoRates p e)) where
  box _ q := by
    have hn : 0 ≤ twoLevel e := le_min (by linarith only [he]) (by norm_num)
    have hu : twoLevel e ≤ 5/8 := min_le_right _ _
    simp only [symm, twoRates]
    split
    · exact ⟨le_min zero_le_one (by linarith only [hn]), min_le_left _ _⟩
    · exact ⟨hn, by linarith only [hu]⟩
  cap _ := by rw [symm, two_sum]; exact min_le_left _ _

theorem two_edges (p : Pos) (he : 0 ≤ e) : Edges (both p) e (symm (twoRates p e)) := by
  have hn : 0 ≤ twoLevel e := le_min (by linarith only [he]) (by norm_num)
  have hu : twoLevel e ≤ 3*e := min_le_left _ _
  have hd : |min 1 (2 * twoLevel e) - twoLevel e| ≤ 3*e := by
    apply abs_le.mpr
    have hl : 0 ≤ min 1 (2 * twoLevel e) := le_min zero_le_one (by linarith only [hn])
    exact ⟨by linarith only [hl, hu], by linarith only [hu, min_le_right (1:ℝ) (2 * twoLevel e)]⟩
  intro q hq i
  change q ≠ p at hq
  constructor
  · simpa only [symm, twoRates, if_neg hq] using hu
  · have h : (lo q = p ∧ hi q ≠ p) ∨ (lo q ≠ p ∧ hi q = p) := by
      cases p <;> cases q <;> simp [lo, hi] at hq ⊢
    rcases h with ⟨hl,hh⟩ | ⟨hl,hh⟩
    · simpa only [symm, twoRates, if_pos hl, if_neg hh] using hd
    · rw [abs_sub_comm]
      simpa only [symm, twoRates, if_neg hl, if_pos hh] using hd

/-- The change at 1/6 comes from the unit bound on the missing position.
The unit message budget becomes tight at 5/24. -/
theorem both_price (p : Pos) (he : 0 ≤ e) :
    Optimum (both p) e (max (1/4) (max (7/18 - 2*e/3) (1/2 - 4*e/3))) := by
  have h := optimal_of he (fun _ hr hd => both_bound p hr hd)
    (two_feasible p he) (two_edges p he) (two_sum p e)
  have hmin : 1/2 - min (1 + 6*e) (12*e) / 9 = max (7/18 - 2*e/3) (1/2 - 4*e/3) := by
    rcases le_total (1 + 6*e) (12*e) with hx | hx
    · rw [min_eq_left hx, max_eq_left (by linarith only [hx] : 1/2 - 4*e/3 ≤ 7/18 - 2*e/3)]
      ring
    · rw [min_eq_right hx, max_eq_right (by linarith only [hx] : 7/18 - 2*e/3 ≤ 1/2 - 4*e/3)]
      ring
  rwa [price_cap, hmin] at h

theorem both_kink (p : Pos) (e : ℝ) :
    (∃ a, Pass (both p) e a ∧ ∀ i, bill a i = 1/4) ↔ 5/24 ≤ e := by
  constructor
  · rintro ⟨a,ha,hb⟩
    have he := ha.nonneg (p := lo p) (by cases p <;> simp [both, lo])
    have hl := (both_price p he).1 a ha false
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
    linarith only [h, hb false]
  · intro he
    have h := (both_price p (show 0 ≤ e by linarith only [he])).2
    have hx : max (7/18 - 2*e/3) (1/2 - 4*e/3) ≤ 1/4 :=
      max_le (by linarith only [he]) (by linarith only [he])
    rwa [max_eq_left hx] at h

#print axioms Clock.difference
#print axioms Clock.gap_eq
#print axioms Clock.fair_gap
#print axioms Clock.unanimous
#print axioms Clock.mixed
#print axioms Clock.feasible
#print axioms Clock.bill
#print axioms realized
#print axioms profile_iff
#print axioms Clock.tests_iff
#print axioms plan_pass
#print axioms plan_bill
#print axioms budget_iff
#print axioms single_bound
#print axioms every_bound
#print axioms single_price
#print axioms every_price
#print axioms single_kink
#print axioms every_kink
#print axioms single_forced
#print axioms single_tickets
#print axioms every_forced
#print axioms both_missing
#print axioms both_price
#print axioms both_kink

end ClockGap
