import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Chapter 15. The sender commits to a fair H, then sees one device reply.
All kernels below are conditional on that public bit. The two clock outcomes
are precisely "did not open" and "opened". Only the latter can use the record.
-/

noncomputable section

namespace ClockDraw

open Finset

abbrev Msg := Option Bool

/-- One independent reply: blank, correct bit, wrong bit. -/
def mix (i : Bool) (f : Msg → ℝ) : ℝ :=
  f none / 2 + f (some i) / 3 + f (some (!i)) / 6

lemma mix_nonneg (i : Bool) {f : Msg → ℝ} (hf : ∀ m, 0 ≤ f m) : 0 ≤ mix i f := by
  unfold mix
  linarith only [hf none, hf (some i), hf (some (!i))]

lemma mix_const (i : Bool) (c : ℝ) : mix i (fun _ => c) = c := by
  unfold mix
  ring

variable {Y : Type} [Fintype Y]

/-- At each message, allocate mass to immediate answers. The remainder
opens the record. In particular, the decisions have no record argument. -/
structure Menu (Y : Type) [Fintype Y] where
  q : Msg → Y → ℝ
  nn : ∀ m y, 0 ≤ q m y
  budget : ∀ m, ∑ y, q m y ≤ 1

def Menu.pay (a : Menu Y) (m : Msg) : ℝ := 1 - ∑ y, a.q m y

def Menu.cost (a : Menu Y) (i : Bool) : ℝ := mix i a.pay

def Menu.one (a : Menu Y) (i : Bool) (y : Y) : ℝ := mix i (fun m => a.q m y)

lemma Menu.pay_nonneg (a : Menu Y) (m : Msg) : 0 ≤ a.pay m :=
  sub_nonneg.mpr (a.budget m)

lemma Menu.cost_nonneg (a : Menu Y) (i : Bool) : 0 ≤ a.cost i :=
  mix_nonneg i a.pay_nonneg

lemma Menu.one_nonneg (a : Menu Y) (i : Bool) (y : Y) : 0 ≤ a.one i y :=
  mix_nonneg i (fun m => a.nn m y)

lemma Menu.balance (a : Menu Y) (i : Bool) : (∑ y, a.one i y) + a.cost i = 1 := by
  simp only [one, cost, mix, pay, sum_add_distrib, ← sum_div]
  ring

/-- Any normalized action after the read may depend on both the record
and the message. This also allows a different action at every message. -/
structure Kernel (Y : Type) [Fintype Y] where
  menu : Menu Y
  post : Bool → Msg → Y → ℝ
  nn : ∀ i m y, 0 ≤ post i m y
  total : ∀ i m, ∑ y, post i m y = 1

def Kernel.two (k : Kernel Y) (i : Bool) (y : Y) : ℝ :=
  mix i (fun m => k.menu.pay m * k.post i m y)

lemma Kernel.two_total (k : Kernel Y) (i : Bool) : ∑ y, k.two i y = k.menu.cost i := by
  simp only [two, Menu.cost, mix, sum_add_distrib, ← sum_div, ← mul_sum, k.total, mul_one]

/-- A record-independent Bernoulli simulator for the one-tick cells. -/
def Split (p n : Bool → Y → ℝ) : Prop :=
  ∃ s : Y → ℝ, ∀ y, (0 ≤ s y ∧ s y ≤ 1) ∧ ∀ i, n i y = p i y * s y

/-- Exact delivery and a simulable automatic clock on the displayed answer. -/
structure Shows (p n r : Bool → Y → ℝ) : Prop where
  exactLaw : ∀ i y, n i y + r i y = p i y
  clock : Split p n

theorem Shows.both {p n r : Bool → Y → ℝ} (h : Shows p n r) :
    ∃ s : Y → ℝ, ∀ y, (0 ≤ s y ∧ s y ≤ 1) ∧
      ∀ i, n i y = p i y * s y ∧ r i y = p i y * (1 - s y) := by
  obtain ⟨s, hs⟩ := h.clock
  refine ⟨s, fun y => ⟨(hs y).1, fun i => ⟨(hs y).2 i, ?_⟩⟩⟩
  linarith only [h.exactLaw i y, (hs y).2 i]

structure Law (p : Bool → Y → ℝ) : Prop where
  nn : ∀ i y, 0 ≤ p i y
  total : ∀ i, ∑ y, p i y = 1

lemma Split.le {p n : Bool → Y → ℝ} (h : Split p n) (hp : Law p) (i : Bool) (y : Y) :
    n i y ≤ p i y := by
  obtain ⟨s, hs⟩ := h
  rw [(hs y).2 i]
  exact mul_le_of_le_one_right (hp.nn i y) (hs y).1.2

/-! Completion works for any finite answer alphabet, including rows where
the record is never opened. In that case the unused post-read law is p. -/

variable {p : Bool → Y → ℝ}

lemma Menu.residual_total (a : Menu Y) (hp : Law p) (i : Bool) :
    ∑ y, (p i y - a.one i y) = a.cost i := by
  rw [sum_sub_distrib, hp.total]
  linarith only [a.balance i]

def Menu.residual (a : Menu Y) (p : Bool → Y → ℝ) (i : Bool) (y : Y) : ℝ :=
  if a.cost i = 0 then p i y else (p i y - a.one i y) / a.cost i

def Menu.finish (a : Menu Y) (hp : Law p) (hs : Split p a.one) : Kernel Y where
  menu := a
  post i _ := a.residual p i
  nn i _ y := by
    simp only [residual]
    split
    · exact hp.nn i y
    · exact div_nonneg (sub_nonneg.mpr (hs.le hp i y)) (a.cost_nonneg i)
  total i _ := by
    by_cases h : a.cost i = 0
    · simpa only [residual, h, if_true] using hp.total i
    · simp only [residual, h, if_false, ← sum_div, a.residual_total hp, div_self h]

theorem Menu.finish_shows (a : Menu Y) (hp : Law p) (hs : Split p a.one) :
    Shows p (a.finish hp hs).menu.one (a.finish hp hs).two := by
  refine ⟨?_, hs⟩
  intro i y
  have htwo : (a.finish hp hs).two i y = a.cost i * a.residual p i y := by
    simp only [Kernel.two, finish, cost, mix]
    ring
  rw [htwo]
  change a.one i y + _ = _
  unfold residual
  split
  · next h =>
      have hb : p i y - a.one i y ≤ ∑ z, (p i z - a.one i z) :=
        single_le_sum (f := fun z => p i z - a.one i z)
          (fun z _ => sub_nonneg.mpr (hs.le hp i z)) (mem_univ y)
      rw [a.residual_total hp, h] at hb
      rw [h, zero_mul]
      linarith only [hb, hs.le hp i y]
  · next h =>
      rw [mul_div_cancel₀ _ h]
      ring

/-! The exposed edge of the device cone. A strict excess rules out
the entire one-tick cell. At equality even a single blank is excluded. -/

theorem Menu.gap (a : Menu Y) (i : Bool) (y : Y) :
    2 * a.one (!i) y - a.one i y = (a.q none y + a.q (some (!i)) y) / 2 := by
  simp only [one, mix, Bool.not_not]
  ring

theorem Menu.excluded (a : Menu Y) (hs : Split p a.one) {i : Bool} {y : Y}
    (h : 2 * p (!i) y < p i y) (j : Bool) : a.one j y = 0 := by
  obtain ⟨s, hs⟩ := hs
  have hg := a.gap i y
  rw [(hs y).2 (!i), (hs y).2 i] at hg
  have hz : s y = 0 := by
    by_contra hn
    have ht := mul_lt_mul_of_pos_right h (lt_of_le_of_ne (hs y).1.1 (Ne.symm hn))
    linarith only [hg, ht, a.nn none y, a.nn (some (!i)) y]
  rw [(hs y).2 j, hz, mul_zero]

theorem Menu.endpoint (a : Menu Y) (hs : Split p a.one) {i : Bool} {y : Y}
    (h : 2 * p (!i) y ≤ p i y) : a.q none y = 0 ∧ a.q (some (!i)) y = 0 := by
  obtain ⟨s, hs⟩ := hs
  have hg := a.gap i y
  rw [(hs y).2 (!i), (hs y).2 i] at hg
  have ht := mul_le_mul_of_nonneg_right h (hs y).1.1
  constructor <;> linarith only [hg, ht, a.nn none y, a.nn (some (!i)) y]

theorem Menu.blank_bound (a : Menu Y) (hs : Split p a.one)
    (h : ∀ y, ∃ i, 2 * p (!i) y ≤ p i y) (j : Bool) : 1 / 2 ≤ a.cost j := by
  have hq : ∀ y, a.q none y = 0 := by
    intro y
    obtain ⟨i, hi⟩ := h y
    exact (a.endpoint hs hi).1
  have hb : a.pay none = 1 := by simp [pay, hq]
  unfold cost mix
  linarith only [hb, a.pay_nonneg (some j), a.pay_nonneg (some (!j))]

/-! A policy chooses a kernel for each previously sent H. Since H is public,
the two simulators may differ. Costs are per fixed record, with no prior. -/

abbrev Policy (Y : Type) [Fintype Y] := Bool → Kernel Y

def bill (k : Policy Y) (i : Bool) : ℝ :=
  ((k false).menu.cost i + (k true).menu.cost i) / 2

def Delivers (t : Bool → Bool → Y → ℝ) (k : Policy Y) : Prop :=
  (∀ i, (k false).menu.cost i = 0) ∧
  ∀ h, Shows (t h) (k h).menu.one (k h).two

def Optimum (ok : Policy Y → Prop) (v : ℝ) : Prop :=
  (∀ k, ok k → ∀ i, v ≤ bill k i) ∧
  ∃ k, ok k ∧ ∀ i, bill k i = v

/-- With H = 0 the fair product law does not depend on the record. -/
def freeMenu (hp : Law p) : Menu Y where
  q _ := p false
  nn _ := hp.nn false
  budget _ := le_of_eq (hp.total false)

lemma free_cost (hp : Law p) (i : Bool) : (freeMenu hp).cost i = 0 := by
  simp [Menu.cost, Menu.pay, freeMenu, hp.total, mix]

lemma free_split (hp : Law p) (he : ∀ i y, p i y = p false y) :
    Split p (freeMenu hp).one := by
  refine ⟨fun _ => 1, fun y => ⟨by norm_num, fun i => ?_⟩⟩
  simp only [Menu.one, freeMenu, mix_const, he i y, mul_one]

/-- Attach the free H = 0 branch and complete the H = 1 menu. -/
def assemble {t : Bool → Bool → Y → ℝ} (ht : ∀ h, Law (t h))
    (he : ∀ i y, t false i y = t false false y)
    (a : Menu Y) (hs : Split (t true) a.one) : Policy Y
  | false => (freeMenu (ht false)).finish (ht false) (free_split (ht false) he)
  | true => a.finish (ht true) hs

theorem assemble_delivers {t : Bool → Bool → Y → ℝ} (ht : ∀ h, Law (t h))
    (he : ∀ i y, t false i y = t false false y)
    (a : Menu Y) (hs : Split (t true) a.one) :
    Delivers t (assemble ht he a hs) := by
  refine ⟨free_cost (ht false), ?_⟩
  intro h
  cases h
  · exact (freeMenu (ht false)).finish_shows (ht false) (free_split (ht false) he)
  · exact a.finish_shows (ht true) hs

theorem assemble_bill {t : Bool → Bool → Y → ℝ} (ht : ∀ h, Law (t h))
    (he : ∀ i y, t false i y = t false false y)
    (a : Menu Y) (hs : Split (t true) a.one) (i : Bool) :
    bill (assemble ht he a hs) i = a.cost i / 2 := by
  change ((freeMenu (ht false)).cost i + a.cost i) / 2 = _
  rw [free_cost, zero_add]

/-! The target on ordered words, with conditional independence given H and i. -/

abbrev Pair := Bool × Bool
abbrev Triple := Bool × Pair

def bit (h i b : Bool) : ℝ :=
  if h then (if b = i then 2 / 3 else 1 / 3) else 1 / 2

def pair (h i : Bool) (u : Pair) : ℝ := bit h i u.1 * bit h i u.2

def triple (h i : Bool) (y : Triple) : ℝ := bit h i y.1 * pair h i y.2

lemma bit_law (h : Bool) : Law (bit h) := by
  constructor
  · intro i b
    cases h <;> cases i <;> cases b <;> norm_num [bit]
  · intro i
    cases h <;> cases i <;> norm_num [Fintype.sum_bool, bit]

lemma Law.prod {Z : Type} [Fintype Z] {q : Bool → Z → ℝ} (hp : Law p) (hq : Law q) :
    Law (fun i (y : Y × Z) => p i y.1 * q i y.2) := by
  constructor
  · exact fun i y => mul_nonneg (hp.nn i y.1) (hq.nn i y.2)
  · intro i
    simp only [Fintype.sum_prod_type, ← mul_sum, hq.total, mul_one, hp.total]

lemma pair_law (h : Bool) : Law (pair h) := (bit_law h).prod (bit_law h)

lemma triple_law (h : Bool) : Law (triple h) := (bit_law h).prod (pair_law h)

/-! Two draws. The two unanimous cells have ratio four in opposite directions. -/

theorem pair_diagonal (a : Menu Pair) (hs : Split (pair true) a.one) (b i : Bool) :
    a.one i (b, b) = 0 := by
  apply a.excluded hs (i := b) _ i
  cases b <;> norm_num [pair, bit]

theorem pair_bound (a : Menu Pair) (hs : Split (pair true) a.one) (i : Bool) :
    5 / 9 ≤ a.cost i := by
  have hb := a.balance i
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pair_diagonal a hs] at hb
  have h01 := hs.le (pair_law true) i (false, true)
  have h10 := hs.le (pair_law true) i (true, false)
  cases i <;> norm_num [pair, bit] at h01 h10 <;> linarith only [hb, h01, h10]

/-- The sender ignores the device and assigns 2/9 to each mixed pair. -/
def pairMenu : Menu Pair where
  q _ u := if u.1 = u.2 then 0 else 2 / 9
  nn _ u := by
    simp only
    split <;> norm_num
  budget _ := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

theorem pair_split : Split (pair true) pairMenu.one := by
  refine ⟨fun u => if u.1 = u.2 then 0 else 1, ?_⟩
  rintro ⟨a, b⟩
  constructor
  · cases a <;> cases b <;> norm_num
  · intro i
    cases a <;> cases b <;> cases i <;> norm_num [Menu.one, pairMenu, mix, pair, bit]

lemma pair_cost (i : Bool) : pairMenu.cost i = 5 / 9 := by
  norm_num [Menu.cost, Menu.pay, mix, pairMenu, Fintype.sum_prod_type, Fintype.sum_bool]

def twoPolicy : Policy Pair := assemble pair_law (fun _ _ => rfl) pairMenu pair_split

theorem two_optimal : Optimum (Delivers pair) (5 / 18) := by
  constructor
  · intro k hk i
    unfold bill
    rw [hk.1 i]
    linarith only [pair_bound _ (hk.2 true).clock i]
  · refine ⟨twoPolicy, assemble_delivers pair_law (fun _ _ => rfl) pairMenu pair_split, ?_⟩
    intro i
    rw [twoPolicy, assemble_bill, pair_cost]
    norm_num

/-! Three draws. The majority determines which edge of the cone to test. -/

def majority (y : Triple) : Bool := if y.1 = y.2.1 then y.1 else y.2.2

def unanimous (y : Triple) : Bool := y.1 == y.2.1 && y.1 == y.2.2

lemma majority_edge (y : Triple) :
    2 * triple true (!(majority y)) y ≤ triple true (majority y) y := by
  rcases y with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> norm_num [majority, triple, pair, bit]

theorem triple_bound (a : Menu Triple) (hs : Split (triple true) a.one) (i : Bool) :
    1 / 2 ≤ a.cost i :=
  a.blank_bound hs (fun y => ⟨majority y, majority_edge y⟩) i

/-- On a bit reply, choose the position of the minority uniformly.
Blanks and unanimous strings have no unread allocation. -/
def tripleQ (m : Msg) (y : Triple) : ℝ :=
  if unanimous y then 0 else if m = some (majority y) then 1 / 3 else 0

lemma triple_total (m : Msg) : ∑ y, tripleQ m y = if m = none then 0 else 1 := by
  rcases m with _ | b
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, tripleQ, unanimous, majority]
  · cases b <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, tripleQ, unanimous, majority]

def tripleMenu : Menu Triple where
  q := tripleQ
  nn m y := by
    unfold tripleQ
    split
    · exact le_rfl
    · split <;> norm_num
  budget m := by
    rw [triple_total]
    split <;> norm_num

def tripleShare (y : Triple) : ℝ := if unanimous y then 0 else 3 / 4

theorem triple_one (i : Bool) (y : Triple) :
    tripleMenu.one i y = triple true i y * tripleShare y := by
  rcases y with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> cases i <;>
    norm_num [Menu.one, tripleMenu, mix, tripleQ, tripleShare, unanimous, majority, triple, pair, bit]

theorem triple_split : Split (triple true) tripleMenu.one := by
  refine ⟨tripleShare, fun y => ⟨?_, fun i => triple_one i y⟩⟩
  unfold tripleShare
  split <;> norm_num

lemma triple_cost (i : Bool) : tripleMenu.cost i = 1 / 2 := by
  simp only [Menu.cost, Menu.pay, mix, tripleMenu, triple_total]
  norm_num

def threePolicy : Policy Triple :=
  assemble triple_law (fun _ _ => rfl) tripleMenu triple_split

theorem three_optimal : Optimum (Delivers triple) (1 / 4) := by
  constructor
  · intro k hk i
    unfold bill
    rw [hk.1 i]
    linarith only [triple_bound _ (hk.2 true).clock i]
  · refine ⟨threePolicy, assemble_delivers triple_law (fun _ _ => rfl) tripleMenu triple_split, ?_⟩
    intro i
    rw [threePolicy, assemble_bill, triple_cost]
    norm_num

/-! Hide a chosen coordinate, preserving the order of the other two.
Both time cells are pushed forward, with no fresh timing decision. -/

inductive Slot where
  | first | middle | last

def fill (d : Slot) (u : Pair) (b : Bool) : Triple :=
  match d with
  | .first => (b, u.1, u.2)
  | .middle => (u.1, b, u.2)
  | .last => (u.1, u.2, b)

def hide (d : Slot) (f : Triple → ℝ) (u : Pair) : ℝ :=
  f (fill d u false) + f (fill d u true)

def erased (d : Slot) (f : Bool → Triple → ℝ) (i : Bool) : Pair → ℝ := hide d (f i)

lemma hide_sum (d : Slot) (f : Triple → ℝ) : ∑ u, hide d f u = ∑ y, f y := by
  cases d <;> simp only [Fintype.sum_prod_type, Fintype.sum_bool, hide, fill] <;> ac_rfl

theorem erased_triple (d : Slot) (h : Bool) : erased d (triple h) = pair h := by
  funext i u
  have hb : bit h i false + bit h i true = 1 := by
    rw [add_comm, ← Fintype.sum_bool]
    exact (bit_law h).total i
  calc
    _ = pair h i u * (bit h i false + bit h i true) := by
      cases d <;> simp only [erased, hide, fill, triple, pair] <;> ring
    _ = pair h i u := by rw [hb, mul_one]

def Menu.project (a : Menu Triple) (d : Slot) : Menu Pair where
  q m := hide d (a.q m)
  nn m _ := add_nonneg (a.nn m _) (a.nn m _)
  budget m := by simpa only [hide_sum] using a.budget m

theorem Menu.project_cost (a : Menu Triple) (d : Slot) (i : Bool) :
    (a.project d).cost i = a.cost i := by
  simp only [cost, mix, pay, project, hide_sum]

theorem Menu.project_one (a : Menu Triple) (d : Slot) :
    (a.project d).one = erased d a.one := by
  funext i u
  simp only [one, mix, project, erased, hide]
  ring

/-- The simulator may depend on the chosen position and H, but observes
only the two retained answer bits in addition to that public information. -/
def AfterDrop (d : Slot) (k : Policy Triple) : Prop :=
  ∀ h, Shows (erased d (triple h)) (erased d (k h).menu.one) (erased d (k h).two)

def AllViews (k : Policy Triple) : Prop := Delivers triple k ∧ ∀ d, AfterDrop d k

lemma projected_split {k : Policy Triple} {d : Slot} (hd : AfterDrop d k) :
    Split (pair true) ((k true).menu.project d).one := by
  rw [Menu.project_one, ← erased_triple d true]
  exact (hd true).clock

/-- Even one fixed deletion test rules out the three-draw optimum. -/
theorem drop_bound {k : Policy Triple} {d : Slot} (hd : AfterDrop d k) (i : Bool) :
    5 / 18 ≤ bill k i := by
  have hh := pair_bound _ (projected_split hd) i
  rw [Menu.project_cost] at hh
  unfold bill
  linarith only [hh, (k false).menu.cost_nonneg i]

lemma repeated_pair (y : Triple) : ∃ d b c, y = fill d (b, b) c := by
  rcases y with ⟨a, b, c⟩
  by_cases hab : a = b
  · subst b
    exact ⟨.last, a, c, rfl⟩
  by_cases hac : a = c
  · subst c
    exact ⟨.middle, a, b, rfl⟩
  have hbc : b = c := by cases a <;> cases b <;> cases c <;> simp_all
  subst c
  exact ⟨.first, b, a, rfl⟩

/-- No full-answer clock hypothesis is needed here. For each word, retain
an equal pair. Its one-tick mass vanishes, as do both nonnegative summands. -/
theorem drops_force_read {k : Policy Triple} (hd : ∀ d, AfterDrop d k)
    (i : Bool) (y : Triple) : (k true).menu.one i y = 0 := by
  obtain ⟨d, b, c, rfl⟩ := repeated_pair y
  have hz := pair_diagonal _ (projected_split (hd d)) b i
  rw [Menu.project_one] at hz
  unfold erased hide at hz
  have h0 := (k true).menu.one_nonneg i (fill d (b, b) false)
  have h1 := (k true).menu.one_nonneg i (fill d (b, b) true)
  cases c <;> linarith only [hz, h0, h1]

theorem drops_cost {k : Policy Triple} (hd : ∀ d, AfterDrop d k) (i : Bool) :
    (k true).menu.cost i = 1 := by
  have hb := (k true).menu.balance i
  simpa only [drops_force_read hd, sum_const_zero, zero_add] using hb

/-- A simulator that factors through the retained pair still works on
the two projected time cells, for arbitrary targets on triples. -/
theorem erase_of_fiber {t n r : Bool → Triple → ℝ}
    (he : ∀ i y, n i y + r i y = t i y) (d : Slot) (s : Pair → ℝ)
    (hb : ∀ u, 0 ≤ s u ∧ s u ≤ 1)
    (hs : ∀ i u b, n i (fill d u b) = t i (fill d u b) * s u) :
    Shows (erased d t) (erased d n) (erased d r) := by
  constructor
  · intro i u
    unfold erased hide
    rw [← he i (fill d u false), ← he i (fill d u true)]
    ring
  · refine ⟨s, fun u => ⟨hb u, fun i => ?_⟩⟩
    unfold erased hide
    rw [hs, hs, add_mul]

def readMenu (Y : Type) [Fintype Y] : Menu Y where
  q _ _ := 0
  nn _ _ := le_rfl
  budget _ := by simp

lemma read_split (t : Bool → Y → ℝ) : Split t (readMenu Y).one := by
  refine ⟨fun _ => 0, fun y => ⟨by norm_num, fun i => ?_⟩⟩
  simp [Menu.one, readMenu, mix]

def robustPolicy : Policy Triple :=
  assemble triple_law (fun _ _ => rfl) (readMenu Triple) (read_split (triple true))

theorem robust_valid : AllViews robustPolicy := by
  have hv : Delivers triple robustPolicy :=
    assemble_delivers triple_law (fun _ _ => rfl) (readMenu Triple) (read_split (triple true))
  refine ⟨hv, fun d h => ?_⟩
  cases h
  · apply erase_of_fiber (hv.2 false).exactLaw d (fun _ => 1) (by intro u; norm_num)
    intro i u b
    change mix i (fun _ => triple false false (fill d u b)) = _
    rw [mix_const, mul_one]
    rfl
  · apply erase_of_fiber (hv.2 true).exactLaw d (fun _ => 0) (by intro u; norm_num)
    intro i u b
    change mix i (fun _ => (0 : ℝ)) = _
    rw [mix_const, mul_zero]

theorem deletion_optimal : Optimum AllViews (1 / 2) := by
  constructor
  · intro k hk i
    unfold bill
    rw [hk.1.1 i, drops_cost hk.2, zero_add]
  · refine ⟨robustPolicy, robust_valid, fun i => ?_⟩
    unfold bill
    rw [robust_valid.1.1 i, drops_cost robust_valid.2, zero_add]

/-! What changes for a given simulator when one bit is hidden? -/

/-- The rate in a retained column is the bit-weighted average of the two
full rates. This is a joint-mass equality, before dividing by the column. -/
theorem erased_rate {n : Bool → Triple → ℝ} {s : Triple → ℝ}
    (hs : ∀ i y, n i y = triple true i y * s y) (d : Slot) (i : Bool) (u : Pair) :
    erased d n i u = pair true i u *
      (bit true i false * s (fill d u false) + bit true i true * s (fill d u true)) := by
  unfold erased hide
  rw [hs, hs]
  cases d <;> simp only [fill, triple, pair] <;> ring

lemma pair_pos (i : Bool) (u : Pair) : 0 < pair true i u := by
  rcases u with ⟨a, b⟩
  cases i <;> cases a <;> cases b <;> norm_num [pair, bit]

/-- The chapter's adjacent-word test. The full fraction s is arbitrary.
The converse uses the unequal conditional laws of the forgotten bit. -/
theorem deletion_iff {n r : Bool → Triple → ℝ} {s : Triple → ℝ}
    (he : ∀ i y, n i y + r i y = triple true i y)
    (hb : ∀ y, 0 ≤ s y ∧ s y ≤ 1)
    (hs : ∀ i y, n i y = triple true i y * s y) (d : Slot) :
    Shows (erased d (triple true)) (erased d n) (erased d r) ↔
      ∀ u, s (fill d u false) = s (fill d u true) := by
  constructor
  · intro h u
    obtain ⟨z, hz⟩ := h.clock
    have hh (i : Bool) :
        bit true i false * s (fill d u false) + bit true i true * s (fill d u true) = z u := by
      have hi := (hz u).2 i
      rw [erased_rate hs, erased_triple] at hi
      exact mul_left_cancel₀ (ne_of_gt (pair_pos i u)) hi
    have h0 := hh false
    have h1 := hh true
    norm_num [bit] at h0 h1
    linarith only [h0, h1]
  · intro h
    apply erase_of_fiber he d (fun u => s (fill d u false)) (fun u => hb _)
    intro i u b
    rw [hs]
    cases b
    · rfl
    · rw [h u]

/-- The two strictly positive 00 columns of the optimal three-draw policy
give different conditional one-tick rates after the last bit is hidden. -/
theorem prefix_rates :
    let n := erased .last (threePolicy true).menu.one
    let u : Pair := (false, false)
    n false u / pair true false u = 1 / 4 ∧ n true u / pair true true u = 1 / 2 := by
  change erased .last tripleMenu.one false (false, false) / _ = _ ∧
    erased .last tripleMenu.one true (false, false) / _ = _
  rw [erased_rate triple_one, erased_rate triple_one]
  norm_num [pair, bit, fill, tripleShare, unanimous]

#print axioms Menu.finish_shows
#print axioms two_optimal
#print axioms three_optimal
#print axioms drop_bound
#print axioms drops_force_read
#print axioms deletion_optimal
#print axioms deletion_iff
#print axioms prefix_rates

end ClockDraw
