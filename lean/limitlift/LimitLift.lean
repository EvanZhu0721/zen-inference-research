import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Lifting the two endpoint tests for recursive majority

We work on complete ordered ternary trees. The argument concerns the charge
of the representation for the **actual** root bit. The finite body of the
table is an input to the theorem. Its final bracket is evaluated here.
-/

namespace LimitLift
noncomputable section
open Classical

def A : ℕ → ℝ
  | 0 => 1
  | 1 => 8 / 3
  | n + 2 => 2 * A (n + 1) + (5 / 3) * A n

def lo : ℝ := 21 / 8
def hi : ℝ := 8 / 3
def s (r : ℝ) := 2 * r + 5 / 3
def w (r : ℝ) := 2 * s r + 5 * r / 3

theorem A_step (n : ℕ) : A (n+2) = 2 * A (n+1) + (5/3) * A n := by rw [A]

/-- Cross multiplication avoids any division by a recursively defined cost. -/
theorem ratios (n : ℕ) :
    0 < A n ∧ lo * A n ≤ A (n+1) ∧ A (n+1) ≤ hi * A n := by
  unfold lo hi
  induction n with
  | zero => norm_num [A]
  | succ n ih =>
    obtain ⟨hp, hl, hu⟩ := ih
    rw [A_step n]
    constructor
    · linarith
    constructor <;> linarith

/-- The interpolation weights already include the change of units by A n. -/
def L (n : ℕ) : ℝ := 64 * A n - 24 * A (n+1)
def R (n : ℕ) : ℝ := 24 * A (n+1) - 63 * A n
def mix (n : ℕ) (x y : ℝ) := L n * x + R n * y

theorem weights (n : ℕ) : 0 ≤ L n ∧ 0 ≤ R n ∧ 0 < L n + R n := by
  obtain ⟨hp, hl, hu⟩ := ratios n
  unfold lo at hl
  unfold hi at hu
  unfold L R
  exact ⟨by linarith, by linarith, by linarith⟩

theorem mix_le {x y x' y' : ℝ} (n : ℕ) (hx : x ≤ x') (hy : y ≤ y') :
    mix n x y ≤ mix n x' y' :=
  add_le_add (mul_le_mul_of_nonneg_left hx (weights n).1)
    (mul_le_mul_of_nonneg_left hy (weights n).2.1)

theorem mix_lt {x y x' y' : ℝ} (n : ℕ) (hx : x < x') (hy : y < y') :
    mix n x y < mix n x' y' := by
  obtain ⟨hl, hr, hp⟩ := weights n
  by_cases h : 0 < L n
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h)
      (mul_le_mul_of_nonneg_left hy.le hr)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le hl)
      (mul_lt_mul_of_pos_left hy (by linarith : 0 < R n))

theorem mix_s (n : ℕ) : mix n (s lo) (s hi) = A (n+2) := by
  rw [A_step n]
  unfold mix L R s lo hi
  ring

theorem mix_w (n : ℕ) : mix n (w lo) (w hi) = A (n+3) := by
  rw [A_step (n+1), A_step n]
  unfold mix L R w s lo hi
  ring

/-! ## Trees and orientation

Move the majority pair to slots a,b. The order is only used to describe
an input to a symmetric bracket. The underlying tree keeps its input order.
-/

inductive Slot | a | b | c
  deriving DecidableEq, Fintype
open Slot

inductive Tree : ℕ → Type
  | leaf (bit : Bool) : Tree 0
  | node {n : ℕ} (xs : Slot → Tree n) : Tree (n+1)

def raw {n : ℕ} : Tree (n+1) → Slot → Tree n
  | .node xs => xs

def bit : {n : ℕ} → Tree n → Bool
  | _, .leaf v => v
  | _, .node xs => if bit (xs a) = bit (xs b) then bit (xs a) else bit (xs c)

def order {n : ℕ} (t : Tree (n+1)) : Slot → Slot :=
  if bit (raw t a) = bit (raw t b) then id
  else if bit (raw t a) = bit (raw t c) then
    fun | a => a | b => c | c => b
  else fun | a => b | b => c | c => a

def kid {n : ℕ} (t : Tree (n+1)) (i : Slot) := raw t (order t i)

theorem kid_all {n : ℕ} (t : Tree (n+1)) (p : Tree n → Prop) :
    (∀ i, p (kid t i)) ↔ ∀ i, p (raw t i) := by
  unfold kid order
  split
  · rfl
  split
  · constructor <;> intro h i <;> cases i
    · exact h a
    · exact h c
    · exact h b
    · exact h a
    · exact h c
    · exact h b
  · constructor <;> intro h i <;> cases i
    · exact h c
    · exact h a
    · exact h b
    · exact h b
    · exact h c
    · exact h a

theorem majority {n : ℕ} (t : Tree (n+1)) :
    bit (kid t a) = bit t ∧ bit (kid t b) = bit t := by
  cases t with
  | node xs =>
    simp only [kid, order, raw, bit]
    cases ha : bit (xs a) <;> cases hb : bit (xs b) <;> cases hc : bit (xs c) <;>
      simp [ha, hb, hc]

def Split : {n : ℕ} → Tree n → Prop
  | 0, _ => True
  | _+1, t => ¬ ∀ i, bit (raw t i) = bit t

def Hard : {n : ℕ} → Tree n → Prop
  | 0, _ => True
  | _+1, t => Split t ∧ ∀ i, Hard (raw t i)

def Below {n : ℕ} (t : Tree (n+1)) := ∀ i, Split (kid t i)

theorem split_iff {n : ℕ} (t : Tree (n+1)) : Split t ↔ bit (kid t c) ≠ bit t := by
  change (¬ ∀ i, bit (raw t i) = bit t) ↔ _
  rw [← kid_all t (fun u => bit u = bit t)]
  constructor
  · intro h he
    apply h
    intro i
    cases i
    · exact (majority t).1
    · exact (majority t).2
    · exact he
  · exact fun h hall => h (hall c)

theorem hard_iff {n : ℕ} (t : Tree (n+1)) :
    Hard t ↔ Split t ∧ ∀ i, Hard (kid t i) := by
  rw [Hard, kid_all t Hard]

abbrev Charge := {n : ℕ} → Tree n → ℝ

/-- Two full winners and 2/3 of the dissenting cost on a split.
On a unanimous hit each child occurs in two of the three pairs. -/
def pair (M : Charge) : {n : ℕ} → Tree n → ℝ
  | 0, _ => 1
  | _+1, t =>
    if Split t then M (kid t a) + M (kid t b) + 2/3 * M (kid t c)
    else 2/3 * (M (kid t a) + M (kid t b) + M (kid t c))

theorem pair_le (M : Charge) {n : ℕ} (t : Tree (n+1))
    (h : ∀ i, M (kid t i) ≤ A n) :
    pair M t ≤ (if Split t then 8/3 else 2) * A n := by
  change (if Split t then M (kid t a) + M (kid t b) + 2/3 * M (kid t c)
    else 2/3 * (M (kid t a) + M (kid t b) + M (kid t c))) ≤ _
  split <;> linarith [h a, h b, h c]

def Special : {n : ℕ} → Tree n → Prop
  | 0, _ => False
  | 1, _ => False
  | _+2, t => ¬ Split t ∧ Below t

/-- The three simultaneous induction invariants. -/
structure Bounds (M : Charge) {n : ℕ} (t : Tree n) : Prop where
  ceiling : M t ≤ A n
  strict : ¬ Hard t → M t < A n
  extra : Special t → M t ≤ A n - 2/3 * A (n-2)

theorem Bounds.save {M : Charge} {n : ℕ} {t : Tree (n+2)} (h : Bounds M t)
    (hs : ¬ Split t) (hb : Below t) : M t ≤ A (n+2) - 2/3 * A n :=
  h.extra ⟨hs, hb⟩


/-- Height two is the finite base test. On a hit, sorted counts 122 mean
a split root with three split children. Counts 222 give the last clause. -/
structure Bases (M : Charge) : Prop where
  literal : ∀ t : Tree 0, M t = 1
  first : ∀ t : Tree 1, M t = pair M t
  second : ∀ t : Tree 2, M t ≤ 7 ∧ (M t = 7 → Split t ∧ Below t) ∧
    (¬ Split t → Below t → M t ≤ 19/3)

variable {M : Charge}

theorem Bases.zero (h : Bases M) (t : Tree 0) : Bounds M t := by
  refine ⟨?_, fun hh => False.elim (hh trivial), fun hs => False.elim hs⟩
  rw [h.literal]
  norm_num [A]

theorem Bases.one_unanimous (h : Bases M) (t : Tree 1) (ht : ¬ Split t) : M t = 2 := by
  rw [h.first]
  change (if Split t then M (kid t a) + M (kid t b) + 2/3 * M (kid t c)
    else 2/3 * (M (kid t a) + M (kid t b) + M (kid t c))) = _
  rw [if_neg ht, h.literal, h.literal, h.literal]
  norm_num

theorem Bases.one (h : Bases M) (t : Tree 1) : Bounds M t := by
  by_cases ht : Split t
  · have hh := (hard_iff t).mpr ⟨ht, fun _ => trivial⟩
    refine ⟨?_, fun hn => False.elim (hn hh), fun hs => False.elim hs⟩
    rw [h.first]
    have he := pair_le M t (fun i => (h.zero (kid t i)).ceiling)
    rw [if_pos ht] at he
    simpa [A] using he
  · have he := h.one_unanimous t ht
    refine ⟨?_, fun _ => ?_, fun hs => False.elim hs⟩ <;> norm_num [he, A]

theorem Bases.two (h : Bases M) (t : Tree 2) : Bounds M t := by
  obtain ⟨hc, he, hu⟩ := h.second t
  have h₂ : A 2 = 7 := by norm_num [A]
  refine ⟨h₂.symm ▸ hc, ?_, ?_⟩
  · intro hn
    rw [h₂]
    apply lt_of_le_of_ne hc
    intro eq
    obtain ⟨hr, hb⟩ := he eq
    exact hn ((hard_iff t).mpr ⟨hr, fun i =>
      (hard_iff (kid t i)).mpr ⟨hb i, fun _ => trivial⟩⟩)
  · intro hs
    change ¬ Split t ∧ Below t at hs
    rw [h₂]
    norm_num [A]
    linarith [hu hs.1 hs.2]

/-! ## Prices at a single grandchild, in the original units -/

def triplePair (M : Charge) {n : ℕ} (g : Tree (n+1)) :=
  pair M (kid g a) + pair M (kid g b) + pair M (kid g c)

/-- In state 3a, even the smallest saving pays for one quarter of a unit. -/
theorem main_discount (base : Bases M) {n : ℕ} (g : Tree (n+1))
    (ih : Bounds M g) (hg : ¬ Split g) (hb : Below g) :
    M g ≤ A (n+1) - A n / 4 := by
  cases n with
  | zero => rw [base.one_unanimous g hg]; norm_num [A]
  | succ n =>
    have hu := (ratios n).2.2
    unfold hi at hu
    linarith [ih.save hg hb]

/-- A 30 placement uses three pair calls. One unanimous child suffices
for the smaller upper bound. At height three every child here is a bit. -/
theorem triplePair_le {n : ℕ} (g : Tree (n+1))
    (ih : ∀ k, k < n → ∀ t : Tree k, Bounds M t) :
    triplePair M g ≤ (if Below g then 61/20 else 14/5) * A n := by
  cases n with
  | zero =>
    have hb : Below g := fun _ => trivial
    rw [if_pos hb]
    change (1 : ℝ) + 1 + 1 ≤ 61/20 * A 0
    norm_num [A]
  | succ n =>
    have hp := (ratios n).1
    have hl := (ratios n).2.1
    unfold lo at hl
    have each (i : Slot) := pair_le M (kid g i)
      (fun j => (ih n (Nat.lt_succ_self n) (kid (kid g i) j)).ceiling)
    have weak (i : Slot) : pair M (kid g i) ≤ 8/3 * A n := by
      have e := each i
      split at e <;> linarith
    unfold triplePair
    split
    · linarith [weak a, weak b, weak c]
    · rename_i hn
      obtain ⟨i, hi'⟩ := not_forall.mp hn
      have e := each i
      rw [if_neg hi'] at e
      cases i <;> linarith [weak a, weak b, weak c]


/-! ## Finite rows

The pair (hit, split) encodes k = 0,1,2,3 by (false,false),
(false,true), (true,true), (true,false). Only k = 3 inspects the
additional flag. The successful placements depend only on the layout.
-/

structure Layout where
  hit : Slot → Slot → Bool
  split : Slot → Slot → Bool
  winners : ∀ i, hit i a = hit i b
  left : hit a a = true
  middle : hit b a = true

abbrev Flags := Slot → Slot → Bool

namespace Layout

def rootSplit (d : Layout) := d.hit c a ≠ true
def childSplit (d : Layout) (i : Slot) := d.hit i c ≠ d.hit i a
def childrenSplit (d : Layout) := ∀ i, d.childSplit i
def SSS (d : Layout) := ¬ d.rootSplit ∧ d.childrenSplit
def SSs (d : Layout) := d.rootSplit ∧ d.childrenSplit
def active (d : Layout) := d.rootSplit ∧ d.childSplit c
def three (d : Layout) (i j : Slot) := d.hit i j = true ∧ d.split i j ≠ true
def discount (d : Layout) (i : Slot) :=
  ¬ d.childSplit i ∧ ∀ j, d.split i j = true

/-- A successful operation containing 30 has three matching grandchildren. -/
def U (d : Layout) (i : Slot) := ∀ j, d.hit i j = true

theorem no_U {d : Layout} (h : d.SSs) (i : Slot) : ¬ d.U i :=
  fun hu => h.2 i ((hu c).trans (hu a).symm)

end Layout

def grand {n : ℕ} (t : Tree (n+2)) (i j : Slot) := kid (kid t i) j

def layout {n : ℕ} (t : Tree (n+3)) : Layout where
  hit := fun i j => decide (bit (grand t i j) = bit t)
  split := fun i j => decide (Split (grand t i j))
  winners := by
    intro i
    simp [grand, (majority (kid t i)).1, (majority (kid t i)).2]
  left := by simp [grand, (majority (kid t a)).1, (majority t).1]
  middle := by simp [grand, (majority (kid t b)).1, (majority t).2]

section TreeRow
variable {n : ℕ} (t : Tree (n+3))

theorem layout_root : (layout t).rootSplit ↔ Split t := by
  simp [Layout.rootSplit, layout, grand, (majority (kid t c)).1, split_iff t]

private theorem bool_test (x y z : Bool) :
    decide (x = z) ≠ decide (y = z) ↔ x ≠ y := by
  cases x <;> cases y <;> cases z <;> decide

theorem layout_child (i : Slot) : (layout t).childSplit i ↔ Split (kid t i) := by
  unfold Layout.childSplit
  change decide (bit (grand t i c) = bit t) ≠ decide (bit (grand t i a) = bit t) ↔ _
  rw [bool_test, grand, grand, (majority (kid t i)).1, split_iff (kid t i)]

theorem layout_SSS : (layout t).SSS ↔ ¬ Split t ∧ Below t := by
  simp only [Layout.SSS, Layout.childrenSplit, layout_root, layout_child, Below]

theorem layout_SSs : (layout t).SSs ↔ Split t ∧ Below t := by
  simp only [Layout.SSs, Layout.childrenSplit, layout_root, layout_child, Below]

theorem layout_discount (i : Slot) :
    (layout t).discount i ↔ ¬ Split (kid t i) ∧ Below (kid t i) := by
  unfold Layout.discount
  rw [layout_child]
  simp [layout, Below, grand]

theorem layout_three (i j : Slot) :
    (layout t).three i j ↔ bit (grand t i j) = bit t ∧ ¬ Split (grand t i j) := by
  simp [Layout.three, layout]

/-- Reprice every k = 3 as 3b throughout SSs, including in the final bracket. -/
def flags : Flags := fun i j => decide (¬ (layout t).SSs ∧ Below (grand t i j))

theorem flags_iff (i j : Slot) :
    flags t i j = true ↔ ¬ (layout t).SSs ∧ Below (grand t i j) := by
  simp [flags]

end TreeRow


/-! ## The 33rd term

The value/charge product below is for disjoint variables. The two
equal factors in each bracket still give six assignments, with repeats.
-/

inductive Call
  | direct (i : Slot)       -- successful P or Q
  | main (i j : Slot)       -- successful MM or WW
  | tt (i j : Slot)         -- successful TT
  | literal (i j k : Slot)  -- one specified label of an ordinary mask
  | thirty (i j : Slot)     -- all three specified labels, using B
  deriving DecidableEq, Fintype

abbrev Prices := Call → ℝ

structure VC where
  value : ℝ
  cost : ℝ

namespace VC

def prod (x y : VC) : VC :=
  ⟨x.value * y.value, x.cost * y.value + x.value * y.cost⟩

def scale (r : ℝ) (x : VC) : VC := ⟨r * x.value, r * x.cost⟩

def add (x y : VC) : VC := ⟨x.value + y.value, x.cost + y.cost⟩

def zero : VC := ⟨0, 0⟩
def unit (p : ℝ) : VC := ⟨1, p⟩

def triple (x y z : VC) := prod (prod x y) z

def bracket (f g h : Slot → VC) : VC :=
  scale (1/6) (add (add (triple (f a) (g b) (h c)) (triple (f a) (g c) (h b)))
    (add (add (triple (f b) (g a) (h c)) (triple (f b) (g c) (h a)))
         (add (triple (f c) (g a) (h b)) (triple (f c) (g b) (h a)))))

@[simp] theorem prod_zero (x : VC) : prod x zero = zero := by
  simp [prod, zero]

@[simp] theorem zero_prod (x : VC) : prod zero x = zero := by
  simp [prod, zero]

/-- Only assignments with the odd factor in slot c can survive. -/
theorem two_of_six (f g : Slot → VC)
    (ha : prod (f a) (g b) = zero) (hb : prod (f b) (g a) = zero) :
    bracket f g g = scale (1/3) (triple (f c) (g a) (g b)) := by
  have swap (x y z : VC) : triple x y z = triple x z y := by
    unfold triple prod
    congr 1 <;> ring
  unfold bracket
  rw [swap (f a) (g c) (g b), swap (f b) (g c) (g a), swap (f c) (g b) (g a)]
  simp only [triple, ha, hb, zero_prod]
  unfold add scale zero
  congr 1 <;> ring

end VC

open VC

def inner (d : Layout) (p : Prices) (i : Slot) : VC :=
  bracket (fun j => if d.hit i j then unit (p (.main i j)) else zero)
    (fun j => if d.hit i j then zero else unit (p (.main i j)))
    (fun j => if d.hit i j then zero else unit (p (.main i j)))

def directP (d : Layout) (p : Prices) (i : Slot) : VC :=
  if d.hit i a then unit (p (.direct i)) else zero

def last (d : Layout) (p : Prices) : VC :=
  scale (12/123) (bracket (inner d p) (directP d p) (directP d p))

def five (p : Prices) : ℝ :=
  p (.direct a) + p (.direct b) +
  p (.main c a) + p (.main c b) + p (.main c c)

theorem inner_eval (d : Layout) (p : Prices) (i : Slot) :
    inner d p i = if d.hit i a ≠ true ∧ d.childSplit i then
      scale (1/3) (unit (p (.main i c) + p (.main i a) + p (.main i b)))
    else zero := by
  unfold inner
  rw [two_of_six]
  · unfold Layout.childSplit
    rw [← d.winners i]
    cases d.hit i a <;> cases d.hit i c <;> simp [triple, prod, unit, scale, zero]
  · rw [← d.winners i]
    cases d.hit i a <;> simp
  · rw [← d.winners i]
    cases d.hit i a <;> simp

/-- Both the mass and the charge are computed from the nested brackets. -/
theorem last_eval (d : Layout) (p : Prices) :
    last d p = if d.active then ⟨4/369, (4/369) * five p⟩ else zero := by
  unfold last
  rw [two_of_six]
  · rw [inner_eval]
    unfold Layout.active Layout.rootSplit
    split
    · simp only [directP, d.left, d.middle, if_true, scale, triple, prod, unit, five]
      congr 1 <;> ring
    · simp [triple, scale, zero, prod]
  · simp [inner_eval, d.left]
  · simp [inner_eval, d.middle]

theorem last_SSs {d : Layout} (h : d.SSs) (p : Prices) :
    (last d p).value = 4/369 ∧ (last d p).cost = 4/369 * five p := by
  rw [last_eval, if_pos (show d.active from ⟨h.1, h.2 c⟩)]
  exact ⟨rfl, rfl⟩


/-! ## The first 32 terms and the two endpoint tests

Expand successful placements and count each call with multiplicity.
The denominator includes the outer bracket and three inner brackets.
Direct operations receive six copies in place of their inner bracket.
The count is independent of both the price and the 3a/3b flag.
-/

structure Body where
  count : Fin 32 → Layout → Call → ℕ
  needsU : ∀ k d i j, count k d (.thirty i j) ≠ 0 → d.U i

def coeff (T : Body) (d : Layout) (op : Call) : ℝ :=
  (∑ k : Fin 32, (T.count k d op : ℝ)) / (123 * 6^4)

theorem coeff_nonneg (T : Body) (d : Layout) (op : Call) : 0 ≤ coeff T d op :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by norm_num)

theorem coeff_thirty_zero (T : Body) {d : Layout} (h : d.SSs) (i j : Slot) :
    coeff T d (.thirty i j) = 0 := by
  have hz (k : Fin 32) : T.count k d (.thirty i j) = 0 :=
    by_contra fun hn => Layout.no_U h i (T.needsU k d i j hn)
  simp [coeff, hz]

def bodyCost (T : Body) (d : Layout) (p : Prices) : ℝ :=
  ∑ op : Call, coeff T d op * p op

def total (T : Body) (d : Layout) (p : Prices) := bodyCost T d p + (last d p).cost

/-- u is one unit, r the grandchild ceiling and v the child ceiling.
In particular the discount on a direct call applies to both 222 and 111. -/
def price (d : Layout) (f : Flags) (u r v : ℝ) : Prices
  | .direct i => if d.discount i then v - 2/3 * u else v
  | .main i j => if d.three i j ∧ f i j = true then r - u/4 else r
  | .tt i j => (if d.split i j then 8/3 else 2) * u
  | .literal _ _ _ => u
  | .thirty i j => (if d.three i j ∧ f i j ≠ true then 14/5 else 61/20) * u

/-- The nine binary flags only distinguish the two forms of k = 3.
The extension of the 30 price outside k = 3 never affects a successful 30. -/
theorem five_states (d : Layout) {f g : Flags}
    (same : ∀ i j, d.three i j → f i j = g i j) (u r v : ℝ) :
    price d f u r v = price d g u r v := by
  funext op
  cases op with
  | main i j | thirty i j =>
    by_cases h : d.three i j
    · simp only [price, same i j h]
    · simp [price, h]
  | _ => rfl

def endpoint (d : Layout) (f : Flags) (r : ℝ) := price d f 1 r (s r)

def budget (d : Layout) (f : Flags) (n : ℕ) :=
  price d f (A n) (A (n+1)) (A (n+2))

/-- Exact local call prices for an input. The scope is successful placements. -/
def actual (M : Charge) {n : ℕ} (t : Tree (n+3)) : Prices
  | .direct i => M (kid t i)
  | .main i j => M (grand t i j)
  | .tt i j => pair M (grand t i j)
  | .literal i j k => M (kid (grand t i j) k)
  | .thirty i j => triplePair M (grand t i j)

/-- The sole recursive interface to the representation. No induction bound
occurs here. The 32 multiplicity arrays and the actual final bracket must
account for the charge of every hit. -/
def Realizes (M : Charge) (T : Body) :=
  ∀ (n : ℕ) (t : Tree (n+3)), M t = total T (layout t) (actual M t)

def target (d : Layout) (r : ℝ) := if d.SSS then w r - 2*r/3 else w r

/-- Only the two endpoints will be required. The flags may be arbitrary,
including the all-3b choice on SSs. -/
def Test (T : Body) (r : ℝ) :=
  ∀ d f, total T d (endpoint d f r) ≤ target d r ∧
    (¬ d.SSS → ¬ d.SSs → total T d (endpoint d f r) < w r)

theorem budget_mix (d : Layout) (f : Flags) (n : ℕ) (op : Call) :
    budget d f n op = mix n (endpoint d f lo op) (endpoint d f hi op) := by
  unfold budget endpoint
  rw [← mix_s n]
  cases op <;> simp only [price, mix, L, R, lo, hi] <;> (try split_ifs) <;> ring

theorem body_mix (T : Body) (d : Layout) (f : Flags) (n : ℕ) :
    bodyCost T d (budget d f n) =
      mix n (bodyCost T d (endpoint d f lo)) (bodyCost T d (endpoint d f hi)) := by
  unfold bodyCost mix
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro op _
  rw [budget_mix, mix]
  ring

theorem total_mix (T : Body) (d : Layout) (f : Flags) (n : ℕ) :
    total T d (budget d f n) =
      mix n (total T d (endpoint d f lo)) (total T d (endpoint d f hi)) := by
  unfold total
  rw [body_mix, last_eval, last_eval, last_eval]
  split
  · simp only [five, budget_mix, mix]
    ring
  · simp only [zero, mix]
    ring

theorem target_mix (d : Layout) (n : ℕ) :
    mix n (target d lo) (target d hi) =
      if d.SSS then A (n+3) - 2/3 * A (n+1) else A (n+3) := by
  unfold target
  split
  · rw [← mix_w n]
    unfold mix L R lo hi
    ring
  · exact mix_w n


/-- From the two endpoint tests to the priced table at arbitrary height.
In SSS, zero slack against the improved target still implies strictness. -/
theorem row_bounds {T : Body} (tl : Test T lo) (th : Test T hi)
    (d : Layout) (f : Flags) (n : ℕ) :
    let z := total T d (budget d f n)
    z ≤ A (n+3) ∧ (d.SSS → z ≤ A (n+3) - 2/3 * A (n+1)) ∧
    (¬ d.SSs → z < A (n+3)) := by
  dsimp only
  obtain ⟨hle, hlt⟩ := tl d f
  obtain ⟨hhe, hht⟩ := th d f
  have h := mix_le n hle hhe
  rw [← total_mix, target_mix] at h
  by_cases hs : d.SSS
  · rw [if_pos hs] at h
    have ht : total T d (budget d f n) < A (n+3) := by
      linarith [(ratios (n+1)).1]
    exact ⟨ht.le, fun _ => h, fun _ => ht⟩
  · rw [if_neg hs] at h
    refine ⟨h, fun h' => False.elim (hs h'), ?_⟩
    intro hn
    rw [total_mix, ← mix_w n]
    exact mix_lt n (hlt hs hn) (hht hs hn)

/-! ## From actual charges to the row prices -/

def Prior (M : Charge) (h : ℕ) :=
  ∀ k, k < h → ∀ t : Tree k, Bounds M t

/-- Repricing can underestimate a 30 call on SSs, so the pointwise
comparison deliberately excludes that case. Its coefficient is zero. -/
def Covered (d : Layout) : Call → Prop
  | .thirty _ _ => ¬ d.SSs
  | _ => True

section Step
variable {n : ℕ} (base : Bases M) (ih : Prior M (n+3)) (t : Tree (n+3))

theorem call_le (op : Call) (hc : Covered (layout t) op) :
    actual M t op ≤ budget (layout t) (flags t) n op := by
  unfold budget
  cases op with
  | direct i =>
    have h := ih (n+2) (by omega) (kid t i)
    simp only [actual, price]
    split
    · rename_i hd
      obtain ⟨hs, hb⟩ := (layout_discount t i).mp hd
      exact h.save hs hb
    · exact h.ceiling
  | main i j =>
    have h := ih (n+1) (by omega) (grand t i j)
    simp only [actual, price]
    split
    · rename_i hd
      exact main_discount base _ h ((layout_three t i j).mp hd.1).2
        ((flags_iff t i j).mp hd.2).2
    · exact h.ceiling
  | tt i j =>
    have h := pair_le M (grand t i j)
      (fun k => (ih n (by omega) (kid (grand t i j) k)).ceiling)
    simpa [actual, price, layout] using h
  | literal i j k =>
    exact (ih n (by omega) (kid (grand t i j) k)).ceiling
  | thirty i j =>
    change ¬ (layout t).SSs at hc
    have h := triplePair_le (M := M) (grand t i j)
      (fun k hk => ih k (by omega))
    simp only [actual, price]
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (ratios n).1.le
    by_cases hb : Below (grand t i j)
    · simp [hb, (flags_iff t i j).mpr ⟨hc, hb⟩]
    · rw [if_neg hb]
      split <;> norm_num

theorem body_le (T : Body) :
    bodyCost T (layout t) (actual M t) ≤
      bodyCost T (layout t) (budget (layout t) (flags t) n) := by
  apply Finset.sum_le_sum
  intro op _
  by_cases hc : Covered (layout t) op
  · exact mul_le_mul_of_nonneg_left (call_le base ih t op hc) (coeff_nonneg _ _ _)
  · cases op with
    | thirty i j =>
      have hs : (layout t).SSs := by_contra hc
      rw [coeff_thirty_zero T hs i j, zero_mul, zero_mul]
    | _ => exact False.elim (hc trivial)

theorem five_le :
    five (actual M t) ≤ five (budget (layout t) (flags t) n) := by
  have h := call_le base ih t
  unfold five
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (h (.direct a) trivial) (h (.direct b) trivial)) (h (.main c a) trivial))
    (h (.main c b) trivial)) (h (.main c c) trivial)

theorem last_le :
    (last (layout t) (actual M t)).cost ≤
      (last (layout t) (budget (layout t) (flags t) n)).cost := by
  rw [last_eval, last_eval]
  split
  · exact mul_le_mul_of_nonneg_left (five_le base ih t) (by norm_num)
  · exact le_rfl
end Step

/-- A stress test for the guard in `call_le`. There are genuine SSs rows
where the reassigned 30 price would be too low for a live 30 call.
At height three its three bits cost 3, strictly more than 14/5. -/
theorem repricing_obstruction (M : Charge) :
    ∃ t : Tree 3, (layout t).SSs ∧ (layout t).three a a ∧ Below (grand t a a) ∧
      budget (layout t) (flags t) 0 (.thirty a a) < actual M t (.thirty a a) := by
  let flat (v : Bool) : Tree 1 := .node (fun _ => .leaf v)
  let mixed (v : Bool) : Tree 2 :=
    .node (fun | a => flat v | b => flat v | c => flat (!v))
  let t : Tree 3 := .node (fun | a => mixed true | b => mixed true | c => mixed false)
  have h : (layout t).SSs := by
    apply (layout_SSs t).mpr
    constructor
    · rw [split_iff]
      exact Bool.false_ne_true
    · intro i
      rw [split_iff]
      cases i
      · exact Bool.false_ne_true
      · exact Bool.false_ne_true
      · exact Ne.symm Bool.false_ne_true
  have hg : (layout t).three a a := by
    rw [layout_three, split_iff]
    exact ⟨rfl, fun hn => hn rfl⟩
  refine ⟨t, h, hg, fun _ => trivial, ?_⟩
  have hf : flags t a a ≠ true := fun he => ((flags_iff t a a).mp he).1 h
  simp only [budget, price, if_pos (And.intro hg hf)]
  change (14:ℝ)/5 * A 0 < 1 + 1 + 1
  norm_num [A]


/-! ## Strictness in the exceptional row -/

/-- Every direct or complete-grandchild call has its ordinary ceiling
after repricing. This assertion uses neither endpoint comparison. -/
theorem five_budget {n : ℕ} {t : Tree (n+3)} (h : (layout t).SSs) :
    five (budget (layout t) (flags t) n) = 2 * A (n+2) + 3 * A (n+1) := by
  have hd (i : Slot) : ¬ (layout t).discount i := fun he => he.1 (h.2 i)
  have hf (i j : Slot) : flags t i j ≠ true :=
    fun he => ((flags_iff t i j).mp he).1 h
  simp [five, budget, price, hd, hf]
  ring

/-- The five complete calls cover all leaves, and the two gates above
those calls (the root and the dissenting child) are split on this row. -/
theorem hard_five {n : ℕ} {t : Tree (n+3)} (h : (layout t).SSs) :
    Hard t ↔ Hard (kid t a) ∧ Hard (kid t b) ∧
      Hard (grand t c a) ∧ Hard (grand t c b) ∧ Hard (grand t c c) := by
  obtain ⟨hr, hb⟩ := (layout_SSs t).mp h
  constructor
  · intro ht
    have hk := ((hard_iff t).mp ht).2
    have hg := ((hard_iff (kid t c)).mp (hk c)).2
    exact ⟨hk a, hk b, hg a, hg b, hg c⟩
  · rintro ⟨ha, hb', hx, hy, hz⟩
    refine (hard_iff t).mpr ⟨hr, ?_⟩
    intro i
    cases i
    · exact ha
    · exact hb'
    · refine (hard_iff (kid t c)).mpr ⟨hb c, ?_⟩
      intro j
      cases j
      · exact hx
      · exact hy
      · exact hz

theorem five_strict {n : ℕ} (ih : Prior M (n+3)) {t : Tree (n+3)}
    (h : (layout t).SSs) (hn : ¬ Hard t) :
    five (actual M t) < five (budget (layout t) (flags t) n) := by
  rw [five_budget h]
  simp only [five, actual]
  have ha := ih (n+2) (by omega) (kid t a)
  have hb := ih (n+2) (by omega) (kid t b)
  have hx := ih (n+1) (by omega) (grand t c a)
  have hy := ih (n+1) (by omega) (grand t c b)
  have hz := ih (n+1) (by omega) (grand t c c)
  by_contra he
  apply hn
  apply (hard_five h).mpr
  have ca := ha.ceiling
  have cb := hb.ceiling
  have cx := hx.ceiling
  have cy := hy.ceiling
  have cz := hz.ceiling
  exact ⟨by_contra fun e => by linarith [ha.strict e],
         by_contra fun e => by linarith [hb.strict e],
         by_contra fun e => by linarith [hx.strict e],
         by_contra fun e => by linarith [hy.strict e],
         by_contra fun e => by linarith [hz.strict e]⟩

theorem last_strict {n : ℕ} (ih : Prior M (n+3)) {t : Tree (n+3)}
    (h : (layout t).SSs) (hn : ¬ Hard t) :
    (last (layout t) (actual M t)).cost <
      (last (layout t) (budget (layout t) (flags t) n)).cost := by
  rw [(last_SSs h _).2, (last_SSs h _).2]
  exact mul_lt_mul_of_pos_left (five_strict ih h hn) (by norm_num)


/-! ## Strong induction -/

theorem lift_step {T : Body} (base : Bases M) (step : Realizes M T)
    (tl : Test T lo) (th : Test T hi) {n : ℕ}
    (ih : Prior M (n+3)) (t : Tree (n+3)) : Bounds M t := by
  obtain ⟨h, he, hs⟩ := row_bounds tl th (layout t) (flags t) n
  have hb := body_le base ih t T
  have eq : M t = total T (layout t) (actual M t) := step n t
  have hm : M t ≤ total T (layout t) (budget (layout t) (flags t) n) := by
    rw [eq]
    exact add_le_add hb (last_le base ih t)
  refine ⟨hm.trans h, ?_, ?_⟩
  · intro hn
    by_cases hr : (layout t).SSs
    · rw [eq]
      exact lt_of_lt_of_le (add_lt_add_of_le_of_lt hb (last_strict ih hr hn)) h
    · exact lt_of_le_of_lt hm (hs hr)
  · intro hu
    exact hm.trans (he ((layout_SSS t).mpr hu))

/-- Uniform ceiling, strict slack off hard trees, and the auxiliary bound
at every height. The same table and representation are used throughout. -/
theorem all_heights {T : Body} (base : Bases M) (step : Realizes M T)
    (tl : Test T lo) (th : Test T hi) (n : ℕ) (t : Tree n) : Bounds M t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact base.zero t
    | 1 => exact base.one t
    | 2 => exact base.two t
    | n+3 => exact lift_step base step tl th ih t


/-! ## Strict support for one side

A law is on actual input trees, with no restriction to a fixed output
side. The charge for a fixed target vanishes on a mismatch.
-/

def treeFintype : (n : ℕ) → Fintype (Tree n)
  | 0 => Fintype.ofEquiv Bool
      ⟨Tree.leaf, fun t => match t with | .leaf v => v,
       fun _ => rfl, fun t => by cases t; rfl⟩
  | n+1 =>
    letI := treeFintype n
    Fintype.ofEquiv (Slot → Tree n)
      ⟨Tree.node, raw, fun _ => rfl, fun t => by cases t; rfl⟩

attribute [local instance] treeFintype

structure Law (n : ℕ) where
  mass : Tree n → ℝ
  nonneg : ∀ t, 0 ≤ mass t
  normalized : ∑ t, mass t = 1

def Law.mean {n : ℕ} (μ : Law n) (q : Tree n → ℝ) :=
  ∑ t, μ.mass t * q t

/-- Equality in a uniform mean bound forces equality at each support point. -/
theorem support_eq {n : ℕ} (μ : Law n) (q : Tree n → ℝ) (z : ℝ)
    (bound : ∀ t, q t ≤ z) (full : z ≤ μ.mean q)
    (t : Tree n) (pos : 0 < μ.mass t) : q t = z := by
  refine (bound t).eq_of_not_lt ?_
  intro ht
  have h : μ.mean q < ∑ u, μ.mass u * z :=
    Finset.sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left (bound u) (μ.nonneg u))
      ⟨t, Finset.mem_univ t, mul_lt_mul_of_pos_left ht pos⟩
  rw [← Finset.sum_mul, μ.normalized, one_mul] at h
  exact (not_lt_of_ge full) h

def side (M : Charge) (b : Bool) {n : ℕ} (t : Tree n) : ℝ :=
  if bit t = b then M t else 0

theorem strict_support {T : Body} (base : Bases M) (step : Realizes M T)
    (tl : Test T lo) (th : Test T hi) {n : ℕ} (b : Bool) (μ : Law n)
    (full : A n ≤ μ.mean (side M b)) (t : Tree n) (pos : 0 < μ.mass t) :
    bit t = b ∧ Hard t := by
  have H := all_heights base step tl th n
  have hp := (ratios n).1
  have bound (u : Tree n) : side M b u ≤ A n := by
    unfold side
    split
    · exact (H u).ceiling
    · exact hp.le
  have he := support_eq μ _ _ bound full t pos
  unfold side at he
  split at he
  · rename_i hb
    exact ⟨hb, by_contra fun hn => (H t).strict hn |>.ne he⟩
  · exact False.elim (hp.ne he)

/-- The caller chooses the family of feasible one-sided charge functions. -/
def gameValue {n : ℕ} (C : Set (Tree n → ℝ)) (μ : Law n) := sInf (μ.mean '' C)

/-- A lower-bound witness for the game (Section 6) is a separate input.
The maximizing law itself need not be the witness. -/
theorem maximin_support {T : Body} (base : Bases M) (step : Realizes M T)
    (tl : Test T lo) (th : Test T hi) {n : ℕ} (b : Bool)
    (C : Set (Tree n → ℝ)) (feasible : side M b ∈ C)
    (nonneg : ∀ q ∈ C, ∀ t, 0 ≤ q t)
    (ν : Law n) (lower : ∀ q ∈ C, A n ≤ ν.mean q)
    (μ : Law n) (optimal : ∀ ρ : Law n, gameValue C ρ ≤ gameValue C μ)
    (t : Tree n) (pos : 0 < μ.mass t) : bit t = b ∧ Hard t := by
  have h₁ : A n ≤ gameValue C ν := by
    unfold gameValue
    refine le_csInf ⟨_, side M b, feasible, rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact lower q hq
  have h₂ : gameValue C μ ≤ μ.mean (side M b) := by
    unfold gameValue
    refine csInf_le ?_ ⟨_, feasible, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact Finset.sum_nonneg fun u _ => mul_nonneg (μ.nonneg u) (nonneg q hq u)
  exact strict_support base step tl th b μ (h₁.trans ((optimal ν).trans h₂)) t pos

#print axioms last_eval
#print axioms repricing_obstruction
#print axioms row_bounds
#print axioms last_strict
#print axioms all_heights
#print axioms strict_support
#print axioms maximin_support

end
end LimitLift
