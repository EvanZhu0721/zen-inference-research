import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

/-!
# Reverse refinement of a weighted product of finite laws

At a fixed word and pilot tape we sample a fresh block only in the selected row.
The first block is already tilted. Swapping the two *base* draws gives an
identity for every test of the retained state, without normalizing the tilt.
-/

noncomputable section
namespace IRPair

abbrev Reply := {x : ℝ // -1 ≤ x ∧ x ≤ 1}

def mix (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) (x y : Reply) : Reply :=
  ⟨(1-t) * x.val + t * y.val, by
    have h := sub_nonneg.mpr ht.2
    constructor
    · linarith only [mul_le_mul_of_nonneg_left x.property.1 h,
        mul_le_mul_of_nonneg_left y.property.1 ht.1]
    · linarith only [mul_le_mul_of_nonneg_left x.property.2 h,
        mul_le_mul_of_nonneg_left y.property.2 ht.1]⟩

def mid := mix (1 / 2) (by constructor <;> norm_num)

theorem mid_val (x y : Reply) : (mid x y).val = (x.val + y.val) / 2 := by
  unfold mid mix
  dsimp
  ring

theorem mid_comm (x y : Reply) : mid x y = mid y x :=
  Subtype.ext (by rw [mid_val, mid_val, add_comm])

/-- Distinct atoms may have identical observed values and zero masses are allowed. -/
structure Law (α : Type) where
  Atom : Type
  [finite : Fintype Atom]
  p : Atom → ℝ
  draw : Atom → α
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

attribute [instance] Law.finite

namespace Law
variable {α β : Type} (P : Law α) (Q : Law β)

def E (f : α → ℝ) : ℝ := ∑ a, P.p a * f (P.draw a)

theorem const (c : ℝ) : P.E (fun _ => c) = c := by
  rw [E, ← sum_mul, P.total, one_mul]

theorem add (f g : α → ℝ) : P.E (fun x => f x + g x) = P.E f + P.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem sub (f g : α → ℝ) : P.E (fun x => f x - g x) = P.E f - P.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem scale (c : ℝ) (f : α → ℝ) : P.E (fun x => c * f x) = c * P.E f := by
  simp only [E, mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem avg (f g : α → ℝ) :
    P.E (fun x => (f x + g x) / 2) = (P.E f + P.E g) / 2 := by
  simp only [E, ← mul_div_assoc, mul_add, sum_add_distrib, ← sum_div]

theorem pos (f : α → ℝ) (h : ∀ x, 0 ≤ f x) : 0 ≤ P.E f :=
  sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (h _)

theorem swap (f : α → β → ℝ) :
    P.E (fun x => Q.E (f x)) = Q.E (fun y => P.E (fun x => f x y)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Both blocks have the same size. Their atoms are sampled independently. -/
def double (B : Law Reply) : Law Reply where
  Atom := B.Atom × B.Atom
  p := fun a => B.p a.1 * B.p a.2
  draw := fun a => mid (B.draw a.1) (B.draw a.2)
  nonneg := fun _ => mul_nonneg (B.nonneg _) (B.nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, B.total, mul_one]

theorem double_E (B : Law Reply) (f : Reply → ℝ) :
    B.double.E f = B.E (fun x => B.E (fun y => f (mid x y))) := by
  simp only [E, double, Fintype.sum_prod_type, mul_sum, mul_assoc]

def mean (B : Law Reply) : ℝ := B.E Subtype.val

theorem double_mean (B : Law Reply) : B.double.mean = B.mean := by
  unfold mean
  rw [double_E]
  simp only [mid_val, avg, const]
  ring

end Law

/- Equation (11). Lean's division by zero returns zero. The zero case is
   proved separately so that no probabilistic step uses this convention. -/

def keep (a b c : ℝ) : ℝ := c / ((a + b) / 2)

theorem zero_input {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : c ≤ (a + b) / 2) (hz : (a + b) / 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · linarith
  constructor <;> linarith

theorem keep_valid {a b c : ℝ} (hc : 0 ≤ c)
    (h : c ≤ (a + b) / 2) : 0 ≤ keep a b c ∧ keep a b c ≤ 1 := by
  unfold keep
  rcases (hc.trans h).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg hc hp.le, (div_le_one hp).mpr h⟩

theorem pair_payment {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : c ≤ (a + b) / 2) :
    (a * keep a b c + b * keep b a c) / 2 = c := by
  have hk : keep b a c = keep a b c := by unfold keep; rw [add_comm b]
  rw [hk, ← add_mul, mul_div_right_comm]
  by_cases hz : (a + b) / 2 = 0
  · rw [hz, zero_mul]
    exact (zero_input ha hb hc h hz).2.2.symm
  · exact mul_div_cancel₀ c hz

theorem pair_deficit {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : c ≤ (a + b) / 2) :
    (a * (1 - keep a b c) + b * (1 - keep b a c)) / 2 = (a+b)/2 - c := by
  linarith only [pair_payment ha hb hc h]

def MidBound (g : Reply → ℝ) : Prop :=
  ∀ x y, g (mid x y) ≤ (g x + g y) / 2

/-- The test can distinguish every midpoint. It cannot see the old order. -/
theorem pair_exact (B : Law Reply) (g f : Reply → ℝ)
    (hn : ∀ x, 0 ≤ g x) (hm : MidBound g) :
    B.E (fun x => g x * B.E (fun y =>
      keep (g x) (g y) (g (mid x y)) * f (mid x y))) =
    B.double.E (fun z => g z * f z) := by
  let K := fun x y => g x * (keep (g x) (g y) (g (mid x y)) * f (mid x y))
  have symmK (x y : Reply) :
      (K x y + K y x) / 2 = g (mid x y) * f (mid x y) := by
    dsimp only [K]
    rw [mid_comm y, ← mul_assoc, ← mul_assoc (g y), ← add_mul, mul_div_right_comm,
      pair_payment (hn _) (hn _) (hn _) (hm _ _)]
  rw [Law.double_E]
  simp only [← Law.scale]
  change B.E (fun x => B.E (K x)) = _
  simp only [← symmK, Law.avg]
  rw [← Law.swap B B K]
  ring

/- Independent rows. Splitting the actual product sum will let the test see
   all untouched rows, even at intermediate scales. -/
section Rows
variable {ι : Type} [DecidableEq ι]

abbrev Rows (ι : Type) := ι → Law Reply
abbrev State (ι : Type) := ι → Reply
abbrev Rest (i : ι) := {j : ι // j ≠ i}

def fill (i : ι) (z : State (Rest i)) (x : Reply) : State ι :=
  fun j => if h : j = i then x else z ⟨j, h⟩

@[simp] theorem fill_at (i : ι) (z : State (Rest i)) (x : Reply) : fill i z x i = x := by
  simp [fill]

@[simp] theorem update_fill (i : ι) (z : State (Rest i)) (x y : Reply) :
    Function.update (fill i z x) i y = fill i z y := by
  funext j
  by_cases h : j = i <;> simp [Function.update_apply, fill, h]

theorem fill_self (i : ι) (w : State ι) : fill i (fun j => w j.val) (w i) = w := by
  funext j
  by_cases h : j = i <;> simp [fill, h]

def others (R : Rows ι) (i : ι) : Rows (Rest i) := fun j => R j.val

def advance (R : Rows ι) (i : ι) : Rows ι := Function.update R i (R i).double

theorem advance_others (R : Rows ι) (i : ι) : others (advance R i) i = others R i := by
  funext j
  exact Function.update_noteq j.property _ _

variable [Fintype ι]

def independent (R : Rows ι) : Law (State ι) where
  Atom := (i : ι) → (R i).Atom
  p := fun a => ∏ i, (R i).p (a i)
  draw := fun a i => (R i).draw (a i)
  nonneg := fun _ => prod_nonneg fun i _ => (R i).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun i => (R i).p)]
    simp only [Law.total, prod_const_one]

theorem prod_split (i : ι) (f : ι → ℝ) :
    ∏ j, f j = f i * ∏ j : Rest i, f j.val := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  exact prod_subtype _ (fun j => by simp) f

theorem independent_split (R : Rows ι) (i : ι) (f : State ι → ℝ) :
    (independent R).E f =
    (independent (others R i)).E (fun z => (R i).E (fun x => f (fill i z x))) := by
  let e := (Equiv.piSplitAt i (fun j => (R j).Atom)).symm
  let term := fun a : (j : ι) → (R j).Atom =>
    (∏ j, (R j).p (a j)) * f (fun j => (R j).draw (a j))
  change (∑ a, term a) = _
  rw [← Equiv.sum_comp e term, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro z _
  dsimp only [Law.E, independent, others]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  dsimp only [term]
  rw [prod_split i]
  have hd : (fun j => (R j).draw (e (x,z) j)) =
      fill i (fun j => (R j.val).draw (z j)) ((R i).draw x) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [e, Equiv.piSplitAt_symm_apply]
    · simp [e, Equiv.piSplitAt_symm_apply, fill, h]
  rw [hd]
  have ho (j : Rest i) : e (x,z) j.val = z j := by
    simp [e, Equiv.piSplitAt_symm_apply, j.property]
  have hi : e (x,z) i = x := by simp [e, Equiv.piSplitAt_symm_apply]
  simp only [hi, ho]
  ring

theorem independent_prod (R : Rows ι) (f : ι → Reply → ℝ) :
    (independent R).E (fun w => ∏ i, f i (w i)) = ∏ i, (R i).E (f i) := by
  simp only [Law.E, independent]
  rw [Fintype.prod_sum (fun i a => (R i).p a * f i ((R i).draw a))]
  simp only [prod_mul_distrib]

end Rows

/- A deterministic schedule may visit a row repeatedly. The recursion updates
   the reference laws too, so the next block always has the current size. -/
section Schedule
variable {ι : Type} [DecidableEq ι]

def Admissible (g : State ι → ℝ) : Prop :=
  (∀ w, 0 ≤ g w) ∧ ∀ (i : ι) (z : State (Rest i)), MidBound (fun x => g (fill i z x))

def next (w : State ι) (i : ι) (y : Reply) := Function.update w i (mid (w i) y)

def chance (g : State ι → ℝ) (w : State ι) (i : ι) (y : Reply) : ℝ :=
  keep (g w) (g (Function.update w i y)) (g (next w i y))

theorem next_bound {g : State ι → ℝ} (hg : Admissible g) (w : State ι) (i : ι) (y : Reply) :
    g (next w i y) ≤ (g w + g (Function.update w i y)) / 2 := by
  unfold next
  rw [← fill_self i w]
  simp only [fill_at, update_fill]
  exact hg.2 i (fun j => w j.val) (w i) y

theorem chance_valid {g : State ι → ℝ} (hg : Admissible g)
    (w : State ι) (i : ι) (y : Reply) : 0 ≤ chance g w i y ∧ chance g w i y ≤ 1 :=
  keep_valid (hg.1 _) (next_bound hg w i y)

theorem zero_pair {g : State ι → ℝ} (hg : Admissible g)
    (w : State ι) (i : ι) (y : Reply) (hz : (g w + g (Function.update w i y)) / 2 = 0) :
    g w = 0 ∧ g (Function.update w i y) = 0 ∧ g (next w i y) = 0 :=
  zero_input (hg.1 _) (hg.1 _) (hg.1 _) (next_bound hg w i y) hz

/-- Fresh independent draw, accepted contribution only. -/
def pass (R : Rows ι) (i : ι) (g f : State ι → ℝ) (w : State ι) : ℝ :=
  (R i).E fun y => chance g w i y * f (next w i y)

def finish : Rows ι → List ι → Rows ι
  | R, [] => R
  | R, i :: is => finish (advance R i) is

/-- Each visit doubles exactly that row. The reference law at the end
    depends on visit counts, even when the order changes the work. -/
theorem finish_count (R : Rows ι) (l : List ι) (j : ι) :
    finish R l j = (Law.double^[l.count j]) (R j) := by
  induction l generalizing R with
  | nil => simp [finish]
  | cons i is ih =>
    rw [finish, ih]
    by_cases h : i = j
    · subst i
      simp [advance, List.count_cons, Function.iterate_succ_apply]
    · simp [advance, List.count_cons, h, Ne.symm h]

def survive (g f : State ι → ℝ) : Rows ι → List ι → State ι → ℝ
  | _, [] => f
  | R, i :: is => pass R i g (survive g f (advance R i) is)

def reject (g : State ι → ℝ) : Rows ι → List ι → State ι → ℝ
  | _, [] => fun _ => 0
  | R, i :: is => fun w =>
    (R i).E (fun y => 1 - chance g w i y) + pass R i g (reject g (advance R i) is) w

theorem reject_nonneg {g : State ι → ℝ} (hg : Admissible g)
    (R : Rows ι) (l : List ι) (w : State ι) : 0 ≤ reject g R l w := by
  induction l generalizing R w with
  | nil => exact le_rfl
  | cons i is ih =>
    exact add_nonneg ((R i).pos _ fun y => sub_nonneg.mpr (chance_valid hg w i y).2)
      ((R i).pos _ fun y => mul_nonneg (chance_valid hg w i y).1 (ih _ _))

theorem partition (g : State ι → ℝ) (R : Rows ι) (l : List ι) (w : State ι) :
    reject g R l w + survive g (fun _ => 1) R l w = 1 := by
  induction l generalizing R w with
  | nil => exact zero_add _
  | cons i is ih =>
    simp only [reject, survive, pass, ← Law.add]
    have h (y : Reply) := ih (advance R i) (next w i y)
    apply Eq.trans _ ((R i).const 1)
    apply congrArg (R i).E
    funext y
    rw [add_assoc, ← mul_add, h]
    ring

variable [Fintype ι]

def tilt (R : Rows ι) (g f : State ι → ℝ) : ℝ :=
  (independent R).E fun w => g w * f w

def mass (R : Rows ι) (g : State ι → ℝ) : ℝ := (independent R).E g

theorem step_exact (R : Rows ι) (i : ι) {g : State ι → ℝ} (hg : Admissible g)
    (f : State ι → ℝ) : tilt R g (pass R i g f) = tilt (advance R i) g f := by
  unfold tilt
  rw [independent_split R i, independent_split (advance R i) i, advance_others]
  apply congrArg (independent (others R i)).E
  funext z
  simp only [pass, chance, next, update_fill, fill_at, advance, Function.update_same]
  exact pair_exact (R i) (fun x => g (fill i z x)) (fun x => f (fill i z x))
    (fun _ => hg.1 _) (hg.2 i z)

theorem schedule_exact (R : Rows ι) (l : List ι) {g : State ι → ℝ} (hg : Admissible g)
    (f : State ι → ℝ) : tilt R g (survive g f R l) = tilt (finish R l) g f := by
  induction l generalizing R with
  | nil => rfl
  | cons i is ih =>
    rw [survive, step_exact R i hg, finish, ih]

theorem rejection_exact (R : Rows ι) (l : List ι) {g : State ι → ℝ} (hg : Admissible g) :
    tilt R g (reject g R l) = mass R g - mass (finish R l) g := by
  have h := schedule_exact R l hg (fun _ => 1)
  simp only [tilt, mul_one] at h
  unfold tilt mass
  rw [← h, ← Law.sub]
  apply congrArg (independent R).E
  funext w
  rw [eq_sub_of_add_eq (partition g R l w), mul_sub, mul_one]

theorem mass_le (R : Rows ι) (l : List ι) {g : State ι → ℝ} (hg : Admissible g) :
    mass (finish R l) g ≤ mass R g := by
  apply sub_nonneg.mp
  rw [← rejection_exact R l hg]
  exact (independent R).pos _ fun w => mul_nonneg (hg.1 w) (reject_nonneg hg _ _ w)

end Schedule


/- The main-array charge in Section 4 for a fixed schedule. A deterministic
   fee is paid on entering the step, including the step on which we reject. -/
section Work
variable {ι : Type} [DecidableEq ι]

def work (g : State ι → ℝ) (fee : Rows ι → ι → ℝ) : Rows ι → List ι → State ι → ℝ
  | _, [] => fun _ => 0
  | R, i :: is => fun w => fee R i + pass R i g (work g fee (advance R i) is) w

def bill (fee : Rows ι → ι → ℝ) : Rows ι → List ι → ℝ
  | _, [] => 0
  | R, i :: is => fee R i + bill fee (advance R i) is

variable [Fintype ι]

theorem work_exact (R : Rows ι) (l : List ι) {g : State ι → ℝ} (hg : Admissible g)
    (fee : Rows ι → ι → ℝ) :
    tilt R g (work g fee R l) = bill (fun A i => mass A g * fee A i) R l := by
  induction l generalizing R with
  | nil => simp only [tilt, work, bill, mul_zero, Law.const]
  | cons i is ih =>
    have split (f : State ι → ℝ) :
        tilt R g (fun w => fee R i + f w) = mass R g * fee R i + tilt R g f := by
      simp only [tilt, mass, mul_add, Law.add]
      rw [mul_comm _ (fee R i), ← Law.scale]
      simp only [mul_comm (fee R i)]
    rw [work, bill, split, step_exact R i hg, ih]

theorem work_le (R : Rows ι) (l : List ι) {g : State ι → ℝ} (hg : Admissible g)
    {fee : Rows ι → ι → ℝ} (hn : ∀ A i, 0 ≤ fee A i) :
    tilt R g (work g fee R l) ≤ mass R g * bill fee R l := by
  rw [work_exact R l hg]
  have bound (A : Rows ι) (s : List ι) (h : mass A g ≤ mass R g) :
      bill (fun B i => mass B g * fee B i) A s ≤ mass R g * bill fee A s := by
    induction s generalizing A with
    | nil => simp [bill]
    | cons i is ih =>
      rw [bill, bill, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h (hn _ _))
        (ih (advance A i) ((mass_le A [i] hg).trans h))
  exact bound R l le_rfl

/-- With n visits and cost j per fresh block, the main draw charge is
    bounded by n * j times the starting unresolved mass. -/
theorem work_round (R : Rows ι) (l : List ι) {g : State ι → ℝ} (hg : Admissible g)
    {j : ℝ} (hj : 0 ≤ j) :
    tilt R g (work g (fun _ _ => j) R l) ≤ l.length * j * mass R g := by
  have hbill (A : Rows ι) (s : List ι) :
      bill (fun _ _ => j) A s = s.length * j := by
    induction s generalizing A with
    | nil => simp [bill]
    | cons i is ih =>
      rw [bill, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
  rw [← hbill R l, mul_comm _ (mass R g)]
  exact work_le R l hg (fun _ _ => hj)

end Work

/- The actual products and the two tilts in Sections 1, 2 and 4. -/
section Products
variable {ι : Type} [Fintype ι]

def F (d θ : ℝ) (x : ι → ℝ) := ∏ i, (1 + θ * d * x i)

def weight (d θ : ℝ) (w : State ι) := F d θ fun i => (w i).val

def S (d : ℝ) (w : State ι) := min (weight d 1 w) (weight d (-1) w)

def D (d : ℝ) (w : State ι) := |weight d 1 w - weight d (-1) w| / 2

def G (d θ : ℝ) (w : State ι) := weight d θ w - S d w

theorem D_eq (d : ℝ) (w : State ι) :
    D d w = (weight d 1 w + weight d (-1) w) / 2 - S d w := by
  unfold D S
  rcases le_total (weight d 1 w) (weight d (-1) w) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- A tangent majorant at θ suffices to compare it to one endpoint.
    We use 0 ≤ d < 1 to keep all factors strictly positive. -/
theorem factor_pos {d θ : ℝ} (hd : 0 ≤ d ∧ d < 1) (ht : -1 ≤ θ ∧ θ ≤ 1)
    (x : Reply) : 0 < 1 + θ * d * x.val := by
  have h : |θ * d * x.val| ≤ 1 * d * 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hd.1]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (abs_le.mpr ht) hd.1)
      (abs_le.mpr x.property) (abs_nonneg _) (by simpa using hd.1)
  rw [one_mul, mul_one] at h
  linarith only [(abs_le.mp h).1, hd.2]

theorem S_pos {d : ℝ} (hd : 0 ≤ d ∧ d < 1) (w : State ι) : 0 < S d w := by
  have hp (s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1) : 0 < weight d s w :=
    prod_pos fun i _ => factor_pos hd hs (w i)
  exact lt_min (hp 1 (by norm_num)) (hp (-1) (by norm_num))

def slope (d θ : ℝ) (x : Reply) := d * x.val / (1 + θ * d * x.val)

theorem tangent_bound {d θ s : ℝ} (hd : 0 ≤ d ∧ d < 1) (ht : -1 ≤ θ ∧ θ ≤ 1)
    (hs : -1 ≤ s ∧ s ≤ 1) (w : State ι) :
    weight d s w ≤ weight d θ w * Real.exp ((s-θ) * ∑ i, slope d θ (w i)) := by
  unfold weight F
  rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
  apply prod_le_prod (fun i _ => (factor_pos hd hs (w i)).le)
  intro i _
  have hp := factor_pos hd ht (w i)
  calc
    _ = (1 + θ * d * (w i).val) * ((s-θ) * slope d θ (w i) + 1) := by
      unfold slope
      rw [mul_add, mul_left_comm _ (s-θ), mul_div_cancel₀ _ hp.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le

theorem S_le_weight {d θ : ℝ} (hd : 0 ≤ d ∧ d < 1) (ht : -1 ≤ θ ∧ θ ≤ 1)
    (w : State ι) : S d w ≤ weight d θ w := by
  have lower (s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1) (h : (s-θ) * ∑ i, slope d θ (w i) ≤ 0) :
      weight d s w ≤ weight d θ w := by
    refine (tangent_bound hd ht hs w).trans ?_
    exact mul_le_of_le_one_right (prod_nonneg fun i _ => (factor_pos hd ht (w i)).le)
      (Real.exp_le_one_iff.mpr h)
  rcases le_total (∑ i, slope d θ (w i)) 0 with h | h
  · exact (min_le_left _ _).trans (lower 1 (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h))
  · exact (min_le_right _ _).trans (lower (-1) (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) h))

variable [DecidableEq ι]

def RowAffine (a : State ι → ℝ) : Prop :=
  ∀ (i : ι) (z : State (Rest i)) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) (x y : Reply),
    a (fill i z (mix t ht x y)) = (1-t) * a (fill i z x) + t * a (fill i z y)

def RowConvex (g : State ι → ℝ) : Prop :=
  ∀ (i : ι) (z : State (Rest i)) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) (x y : Reply),
    g (fill i z (mix t ht x y)) ≤ (1-t) * g (fill i z x) + t * g (fill i z y)

theorem weight_affine (d θ : ℝ) : RowAffine (ι := ι) (weight d θ) := by
  intro i z t ht x y
  have splitF (v : Reply) :
      weight d θ (fill i z v) =
        (1 + θ * d * v.val) * ∏ j : Rest i, (1 + θ * d * (z j).val) := by
    unfold weight F
    rw [prod_split i]
    simp only [fill_at]
    congr 1
    exact prod_congr rfl fun j _ => by simp [fill, j.property]
  rw [splitF, splitF, splitF]
  dsimp only [mix]
  ring

/-- Affine minus the lower envelope of two affine functions. -/
theorem gap_convex {a b c : State ι → ℝ} (ha : RowAffine a)
    (hb : RowAffine b) (hc : RowAffine c) :
    RowConvex (fun w => a w - min (b w) (c w)) := by
  intro i z t ht x y
  have h (w : State ι) := min_le_left (b w) (c w)
  have k (w : State ι) := min_le_right (b w) (c w)
  dsimp only
  rw [ha i z t ht, hb i z t ht, hc i z t ht]
  have hmin := le_min
    (add_le_add (mul_le_mul_of_nonneg_left (h (fill i z x)) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (h (fill i z y)) ht.1))
    (add_le_add (mul_le_mul_of_nonneg_left (k (fill i z x)) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (k (fill i z y)) ht.1))
  linarith only [hmin]

theorem G_convex (d θ : ℝ) : RowConvex (ι := ι) (G d θ) :=
  gap_convex (weight_affine d θ) (weight_affine d 1) (weight_affine d (-1))

theorem D_convex (d : ℝ) : RowConvex (ι := ι) (D d) := by
  have ha : RowAffine (ι := ι) (fun w => (weight d 1 w + weight d (-1) w) / 2) := by
    intro i z t ht x y
    dsimp only
    rw [weight_affine d 1 i z t ht, weight_affine d (-1) i z t ht]
    ring
  rw [show (D d : State ι → ℝ) = _ from funext (D_eq d)]
  exact gap_convex ha (weight_affine d 1) (weight_affine d (-1))

theorem feasible {g : State ι → ℝ} (hn : ∀ w, 0 ≤ g w) (hc : RowConvex g) :
    Admissible g := by
  refine ⟨hn, ?_⟩
  intro i z x y
  unfold mid
  linarith only [hc i z (1/2) (by norm_num) x y]

theorem G_valid {d θ : ℝ} (hd : 0 ≤ d ∧ d < 1) (ht : -1 ≤ θ ∧ θ ≤ 1) :
    Admissible (ι := ι) (G d θ) :=
  feasible (fun w => sub_nonneg.mpr (S_le_weight hd ht w)) (G_convex d θ)

theorem D_valid (d : ℝ) : Admissible (ι := ι) (D d) :=
  feasible (fun _ => div_nonneg (abs_nonneg _) (by norm_num)) (D_convex d)

end Products

/- Section 6. Means stay fixed even between two coordinate updates. -/
section Accounting
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def means (R : Rows ι) (i : ι) := (R i).mean

theorem means_finish (R : Rows ι) (l : List ι) : means (finish R l) = means R := by
  induction l generalizing R with
  | nil => rfl
  | cons i is ih =>
    rw [finish, ih]
    funext j
    by_cases h : j = i
    · subst j
      simp [means, advance, Law.double_mean]
    · simp [means, advance, h]

theorem mass_weight (R : Rows ι) (d θ : ℝ) : mass R (weight d θ) = F d θ (means R) := by
  unfold mass weight F
  rw [independent_prod R (fun _ x => 1 + θ * d * x.val)]
  simp only [Law.add, Law.const, Law.scale, means, Law.mean]

theorem mass_D (R : Rows ι) (d : ℝ) :
    mass R (D d) = (F d 1 (means R) + F d (-1) (means R)) / 2 - mass R (S d) := by
  rw [← mass_weight R d 1, ← mass_weight R d (-1)]
  unfold mass
  rw [show (D d : State ι → ℝ) = _ from funext (D_eq d), Law.sub, Law.avg]

theorem mass_G (R : Rows ι) (d θ : ℝ) :
    mass R (G d θ) = F d θ (means R) - mass R (S d) := by
  rw [← mass_weight R d θ]
  exact (independent R).sub _ _

/-- All free releases *before* the terminal split, including the initial S. -/
theorem released (R : Rows ι) (l : List ι) (d : ℝ) :
    mass R (S d) + tilt R (D d) (reject (D d) R l) = mass (finish R l) (S d) := by
  rw [rejection_exact R l (D_valid d), mass_D, mass_D, means_finish]
  ring

/-- Equality is in unnormalized units. The two proposal budgets differ. -/
theorem same_deficit (R : Rows ι) (l : List ι) {d θ : ℝ}
    (hd : 0 ≤ d ∧ d < 1) (ht : -1 ≤ θ ∧ θ ≤ 1) :
    tilt R (G d θ) (reject (G d θ) R l) = tilt R (D d) (reject (D d) R l) := by
  rw [rejection_exact R l (G_valid hd ht), rejection_exact R l (D_valid d),
    mass_D, mass_D, mass_G, mass_G, means_finish]
  ring

end Accounting

/- Isolate precisely what Section 6 still needs from the interval walk.
   q(w) is a common conditional transmission probability on the two paths.
   U is an arbitrary signed entrance function subject to the split bounds.
   No martingale or signed transmission identity is assumed. -/
section Terminal
variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem part_valid {a b : ℝ} (h : 0 ≤ a ∧ a ≤ b) :
    (0 ≤ a / b ∧ a / b ≤ 1) ∧ b * (a / b) = a := by
  rcases (h.1.trans h.2).eq_or_lt with hz | hp
  · have ha : a = 0 := le_antisymm (h.2.trans hz.ge) h.1
    simp [ha]
  · exact ⟨⟨div_nonneg h.1 hp.le, (div_le_one hp).mpr h.2⟩, mul_div_cancel₀ _ hp.ne'⟩

theorem terminal_part (R : Rows ι) (l : List ι) {g a : State ι → ℝ} (hg : Admissible g)
    (ha : ∀ w, 0 ≤ a w ∧ a w ≤ g w) :
    tilt R g (survive g (fun w => a w / g w) R l) = mass (finish R l) a := by
  rw [schedule_exact R l hg]
  exact congrArg (independent (finish R l)).E (funext fun w => (part_valid (ha w)).2)

def pre (U q : State ι → ℝ) (w : State ι) := |U w| * (1 - q w)

def post (d θ : ℝ) (U q : State ι → ℝ) (w : State ι) :=
  weight d θ w - (S d w + |U w| + θ * U w) + (|U w| + θ * U w) * q w

theorem pre_valid {d : ℝ} {U q : State ι → ℝ}
    (hu : ∀ w, |U w| ≤ D d w) (hq : ∀ w, 0 ≤ q w ∧ q w ≤ 1) (w : State ι) :
    0 ≤ pre U q w ∧ pre U q w ≤ D d w :=
  ⟨mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hq w).2),
    (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (hq w).1)).trans (hu w)⟩

theorem post_valid {d θ : ℝ} {U q : State ι → ℝ} (ht : -1 ≤ θ ∧ θ ≤ 1)
    (hl : ∀ w, S d w + |U w| + θ * U w ≤ weight d θ w)
    (hq : ∀ w, 0 ≤ q w ∧ q w ≤ 1) (w : State ι) :
    0 ≤ post d θ U q w ∧ post d θ U q w ≤ G d θ w := by
  have h : |θ * U w| ≤ |U w| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ht)
  have ha : 0 ≤ |U w| + θ * U w := by linarith only [(abs_le.mp h).1]
  unfold post G
  refine ⟨add_nonneg (sub_nonneg.mpr (hl w)) (mul_nonneg ha (hq w).1), ?_⟩
  linarith only [mul_le_of_le_one_right ha (hq w).2]

def freeMass (R : Rows ι) (l : List ι) (d : ℝ) (U q : State ι → ℝ) :=
  mass R (S d) + tilt R (D d) (reject (D d) R l) +
    tilt R (D d) (survive (D d) (fun w => pre U q w / D d w) R l)

def paidMass (R : Rows ι) (l : List ι) (d θ : ℝ) (U q : State ι → ℝ) :=
  tilt R (G d θ) (survive (G d θ) (fun w => post d θ U q w / G d θ w) R l)

/-- Equation (16) with the unsigned transmitted mass written as a finite sum. -/
theorem free_formula (R : Rows ι) (l : List ι) {d : ℝ} {U q : State ι → ℝ}
    (hu : ∀ w, |U w| ≤ D d w) (hq : ∀ w, 0 ≤ q w ∧ q w ≤ 1) :
    freeMass R l d U q = mass (finish R l) (fun w => S d w + |U w|) -
      mass (finish R l) (fun w => |U w| * q w) := by
  rw [freeMass, released, terminal_part R l (D_valid d) (pre_valid hu hq)]
  unfold mass
  rw [← Law.add, ← Law.sub]
  apply congrArg (independent (finish R l)).E
  funext w
  unfold pre
  ring

/-- Exact residual, including for a walk that fails to conserve signed mass. -/
theorem phase_defect (R : Rows ι) (l : List ι) {d θ : ℝ} {U q : State ι → ℝ}
    (hd : 0 ≤ d ∧ d < 1) (ht : -1 ≤ θ ∧ θ ≤ 1)
    (hu : ∀ w, |U w| ≤ D d w)
    (hl : ∀ w, S d w + |U w| + θ * U w ≤ weight d θ w)
    (hq : ∀ w, 0 ≤ q w ∧ q w ≤ 1) :
    freeMass R l d U q + paidMass R l d θ U q = F d θ (means R) +
      θ * (mass (finish R l) (fun w => U w * q w) - mass (finish R l) U) := by
  rw [freeMass, released, terminal_part R l (D_valid d) (pre_valid hu hq), paidMass,
    terminal_part R l (G_valid hd ht) (post_valid ht hl hq),
    ← means_finish R l, ← mass_weight]
  unfold mass
  rw [← Law.add, ← Law.add, ← Law.sub, ← Law.scale, ← Law.add]
  apply congrArg (independent (finish R l)).E
  funext w
  unfold pre post
  ring

end Terminal

/- Stress test. Jointly averaging just two rows can break (11), even for
   the exact product, with d = 1/2 and an interior parameter θ = 0. -/
theorem G_joint_failure :
    let v : State Bool := fun _ => ⟨1, by norm_num⟩
    let w : State Bool := fun _ => ⟨0, by norm_num⟩
    let g : State Bool → ℝ := G (1/2) 0
    let p := keep (g v) (g w) (g (fun i => mid (v i) (w i)))
    0 < g v ∧ p = 7/6 ∧ 1 < p := by
  norm_num [keep, G, S, weight, F, Fintype.prod_bool, mid_val, min_def]

/-- Three rows suffice for D. Both ordered inputs have positive weight. -/
theorem D_joint_failure :
    let a : Reply := ⟨1, by norm_num⟩
    let b : Reply := ⟨0, by norm_num⟩
    let v : State (Option Bool) := fun i => if i = some false then b else a
    let w : State (Option Bool) := fun i => if i = some true then b else a
    let g : State (Option Bool) → ℝ := D (1/2)
    let p := keep (g v) (g w) (g (fun i => mid (v i) (w i)))
    g v = 1 ∧ g w = 1 ∧ p = 33/32 ∧ 1 < p := by
  norm_num [keep, D, weight, F, Fintype.prod_option, Fintype.prod_bool, mid_val, abs_of_pos]

/-- Even on one row it is false that each order pays separately. -/
theorem ordered_failure :
    let v : State Unit := fun _ => ⟨1, by norm_num⟩
    let w : State Unit := fun _ => ⟨1/2, by norm_num⟩
    let g : State Unit → ℝ := D (1/2)
    let c := g (fun i => mid (v i) (w i))
    let p := keep (g v) (g w) c
    p = 1 ∧ g v * p > c ∧ g w * p < c := by
  norm_num [keep, D, weight, F, mid_val, abs_of_pos]

end IRPair

/- Kernel dependency audit for the main results and stress tests. -/
#print axioms IRPair.zero_input
#print axioms IRPair.keep_valid
#print axioms IRPair.pair_payment
#print axioms IRPair.pair_deficit
#print axioms IRPair.pair_exact
#print axioms IRPair.independent_split
#print axioms IRPair.independent_prod
#print axioms IRPair.chance_valid
#print axioms IRPair.zero_pair
#print axioms IRPair.finish_count
#print axioms IRPair.step_exact
#print axioms IRPair.schedule_exact
#print axioms IRPair.rejection_exact
#print axioms IRPair.mass_le
#print axioms IRPair.work_exact
#print axioms IRPair.work_le
#print axioms IRPair.work_round
#print axioms IRPair.S_pos
#print axioms IRPair.S_le_weight
#print axioms IRPair.weight_affine
#print axioms IRPair.gap_convex
#print axioms IRPair.G_convex
#print axioms IRPair.D_convex
#print axioms IRPair.G_valid
#print axioms IRPair.D_valid
#print axioms IRPair.means_finish
#print axioms IRPair.mass_weight
#print axioms IRPair.released
#print axioms IRPair.same_deficit
#print axioms IRPair.terminal_part
#print axioms IRPair.pre_valid
#print axioms IRPair.post_valid
#print axioms IRPair.free_formula
#print axioms IRPair.phase_defect
#print axioms IRPair.G_joint_failure
#print axioms IRPair.D_joint_failure
#print axioms IRPair.ordered_failure
