import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One side of the balanced certificate for recursive ternary majority

We use full leaf assignments and partial leaf assignments of the same shape.
Each theorem about a price takes a condition on individual cylinders.
The only construction parameter is a pair of exact child representations.
-/

noncomputable section
open Finset
namespace LimitBalance

/-- Ordered leaves of a complete ternary tree. -/
def Leaves (T : Type) : ℕ → Type
  | 0 => T
  | n + 1 => Leaves T n × Leaves T n × Leaves T n

instance leavesFinite {T : Type} [Fintype T] : (n : ℕ) → Fintype (Leaves T n)
  | 0 => inferInstanceAs (Fintype T)
  | n + 1 =>
    letI := leavesFinite (T := T) n
    inferInstanceAs (Fintype (Leaves T n × Leaves T n × Leaves T n))

abbrev Input := Leaves Bool
abbrev Cyl := Leaves (Option Bool)

variable {n : ℕ}

def maj (a b c : Bool) : Bool := if a = b then a else c

def label : {h : ℕ} → Input h → Bool
  | 0, x => x
  | _ + 1, x => maj (label x.1) (label x.2.1) (label x.2.2)

def unanimous (x : Input (n + 1)) : Prop :=
  label x.1 = label x.2.1 ∧ label x.2.1 = label x.2.2

def hard : {h : ℕ} → Input h → Prop
  | 0, _ => True
  | _ + 1, x => ¬unanimous x ∧ hard x.1 ∧ hard x.2.1 ∧ hard x.2.2

def bit (i a : Bool) : ℝ := if a = i then 1 else 0

/-- A leaf with no constraint contributes one to membership and zero to width. -/
def hit : {h : ℕ} → Cyl h → Input h → ℝ
  | 0, c, x => (c : Option Bool).elim 1 (fun i => bit i x)
  | _ + 1, c, x => hit c.1 x.1 * hit c.2.1 x.2.1 * hit c.2.2 x.2.2

def width : {h : ℕ} → Cyl h → ℕ
  | 0, c => (c : Option Bool).elim 0 (fun _ => 1)
  | _ + 1, c => width c.1 + width c.2.1 + width c.2.2

def emptyCyl : (h : ℕ) → Cyl h
  | 0 => none
  | h + 1 => (emptyCyl h, emptyCyl h, emptyCyl h)

theorem hit_nonneg (c : Cyl n) (x : Input n) : 0 ≤ hit c x := by
  induction n with
  | zero =>
    change 0 ≤ (c : Option Bool).elim (1 : ℝ) (fun i => bit i x)
    cases c <;> simp [Option.elim, bit]
    split <;> simp
  | succ n ih =>
    rw [hit]
    exact mul_nonneg (mul_nonneg (ih _ _) (ih _ _)) (ih _ _)

theorem empty_hit (x : Input n) : hit (emptyCyl n) x = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [emptyCyl, hit, ih, one_mul]

theorem empty_width : width (emptyCyl n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [emptyCyl, width, ih, zero_add]

/-- A finite family allows repeated cylinders, each with its own nonnegative weight. -/
structure Family (h : ℕ) where
  Idx : Type
  [finite : Fintype Idx]
  rect : Idx → Cyl h
  w : Idx → ℝ
  pos : ∀ j, 0 ≤ w j

attribute [instance] Family.finite

namespace Family

def value (f : Family n) (x : Input n) : ℝ :=
  ∑ j, f.w j * hit (f.rect j) x

def cost (f : Family n) (x : Input n) : ℝ :=
  ∑ j, f.w j * hit (f.rect j) x * (width (f.rect j) : ℝ)

theorem cost_nonneg (f : Family n) (x : Input n) : 0 ≤ f.cost x :=
  sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (f.pos j) (hit_nonneg _ _)) (Nat.cast_nonneg _)

theorem cost_zero (f : Family n) (x : Input n) (e : f.value x = 0) : f.cost x = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg
    (s := univ) (f := fun j => f.w j * hit (f.rect j) x)
    (fun j _ => mul_nonneg (f.pos j) (hit_nonneg _ _))).mp e
  exact sum_eq_zero fun j hj => by rw [h j hj, zero_mul]

def single (c : Cyl n) : Family n where
  Idx := Unit
  rect := fun _ => c
  w := fun _ => 1
  pos := fun _ => zero_le_one

def plus (f g : Family n) : Family n where
  Idx := f.Idx ⊕ g.Idx
  rect := Sum.elim f.rect g.rect
  w := Sum.elim f.w g.w
  pos := fun j => by cases j with
    | inl a => exact f.pos a
    | inr b => exact g.pos b

/-- Conjunction on disjoint leaf blocks. The three widths add by definition. -/
def block (f g k : Family n) : Family (n + 1) where
  Idx := f.Idx × g.Idx × k.Idx
  rect := fun j => (f.rect j.1, g.rect j.2.1, k.rect j.2.2)
  w := fun j => f.w j.1 * g.w j.2.1 * k.w j.2.2
  pos := fun j => mul_nonneg (mul_nonneg (f.pos j.1) (g.pos j.2.1)) (k.pos j.2.2)

theorem value_plus (f g : Family n) (x : Input n) :
    (f.plus g).value x = f.value x + g.value x := by
  simp only [value, plus, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem cost_plus (f g : Family n) (x : Input n) :
    (f.plus g).cost x = f.cost x + g.cost x := by
  simp only [cost, plus, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

private theorem sum_three {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (a : I → ℝ) (b : J → ℝ) (c : K → ℝ) :
    (∑ i, a i) * (∑ j, b j) * (∑ k, c k) = ∑ i, ∑ j, ∑ k, a i * b j * c k := by
  rw [sum_mul, sum_mul]
  apply sum_congr rfl
  intro i _
  have h : a i * (∑ j, b j) = ∑ j, a i * b j := mul_sum _ _ _
  rw [h, sum_mul]
  simp only [mul_sum]

theorem value_block (f g k : Family n) (x : Input (n + 1)) :
    (block f g k).value x = f.value x.1 * g.value x.2.1 * k.value x.2.2 := by
  simp only [value, block, Fintype.sum_prod_type, hit, sum_three]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  ring

theorem cost_block (f g k : Family n) (x : Input (n + 1)) :
    (block f g k).cost x =
      f.cost x.1 * g.value x.2.1 * k.value x.2.2 +
      f.value x.1 * g.cost x.2.1 * k.value x.2.2 +
      f.value x.1 * g.value x.2.1 * k.cost x.2.2 := by
  simp only [cost, value, block, Fintype.sum_prod_type, hit, width, Nat.cast_add,
    sum_three, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  ring

end Family

/-- A finite signed measure on leaves can be evaluated on every cylinder. -/
def mass (d : Input n → ℝ) (c : Cyl n) : ℝ :=
  ∑ x, d x * hit c x

def onSide (i : Bool) (d : Input n → ℝ) : Prop :=
  ∀ x, label x ≠ i → d x = 0

structure Law (h : ℕ) (i : Bool) where
  p : Input h → ℝ
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1
  side : onSide i p

variable {i : Bool} {α : ℝ}

/-- The one-sided unit price condition of §7. The correction may be signed. -/
structure Price (u : Law n i) (v : Law n (!i)) (L : Input n → ℝ) (α : ℝ) : Prop where
  total : ∑ x, L x = 0
  side : onSide i L
  cylinder : ∀ c : Cyl n,
    α * max (mass u.p c - mass v.p c) 0 + mass L c ≤ (width c : ℝ) * mass u.p c

theorem sum_value (f : Family n) (d : Input n → ℝ) :
    ∑ j, f.w j * mass d (f.rect j) = ∑ x, d x * f.value x := by
  simp only [mass, Family.value, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro j _
  ring

theorem sum_cost (f : Family n) (d : Input n → ℝ) :
    ∑ j, f.w j * ((width (f.rect j) : ℝ) * mass d (f.rect j)) =
      ∑ x, d x * f.cost x := by
  simp only [mass, Family.cost, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro j _
  ring

section
variable {u : Law n i} {v : Law n (!i)} {L : Input n → ℝ}

/-- Weak duality for any finite nonnegative family, derived term by term. -/
theorem Price.weighted (P : Price u v L α) (ha : 0 ≤ α) (f : Family n) :
    α * ((∑ x, u.p x * f.value x) - ∑ x, v.p x * f.value x) +
      (∑ x, L x * f.value x) ≤ ∑ x, u.p x * f.cost x := by
  rw [← sum_value, ← sum_value, ← sum_value, ← sum_cost, ← sum_sub_distrib,
      mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have pc := (add_le_add_right
    (mul_le_mul_of_nonneg_left (le_max_left _ 0) ha) (mass L (f.rect j))).trans
    (P.cylinder (f.rect j))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left pc (f.pos j))
  ring

theorem sum_onSide {d f : Input n → ℝ} {b : Bool} {k : ℝ}
    (hd : onSide b d) (hf : ∀ x, label x = b → f x = k) :
    ∑ x, d x * f x = (∑ x, d x) * k := by
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases h : label x = b
  · rw [hf x h]
  · rw [hd x h, zero_mul, zero_mul]

/-- One can also keep a pointwise deficit k on the opposite side. -/
theorem Price.levels (P : Price u v L α) (ha : 0 ≤ α) (f : Family n) (k : Input n → ℝ)
    (own : ∀ x, label x = i → f.value x = 3)
    (other : ∀ x, label x = (!i) → f.value x = 1 - k x) :
    α * (2 + ∑ x, v.p x * k x) ≤ ∑ x, u.p x * f.cost x := by
  have ho : ∑ x, v.p x * f.value x = 1 - ∑ x, v.p x * k x := by
    calc
      _ = ∑ x, (v.p x - v.p x * k x) := by
        apply sum_congr rfl
        intro x _
        by_cases hx : label x = (!i)
        · rw [other x hx, mul_sub, mul_one]
        · simp [v.side x hx]
      _ = _ := by rw [sum_sub_distrib, v.total]
  have le := P.weighted ha f
  rw [sum_onSide u.side own, ho, sum_onSide P.side own, u.total, P.total] at le
  linarith

/-- The gap of two between the levels survives averaging. For negative prices
the conclusion already follows from nonnegative costs. -/
theorem Price.two_le (P : Price u v L α) (f : Family n)
    (hf : ∀ x, f.value x = 1 + 2 * bit i (label x)) :
    2 * α ≤ ∑ x, u.p x * f.cost x := by
  rcases le_total 0 α with ha | ha
  · have own : ∀ x, label x = i → f.value x = 3 := by
      intro x h
      rw [hf, h]
      simp [bit]
      ring
    have other : ∀ x, label x = (!i) → f.value x = 1 - 0 := by
      intro x h
      rw [hf, h]
      cases i <;> simp [bit]
    simpa [mul_comm] using P.levels ha f (fun _ => 0) own other
  · have h : 0 ≤ ∑ x, u.p x * f.cost x :=
      sum_nonneg fun x _ => mul_nonneg (u.nonneg x) (f.cost_nonneg x)
    linarith

end

/-- An exact pair of literal representations at child height. Bounds on
their cost will only be needed after the parent identities are proved. -/
structure Literals (h : ℕ) where
  rep : Bool → Family h
  exactValue : ∀ i x, (rep i).value x = bit i (label x)

def full (i a b c : Bool) : ℝ :=
  bit i a * bit i b * bit (!i) c +
  bit i a * bit (!i) b * bit i c +
  bit (!i) a * bit i b * bit i c +
  bit (!i) a * bit (!i) b * bit (!i) c

/-- The four patterns contribute exactly at zero or two matching children. -/
theorem count_identity (i a b c : Bool) :
    bit i a + bit i b + bit i c + full i a b c = 1 + 2 * bit i (maj a b c) := by
  cases i <;> cases a <;> cases b <;> cases c <;> norm_num [bit, full, maj]

/-- Number of times a child with label b is charged on the parent's own side. -/
def mult (x : Input (n + 1)) (b : Bool) : ℝ :=
  bit (label x) b + full (label x) (label x.1) (label x.2.1) (label x.2.2)

instance unanimousDec (x : Input (n + 1)) : Decidable (unanimous x) := by
  unfold unanimous
  infer_instance

private def missing (a b c : Bool) : ℝ := if a = b ∧ b = c then 2 else 0

/-- On a split the two agreeing children are charged twice, the dissenter
once. On a unanimous input each child is charged once. -/
theorem multiplicities (x : Input (n + 1)) :
    1 ≤ mult x (label x.1) ∧ 1 ≤ mult x (label x.2.1) ∧ 1 ≤ mult x (label x.2.2) ∧
    mult x (label x.1) + mult x (label x.2.1) + mult x (label x.2.2) +
      (if unanimous x then 2 else 0) = 5 := by
  have hm : (if unanimous x then (2 : ℝ) else 0) =
      missing (label x.1) (label x.2.1) (label x.2.2) := rfl
  rw [hm]
  simp only [mult, label]
  generalize label x.1 = a
  generalize label x.2.1 = b
  generalize label x.2.2 = c
  cases a <;> cases b <;> cases c <;> norm_num [full, bit, maj, missing]

namespace Literals
open Family

variable (R : Literals n)

def actual (x : Input n) : ℝ := (R.rep (label x)).cost x

theorem cost_literal (i : Bool) (x : Input n) :
    (R.rep i).cost x = bit i (label x) * R.actual x := by
  by_cases h : label x = i
  · simp [actual, bit, h]
  · have hz := (R.rep i).cost_zero x (by rw [R.exactValue]; simp [bit, h])
    simp [hz, bit, h]

/-- The three singles and the three patterns with two matching children. -/
def trimmed (i : Bool) : Family (n + 1) :=
  let e := single (emptyCyl n)
  let p := R.rep i
  let q := R.rep (!i)
  let singles := ((block p e e).plus (block e p e)).plus (block e e p)
  let patterns := ((block p p q).plus (block p q p)).plus (block q p p)
  singles.plus patterns

/-- The seven-term family in §7 includes the all-opposite pattern. -/
def test (i : Bool) : Family (n + 1) :=
  let q := R.rep (!i)
  (R.trimmed i).plus (block q q q)

theorem value_empty (x : Input n) : (single (emptyCyl n)).value x = 1 := by
  simp [value, single, empty_hit]

theorem cost_empty (x : Input n) : (single (emptyCyl n)).cost x = 0 := by
  simp [cost, single, empty_width]

theorem test_value (i : Bool) (x : Input (n + 1)) :
    (R.test i).value x = 1 + 2 * bit i (label x) := by
  simp only [test, trimmed, value_plus, value_block, value_empty, R.exactValue, one_mul, mul_one]
  rw [add_assoc]
  exact count_identity i (label x.1) (label x.2.1) (label x.2.2)

theorem pattern_cost (a b c : Bool) (x : Input (n + 1)) :
    (block (R.rep a) (R.rep b) (R.rep c)).cost x =
      bit a (label x.1) * bit b (label x.2.1) * bit c (label x.2.2) *
        (R.actual x.1 + R.actual x.2.1 + R.actual x.2.2) := by
  rw [cost_block]
  simp only [R.cost_literal, R.exactValue]
  ring

theorem test_cost (x : Input (n + 1)) :
    (R.test (label x)).cost x =
      mult x (label x.1) * R.actual x.1 + mult x (label x.2.1) * R.actual x.2.1 +
        mult x (label x.2.2) * R.actual x.2.2 := by
  simp only [test, trimmed, cost_plus, R.pattern_cost]
  simp only [cost_block, cost_empty, value_empty, R.cost_literal, R.exactValue,
    zero_mul, mul_zero, zero_add, add_zero, mul_one, one_mul, mult, full]
  ring

/-- Exact loss against the cap 5A at a point. The first term counts the
two missing charges on a unanimous root. -/
def loss (A : ℝ) (x : Input (n + 1)) : ℝ :=
  (if unanimous x then 2 else 0) * A +
  mult x (label x.1) * (A - R.actual x.1) +
  mult x (label x.2.1) * (A - R.actual x.2.1) +
  mult x (label x.2.2) * (A - R.actual x.2.2)

theorem cost_add_loss (A : ℝ) (x : Input (n + 1)) :
    (R.test (label x)).cost x + R.loss A x = 5 * A := by
  rw [R.test_cost, loss, ← (multiplicities x).2.2.2]
  ring

def Bounded (A : ℝ) : Prop := ∀ x, R.actual x ≤ A

def Strict (A : ℝ) : Prop := ∀ x, ¬hard x → R.actual x < A

variable {R} {A : ℝ}

theorem Bounded.loss_floor (H : R.Bounded A) (x : Input (n + 1)) :
    (if unanimous x then 2 else 0) * A +
      (A - R.actual x.1) + (A - R.actual x.2.1) + (A - R.actual x.2.2) ≤ R.loss A x := by
  obtain ⟨ha, hb, hc, _⟩ := multiplicities x
  exact add_le_add (add_le_add (add_le_add le_rfl
    (le_mul_of_one_le_left (sub_nonneg.mpr (H _)) ha))
    (le_mul_of_one_le_left (sub_nonneg.mpr (H _)) hb))
    (le_mul_of_one_le_left (sub_nonneg.mpr (H _)) hc)

theorem Bounded.loss_nonneg (H : R.Bounded A) (x : Input (n + 1)) : 0 ≤ R.loss A x := by
  have hA := ((R.rep (label x.1)).cost_nonneg x.1).trans (H x.1)
  have h := H.loss_floor x
  have hp : 0 ≤ (if unanimous x then (2 : ℝ) else 0) * A :=
    mul_nonneg (by split <;> norm_num) hA
  linarith [H x.1, H x.2.1, H x.2.2]

theorem Bounded.unanimous_cost (H : R.Bounded A) (x : Input (n + 1)) (hx : unanimous x) :
    (R.test (label x)).cost x ≤ 3 * A := by
  have h := H.loss_floor x
  rw [if_pos hx] at h
  linarith [R.cost_add_loss A x, H x.1, H x.2.1, H x.2.2]

theorem Bounded.loss_pos (H : R.Bounded A) (S : R.Strict A) (hA : 0 < A)
    (x : Input (n + 1)) (hx : ¬hard x) : 0 < R.loss A x := by
  have h := H.loss_floor x
  by_cases hu : unanimous x
  · rw [if_pos hu] at h
    linarith [H x.1, H x.2.1, H x.2.2]
  rw [if_neg hu] at h
  by_contra! hz
  apply hx
  rw [hard]
  refine ⟨hu, ?_, ?_, ?_⟩
  · by_contra hn
    linarith [S x.1 hn, H x.2.1, H x.2.2]
  · by_contra hn
    linarith [H x.1, S x.2.1 hn, H x.2.2]
  · by_contra hn
    linarith [H x.1, H x.2.1, S x.2.2 hn]

end Literals

section
variable {p : Law (n + 1) i} {q : Law (n + 1) (!i)} {D : Input (n + 1) → ℝ}
  {R : Literals n} {A : ℝ}

theorem Literals.mean_cost (R : Literals n) (p : Law (n + 1) i) (A : ℝ) :
    (∑ x, p.p x * (R.test i).cost x) + (∑ x, p.p x * R.loss A x) = 5 * A := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ x, p.p x * (5 * A) := by
      apply sum_congr rfl
      intro x _
      rw [← mul_add]
      by_cases hx : label x = i
      · have e := R.cost_add_loss A x
        rw [hx] at e
        rw [e]
      · rw [p.side x hx, zero_mul, zero_mul]
    _ = 5 * A := by rw [← sum_mul, p.total, one_mul]

/-- The price loses at least half the mean pointwise deficit. This identity
on the cost side needs only literal exactness, even if A is a poor bound. -/
theorem Price.with_loss (P : Price p q D α) (R : Literals n) (A : ℝ) :
    2 * α + (∑ x, p.p x * R.loss A x) ≤ 5 * A := by
  have h := P.two_le (R.test i) (R.test_value i)
  exact (add_le_add_right h _).trans_eq (R.mean_cost p A)

/-- Either side, all pairs of laws, all heights h = n + 1. -/
theorem Price.upper (P : Price p q D α) (H : R.Bounded A) : α ≤ 5 * A / 2 := by
  have h : 0 ≤ ∑ x, p.p x * R.loss A x :=
    sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (H.loss_nonneg x)
  linarith [P.with_loss R A]

/-- Even a single atom below the hard set gives an explicit loss. -/
theorem Price.atom_bound (P : Price p q D α) (H : R.Bounded A) (x : Input (n + 1)) :
    2 * α + p.p x * R.loss A x ≤ 5 * A := by
  have h : p.p x * R.loss A x ≤ ∑ y, p.p y * R.loss A y :=
    single_le_sum (f := fun y => p.p y * R.loss A y)
      (fun y _ => mul_nonneg (p.nonneg y) (H.loss_nonneg y)) (mem_univ x)
  exact (add_le_add_left h _).trans (P.with_loss R A)

theorem Price.strict_of_atom (P : Price p q D α) (H : R.Bounded A) (S : R.Strict A)
    (hA : 0 < A) (x : Input (n + 1)) (hx : ¬hard x) (hp : 0 < p.p x) :
    α < 5 * A / 2 := by
  have h := mul_pos hp (H.loss_pos S hA x hx)
  linarith [P.atom_bound H x]

/-- Equality forces support of the priced law on inputs with every gate split. -/
theorem Price.hard_support (P : Price p q D α) (H : R.Bounded A) (S : R.Strict A)
    (hA : 0 < A) (eq : α = 5 * A / 2) : ∀ x, ¬hard x → p.p x = 0 := by
  intro x hx
  apply le_antisymm _ (p.nonneg x)
  by_contra! hp
  exact (P.strict_of_atom H S hA x hx hp).ne eq

open scoped Classical in
def nonhardMass (p : Law n i) : ℝ := ∑ x, if hard x then 0 else p.p x

theorem Price.strict (P : Price p q D α) (H : R.Bounded A) (S : R.Strict A)
    (hA : 0 < A) (hm : 0 < nonhardMass p) : α < 5 * A / 2 := by
  apply lt_of_le_of_ne (P.upper H)
  intro he
  have hz : nonhardMass p = 0 := by
    apply sum_eq_zero
    intro x _
    split
    · rfl
    · exact P.hard_support H S hA he x (by assumption)
  exact hm.ne hz.symm

/-- The sequence in §1. Its identification with an optimum is not used. -/
def cap : ℕ → ℝ
  | 0 => 1
  | 1 => 8 / 3
  | k + 2 => 2 * cap (k + 1) + (5 / 3) * cap k

theorem cap_pos (n : ℕ) : 0 < cap n := by
  suffices 0 < cap n ∧ 0 < cap (n + 1) from this.1
  induction n with
  | zero => norm_num [cap]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [cap]
    linarith [ih.1, ih.2]

/-- The upper and rigidity conclusions of §7 at each positive height. The
child construction can depend on height but need not depend on either law. -/
theorem balanced (P : Price p q D α)
    (child : ∃ W : Literals n, W.Bounded (cap n) ∧ W.Strict (cap n)) :
    α ≤ 5 * cap n / 2 ∧
    (0 < nonhardMass p → α < 5 * cap n / 2) ∧
    (α = 5 * cap n / 2 → ∀ x, ¬hard x → p.p x = 0) := by
  obtain ⟨W, H, S⟩ := child
  exact ⟨P.upper H, P.strict H S (cap_pos n), P.hard_support H S (cap_pos n)⟩

/-- A conditional interface to the terminal rebate of §6. This implication
does not assert that either of the two cylinder inequalities is feasible. -/
theorem Price.of_rebate {u : Law n i} {v : Law n (!i)} {L : Input n → ℝ}
    (g : Cyl n → ℝ) (side : onSide i L) (total : ∑ x, L x = 0)
    (rebate : ∀ c, g c ≤ α * min (mass u.p c) (mass v.p c))
    (charge : ∀ c, α * mass u.p c - g c + mass L c ≤ (width c : ℝ) * mass u.p c) :
    Price u v L α := by
  refine ⟨total, side, fun c => ?_⟩
  have h : max (mass u.p c - mass v.p c) 0 =
      mass u.p c - min (mass u.p c) (mass v.p c) := by
    rcases le_total (mass u.p c) (mass v.p c) with hl | hl
    · rw [min_eq_left hl, max_eq_right (sub_nonpos.mpr hl), sub_self]
    · rw [min_eq_right hl, max_eq_left (sub_nonneg.mpr hl)]
  rw [h, mul_sub]
  linarith [rebate c, charge c]

/-! ## A restriction on the opposite law

Omit the all-opposite pattern. The priced side still sees value 3.
On the opposite side the value drops from 1 to 0 exactly at unanimous roots.
-/

def rootMass (p : Law (n + 1) i) : ℝ :=
  ∑ x, p.p x * (if unanimous x then 1 else 0)

private theorem all_opposite (i a b c : Bool) :
    bit (!i) a * bit (!i) b * bit (!i) c =
      bit (!i) (maj a b c) * (if a = b ∧ b = c then 1 else 0) := by
  cases i <;> cases a <;> cases b <;> cases c <;> norm_num [bit, maj]

theorem Literals.trimmed_value (R : Literals n) (i : Bool) (x : Input (n + 1)) :
    (R.trimmed i).value x = 1 + 2 * bit i (label x) -
      bit (!i) (label x) * (if unanimous x then 1 else 0) := by
  have h := R.test_value i x
  simp only [Literals.test, Family.value_plus, Family.value_block, R.exactValue,
    all_opposite] at h
  exact eq_sub_of_add_eq h

theorem Price.both (P : Price p q D α) (ha : 0 ≤ α) (R : Literals n) (A : ℝ) :
    α * (2 + rootMass q) + (∑ x, p.p x * R.loss A x) ≤ 5 * A := by
  have h : α * (2 + rootMass q) ≤ ∑ x, p.p x * (R.trimmed i).cost x := by
    apply P.levels ha (R.trimmed i) (fun x => if unanimous x then 1 else 0)
    · intro x hx
      rw [R.trimmed_value, hx]
      cases i <;> norm_num [bit]
    · intro x hx
      rw [R.trimmed_value, hx]
      cases i <;> norm_num [bit]
  have le : (∑ x, p.p x * (R.trimmed i).cost x) ≤ ∑ x, p.p x * (R.test i).cost x := by
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (p.nonneg x)
    rw [Literals.test, Family.cost_plus]
    exact le_add_of_nonneg_right (Family.cost_nonneg _ _)
  exact (add_le_add_right (h.trans le) _).trans_eq (R.mean_cost p A)

/-- The two root probabilities alone give a quantitative obstruction. -/
theorem Price.roots (P : Price p q D α) (ha : 0 ≤ α) (H : R.Bounded A) :
    α * (2 + rootMass q) + 2 * A * rootMass p ≤ 5 * A := by
  refine le_trans (add_le_add_left ?_ _) (P.both ha R A)
  rw [rootMass, mul_sum]
  apply sum_le_sum
  intro x _
  have h : (if unanimous x then 2 else 0) * A ≤ R.loss A x := by
    linarith [H.loss_floor x, H x.1, H x.2.1, H x.2.2]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (p.nonneg x))
  split <;> ring

/-- Attaining the cap on just one side rules out a unanimous root under
the opposite law, even without strict child bounds. -/
theorem Price.opposite_root (P : Price p q D α) (H : R.Bounded A) (hA : 0 < A)
    (eq : α = 5 * A / 2) : ∀ x, unanimous x → q.p x = 0 := by
  have ha : 0 < α := by linarith
  have hl : 0 ≤ ∑ x, p.p x * R.loss A x :=
    sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (H.loss_nonneg x)
  have hr : rootMass q ≤ 0 := by
    by_contra! hp
    linarith [mul_pos ha hp, P.both ha.le R A]
  intro x hx
  have le : q.p x * (if unanimous x then 1 else 0) ≤ rootMass q :=
    single_le_sum (f := fun y => q.p y * (if unanimous y then 1 else 0))
      (fun y _ => mul_nonneg (q.nonneg y) (by split <;> norm_num)) (mem_univ x)
  rw [if_pos hx, mul_one] at le
  exact le_antisymm (le.trans hr) (q.nonneg x)

end

/-! ## Sharpness check at the first gate

Here the child representations, the two laws, and the signed corrections
are all explicit. No existence or price hypothesis is needed.
-/

namespace FirstGate

def literals : Literals 0 where
  rep := fun b => Family.single (some b : Cyl 0)
  exactValue := by
    intro b x
    simp [Family.single, Family.value, hit, label, Option.elim]

theorem child : ∃ W : Literals 0, W.Bounded (cap 0) ∧ W.Strict (cap 0) := by
  refine ⟨literals, ?_, ?_⟩
  · intro x
    simp [Literals.actual, literals, Family.single, Family.cost, hit, width,
      Option.elim, label, bit, cap]
  · intro x hx
    exact (hx (by rw [hard]; trivial)).elim

open scoped Classical

private def atom (y x : Input 1) : ℝ := if x = y then 1 else 0

private theorem atom_total (y : Input 1) : ∑ x, atom y x = 1 := by
  simp [atom]

private theorem atom_hit (y : Input 1) (c : Cyl 1) :
    ∑ x, atom y x * hit c x = hit c y := by
  simp [atom, ite_mul]

private theorem atom_off (x y : Input 1) (hx : label x ≠ i) (hy : label y = i) :
    atom y x = 0 := by
  have hn : x ≠ y := by rintro rfl; exact hx hy
  simp [atom, hn]

/-- Uniform choice of the dissenting position. -/
def law (i : Bool) : Law 1 i where
  p := fun x => (atom (i, i, !i) x + atom (i, !i, i) x + atom (!i, i, i) x) / 3
  nonneg := by
    intro x
    have h (y : Input 1) : 0 ≤ atom y x := by unfold atom; split <;> norm_num
    exact div_nonneg (add_nonneg (add_nonneg (h _) (h _)) (h _)) (by norm_num)
  total := by
    rw [← sum_div, sum_add_distrib, sum_add_distrib]
    norm_num [atom_total]
  side := by
    intro x hx
    dsimp only
    rw [atom_off x (i, i, !i) hx (by cases i <;> rfl),
      atom_off x (i, !i, i) hx (by cases i <;> rfl),
      atom_off x (!i, i, i) hx (by cases i <;> rfl)]
    norm_num

def correction (i : Bool) (x : Input 1) : ℝ := ((law i).p x - atom (i, i, i) x) / 2

theorem law_mass (i : Bool) (c : Cyl 1) :
    mass (law i).p c =
      (hit c (i, i, !i) + hit c (i, !i, i) + hit c (!i, i, i)) / 3 := by
  simp only [mass, law, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib, atom_hit]

theorem correction_mass (i : Bool) (c : Cyl 1) :
    mass (correction i) c = (mass (law i).p c - hit c (i, i, i)) / 2 := by
  simp only [mass, correction, div_mul_eq_mul_div, sub_mul, ← sum_div,
    sum_sub_distrib, atom_hit]

/-- The 27 partial assignments at the first gate cover widths 0, 1, 2 and 3.
The test includes mixed and empty cylinders on both sides. -/
theorem price (i : Bool) : Price (law i) (law (!i)) (correction i) (5 / 2) := by
  constructor
  · simp only [correction, ← sum_div, sum_sub_distrib, atom_total, (law i).total]
    norm_num
  · intro x hx
    rw [correction, (law i).side x hx, atom_off x (i, i, i) hx (by cases i <;> rfl)]
    norm_num
  · intro c
    rw [correction_mass, law_mass, law_mass]
    rcases c with ⟨_ | (_ | _), _ | (_ | _), _ | (_ | _)⟩ <;>
      cases i <;> norm_num [hit, width, Option.elim, bit, max_def]

/-- The bound holds universally at height one, and one pair of laws
attains both prices simultaneously. -/
theorem sharp :
    (∀ (b : Bool) (s : Law 1 b) (t : Law 1 (!b)) (L : Input 1 → ℝ) (a : ℝ),
      Price s t L a → a ≤ 5 / 2) ∧
    Price (law false) (law true) (correction false) (5 / 2) ∧
    Price (law true) (law false) (correction true) (5 / 2) := by
  refine ⟨?_, price false, price true⟩
  intro b s t L a P
  simpa only [cap, mul_one] using (balanced P child).1

end FirstGate

#print axioms Price.weighted
#print axioms Literals.test_value
#print axioms Literals.cost_add_loss
#print axioms Price.with_loss
#print axioms Price.upper
#print axioms Price.strict
#print axioms Price.hard_support
#print axioms balanced
#print axioms Price.of_rebate
#print axioms Price.both
#print axioms Price.roots
#print axioms Price.opposite_root
#print axioms FirstGate.sharp

end LimitBalance
end
