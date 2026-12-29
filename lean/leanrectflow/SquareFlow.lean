import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset
noncomputable section
namespace SquareFlow

/-!
The first part of the proof of Theorem 3 in chapter 4. The two addresses
have values in A and B. All probabilities are per input, with no input prior.
A distribution is a finite table of exact real weights.
-/

structure Law (X : Type) [Fintype X] where
  prob : X → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  mass : ∑ x, prob x = 1

variable {A B X Y : Type} [Fintype Y]

namespace Law

variable [Fintype X]

open Classical in
def point (x : X) : Law X where
  prob z := if x = z then 1 else 0
  nonneg z := by simp only; split <;> norm_num
  mass := by simp

/-- Split a nonnegative flow by its incoming mass. The default law is used
only off the support, so the kernel is total even on unreachable histories. -/
def condition (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (m : ℝ) (hm : ∑ x, w x = m)
    (fallback : Law X) : Law X :=
  if h : m = 0 then fallback
  else
    { prob := fun x => w x / m
      nonneg := fun x => div_nonneg (hw x) (hm ▸ sum_nonneg (fun z _ => hw z) : 0 ≤ m)
      mass := by rw [← sum_div, hm, div_self h] }

theorem condition_apply (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (m : ℝ) (hm : ∑ x, w x = m)
    (fallback : Law X) (x : X) :
    m * (condition w hw m hm fallback).prob x = w x := by
  unfold condition
  split
  next h =>
    have hz := (sum_eq_zero_iff_of_nonneg (fun z _ => hw z)).mp (hm.trans h) x (mem_univ x)
    rw [h, zero_mul, hz]
  next h => exact mul_div_cancel₀ _ h

/-- At the first reply, a 'none' action asks for the other address. -/
def step (q : ℝ) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (cap : ∑ y, w y ≤ q) :
    Law (Option Y) :=
  condition (fun z => Option.elim z (q - ∑ y, w y) w)
    (by rintro (_ | y)
        · exact sub_nonneg.mpr cap
        · exact hw y)
    q (by rw [Fintype.sum_option]; exact sub_add_cancel _ _) (point none)

theorem step_stop (q : ℝ) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (cap : ∑ y, w y ≤ q)
    (y : Y) : q * (step q w hw cap).prob (some y) = w y := by
  unfold step
  rw [condition_apply]
  rfl

theorem step_continue (q : ℝ) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (cap : ∑ y, w y ≤ q) :
    q * (step q w hw cap).prob none = q - ∑ y, w y := by
  unfold step
  rw [condition_apply]
  rfl

/-- Read the first address with probability q. There is no blind output. -/
def chooseAddress (Y : Type) [Fintype Y] (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) :
    Law (Y ⊕ Bool) where
  prob := Sum.elim (fun _ => 0) (fun b => if b then 1 - q else q)
  nonneg := by
    rintro (_ | (_ | _))
    · exact le_rfl
    · exact lo
    · exact sub_nonneg.mpr hi
  mass := by simp [Fintype.sum_sum_type, Fintype.sum_bool]

end Law

/-- Legal decision kernels. The root sees no input. It returns a blind answer
or requests A (false) or B (true). Only the observed coordinate is available
at the next decision. The final kernel also remembers the order of reads. -/
structure Policy (A B Y : Type) [Fintype Y] where
  start : Law (Y ⊕ Bool)
  afterA : A → Law (Option Y)
  afterB : B → Law (Option Y)
  lastAB : A → B → Law Y
  lastBA : B → A → Law Y

/-- Bounds on the joint mass of early delivery, and normalization of the target. -/
structure Bounds (P p : A → B → Y → ℝ) : Prop where
  nonneg : ∀ i j y, 0 ≤ p i j y
  dominated : ∀ i j y, p i j y ≤ P i j y
  mass : ∀ i j, ∑ y, P i j y = 1

def Rectangles (p : A → B → Y → ℝ) : Prop :=
  ∀ i i' j j' y, p i j y + p i' j' y = p i j' y + p i' j y

namespace Policy

variable (s : Policy A B Y)

def qa := s.start.prob (.inr false)
def qb := s.start.prob (.inr true)
def blind (y : Y) := s.start.prob (.inl y)

/-- Joint weights of the terminal histories with zero or one read. -/
def early (i : A) (j : B) (y : Y) :=
  s.blind y + s.qa * (s.afterA i).prob (some y) + s.qb * (s.afterB j).prob (some y)

/-- Joint weights of the histories that request the second distinct address. -/
def ab (i : A) := s.qa * (s.afterA i).prob none
def ba (j : B) := s.qb * (s.afterB j).prob none
def price (i : A) (j : B) := s.ab i + s.ba j

def total (i : A) (j : B) (y : Y) :=
  s.early i j y + (s.ab i * (s.lastAB i j).prob y + s.ba j * (s.lastBA j i).prob y)

def Realizes (P p : A → B → Y → ℝ) : Prop := s.total = P ∧ s.early = p

theorem root_mass : (∑ y, s.blind y) + (s.qb + s.qa) = 1 := by
  have h := s.start.mass
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at h
  exact h

theorem reply_mass (r : Law (Option Y)) : r.prob none + ∑ y, r.prob (some y) = 1 := by
  rw [← Fintype.sum_option, r.mass]

theorem early_add_price (i : A) (j : B) :
    (∑ y, s.early i j y) + s.price i j = 1 := by
  unfold early price ab ba
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith only [s.root_mass, congrArg (fun t => s.qa * t) (reply_mass (s.afterA i)),
    congrArg (fun t => s.qb * t) (reply_mass (s.afterB j))]

theorem total_mass (i : A) (j : B) : ∑ y, s.total i j y = 1 := by
  unfold total
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      Law.mass, Law.mass, mul_one, mul_one]
  exact s.early_add_price i j

theorem bounds : Bounds s.total s.early where
  nonneg i j _ := add_nonneg
    (add_nonneg (s.start.nonneg _) (mul_nonneg (s.start.nonneg _) ((s.afterA i).nonneg _)))
    (mul_nonneg (s.start.nonneg _) ((s.afterB j).nonneg _))
  dominated i j _ := le_add_of_nonneg_right (add_nonneg
    (mul_nonneg (mul_nonneg (s.start.nonneg _) ((s.afterA i).nonneg _))
      ((s.lastAB i j).nonneg _))
    (mul_nonneg (mul_nonneg (s.start.nonneg _) ((s.afterB j).nonneg _))
      ((s.lastBA j i).nonneg _)))
  mass := s.total_mass

theorem rectangles : Rectangles s.early := by
  intro i i' j j' y
  unfold early
  ring

theorem price_eq {P p : A → B → Y → ℝ} (h : s.Realizes P p) (i : A) (j : B) :
    s.price i j = 1 - ∑ y, p i j y := by
  rw [← h.2]
  linarith only [s.early_add_price i j]

end Policy

variable {P p : A → B → Y → ℝ} {q : ℝ}

/-- Joint, unconditioned stopping weights and a fixed root budget. -/
structure Allocation (p : A → B → Y → ℝ) (q : ℝ) where
  u : A → Y → ℝ
  v : B → Y → ℝ
  u_nonneg : ∀ i y, 0 ≤ u i y
  v_nonneg : ∀ j y, 0 ≤ v j y
  split : ∀ i j y, p i j y = u i y + v j y
  capA : ∀ i, ∑ y, u i y ≤ q
  capB : ∀ j, ∑ y, v j y ≤ 1 - q

namespace Policy

variable (s : Policy A B Y)

/-- Assign all blind mass to A, preserving the joint early output law. -/
def absorb : Allocation s.early (1 - s.qb) where
  u i y := s.blind y + s.qa * (s.afterA i).prob (some y)
  v j y := s.qb * (s.afterB j).prob (some y)
  u_nonneg i _ := add_nonneg (s.start.nonneg _)
    (mul_nonneg (s.start.nonneg _) ((s.afterA i).nonneg _))
  v_nonneg j _ := mul_nonneg (s.start.nonneg _) ((s.afterB j).nonneg _)
  split _ _ _ := rfl
  capA i := by
    have h : 0 ≤ s.qa * (s.afterA i).prob none :=
      mul_nonneg (s.start.nonneg _) ((s.afterA i).nonneg _)
    rw [sum_add_distrib, ← mul_sum]
    linarith only [h, s.root_mass, congrArg (fun t => s.qa * t) (reply_mass (s.afterA i))]
  capB j := by
    have h : 0 ≤ s.qb * (s.afterB j).prob none :=
      mul_nonneg (s.start.nonneg _) ((s.afterB j).nonneg _)
    rw [← mul_sum]
    linarith only [h, congrArg (fun t => s.qb * t) (reply_mass (s.afterB j))]

/-- The address is selected with the specified probability before any reply. -/
def Fixed (q : ℝ) : Prop := (∀ y, s.blind y = 0) ∧ s.qa = q

theorem fixed_qb (h : s.Fixed q) : s.qb = 1 - q := by
  have h0 := s.root_mass
  simp only [h.1, sum_const_zero, zero_add, h.2] at h0
  linarith

theorem allocation_of_fixed (h : s.Fixed q) (e : s.early = p) :
    Nonempty (Allocation p q) := by
  have he : 1 - s.qb = q := by rw [s.fixed_qb h]; ring
  rw [← e, ← he]
  exact ⟨s.absorb⟩

end Policy

namespace Bounds

variable (h : Bounds P p)

theorem early_le_one (i : A) (j : B) : ∑ y, p i j y ≤ 1 :=
  (sum_le_sum (fun y _ => h.dominated i j y)).trans_eq (h.mass i j)

theorem residual_mass (i : A) (j : B) :
    ∑ y, (P i j y - p i j y) = 1 - ∑ y, p i j y := by
  rw [sum_sub_distrib, h.mass]

/-- Both orders use this same conditional completion. On a zero residual
row we use the original target, which is a law by the three bounds. -/
def residual (i : A) (j : B) : Law Y :=
  Law.condition (fun y => P i j y - p i j y) (fun y => sub_nonneg.mpr (h.dominated i j y))
    _ (h.residual_mass i j)
    ⟨P i j, fun y => (h.nonneg i j y).trans (h.dominated i j y), h.mass i j⟩

theorem residual_apply (i : A) (j : B) (y : Y) :
    (1 - ∑ z, p i j z) * (h.residual i j).prob y = P i j y - p i j y := by
  unfold residual
  rw [Law.condition_apply]

end Bounds

namespace Allocation

variable [Nonempty A] [Nonempty B] (a : Allocation p q)

theorem lo : 0 ≤ q := by
  obtain ⟨i⟩ := ‹Nonempty A›
  exact (sum_nonneg (fun y _ => a.u_nonneg i y)).trans (a.capA i)

theorem hi : q ≤ 1 := by
  obtain ⟨j⟩ := ‹Nonempty B›
  exact sub_nonneg.mp ((sum_nonneg (fun y _ => a.v_nonneg j y)).trans (a.capB j))

/-- A concrete policy at every feasible root split, including q = 0 or 1. -/
def implement (h : Bounds P p) : Policy A B Y where
  start := Law.chooseAddress Y q a.lo a.hi
  afterA i := Law.step q (a.u i) (a.u_nonneg i) (a.capA i)
  afterB j := Law.step (1 - q) (a.v j) (a.v_nonneg j) (a.capB j)
  lastAB := h.residual
  lastBA j i := h.residual i j

theorem fixed (h : Bounds P p) : (a.implement h).Fixed q := ⟨fun _ => rfl, rfl⟩

theorem early_eq (h : Bounds P p) : (a.implement h).early = p := by
  funext i j y
  change 0 + q * (Law.step q (a.u i) (a.u_nonneg i) (a.capA i)).prob (some y) +
    (1 - q) * (Law.step (1 - q) (a.v j) (a.v_nonneg j) (a.capB j)).prob (some y) = _
  rw [zero_add, Law.step_stop, Law.step_stop, a.split]

theorem price (h : Bounds P p) (i : A) (j : B) :
    (a.implement h).price i j = 1 - ∑ y, p i j y := by
  have t := (a.implement h).early_add_price i j
  rw [a.early_eq h] at t
  linarith only [t]

theorem realizes (h : Bounds P p) : (a.implement h).Realizes P p := by
  refine ⟨?_, a.early_eq h⟩
  funext i j y
  unfold Policy.total
  rw [a.early_eq h]
  change p i j y + ((a.implement h).ab i * (h.residual i j).prob y +
    (a.implement h).ba j * (h.residual i j).prob y) = P i j y
  rw [← add_mul, ← Policy.price, a.price, h.residual_apply]
  ring

end Allocation

def Attainable (P p : A → B → Y → ℝ) : Prop := ∃ s : Policy A B Y, s.Realizes P p

def AtSplit (P p : A → B → Y → ℝ) (q : ℝ) : Prop :=
  ∃ s : Policy A B Y, s.Realizes P p ∧ s.Fixed q

theorem fixed_iff [Nonempty A] [Nonempty B] :
    AtSplit P p q ↔ Bounds P p ∧ Nonempty (Allocation p q) := by
  constructor
  · rintro ⟨s, ⟨rfl, rfl⟩, hs⟩
    exact ⟨s.bounds, s.allocation_of_fixed hs rfl⟩
  · rintro ⟨h, ⟨a⟩⟩
    exact ⟨a.implement h, a.realizes h, a.fixed h⟩

theorem absorb_blind [Nonempty A] [Nonempty B] (s : Policy A B Y) :
    AtSplit s.total s.early (1 - s.qb) :=
  fixed_iff.mpr ⟨s.bounds, ⟨s.absorb⟩⟩

/-! Row minima and the budget interval used in the book. -/

section Minima

variable [Fintype X] [Nonempty X]

def least (f : X → ℝ) : ℝ := univ.inf' univ_nonempty f

theorem least_le (f : X → ℝ) (x : X) : least f ≤ f x := inf'_le f (mem_univ x)

theorem least_attained (f : X → ℝ) : ∃ x, least f = f x := by
  obtain ⟨x, _, hx⟩ := exists_mem_eq_inf' univ_nonempty f
  exact ⟨x, hx⟩

def peak (w : X → Y → ℝ) : ℝ := univ.sup' univ_nonempty (fun x => ∑ y, w x y)

theorem le_peak (w : X → Y → ℝ) (x : X) : ∑ y, w x y ≤ peak w :=
  le_sup' (fun x => ∑ y, w x y) (mem_univ x)

theorem peak_attained (w : X → Y → ℝ) : ∃ x, peak w = ∑ y, w x y := by
  obtain ⟨x, _, hx⟩ := exists_mem_eq_sup' univ_nonempty (fun x => ∑ y, w x y)
  exact ⟨x, hx⟩

end Minima

section Separation

variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

def rowMin (p : A → B → Y → ℝ) (i : A) (y : Y) := least (fun j => p i j y)

/-- Two rows differ by a constant across columns. Subtract their minima
to remove it. The minimizing columns need not be unique. -/
theorem same_remainder (r : Rectangles p) (i k : A) (j : B) (y : Y) :
    p i j y - rowMin p i y = p k j y - rowMin p k y := by
  obtain ⟨b, hb⟩ := least_attained (fun t => p i t y)
  obtain ⟨c, hc⟩ := least_attained (fun t => p k t y)
  unfold rowMin
  apply le_antisymm
  · linarith only [r i k j b y, hb, least_le (fun t => p k t y) b]
  · linarith only [r i k j c y, hc, least_le (fun t => p i t y) c]

def remainder (p : A → B → Y → ℝ) (j : B) (y : Y) :=
  let k := Classical.arbitrary A
  p k j y - rowMin p k y

theorem decompose (r : Rectangles p) (i : A) (j : B) (y : Y) :
    p i j y = rowMin p i y + remainder p j y := by
  unfold remainder
  rw [← same_remainder r i]
  ring

theorem rowMin_nonneg (h : Bounds P p) (i : A) (y : Y) : 0 ≤ rowMin p i y := by
  obtain ⟨j, hj⟩ := least_attained (fun t => p i t y)
  exact (h.nonneg i j y).trans_eq hj.symm

theorem remainder_nonneg (p : A → B → Y → ℝ) (j : B) (y : Y) : 0 ≤ remainder p j y :=
  sub_nonneg.mpr (least_le (fun t => p (Classical.arbitrary A) t y) j)

/-- The two maximizing coordinates can be combined in one legal input. -/
theorem joint_capacity (h : Bounds P p) (r : Rectangles p) :
    peak (rowMin p) + peak (remainder p) ≤ 1 := by
  obtain ⟨i, hi⟩ := peak_attained (rowMin p)
  obtain ⟨j, hj⟩ := peak_attained (remainder p)
  rw [hi, hj, ← sum_add_distrib]
  simp_rw [← decompose r]
  exact h.early_le_one i j

def rowAllocation (h : Bounds P p) (r : Rectangles p)
    (lo : peak (rowMin p) ≤ q) (hi : q ≤ 1 - peak (remainder p)) : Allocation p q where
  u := rowMin p
  v := remainder p
  u_nonneg := rowMin_nonneg h
  v_nonneg := remainder_nonneg p
  split := decompose r
  capA i := (le_peak _ i).trans lo
  capB j := (le_peak _ j).trans (by linarith only [hi])

/-- Take the lower endpoint of the book's interval. -/
def sampler (h : Bounds P p) (r : Rectangles p) : Policy A B Y :=
  (rowAllocation h r le_rfl (by linarith only [joint_capacity h r])).implement h

theorem sampler_realizes (h : Bounds P p) (r : Rectangles p) : (sampler h r).Realizes P p :=
  Allocation.realizes _ _

end Separation

/-- On bits one diagonal identity per output suffices. -/
theorem bool_rectangles {p : Bool → Bool → Y → ℝ}
    (d : ∀ y, p false false y + p true true y = p false true y + p true false y) :
    Rectangles p := by
  intro i k j l y
  cases i <;> cases k <;> cases j <;> cases l <;> linarith only [d y]

/-- Chapter 4, Theorem 3, the exact feasible set before price optimization. -/
theorem square_iff (P p : Bool → Bool → Y → ℝ) :
    Attainable P p ↔
      (∀ i j y, 0 ≤ p i j y) ∧
      (∀ i j y, p i j y ≤ P i j y) ∧
      (∀ i j, ∑ y, P i j y = 1) ∧
      (∀ y, p false false y + p true true y = p false true y + p true false y) := by
  constructor
  · rintro ⟨s, rfl, rfl⟩
    exact ⟨s.bounds.nonneg, s.bounds.dominated, s.bounds.mass,
      s.rectangles false true false true⟩
  · rintro ⟨hn, hd, hm, d⟩
    have h : Bounds P p := ⟨hn, hd, hm⟩
    exact ⟨sampler h (bool_rectangles d), sampler_realizes h _⟩

section FiniteRectangles

variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- Two addresses, arbitrary finite nonempty reply alphabets. -/
theorem rectangle_iff (P p : A → B → Y → ℝ) :
    Attainable P p ↔ Bounds P p ∧ Rectangles p := by
  constructor
  · rintro ⟨s, rfl, rfl⟩
    exact ⟨s.bounds, s.rectangles⟩
  · rintro ⟨h, r⟩
    exact ⟨sampler h r, sampler_realizes h r⟩

/-! Sharp bounds for a prescribed first-address probability. The common
mass in the row minima can be moved to B without changing any early event. -/

def common (p : A → B → Y → ℝ) (y : Y) := least (fun i => rowMin p i y)

theorem common_le (p : A → B → Y → ℝ) (i : A) (y : Y) :
    common p y ≤ rowMin p i y := least_le (fun k => rowMin p k y) i

theorem common_nonneg (h : Bounds P p) (y : Y) : 0 ≤ common p y := by
  obtain ⟨i, hi⟩ := least_attained (fun k => rowMin p k y)
  exact (rowMin_nonneg h i y).trans_eq hi.symm

theorem Allocation.forcedB (a : Allocation p q) (r : Rectangles p) (j : B) (y : Y) :
    remainder p j y ≤ a.v j y := by
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨b, hb⟩ := least_attained (fun t => p i t y)
  change rowMin p i y = p i b y at hb
  linarith only [hb, a.split i b y, a.v_nonneg b y, a.split i j y, decompose r i j y]

theorem Allocation.forcedA (a : Allocation p q) (r : Rectangles p) (i : A) (y : Y) :
    rowMin p i y - common p y ≤ a.u i y := by
  obtain ⟨j⟩ := ‹Nonempty B›
  obtain ⟨k, hk⟩ := least_attained (fun t => rowMin p t y)
  change common p y = rowMin p k y at hk
  linarith only [hk, a.split i j y, a.split k j y, a.u_nonneg k y,
    decompose r i j y, decompose r k j y]

theorem Allocation.interval (a : Allocation p q) (r : Rectangles p) :
    peak (rowMin p) - (∑ y, common p y) ≤ q ∧ q ≤ 1 - peak (remainder p) := by
  obtain ⟨i, hi⟩ := peak_attained (rowMin p)
  obtain ⟨j, hj⟩ := peak_attained (remainder p)
  constructor
  · rw [hi, ← sum_sub_distrib]
    exact (sum_le_sum (fun y _ => a.forcedA r i y)).trans (a.capA i)
  · have t := (sum_le_sum (fun y _ => a.forcedB r j y)).trans (a.capB j)
    linarith only [hj, t]

/-- Cut an exact amount from a finite nonnegative measure. -/
theorem portion (c : Y → ℝ) (hc : ∀ y, 0 ≤ c y) (d : ℝ)
    (hd : 0 < d) (hcap : d ≤ ∑ y, c y) :
    ∃ w : Y → ℝ, (∀ y, 0 ≤ w y) ∧ (∀ y, w y ≤ c y) ∧ ∑ y, w y = d := by
  have ht := hd.trans_le hcap
  have hfrac : d / (∑ y, c y) ≤ 1 := (div_le_one ht).mpr hcap
  refine ⟨fun y => d / (∑ z, c z) * c y, fun y =>
    mul_nonneg (div_nonneg hd.le ht.le) (hc y), fun y => ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hfrac (hc y)).trans_eq (one_mul _)
  · rw [← mul_sum, div_mul_cancel₀ _ ht.ne']

theorem allocation_in_interval (h : Bounds P p) (r : Rectangles p)
    (lo : peak (rowMin p) - (∑ y, common p y) ≤ q) (hi : q ≤ 1 - peak (remainder p)) :
    Nonempty (Allocation p q) := by
  by_cases fits : peak (rowMin p) ≤ q
  · exact ⟨rowAllocation h r fits hi⟩
  obtain ⟨w, hw, hc, hwSum⟩ := portion (common p) (common_nonneg h) (peak (rowMin p) - q)
    (by linarith only [fits]) (by linarith only [lo])
  refine ⟨{
    u := fun i y => rowMin p i y - w y
    v := fun j y => remainder p j y + w y
    u_nonneg := fun i y => sub_nonneg.mpr ((hc y).trans (common_le p i y))
    v_nonneg := fun j y => add_nonneg (remainder_nonneg p j y) (hw y)
    split := fun i j y => by rw [decompose r i j y]; ring
    capA := fun i => ?_
    capB := fun j => ?_ }⟩
  · rw [sum_sub_distrib, hwSum]
    linarith only [le_peak (rowMin p) i]
  · rw [sum_add_distrib, hwSum]
    linarith only [le_peak (remainder p) j, joint_capacity h r]

/-- The exact projection onto the root choice. The book uses the smaller
sufficient interval obtained by leaving all of the common mass on A. -/
theorem fixed_interval_iff (P p : A → B → Y → ℝ) (q : ℝ) :
    AtSplit P p q ↔ Bounds P p ∧ Rectangles p ∧
      peak (rowMin p) - (∑ y, common p y) ≤ q ∧ q ≤ 1 - peak (remainder p) := by
  constructor
  · intro hq
    obtain ⟨a⟩ := (fixed_iff.mp hq).2
    obtain ⟨s, hs, _⟩ := hq
    obtain ⟨h, r⟩ := (rectangle_iff P p).mp ⟨s, hs⟩
    exact ⟨h, r, a.interval r⟩
  · rintro ⟨h, r, lo, hi⟩
    exact fixed_iff.mpr ⟨h, allocation_in_interval h r lo hi⟩

end FiniteRectangles

/-- If A is never read first, the early law cannot depend on A. -/
theorem zero_iff [Nonempty A] [Nonempty B] :
    AtSplit P p 0 ↔ Bounds P p ∧ ∀ i k j y, p i j y = p k j y := by
  constructor
  · rintro ⟨s, ⟨rfl, rfl⟩, h⟩
    exact ⟨s.bounds, fun i k j y => by simp only [Policy.early, h.2, zero_mul]⟩
  · rintro ⟨h, e⟩
    obtain ⟨k⟩ := ‹Nonempty A›
    refine fixed_iff.mpr ⟨h, ⟨{
      u := fun _ _ => 0
      v := p k
      u_nonneg := fun _ _ => le_rfl
      v_nonneg := h.nonneg k
      split := fun i j y => by rw [zero_add, e i k]
      capA := fun _ => by simp
      capB := fun j => by rw [sub_zero]; exact h.early_le_one k j }⟩⟩

/-- If A is always read first, the early law cannot depend on B. -/
theorem one_iff [Nonempty A] [Nonempty B] :
    AtSplit P p 1 ↔ Bounds P p ∧ ∀ i j l y, p i j y = p i l y := by
  constructor
  · rintro ⟨s, ⟨rfl, rfl⟩, h⟩
    exact ⟨s.bounds, fun i j l y => by
      simp only [Policy.early, s.fixed_qb h, sub_self, zero_mul]⟩
  · rintro ⟨h, e⟩
    obtain ⟨l⟩ := ‹Nonempty B›
    refine fixed_iff.mpr ⟨h, ⟨{
      u := fun i => p i l
      v := fun _ _ => 0
      u_nonneg := fun i => h.nonneg i l
      v_nonneg := fun _ _ => le_rfl
      split := fun i j y => by rw [add_zero, e i j l]
      capA := fun i => h.early_le_one i l
      capB := fun _ => by simp }⟩⟩

/-! Counterexamples to imposing a fixed root probability. -/

def copyMass (r : ℝ) (i y : Bool) : ℝ := if i = y then r else 0

theorem copyMass_sum (r : ℝ) (i : Bool) : ∑ y, copyMass r i y = r := by
  cases i <;> simp [Fintype.sum_bool, copyMass]

theorem copyMass_nonneg {r : ℝ} (hr : 0 ≤ r) (i y : Bool) : 0 ≤ copyMass r i y := by
  unfold copyMass
  split <;> simp [hr]

/-- With probability r copy A, otherwise copy B. -/
def copyMix (r : ℝ) (i j y : Bool) := copyMass r i y + copyMass (1 - r) j y

/-- Exact one-read delivery forces the root probability, even away from
the deterministic endpoints. The two off-diagonal outputs force both caps. -/
theorem copyMix_fixed_iff {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) (q : ℝ) :
    AtSplit (copyMix r) (copyMix r) q ↔ q = r := by
  rw [fixed_iff]
  constructor
  · rintro ⟨_, ⟨a⟩⟩
    have e00 := a.split false false true
    have e11 := a.split true true false
    have e0 := a.split false true false
    have e1 := a.split false true true
    have ca := a.capA false
    have cb := a.capB true
    simp only [Fintype.sum_bool] at ca cb
    simp [copyMix, copyMass] at e00 e11 e0 e1
    linarith only [ca, cb, e00, e11, e0, e1, a.u_nonneg false true, a.u_nonneg true false,
      a.v_nonneg false true, a.v_nonneg true false]
  · rintro rfl
    have hn := copyMass_nonneg lo
    have ht := copyMass_nonneg (sub_nonneg.mpr hi)
    refine ⟨⟨fun i j y => add_nonneg (hn i y) (ht j y), fun _ _ _ => le_rfl, ?_⟩,
      ⟨⟨copyMass q, copyMass (1 - q), hn, ht, fun _ _ _ => rfl,
        fun i => (copyMass_sum _ i).le, fun j => (copyMass_sum _ j).le⟩⟩⟩
    intro i j
    unfold copyMix
    rw [sum_add_distrib, copyMass_sum, copyMass_sum]
    ring

theorem fixed_counterexample {r q : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) (hne : q ≠ r) :
    Attainable (copyMix r) (copyMix r) ∧ ¬ AtSplit (copyMix r) (copyMix r) q := by
  obtain ⟨s, hs, _⟩ := (copyMix_fixed_iff lo hi r).mpr rfl
  exact ⟨⟨s, hs⟩, fun h => hne ((copyMix_fixed_iff lo hi q).mp h)⟩

/-! A single private random tape. A finite seed with arbitrary real weights
selects a complete deterministic decision tree before the input is observed.
No independence is imposed on the decisions of a given tree. -/

/-- A finite seed space with a deterministic decoding into X. -/
structure Draw (X : Type) where
  Seed : Type
  [finite : Fintype Seed]
  law : Law Seed
  decode : Seed → X

attribute [instance] Draw.finite

namespace Draw

variable {Z T : Type}

def mean (d : Draw X) (f : X → ℝ) : ℝ := ∑ k, d.law.prob k * f (d.decode k)

def sample [Fintype X] (w : Law X) : Draw X := ⟨X, w, id⟩

theorem mean_const (d : Draw X) (c : ℝ) : d.mean (fun _ => c) = c := by
  unfold mean
  rw [← sum_mul, Law.mass, one_mul]

theorem mean_add (d : Draw X) (f g : X → ℝ) :
    d.mean (fun x => f x + g x) = d.mean f + d.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sum (d : Draw X) (f : X → Y → ℝ) :
    (∑ y, d.mean (fun x => f x y)) = d.mean (fun x => ∑ y, f x y) := by
  unfold mean
  rw [sum_comm]
  simp only [mul_sum]

theorem mean_mono (d : Draw X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    d.mean f ≤ d.mean g :=
  sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h _) (d.law.nonneg k))

/-- Independent seeds are needed only to build a witness in the converse. -/
def pair (d : Draw X) (e : Draw Z) (combine : X → Z → T) : Draw T where
  Seed := d.Seed × e.Seed
  law := {
    prob := fun k => d.law.prob k.1 * e.law.prob k.2
    nonneg := fun k => mul_nonneg (d.law.nonneg _) (e.law.nonneg _)
    mass := by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, Law.mass, mul_one] }
  decode k := combine (d.decode k.1) (e.decode k.2)

theorem mean_pair (d : Draw X) (e : Draw Z) (combine : X → Z → T) (f : T → ℝ) :
    (d.pair e combine).mean f = d.mean (fun x => e.mean (fun z => f (combine x z))) := by
  change (∑ k : d.Seed × e.Seed,
    d.law.prob k.1 * e.law.prob k.2 * f (combine (d.decode k.1) (e.decode k.2))) = _
  rw [Fintype.sum_prod_type]
  simp only [mean, mul_sum, mul_assoc]

/-- Supply all possible replies with a pre-drawn decision table.
Only the indicated marginals are asserted or used. -/
theorem table {I : Type} [Fintype I] [Nonempty X] (d : I → Draw X) :
    ∃ t : Draw (I → X), ∀ i (f : X → ℝ), t.mean (fun v => f (v i)) = (d i).mean f := by
  classical
  suffices ∀ s : Finset I, ∃ t : Draw (I → X), ∀ i ∈ s, ∀ f : X → ℝ,
      t.mean (fun v => f (v i)) = (d i).mean f by
    obtain ⟨t, ht⟩ := this univ
    exact ⟨t, fun i => ht i (mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨Unit, Law.point (), fun _ _ => Classical.arbitrary X⟩,
      fun i hi => by simp at hi⟩
  | @insert i s _ ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(d i).pair t (fun x v => Function.update v i x), ?_⟩
    intro j hj f
    rw [mean_pair]
    by_cases h : j = i
    · subst j
      simp only [Function.update_same, mean_const]
    · simp only [Function.update_noteq h, mean_const]
      exact ht j ((mem_insert.mp hj).resolve_left h) f

end Draw

/-- The Boolean in an outcome records whether the other address was read. -/
structure Continuation (B Y : Type) where
  stop : Option Y
  finish : B → Y

def Continuation.run (c : Continuation B Y) (j : B) : Bool × Y :=
  match c.stop with
  | some y => (false, y)
  | none => (true, c.finish j)

structure Tree (A B Y : Type) where
  first : Y ⊕ Bool
  onA : A → Continuation B Y
  onB : B → Continuation A Y

def Tree.run (t : Tree A B Y) (i : A) (j : B) : Bool × Y :=
  match t.first with
  | .inl y => (false, y)
  | .inr false => (t.onA i).run j
  | .inr true => (t.onB j).run i

open Classical in
def hit (y z : Y) : ℝ := if y = z then 1 else 0

def delivered (y : Y) (out : Bool × Y) := hit y out.2

def stopped (y : Y) (out : Bool × Y) : ℝ := if out.1 then 0 else hit y out.2

/-- Events on one common seed space, evaluated separately at every input. -/
def TapeRealizes (d : Draw (Tree A B Y)) (P p : A → B → Y → ℝ) : Prop :=
  (∀ i j y, d.mean (fun t => delivered y (t.run i j)) = P i j y) ∧
  (∀ i j y, d.mean (fun t => stopped y (t.run i j)) = p i j y)

theorem stopped_bounds (y : Y) (o : Bool × Y) :
    0 ≤ stopped y o ∧ stopped y o ≤ delivered y o := by
  rcases o with ⟨(_ | _), z⟩ <;> by_cases h : y = z <;>
    simp [stopped, delivered, hit, h]

theorem delivered_sum (o : Bool × Y) : ∑ y, delivered y o = 1 := by
  classical
  simp [delivered, hit]

theorem Continuation.stopped_eq (c : Continuation B Y) (j : B) (y : Y) :
    stopped y (c.run j) = Option.elim c.stop 0 (hit y) := by
  cases h : c.stop <;> simp [Continuation.run, h, stopped]

theorem Tree.early_rectangle (t : Tree A B Y) (y : Y) (i k : A) (j l : B) :
    stopped y (t.run i j) + stopped y (t.run k l) =
      stopped y (t.run i l) + stopped y (t.run k j) := by
  rcases h : t.first with _ | (_ | _) <;> simp only [Tree.run, h, Continuation.stopped_eq]
  ring

theorem tape_necessary {d : Draw (Tree A B Y)} (h : TapeRealizes d P p) :
    Bounds P p ∧ Rectangles p := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j y
    rw [← h.2, ← d.mean_const 0]
    exact d.mean_mono (fun t => (stopped_bounds _ (t.run i j)).1)
  · intro i j y
    rw [← h.1, ← h.2]
    exact d.mean_mono (fun t => (stopped_bounds _ (t.run i j)).2)
  · intro i j
    simp_rw [← h.1 i j, Draw.mean_sum, delivered_sum, Draw.mean_const]
  · intro i k j l y
    simp only [← h.2, ← Draw.mean_add]
    exact congrArg d.mean (funext (fun t => t.early_rectangle y i k j l))

def readAgain (out : Bool × Y) : ℝ := if out.1 then 1 else 0

theorem TapeRealizes.price_eq {d : Draw (Tree A B Y)} (h : TapeRealizes d P p)
    (i : A) (j : B) :
    d.mean (fun t => readAgain (t.run i j)) = 1 - ∑ y, p i j y := by
  have partition (o : Bool × Y) : (∑ y, stopped y o) + readAgain o = 1 := by
    rcases o with ⟨(_ | _), z⟩
    · simpa only [stopped, readAgain, Bool.false_eq_true, if_false, add_zero, delivered]
        using delivered_sum (false, z)
    · simp [stopped, readAgain]
  apply eq_sub_of_add_eq'
  simp only [← h.2, Draw.mean_sum, ← Draw.mean_add, partition, Draw.mean_const]

/-! Compile the local kernels into a single finite random tree. The test
function f observes both the delivery time and the delivered symbol. -/

theorem Law.nonempty (w : Law Y) : Nonempty Y := by
  by_contra h
  letI : IsEmpty Y := not_nonempty_iff.mp h
  have t := w.mass
  simp at t

theorem draw_continuation [Fintype B] [Nonempty Y]
    (step : Law (Option Y)) (last : B → Law Y) :
    ∃ d : Draw (Continuation B Y), ∀ j (f : Bool × Y → ℝ),
      d.mean (fun c => f (c.run j)) =
        step.prob none * (∑ y, (last j).prob y * f (true, y)) +
          ∑ y, step.prob (some y) * f (false, y) := by
  obtain ⟨t, ht⟩ := Draw.table (fun j => Draw.sample (last j))
  refine ⟨(Draw.sample step).pair t Continuation.mk, ?_⟩
  intro j f
  rw [Draw.mean_pair]
  change (∑ z, step.prob z * t.mean (fun v => f ((Continuation.mk z v).run j))) = _
  rw [Fintype.sum_option]
  simp only [Continuation.run, Draw.mean_const]
  rw [ht j (fun y => f (true, y))]
  rfl

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem Policy.compile (s : Policy A B Y) :
    ∃ d : Draw (Tree A B Y),
      (∀ g : Y ⊕ Bool → ℝ, d.mean (fun t => g t.first) = ∑ z, s.start.prob z * g z) ∧
      ∀ i j (f : Bool × Y → ℝ),
      d.mean (fun t => f (t.run i j)) =
        (∑ y, s.early i j y * f (false, y)) +
        (∑ y, (s.ab i * (s.lastAB i j).prob y + s.ba j * (s.lastBA j i).prob y) *
          f (true, y)) := by
  letI : Nonempty Y :=
    (s.lastAB (Classical.arbitrary A) (Classical.arbitrary B)).nonempty
  letI : Nonempty (Continuation A Y) := ⟨⟨none, fun _ => Classical.arbitrary Y⟩⟩
  letI : Nonempty (Continuation B Y) := ⟨⟨none, fun _ => Classical.arbitrary Y⟩⟩
  choose dA hA using fun i => draw_continuation (s.afterA i) (s.lastAB i)
  choose dB hB using fun j => draw_continuation (s.afterB j) (s.lastBA j)
  obtain ⟨tA, htA⟩ := Draw.table dA
  obtain ⟨tB, htB⟩ := Draw.table dB
  refine ⟨(Draw.sample s.start).pair (tA.pair tB Prod.mk)
    (fun z v => Tree.mk z v.1 v.2), ?_, ?_⟩
  · intro g
    simp only [Draw.mean_pair, Draw.mean_const]
    rfl
  intro i j f
  rw [Draw.mean_pair]
  change (∑ z, s.start.prob z * (tA.pair tB Prod.mk).mean
    (fun v => f ((Tree.mk z v.1 v.2).run i j))) = _
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [Tree.run, Draw.mean_pair, Draw.mean_const]
  rw [htA i (fun c => f (c.run j)), htB j (fun c => f (c.run i)), hA, hB]
  simp only [early, ab, ba, blind, qa, qb, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

theorem sum_hit (w : Y → ℝ) (y : Y) : ∑ z, w z * hit y z = w y := by
  classical
  simp [hit]

theorem Policy.to_tape (s : Policy A B Y) :
    ∃ d : Draw (Tree A B Y), TapeRealizes d s.total s.early ∧
      ∀ g : Y ⊕ Bool → ℝ, d.mean (fun t => g t.first) = ∑ z, s.start.prob z * g z := by
  obtain ⟨d, hroot, h⟩ := s.compile
  refine ⟨d, ⟨?_, ?_⟩, hroot⟩
  · intro i j y
    rw [h i j (delivered y)]
    simp only [delivered, sum_hit, total]
  · intro i j y
    rw [h i j (stopped y)]
    simp [stopped, sum_hit]

theorem private_tape_iff (P p : A → B → Y → ℝ) :
    (∃ d : Draw (Tree A B Y), TapeRealizes d P p) ↔ Bounds P p ∧ Rectangles p := by
  constructor
  · rintro ⟨d, h⟩
    exact tape_necessary h
  · intro hr
    obtain ⟨s, rfl, rfl⟩ := (rectangle_iff P p).mpr hr
    obtain ⟨d, hd, _⟩ := s.to_tape
    exact ⟨d, hd⟩

theorem square_tape_iff (P p : Bool → Bool → Y → ℝ) :
    (∃ d : Draw (Tree Bool Bool Y), TapeRealizes d P p) ↔
      (∀ i j y, 0 ≤ p i j y) ∧
      (∀ i j y, p i j y ≤ P i j y) ∧
      (∀ i j, ∑ y, P i j y = 1) ∧
      (∀ y, p false false y + p true true y = p false true y + p true false y) := by
  rw [private_tape_iff, ← rectangle_iff, square_iff]

/-! The fixed-budget obstruction survives arbitrary correlations on the tape. -/

/-- Equality of the root law against every real test function. In particular
the tape has no positive probability of a blind output. -/
def TapeFixed (d : Draw (Tree A B Y)) (q : ℝ) : Prop :=
  ∀ g : Y ⊕ Bool → ℝ, d.mean (fun t => g t.first) =
    q * g (.inr false) + (1 - q) * g (.inr true)

/-- Book any blind output to A, as in Policy.absorb. -/
def toA : Y ⊕ Bool → ℝ := Sum.elim (fun _ => 1) (fun b => if b then 0 else 1)

theorem toA_bounds (z : Y ⊕ Bool) : 0 ≤ toA z ∧ 0 ≤ 1 - toA z := by
  rcases z with _ | (_ | _) <;> simp [toA]

/-- On a fixed tape one can fill in the unobserved reply arbitrarily. -/
theorem Tree.split_stop (t : Tree A B Y) (i i₀ : A) (j j₀ : B) (y : Y) :
    stopped y (t.run i j) =
      toA t.first * stopped y (t.run i j₀) +
      (1 - toA t.first) * stopped y (t.run i₀ j) := by
  rcases h : t.first with _ | (_ | _) <;>
    simp [Tree.run, h, Continuation.stopped_eq, toA]

theorem tape_cap (d : Draw (Tree A B Y)) (g : Y ⊕ Bool → ℝ) (hg : ∀ z, 0 ≤ g z)
    (i : A) (j : B) :
    (∑ y, d.mean (fun t => g t.first * stopped y (t.run i j))) ≤
      d.mean (fun t => g t.first) := by
  rw [Draw.mean_sum]
  apply d.mean_mono
  intro t
  rw [← mul_sum]
  have hs := sum_le_sum (s := univ) (fun y _ => (stopped_bounds y (t.run i j)).2)
  rw [delivered_sum] at hs
  exact (mul_le_mul_of_nonneg_left hs (hg _)).trans_eq (mul_one _)

theorem tape_fixed_iff (P p : A → B → Y → ℝ) (q : ℝ) :
    (∃ d : Draw (Tree A B Y), TapeRealizes d P p ∧ TapeFixed d q) ↔ AtSplit P p q := by
  constructor
  · rintro ⟨d, h, hq⟩
    let i₀ := Classical.arbitrary A
    let j₀ := Classical.arbitrary B
    refine fixed_iff.mpr ⟨(tape_necessary h).1, ⟨{
      u := fun i y => d.mean (fun t => toA t.first * stopped y (t.run i j₀))
      v := fun j y => d.mean (fun t => (1 - toA t.first) * stopped y (t.run i₀ j))
      u_nonneg := fun i y => ?_
      v_nonneg := fun j y => ?_
      split := fun i j y => ?_
      capA := fun i => ?_
      capB := fun j => ?_ }⟩⟩
    · rw [← d.mean_const 0]
      exact d.mean_mono (fun t => mul_nonneg (toA_bounds _).1 (stopped_bounds _ _).1)
    · rw [← d.mean_const 0]
      exact d.mean_mono (fun t => mul_nonneg (toA_bounds _).2 (stopped_bounds _ _).1)
    · rw [← h.2, ← Draw.mean_add]
      exact congrArg d.mean (funext (fun t => t.split_stop i i₀ j j₀ y))
    · apply (tape_cap d toA (fun z => (toA_bounds z).1) i j₀).trans_eq
      rw [hq toA]
      simp [toA]
    · apply (tape_cap d (fun z => 1 - toA z) (fun z => (toA_bounds z).2) i₀ j).trans_eq
      rw [hq (fun z => 1 - toA z)]
      simp [toA]
  · rintro ⟨s, ⟨rfl, rfl⟩, hs⟩
    obtain ⟨d, hd, hr⟩ := s.to_tape
    refine ⟨d, hd, fun g => ?_⟩
    rw [hr, Fintype.sum_sum_type, Fintype.sum_bool]
    change (∑ y, s.blind y * g (.inl y)) +
      (s.qb * g (.inr true) + s.qa * g (.inr false)) = _
    simp only [hs.1, zero_mul, sum_const_zero, zero_add, hs.2, s.fixed_qb hs, add_comm]

#print axioms square_iff
#print axioms sampler_realizes
#print axioms Policy.price_eq
#print axioms absorb_blind
#print axioms rectangle_iff
#print axioms joint_capacity
#print axioms fixed_iff
#print axioms fixed_interval_iff
#print axioms zero_iff
#print axioms one_iff
#print axioms copyMix_fixed_iff
#print axioms fixed_counterexample
#print axioms Policy.compile
#print axioms square_tape_iff
#print axioms private_tape_iff
#print axioms tape_fixed_iff
#print axioms TapeRealizes.price_eq

end SquareFlow
