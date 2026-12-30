import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Fresh purchases, strict-prices §3. All probabilities and charges are real. -/

open Finset
open scoped BigOperators
noncomputable section
namespace StPrior

variable {I Z K Y W : Type} [Fintype Z] [Fintype K] [Fintype Y] [Fintype W]

/-- A finite lottery, allowing unused names. -/
structure Law (Z : Type) [Fintype Z] where
  w : Z → ℝ
  pos : ∀ z, 0 ≤ w z
  total : ∑ z, w z = 1

/-- Fair reply weights and posterior sign means. -/
structure Item (Z : Type) [Fintype Z] extends Law Z where
  z : Z → ℝ
  bound : ∀ j, |z j| ≤ 1
  centered : ∑ j, w j * z j = 0

def Item.v (D : Item Z) := ∑ j, D.w j * |D.z j|

def Item.row (D : Item Z) (s : ℝ) (j : Z) := D.w j * (1 + s * D.z j)

theorem unit_mul {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem Item.row_nonneg (D : Item Z) {s : ℝ} (hs : |s| ≤ 1) (j : Z) :
    0 ≤ D.row s j := by
  apply mul_nonneg (D.pos _)
  linarith [(abs_le.mp (unit_mul hs (D.bound j))).1]

theorem Item.row_total (D : Item Z) (s : ℝ) : ∑ j, D.row s j = 1 := by
  simp only [row, mul_add, mul_one, mul_left_comm (D.w _) s, sum_add_distrib,
    ← mul_sum, D.centered, D.total, mul_zero, add_zero]

/-- The half-sum and half-difference of the two probabilities of reaching a node. -/
structure Mass where
  f : ℝ
  b : ℝ
  valid : |b| ≤ f

namespace Mass

def root : Mass := ⟨1, 0, by simp⟩

theorem nn (m : Mass) : 0 ≤ m.f := (abs_nonneg _).trans m.valid

def atMean (m : Mass) (s : ℝ) := m.f + s * m.b

theorem atMean_bounds (m : Mass) {s : ℝ} (hs : |s| ≤ 1) :
    0 ≤ m.atMean s ∧ m.atMean s ≤ 2 * m.f := by
  have h : |s * m.b| ≤ m.f := by
    rw [abs_mul]
    exact (mul_le_mul hs m.valid (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  unfold atMean
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

def split (m : Mass) (L : Law K) (k : K) : Mass where
  f := L.w k * m.f
  b := L.w k * m.b
  valid := by
    rw [abs_mul, abs_of_nonneg (L.pos k)]
    exact mul_le_mul_of_nonneg_left m.valid (L.pos k)

theorem split_abs (m : Mass) (L : Law K) (k : K) :
    |(m.split L k).b| = L.w k * |m.b| := by
  simp only [split, abs_mul, abs_of_nonneg (L.pos k)]

theorem split_total (m : Mass) (L : Law K) :
    ∑ k, (m.split L k).f = m.f := by
  simp only [split, ← sum_mul, L.total, one_mul]

theorem split_abs_total (m : Mass) (L : Law K) :
    ∑ k, |(m.split L k).b| = |m.b| := by
  simp only [split_abs, ← sum_mul, L.total, one_mul]

def reply (m : Mass) (D : Item Z) (j : Z) : Mass where
  f := D.w j * (m.f + m.b * D.z j)
  b := D.w j * (m.b + m.f * D.z j)
  valid := by
    rw [abs_mul, abs_of_nonneg (D.pos j)]
    apply mul_le_mul_of_nonneg_left _ (D.pos j)
    have hb := abs_le.mp m.valid
    have hz := abs_le.mp (D.bound j)
    apply abs_le.mpr
    constructor
    · linarith [mul_nonneg (show 0 ≤ m.f + m.b by linarith) (show 0 ≤ 1 + D.z j by linarith)]
    · linarith [mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hz.2)]

theorem reply_at (m : Mass) (D : Item Z) (j : Z) {s : ℝ} (hs : |s| = 1) :
    (m.reply D j).atMean s = m.atMean s * D.row s j := by
  rcases (abs_eq zero_le_one).mp hs with rfl | rfl <;>
    simp only [atMean, reply, Item.row] <;> ring

theorem reply_total (m : Mass) (D : Item Z) :
    ∑ j, (m.reply D j).f = m.f := by
  simp only [reply, mul_add, mul_left_comm (D.w _) m.b, sum_add_distrib,
    ← sum_mul, ← mul_sum, D.centered, D.total, mul_zero, one_mul, add_zero]

/-- Chord bound at fixed sign of the past. The linear term cancels under the fair law. -/
theorem chord (m : Mass) {z : ℝ} (hz : |z| ≤ 1) :
    |m.b + m.f * z| ≤ |m.b| + m.b * z + (m.f - |m.b|) * |z| := by
  have t := abs_le.mp hz
  have u := sub_nonneg.mpr m.valid
  have h : |m.b + |m.b| * z| = |m.b| + m.b * z := by
    rcases le_total 0 m.b with hb | hb
    · rw [abs_of_nonneg hb, abs_of_nonneg (by
        linarith [mul_nonneg hb (show 0 ≤ 1 + z by linarith)] : 0 ≤ m.b + m.b * z)]
    · rw [abs_of_nonpos hb, abs_of_nonpos (by
        linarith [mul_nonneg (neg_nonneg.mpr hb) (sub_nonneg.mpr t.2)] :
          m.b + -m.b * z ≤ 0)]
      ring
  calc
    _ = |(m.b + |m.b| * z) + (m.f - |m.b|) * z| := by congr 1; ring
    _ ≤ _ := by
      simpa only [h, abs_mul, abs_of_nonneg u] using
        abs_add_le (m.b + |m.b| * z) ((m.f - |m.b|) * z)

/-- Equation (2) in mass units, including histories of zero mass. -/
theorem gain (m : Mass) (D : Item Z) :
    ∑ j, |(m.reply D j).b| ≤ |m.b| + (m.f - |m.b|) * D.v := by
  calc
    _ ≤ ∑ j, D.w j * (|m.b| + m.b * D.z j + (m.f - |m.b|) * |D.z j|) := by
      apply sum_le_sum
      intro j _
      simp only [reply, abs_mul, abs_of_nonneg (D.pos j)]
      exact mul_le_mul_of_nonneg_left (m.chord (D.bound j)) (D.pos j)
    _ = _ := by
      simp only [Item.v, mul_add, mul_left_comm (D.w _) m.b,
        mul_left_comm (D.w _) (m.f - |m.b|), sum_add_distrib, ← sum_mul, ← mul_sum,
        D.centered, D.total, mul_zero, add_zero, one_mul]

/-- Reverse triangle bound used to pay for repeat purchases. -/
theorem cover (m : Mass) (D : Item Z) :
    m.f * D.v ≤ |m.b| + ∑ j, |(m.reply D j).b| := by
  calc
    _ ≤ ∑ j, D.w j * (|m.b| + |m.b + m.f * D.z j|) := by
      rw [Item.v, mul_sum]
      apply sum_le_sum
      intro j _
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (D.pos j)
      have h := abs_add_le (-m.b) (m.b + m.f * D.z j)
      simpa only [neg_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg m.nn] using h
    _ = _ := by
      simp only [reply, abs_mul, abs_of_nonneg (D.pos _), mul_add _ |m.b|,
        sum_add_distrib, ← sum_mul, D.total, one_mul]

end Mass

/-- Total variation for the two conditional rows. -/
def tv (u v : Y → ℝ) := ∑ y, |(u y - v y) / 2|

theorem Item.tv_rows (D : Item Z) : tv (D.row 1) (D.row (-1)) = D.v := by
  apply sum_congr rfl
  intro j _
  rw [show (D.row 1 j - D.row (-1) j) / 2 = D.w j * D.z j by unfold row; ring,
    abs_mul, abs_of_nonneg (D.pos j)]

/-- A zero predictive factor also annihilates the numerator. -/
theorem posterior_cancel {x z : ℝ} (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    (1 + x * z) * |(x + z) / (1 + x * z)| = |x + z| := by
  have hp := (abs_le.mp (unit_mul hx hz)).1
  have hn : 0 ≤ 1 + x * z := by linarith
  by_cases h : 1 + x * z = 0
  · have hu := abs_le_one_iff_mul_self_le_one.mp hx
    have hv := abs_le_one_iff_mul_self_le_one.mp hz
    have hh : x + z = 0 := by nlinarith [sq_nonneg (x + z)]
    simp [hh]
  · rw [abs_div, abs_of_nonneg hn, mul_div_cancel₀ _ h]

theorem posterior_gain (D : Item Z) {x : ℝ} (hx : |x| ≤ 1) :
    (∑ j, D.row x j * |(x + D.z j) / (1 + x * D.z j)|) - |x| =
      (∑ j, D.w j * |x + D.z j|) - |x| ∧
    (∑ j, D.w j * |x + D.z j|) - |x| ≤ (1 - |x|) * D.v := by
  constructor
  · simp only [Item.row, mul_assoc, posterior_cancel hx (D.bound _)]
  · apply sub_le_iff_le_add'.mpr
    simpa only [Mass.reply, one_mul, abs_mul, abs_of_nonneg (D.pos _)] using
      (Mass.gain ⟨1, x, hx⟩ D)

/-- The weight removed from the original maximizing sign. -/
def weight (U e : ℝ) := e / (U + e)
def prior (U e s : ℝ) := (1 - weight U e) * s
def coeff (L U e : ℝ) := weight U e * (L + e)

theorem weight_bounds {U e : ℝ} (hU : 0 ≤ U) (he : 0 < e) :
    0 < weight U e ∧ weight U e ≤ 1 := by
  have hd : 0 < U + e := by linarith
  exact ⟨div_pos he hd, (div_le_iff hd).mpr (by linarith)⟩

theorem prior_bound {U e s : ℝ} (hU : 0 ≤ U) (he : 0 < e) (hs : |s| = 1) :
    |prior U e s| ≤ 1 := by
  obtain ⟨h, h'⟩ := weight_bounds hU he
  rw [prior, abs_mul, hs, mul_one, abs_of_nonneg (sub_nonneg.mpr h')]
  linarith

/-- Equation (4), generalized to any lower price ratio L, including zero. -/
theorem prior_margin (m : Mass) {s p v e L U : ℝ} (hs : |s| = 1)
    (he : 0 < e) (hU : 0 ≤ U) (hl : L * v ≤ p) (hu : p ≤ U * v) :
    let q := p + e * v
    let gap := m.atMean (prior U e s) * q - m.atMean s * p - e * ((m.f - |m.b|) * v)
    gap = e * |m.b| * v + s * m.b * (e * v - weight U e * q) ∧
      coeff L U e * |m.b| * v ≤ gap := by
  intro q gap
  have h : gap = e * |m.b| * v + s * m.b * (e * v - weight U e * q) := by
    dsimp only [gap, q, Mass.atMean, prior]
    ring
  refine ⟨h, ?_⟩
  have hw := (weight_bounds hU he).1.le
  have hq : 0 ≤ e * v - weight U e * q := by
    have hmul : weight U e * (U + e) = e :=
      div_mul_cancel₀ _ (by linarith : U + e ≠ 0)
    have hm := mul_le_mul_of_nonneg_left (add_le_add_left hu (e * v)) hw
    dsimp only [q]
    linarith only [hm, congrArg (· * v) hmul]
  have hlow : coeff L U e * v ≤ weight U e * q := by
    dsimp only [coeff, q]
    linarith only [mul_le_mul_of_nonneg_left hl hw]
  have hb : -|m.b| ≤ s * m.b := by
    have hsb := neg_le_abs (s * m.b)
    rw [abs_mul, hs, one_mul] at hsb
    linarith
  rw [h]
  linarith only [mul_le_mul_of_nonneg_right hb hq,
    mul_le_mul_of_nonneg_left hlow (abs_nonneg m.b)]

structure Menu (I Z : Type) [Fintype Z] where
  item : I → Item Z
  p : I → ℝ

def Menu.q (M : Menu I Z) (e : ℝ) (i : I) := M.p i + e * (M.item i).v

/-- Uniform witnesses, independent of the policy. Null names need no gap. -/
structure Bounds (M : Menu I Z) (a d L U : ℝ) : Prop where
  apos : 0 < a
  dpos : 0 < d
  Lnn : 0 ≤ L
  Unn : 0 ≤ U
  info : ∀ i, a ≤ (M.item i).v
  gap : ∀ i j, 0 < (M.item i).w j → d ≤ |(M.item i).z j|
  lower : ∀ i, L * (M.item i).v ≤ M.p i
  upper : ∀ i, M.p i ≤ U * (M.item i).v

/-- Private coins cost nothing. A stop can include a stochastic map to the
preliminary output Y. All three alphabets of branches and outputs are finite. -/
inductive Tree (I Z K Y : Type) [Fintype K] [Fintype Y] where
  | stop (out : Law Y)
  | coin (mix : Law K) (next : K → Tree I Z K Y)
  | buy (i : I) (next : Z → Tree I Z K Y)

abbrev Charge (I : Type) := Bool → I → ℝ
abbrev Reward (I : Type) := Bool → I → Mass → ℝ

/-- The flag records whether some earlier purchase occurred. -/
def flat (p : I → ℝ) : Charge I := fun _ i => p i
def discounted (p : I → ℝ) (ω : ℝ) : Charge I :=
  fun paid i => p i - ω * (if paid then 1 else 0)
def priced (s : ℝ) (c : Charge I) : Reward I := fun paid i m => m.atMean s * c paid i
def growth (M : Menu I Z) : Reward I := fun _ i m => (m.f - |m.b|) * (M.item i).v
def before : Reward I := fun _ _ m => |m.b|
def repeatMass : Reward I := fun paid _ m => if paid then m.f else 0

namespace Tree

variable (M : Menu I Z)

/-- Conditional expected sum, evaluated using the actual row at each purchase. -/
def cost (s : ℝ) (c : Charge I) : Tree I Z K Y → Bool → ℝ
  | .stop _, _ => 0
  | .coin l t, b => ∑ k, l.w k * cost s c (t k) b
  | .buy i t, b => c b i + ∑ j, (M.item i).row s j * cost s c (t j) true

/-- Sum of local mass contributions, with the two reach probabilities kept together. -/
def tally (r : Reward I) : Tree I Z K Y → Bool → Mass → ℝ
  | .stop _, _, _ => 0
  | .coin l t, b, m => ∑ k, tally r (t k) b (m.split l k)
  | .buy i t, b, m => r b i m + ∑ j, tally r (t j) true (m.reply (M.item i) j)

def terminal (g : Law Y → Mass → ℝ) : Tree I Z K Y → Mass → ℝ
  | .stop l, m => g l m
  | .coin l t, m => ∑ k, terminal g (t k) (m.split l k)
  | .buy i t, m => ∑ j, terminal g (t j) (m.reply (M.item i) j)

theorem tally_cost {s : ℝ} (hs : |s| = 1) (c : Charge I) (t : Tree I Z K Y)
    (b : Bool) (m : Mass) :
    t.tally M (priced s c) b m = m.atMean s * t.cost M s c b := by
  induction t generalizing b m with
  | stop => simp [tally, cost]
  | coin l t ih =>
    simp only [tally, cost, ih, mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [Mass.atMean, Mass.split]
    ring
  | buy i t ih =>
    simp only [tally, cost, ih, Mass.reply_at _ _ _ hs, priced, mul_add, mul_sum, mul_assoc]

theorem tally_mono {g h : Reward I} (H : ∀ b i m, g b i m ≤ h b i m)
    (t : Tree I Z K Y) (b : Bool) (m : Mass) :
    t.tally M g b m ≤ t.tally M h b m := by
  induction t generalizing b m with
  | stop => exact le_rfl
  | coin l t ih => exact sum_le_sum fun k _ => ih k b _
  | buy i t ih => exact add_le_add (H b i m) (sum_le_sum fun j _ => ih j true _)

theorem tally_linear (g h : Reward I) (u v : ℝ)
    (t : Tree I Z K Y) (b : Bool) (m : Mass) :
    t.tally M (fun b i m => u * g b i m + v * h b i m) b m =
      u * t.tally M g b m + v * t.tally M h b m := by
  induction t generalizing b m with
  | stop => simp [tally]
  | coin l t ih => simp only [tally, ih, sum_add_distrib, mul_sum]
  | buy i t ih =>
    simp only [tally, ih, sum_add_distrib, mul_sum, mul_add]
    ring

theorem tally_nonneg {g : Reward I} (H : ∀ b i m, 0 ≤ g b i m)
    (t : Tree I Z K Y) (b : Bool) (m : Mass) :
    0 ≤ t.tally M g b m := by
  induction t generalizing b m with
  | stop => exact le_rfl
  | coin l t ih => exact sum_nonneg fun k _ => ih k b _
  | buy i t ih => exact add_nonneg (H b i m) (sum_nonneg fun j _ => ih j true _)

/-- Total variation with the complete leaf history retained. -/
def full (t : Tree I Z K Y) (m : Mass) := t.terminal M (fun _ n => |n.b|) m

theorem telescope (t : Tree I Z K Y) (b : Bool) (m : Mass) :
    t.full M m ≤ |m.b| + t.tally M (growth M) b m := by
  unfold full
  induction t generalizing b m with
  | stop => simp [terminal, tally]
  | coin l t ih =>
    simp only [terminal, tally]
    have h := sum_le_sum (s := univ) fun k _ => ih k b (m.split l k)
    rwa [sum_add_distrib, m.split_abs_total] at h
  | buy i t ih =>
    simp only [terminal, tally, growth]
    have h := sum_le_sum (s := univ) fun j _ => ih j true (m.reply (M.item i) j)
    rw [sum_add_distrib] at h
    rw [← add_assoc]
    exact h.trans (add_le_add (m.gain (M.item i)) le_rfl)

/-- With paid = false, the fair mass of paths with at least two future
purchases. With paid = true, only one more purchase is needed. -/
def hit : Tree I Z K Y → Bool → Mass → ℝ
  | .stop _, _, _ => 0
  | .coin l t, b, m => ∑ k, hit (t k) b (m.split l k)
  | .buy i t, b, m =>
      if b then m.f else ∑ j, hit (t j) true (m.reply (M.item i) j)

variable {M} {a d L U e : ℝ}

/-- After the first purchase the potential f - |b| pays for a possible last step.
No extra term for a free coin or for stopping. -/
theorem pay_tail (B : Bounds M a d L U) (t : Tree I Z K Y) (m : Mass) :
    a * t.tally M repeatMass true m ≤
      2 * t.tally M before true m + (m.f - |m.b|) := by
  induction t generalizing m with
  | stop => simpa [tally] using sub_nonneg.mpr m.valid
  | coin l t ih =>
    have h := sum_le_sum (s := univ) fun k _ => ih k (m.split l k)
    rw [sum_add_distrib, sum_sub_distrib, m.split_total, m.split_abs_total,
      ← mul_sum, ← mul_sum] at h
    exact h
  | buy i t ih =>
    have h := sum_le_sum (s := univ) fun j _ => ih j (m.reply (M.item i) j)
    rw [sum_add_distrib, sum_sub_distrib, m.reply_total, ← mul_sum, ← mul_sum] at h
    simp only [tally, repeatMass, before, if_true]
    linarith only [h, m.cover (M.item i), mul_le_mul_of_nonneg_left (B.info i) m.nn]

theorem pay_hit (B : Bounds M a d L U) (t : Tree I Z K Y) (b : Bool) (m : Mass) :
    a * t.tally M repeatMass b m ≤ 2 * t.tally M before b m + t.hit M b m := by
  induction t generalizing b m with
  | stop => simp [tally, hit]
  | coin l t ih =>
    have h := sum_le_sum (s := univ) fun k _ => ih k b (m.split l k)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
    exact h
  | buy i t ih =>
    cases b
    · have h := sum_le_sum (s := univ) fun j _ => ih j true (m.reply (M.item i) j)
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
      simp only [tally, repeatMass, before, hit, Bool.false_eq_true, if_false]
      linarith only [h, abs_nonneg m.b]
    · apply (pay_tail B (.buy i t) m).trans
      simp only [hit, if_true]
      exact add_le_add le_rfl (sub_le_self _ (abs_nonneg _))

/-- Before a second purchase only coins could have intervened since the first.
Its posterior thus still has magnitude at least d on positive mass paths. -/
theorem hit_bound (B : Bounds M a d L U) (t : Tree I Z K Y) (b : Bool) (m : Mass)
    (h : if b then d * m.f ≤ |m.b| else m.b = 0) :
    d * t.hit M b m ≤ t.tally M before b m := by
  induction t generalizing b m with
  | stop => simp [hit, tally]
  | coin l t ih =>
    rw [hit, tally, mul_sum]
    apply sum_le_sum
    intro k _
    apply ih
    cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at *
    · simp [Mass.split, h]
    · rw [Mass.split_abs]
      change d * (l.w k * m.f) ≤ _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h (l.pos k)
  | buy i t ih =>
    cases b
    · simp only [hit, tally, before, Bool.false_eq_true, if_false, mul_sum] at h ⊢
      rw [h, abs_zero, zero_add]
      apply sum_le_sum
      intro j _
      apply ih
      simp only [if_true, Mass.reply, h, zero_mul, zero_add, add_zero, abs_mul,
        abs_of_nonneg ((M.item i).pos j), abs_of_nonneg m.nn]
      rcases ((M.item i).pos j).eq_or_lt with hw | hw
      · rw [← hw, zero_mul, zero_mul, mul_zero]
      · rw [mul_comm d, ← mul_assoc _ m.f]
        exact mul_le_mul_of_nonneg_left (B.gap i j hw) (mul_nonneg ((M.item i).pos j) m.nn)
    · simp only [hit, if_true, tally] at h ⊢
      exact h.trans (le_add_of_nonneg_right (sum_nonneg fun j _ =>
        tally_nonneg M (g := before) (fun _ _ _ => abs_nonneg _) (t j) true _))

/-- Equation (5), with the intermediate probability retained. -/
theorem accounting (B : Bounds M a d L U) (t : Tree I Z K Y) :
    let R := t.tally M repeatMass false Mass.root
    let A := t.tally M before false Mass.root
    let H := t.hit M false Mass.root
    a * R ≤ 2 * A + H ∧ 2 * A + H ≤ (2 + 1 / d) * A := by
  intro R A H
  refine ⟨pay_hit B t false Mass.root, ?_⟩
  have h : d * H ≤ A := hit_bound B t false Mass.root rfl
  have h' : H ≤ A / d := (le_div_iff B.dpos).mpr ((mul_comm H d).le.trans h)
  rw [add_mul, one_div, inv_mul_eq_div]
  exact add_le_add le_rfl h'

/-- Conditional expectation at the root, where either sign has reach one. -/
theorem conditional {s : ℝ} (hs : |s| = 1) (c : Charge I) (t : Tree I Z K Y) :
    t.tally M (priced s c) false Mass.root = t.cost M s c false := by
  rw [tally_cost M hs]
  simp [Mass.atMean, Mass.root]

/-- Mixture is performed on path masses. Multiplying one-step mixed rows
instead would draw a fresh hidden sign at each step. -/
theorem mixture (c : ℝ) (r : Charge I) (t : Tree I Z K Y) :
    t.tally M (priced c r) false Mass.root =
      (1 + c) / 2 * t.cost M 1 r false + (1 - c) / 2 * t.cost M (-1) r false := by
  have h : priced c r = fun b i m =>
      (1 + c) / 2 * priced 1 r b i m + (1 - c) / 2 * priced (-1) r b i m := by
    funext b i m
    unfold priced Mass.atMean
    ring
  rw [h, tally_linear, conditional (by simp : |(1 : ℝ)| = 1),
    conditional (by simp : |(-1 : ℝ)| = 1)]

theorem mixture_le {c : ℝ} (hc : |c| ≤ 1) (r : Charge I) (t : Tree I Z K Y) :
    t.tally M (priced c r) false Mass.root ≤
      max (t.cost M 1 r false) (t.cost M (-1) r false) := by
  rw [mixture]
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  have hp := mul_le_mul_of_nonneg_left
    (le_max_left (t.cost M 1 r false) (t.cost M (-1) r false))
    (show 0 ≤ (1 + c) / 2 by linarith)
  have hn := mul_le_mul_of_nonneg_left
    (le_max_right (t.cost M 1 r false) (t.cost M (-1) r false))
    (show 0 ≤ (1 - c) / 2 by linarith)
  linarith only [hp, hn]

/-- A repeat costs at most twice its fair mass under any one prior. -/
theorem discount_bound {c ω : ℝ} (hc : |c| ≤ 1) (hω : 0 ≤ ω) (q : I → ℝ)
    (t : Tree I Z K Y) :
    t.tally M (priced c (flat q)) false Mass.root -
      2 * ω * t.tally M repeatMass false Mass.root ≤
        t.tally M (priced c (discounted q ω)) false Mass.root := by
  have h : ∀ b i m, 1 * priced c (flat q) b i m + -(2 * ω) * repeatMass b i m ≤
      priced c (discounted q ω) b i m := by
    intro b i m
    cases b <;> simp only [priced, flat, discounted, repeatMass, if_true,
      Bool.false_eq_true, if_false] <;>
      linarith only [mul_le_mul_of_nonneg_left (m.atMean_bounds hc).2 hω]
  have k := tally_mono M h t false Mass.root
  rwa [tally_linear, one_mul, neg_mul, ← sub_eq_add_neg] at k

/-- Variation of complete histories is covered by either conditional variation bill. -/
theorem per_sign {s : ℝ} (hs : |s| = 1) (t : Tree I Z K Y) :
    t.full M Mass.root ≤ t.cost M s (flat (fun i => (M.item i).v)) false := by
  rw [← conditional hs]
  have h := t.telescope M false Mass.root
  simp only [Mass.root, abs_zero, zero_add] at h
  apply h.trans
  apply tally_mono
  intro _ i m
  apply mul_le_mul_of_nonneg_right
  · have ht := neg_le_abs (s * m.b)
    rw [abs_mul, hs, one_mul] at ht
    unfold Mass.atMean
    linarith
  · exact sum_nonneg fun j _ => mul_nonneg ((M.item i).pos j) (abs_nonneg _)

/-- Summing (4), comparing the original sign bill to the new prior bill. -/
theorem shifted (B : Bounds M a d L U) (he : 0 < e)
    {s : ℝ} (hs : |s| = 1) (t : Tree I Z K Y) :
    t.cost M s (flat M.p) false + e * t.full M Mass.root +
      coeff L U e * a * t.tally M before false Mass.root ≤
        t.tally M (priced (prior U e s) (flat (M.q e))) false Mass.root := by
  have h : ∀ b i m,
      1 * (1 * priced s (flat M.p) b i m + e * growth M b i m) +
        (coeff L U e * a) * before b i m ≤
      priced (prior U e s) (flat (M.q e)) b i m := by
    intro b i m
    have hk := mul_nonneg (weight_bounds B.Unn he).1.le (add_nonneg B.Lnn he.le)
    have h1 := (prior_margin m hs he B.Unn (B.lower i) (B.upper i)).2
    have h2 := mul_le_mul_of_nonneg_left (B.info i) (mul_nonneg hk (abs_nonneg m.b))
    simp only [priced, flat, growth, before, Menu.q, coeff] at h1 ⊢
    linarith only [h1, h2]
  have k := tally_mono M h t false Mass.root
  rw [tally_linear, tally_linear, one_mul, one_mul, conditional hs] at k
  have ht := t.telescope M false Mass.root
  rw [show Mass.root.b = 0 from rfl, abs_zero, zero_add] at ht
  exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht he.le)) le_rfl).trans k

end Tree

/-- Slack per fair repeat and a uniform discount per conditional repeat. -/
def slack (a d L U e : ℝ) := coeff L U e * a * a / (2 + 1 / d)
def omega (a d L U e : ℝ) := min (e * a / 2) (slack a d L U e / 2)

variable {M : Menu I Z} {a d L U e : ℝ}

theorem Bounds.rate (B : Bounds M a d L U) (he : 0 < e) :
    0 < omega a d L U e ∧ ∀ i, omega a d L U e ≤ M.q e i / 2 := by
  have ha := B.apos
  have hd := B.dpos
  have hl := B.Lnn
  have hu := B.Unn
  constructor
  · unfold omega slack coeff weight
    exact lt_min (by positivity) (by positivity)
  · intro i
    apply (min_le_left _ _).trans
    have hp := (mul_nonneg hl (ha.le.trans (B.info i))).trans (B.lower i)
    unfold Menu.q
    linarith only [hp, mul_le_mul_of_nonneg_left (B.info i) he.le]

namespace Tree

theorem slack_bound (B : Bounds M a d L U) (he : 0 < e) (t : Tree I Z K Y) :
    2 * omega a d L U e * t.tally M repeatMass false Mass.root ≤
      slack a d L U e * t.tally M repeatMass false Mass.root ∧
    slack a d L U e * t.tally M repeatMass false Mass.root ≤
      coeff L U e * a * t.tally M before false Mass.root := by
  have h0 : 0 ≤ t.tally M repeatMass false Mass.root := by
    apply tally_nonneg
    intro b i m
    cases b <;> simp [repeatMass, m.nn]
  constructor
  · apply mul_le_mul_of_nonneg_right _ h0
    unfold omega
    linarith only [min_le_right (e * a / 2) (slack a d L U e / 2)]
  · have hh := (accounting B t).1.trans (accounting B t).2
    have hd := B.dpos
    have hk : 0 ≤ coeff L U e * a :=
      mul_nonneg (mul_nonneg (weight_bounds B.Unn he).1.le (add_nonneg B.Lnn he.le)) B.apos.le
    rw [slack, div_mul_eq_mul_div, div_le_iff (show 0 < 2 + 1 / d by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh hk]

/-- Explicit original maximizing sign. No maximizing property for the shifted
bill or for the discounted bill is required. -/
theorem worst_sign (t : Tree I Z K Y) :
    ∃ s : ℝ, |s| = 1 ∧ max (t.cost M 1 (flat M.p) false) (t.cost M (-1) (flat M.p) false)
      = t.cost M s (flat M.p) false := by
  rcases le_total (t.cost M 1 (flat M.p) false) (t.cost M (-1) (flat M.p) false) with h | h
  · exact ⟨-1, by simp, max_eq_right h⟩
  · exact ⟨1, by simp, max_eq_left h⟩

/-- Stronger history form of (3). The sole price premise is sequential
closure for this policy at the unshifted prices. -/
theorem strict_history (B : Bounds M a d L U) (he : 0 < e) (t : Tree I Z K Y)
    {P : ℝ} (closed : P ≤
      max (t.cost M 1 (flat M.p) false) (t.cost M (-1) (flat M.p) false)) :
    let r := discounted (M.q e) (omega a d L U e)
    P + e * t.full M Mass.root ≤ max (t.cost M 1 r false) (t.cost M (-1) r false) := by
  intro r
  obtain ⟨s, hs, hmax⟩ := worst_sign (M := M) t
  rw [hmax] at closed
  have hc := prior_bound B.Unn he hs
  apply le_trans _ (mixture_le hc r t)
  apply le_trans _ (discount_bound hc (B.rate he).1.le (M.q e) t)
  have hs' := slack_bound B he t
  linarith only [closed, shifted B he hs t, hs'.1.trans hs'.2]


end Tree

/-- Forgetting a finite tag can only contract total variation. -/
theorem tv_sum (u v : K → Y → ℝ) :
    tv (fun y => ∑ k, u k y) (fun y => ∑ k, v k y) ≤ ∑ k, tv (u k) (v k) := by
  unfold tv
  rw [sum_comm (s := (univ : Finset K))]
  apply sum_le_sum
  intro y _
  rw [← sum_sub_distrib, sum_div]
  exact abs_sum_le_sum_abs _ _

def post (k : Y → Law W) (u : Y → ℝ) (w : W) := ∑ y, u y * (k y).w w

theorem tv_split (l : Law Y) (p n : ℝ) :
    tv (fun y => p * l.w y) (fun y => n * l.w y) = |(p - n) / 2| := by
  unfold tv
  simp only [← sub_mul, mul_div_right_comm (p - n) _ 2, abs_mul,
    abs_of_nonneg (l.pos _), ← mul_sum, l.total, mul_one]

theorem tv_post (k : Y → Law W) (u v : Y → ℝ) :
    tv (post k u) (post k v) ≤ tv u v := by
  apply (tv_sum (fun y w => u y * (k y).w w) (fun y w => v y * (k y).w w)).trans
  simp only [tv_split]
  exact le_rfl

theorem post_law (k : Y → Law W) {u : Y → ℝ}
    (hu : (∀ y, 0 ≤ u y) ∧ ∑ y, u y = 1) :
    (∀ w, 0 ≤ post k u w) ∧ ∑ w, post k u w = 1 := by
  constructor
  · exact fun w => sum_nonneg fun y _ => mul_nonneg (hu.1 y) ((k y).pos w)
  · unfold post
    rw [sum_comm]
    simp only [← mul_sum, Law.total, mul_one, hu.2]

namespace Tree

variable (M)

/-- Distribution at the preliminary coarsening. This recursion uses conditional
rows, independently of the mass accounting above. -/
def output (s : ℝ) : Tree I Z K Y → Y → ℝ
  | .stop l, y => l.w y
  | .coin l t, y => ∑ k, l.w k * output s (t k) y
  | .buy i t, y => ∑ j, (M.item i).row s j * output s (t j) y

theorem output_law {s : ℝ} (hs : |s| = 1) (t : Tree I Z K Y) :
    (∀ y, 0 ≤ t.output M s y) ∧ ∑ y, t.output M s y = 1 := by
  induction t with
  | stop l => exact ⟨l.pos, l.total⟩
  | coin l t ih =>
    constructor
    · exact fun y => sum_nonneg fun k _ => mul_nonneg (l.pos k) ((ih k).1 y)
    · simp only [output]
      rw [sum_comm]
      simp only [← mul_sum, (ih _).2, mul_one, l.total]
  | buy i t ih =>
    constructor
    · exact fun y => sum_nonneg fun j _ =>
        mul_nonneg ((M.item i).row_nonneg hs.le j) ((ih j).1 y)
    · simp only [output]
      rw [sum_comm]
      simp only [← mul_sum, (ih _).2, mul_one, Item.row_total]

theorem coarsen (t : Tree I Z K Y) (m : Mass) :
    tv (fun y => m.atMean 1 * t.output M 1 y)
       (fun y => m.atMean (-1) * t.output M (-1) y) ≤ t.full M m := by
  unfold full
  induction t generalizing m with
  | stop l =>
    simp only [output, tv_split, terminal]
    rw [show (m.atMean 1 - m.atMean (-1)) / 2 = m.b by unfold Mass.atMean; ring]
  | coin l t ih =>
    simp only [output, mul_sum, terminal]
    apply (tv_sum (fun k y => m.atMean 1 * (l.w k * (t k).output M 1 y))
      (fun k y => m.atMean (-1) * (l.w k * (t k).output M (-1) y))).trans
    apply sum_le_sum
    intro k _
    have hs : ∀ s, (m.split l k).atMean s = m.atMean s * l.w k := by
      intro s
      simp only [Mass.atMean, Mass.split]
      ring
    simpa only [hs, mul_assoc] using ih k (m.split l k)
  | buy i t ih =>
    simp only [output, mul_sum, terminal]
    apply (tv_sum (fun j y => m.atMean 1 * ((M.item i).row 1 j * (t j).output M 1 y))
      (fun j y => m.atMean (-1) * ((M.item i).row (-1) j * (t j).output M (-1) y))).trans
    apply sum_le_sum
    intro j _
    simpa only [Mass.reply_at _ _ _ (by simp : |(1 : ℝ)| = 1),
      Mass.reply_at _ _ _ (by simp : |(-1 : ℝ)| = 1), mul_assoc] using
      ih j (m.reply (M.item i) j)

def loss (t : Tree I Z K Y) :=
  t.full M Mass.root - tv (t.output M 1) (t.output M (-1))

theorem loss_nonneg (t : Tree I Z K Y) : 0 ≤ t.loss M := by
  apply sub_nonneg.mpr
  simpa only [Mass.atMean, Mass.root, mul_zero, add_zero, one_mul] using
    t.coarsen M Mass.root

/-- Equation (3). P is evaluated on the final experiment, after an arbitrary
private channel. The loss is charged only through the preliminary coarsening. -/
theorem strict_price (B : Bounds M a d L U) (he : 0 < e) (t : Tree I Z K Y)
    (k : Y → Law W) (P : (W → ℝ) → (W → ℝ) → ℝ)
    (closed : P (post k (t.output M 1)) (post k (t.output M (-1))) ≤
      max (t.cost M 1 (flat M.p) false) (t.cost M (-1) (flat M.p) false)) :
    let u := post k (t.output M 1)
    let v := post k (t.output M (-1))
    let r := discounted (M.q e) (omega a d L U e)
    P u v + e * tv u v + e * t.loss M ≤
      max (t.cost M 1 r false) (t.cost M (-1) r false) := by
  intro u v _
  apply le_trans _ (strict_history B he t closed)
  have h : tv u v ≤ tv (t.output M 1) (t.output M (-1)) := tv_post k _ _
  unfold loss
  linarith only [mul_le_mul_of_nonneg_left h he.le]

end Tree

/-- A finite, nonempty menu supplies all uniform constants. Both price ratios
may be zero. Minima over replies are taken only on their support. -/
theorem Menu.constants [Fintype I] [Nonempty I] (M : Menu I Z)
    (hp : ∀ i, 0 ≤ M.p i)
    (hz : ∀ i j, 0 < (M.item i).w j → (M.item i).z j ≠ 0) :
    ∃ a d L U, Bounds M a d L U ∧ ((∀ i, 0 < M.p i) → 0 < L) := by
  let S := univ.filter (fun x : I × Z => 0 < (M.item x.1).w x.2)
  have hs : S.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    by_contra h
    have hw : ∀ j, (M.item i).w j = 0 := by
      intro j
      apply le_antisymm _ ((M.item i).pos j)
      exact le_of_not_gt fun hj => h ⟨(i,j), mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    have ht := (M.item i).total
    simp [hw] at ht
  obtain ⟨x, hx, hmin⟩ := exists_min_image S (fun x => |(M.item x.1).z x.2|) hs
  let d := |(M.item x.1).z x.2|
  have hd : 0 < d := abs_pos.mpr (hz _ _ (mem_filter.mp hx).2)
  have gap : ∀ i j, 0 < (M.item i).w j → d ≤ |(M.item i).z j| :=
    fun i j h => hmin (i, j) (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hv : ∀ i, 0 < (M.item i).v := by
    intro i
    apply hd.trans_le
    calc
      d = ∑ j, (M.item i).w j * d := by rw [← sum_mul, (M.item i).total, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        rcases ((M.item i).pos j).eq_or_lt with h | h
        · simp [← h]
        · exact mul_le_mul_of_nonneg_left (gap i j h) h.le
  let ratio := fun i => M.p i / (M.item i).v
  obtain ⟨l, _, hl⟩ := exists_min_image univ ratio univ_nonempty
  obtain ⟨u, _, hu⟩ := exists_max_image univ ratio univ_nonempty
  obtain ⟨i, _, hi⟩ := exists_min_image univ (fun i => (M.item i).v) univ_nonempty
  refine ⟨(M.item i).v, d, ratio l, ratio u, ?_, fun h => div_pos (h l) (hv l)⟩
  exact ⟨hv i, hd, div_nonneg (hp l) (hv l).le, div_nonneg (hp u) (hv u).le,
    fun j => hi j (mem_univ j), gap, fun j => (le_div_iff (hv j)).mp (hl j (mem_univ j)),
    fun j => (div_le_iff (hv j)).mp (hu j (mem_univ j))⟩

namespace Tree

variable (M)

/-- Evaluate once at stopping, carrying the actual purchase count and
undiscounted spend down the tree. Natural subtraction truncates at zero. -/
def settle (s : ℝ) (q : I → ℝ) (ω : ℝ) : Tree I Z K Y → ℕ → ℝ → ℝ
  | .stop _, n, x => x - ω * ((n - 1 : ℕ) : ℝ)
  | .coin l t, n, x => ∑ k, l.w k * settle s q ω (t k) n x
  | .buy i t, n, x =>
      ∑ j, (M.item i).row s j * settle s q ω (t j) (n + 1) (x + q i)

theorem settle_aux (s : ℝ) (q : I → ℝ) (ω : ℝ) (t : Tree I Z K Y) (n : ℕ) (x : ℝ) :
    t.settle M s q ω n x =
      x - ω * ((n - 1 : ℕ) : ℝ) + t.cost M s (discounted q ω) (decide (0 < n)) := by
  induction t generalizing n x with
  | stop => simp [settle, cost]
  | coin l t ih =>
    simp only [settle, cost, ih, mul_add, sum_add_distrib, ← sum_mul, l.total, one_mul]
  | buy i t ih =>
    simp only [settle, cost, ih, Nat.succ_sub_one,
      mul_add, sum_add_distrib, ← sum_mul, Item.row_total, one_mul]
    cases n <;> simp [discounted] <;> ring

theorem settle_eq (s : ℝ) (q : I → ℝ) (ω : ℝ) (t : Tree I Z K Y) :
    t.settle M s q ω 0 0 = t.cost M s (discounted q ω) false := by
  simp [settle_aux]

/-- Zero spend with a unit bonus per repeat counts (N-1)₊ at the leaf. -/
theorem fair_repeats (t : Tree I Z K Y) :
    t.tally M repeatMass false Mass.root =
      (t.settle M 1 (fun _ => 0) (-1) 0 0 + t.settle M (-1) (fun _ => 0) (-1) 0 0) / 2 := by
  have h : (repeatMass : Reward I) = priced 0 (discounted (fun _ => 0) (-1)) := by
    funext b i m
    cases b <;> simp [repeatMass, priced, Mass.atMean, discounted]
  rw [h, mixture, settle_eq, settle_eq]
  ring

end Tree

/-- One discount works simultaneously for all finite depths, coin spaces,
coarsenings and output alphabets. No lower bound on the original prices. -/
theorem strict_menu [Fintype I] [Nonempty I] (M : Menu I Z)
    (hp : ∀ i, 0 ≤ M.p i)
    (hz : ∀ i j, 0 < (M.item i).w j → (M.item i).z j ≠ 0) (he : 0 < e) :
    ∃ ω : ℝ, 0 < ω ∧ (∀ i, ω ≤ M.q e i / 2) ∧
      ∀ {K Y W : Type} [Fintype K] [Fintype Y] [Fintype W]
        (t : Tree I Z K Y) (k : Y → Law W) (P : (W → ℝ) → (W → ℝ) → ℝ),
        let u := post k (t.output M 1)
        let v := post k (t.output M (-1))
        P u v ≤ max (t.cost M 1 (flat M.p) false) (t.cost M (-1) (flat M.p) false) →
        P u v + e * tv u v + e * t.loss M ≤
          max (t.settle M 1 (M.q e) ω 0 0) (t.settle M (-1) (M.q e) ω 0 0) := by
  obtain ⟨a, d, L, U, B, _⟩ := M.constants hp hz
  refine ⟨omega a d L U e, (B.rate he).1, (B.rate he).2, ?_⟩
  intro K Y W _ _ _ t k P _ _ h
  rw [Tree.settle_eq, Tree.settle_eq]
  exact Tree.strict_price M B he t k P h

/-! Two obstructions in one two-purchase family. All original prices vanish.
The first item has posterior means +x, -x, +1, -1, each on a named quarter.
Only the +x name triggers a fresh revelation. -/
namespace Obstruction

abbrev Name := Bool × Bool

def test (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) : Item Name where
  w _ := 1 / 4
  pos _ := by norm_num
  total := by norm_num [Name, Fintype.sum_prod_type, Fintype.sum_bool]
  z j := (if j.2 then 1 else -1) * (if j.1 then x else 1)
  bound := by
    rintro ⟨b, c⟩
    cases b <;> cases c <;> simp [abs_of_nonneg hx.1, hx.2]
  centered := by
    simp [Name, Fintype.sum_prod_type, Fintype.sum_bool]

def menu (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) : Menu Bool Name where
  item i := if i then test 1 ⟨zero_le_one, le_rfl⟩ else test x hx
  p _ := 0

def point (b : Bool) : Law Bool where
  w y := if y = b then 1 else 0
  pos y := by by_cases hy : y = b <;> simp [hy]
  total := by cases b <;> simp [Fintype.sum_bool]

def exampleTree : Tree Bool Name Unit Bool :=
  .buy false fun j =>
    if j.1 && j.2 then .buy true (fun k => .stop (point k.2))
    else .stop (point j.2)

variable {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)

theorem informative :
    (test x hx).v = (1 + x) / 2 := by
  simp [Item.v, test, Name, Fintype.sum_prod_type, Fintype.sum_bool, abs_of_nonneg hx.1]
  ring

theorem support_gap (h : 0 < x) : ∀ i j, 0 < ((menu x hx).item i).w j →
    ((menu x hx).item i).z j ≠ 0 := by
  rintro i ⟨b, c⟩ _
  cases i <;> cases b <;> cases c <;> simp [menu, test, h.ne']

theorem zero_bill (s : ℝ) :
    exampleTree.cost (menu x hx) s (flat (menu x hx).p) false = 0 := by
  simp [exampleTree, Tree.cost, flat, menu, Name, Fintype.sum_prod_type, Fintype.sum_bool]

theorem bill (s e ω : ℝ) :
    exampleTree.cost (menu x hx) s (discounted ((menu x hx).q e) ω) false =
      e * ((1 + x) / 2) + (1 + s * x) / 4 * (e - ω) := by
  simp [exampleTree, Tree.cost, discounted, Menu.q, menu, informative,
    Name, Fintype.sum_prod_type, Fintype.sum_bool, Item.row]
  simp [test]
  ring_nf
  simp

theorem separation :
    tv (exampleTree.output (menu x hx) 1) (exampleTree.output (menu x hx) (-1)) =
      (3 + x) / 4 := by
  have h (b : Bool) :
      (exampleTree.output (menu x hx) 1 b - exampleTree.output (menu x hx) (-1) b) / 2 =
        (if b then 1 else -1) * ((3 + x) / 8) := by
    cases b <;> simp [exampleTree, Tree.output, point, menu, test, Item.row,
      Name, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring
  simp only [tv, Fintype.sum_bool, h, abs_mul, abs_neg, abs_one, one_mul,
    abs_of_nonneg (show 0 ≤ (3 + x) / 8 by linarith [hx.1])]
  norm_num
  ring

/-- For 0 < x < 1 the minus sign maximizes the old bill (a tie), yet
its new discounted bill cannot even cover the output variation. -/
theorem old_sign_fails (h : 0 < x ∧ x < 1) (e : ℝ) {ω : ℝ} (hω : 0 < ω) :
    let M := menu x hx
    let t := exampleTree
    max (t.cost M 1 (flat M.p) false) (t.cost M (-1) (flat M.p) false) =
      t.cost M (-1) (flat M.p) false ∧
    t.cost M (-1) (discounted (M.q e) ω) false <
      e * tv (t.output M 1) (t.output M (-1)) := by
  simp only [zero_bill, max_self, true_and, bill, separation]
  linarith only [mul_pos (sub_pos.mpr h.2) hω]

/-- At x = 0 the first item still has variation 1/2, but neutral replies
make the strict discount impossible even after maximizing over both signs. -/
theorem neutral_fails (e : ℝ) {ω : ℝ} (hω : 0 < ω) :
    let M := menu 0 ⟨le_rfl, zero_le_one⟩
    let r := discounted (M.q e) ω
    let t := exampleTree
    max (t.cost M 1 r false) (t.cost M (-1) r false) <
      e * tv (t.output M 1) (t.output M (-1)) := by
  simp only [bill, separation, mul_zero, max_self]
  linarith

end Obstruction

/-- The coefficient from the zero-floor argument in §3. -/
theorem zero_floor (a d U e : ℝ) :
    slack a d 0 U e = e ^ 2 * a ^ 2 / ((U + e) * (2 + 1 / d)) := by
  unfold slack coeff weight
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- When prices have a positive ratio floor, the same discount has a
linear lower bound uniform over 0 < e ≤ 1. -/
theorem Bounds.linear_rate (B : Bounds M a d L U) (hl : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → e * c ≤ omega a d L U e := by
  have ha := B.apos
  have hd := B.dpos
  have hu := B.Unn
  let r := L / (U + 1)
  refine ⟨min (a / 2) (r * a * a / (2 + 1 / d) / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro e he he1
  have h : e * r ≤ coeff L U e := by
    have hh : e / (U + 1) ≤ e / (U + e) :=
      div_le_div_of_nonneg_left he.le (by linarith) (by linarith)
    dsimp only [r, coeff, weight]
    rw [← mul_div_assoc, mul_comm e L, mul_div_assoc, mul_comm (e / (U + e))]
    exact mul_le_mul (le_add_of_nonneg_right he.le) hh (by positivity) (by positivity)
  apply le_min
  · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) he.le).trans
    rw [mul_div_assoc]
  · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) he.le).trans
    rw [slack, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ha.le) ha.le)
        (by positivity)) (by positivity)

end StPrior

#print axioms StPrior.posterior_gain
#print axioms StPrior.Mass.cover
#print axioms StPrior.Tree.per_sign
#print axioms StPrior.prior_margin
#print axioms StPrior.Tree.accounting
#print axioms StPrior.Tree.mixture
#print axioms StPrior.Tree.shifted
#print axioms StPrior.Tree.strict_history
#print axioms StPrior.Tree.loss_nonneg
#print axioms StPrior.Tree.strict_price
#print axioms StPrior.Tree.fair_repeats
#print axioms StPrior.strict_menu
#print axioms StPrior.zero_floor
#print axioms StPrior.Bounds.linear_rate
#print axioms StPrior.Obstruction.old_sign_fails
#print axioms StPrior.Obstruction.neutral_fails
