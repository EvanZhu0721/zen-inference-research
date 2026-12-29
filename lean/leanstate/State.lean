import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Two binary addresses and a finite answer alphabet. All numbers are real
probabilities. Branch weights below are unconditional masses. The equivalence
with local randomized decisions is proved before any bounds are used.
-/
noncomputable section
open Finset
namespace StatePrice
variable {Y : Type} [Fintype Y]

/-- Factor even an unreachable node. Its conditional law may be arbitrary. -/
theorem factor [Nonempty Y] (p : Y → ℝ) (m : ℝ)
    (hp : ∀ y, 0 ≤ p y) (hm : ∑ y, p y = m) :
    ∃ q : Y → ℝ, (∀ y, 0 ≤ q y) ∧ ∑ y, q y = 1 ∧ ∀ y, m * q y = p y := by
  classical
  by_cases h : m = 0
  · obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine ⟨fun y => if y₀ = y then 1 else 0, ?_, by simp, ?_⟩
    · intro y
      dsimp only
      split <;> norm_num
    · have z := (sum_eq_zero_iff_of_nonneg (s := univ) (f := p)
        (fun y _ => hp y)).mp (hm.trans h)
      intro y
      simp [h, z y (mem_univ y)]
  · have h0 : 0 ≤ m := hm ▸ sum_nonneg (fun y _ => hp y)
    refine ⟨fun y => p y / m, fun y => div_nonneg (hp y) h0, ?_, ?_⟩
    · rw [← sum_div, hm, div_self h]
    · exact fun y => mul_div_cancel₀ _ h

/-- The arguments of 'finish' are in observation order. -/
structure Arm (Y : Type) where
  first : ℝ
  give : Bool → Y → ℝ
  more : Bool → ℝ
  finish : Bool → Bool → Y → ℝ

structure Plan (Y : Type) where
  free : Y → ℝ
  row : Arm Y
  col : Arm Y

/-- A local kernel uses conditional probabilities at each subsequent node. -/
structure Arm.Kernel (k : Arm Y) : Prop where
  root : 0 ≤ k.first
  stop : ∀ x y, 0 ≤ k.give x y
  query : ∀ x, 0 ≤ k.more x
  answer : ∀ x z y, 0 ≤ k.finish x z y
  split : ∀ x, (∑ y, k.give x y) + k.more x = 1
  endSum : ∀ x z, ∑ y, k.finish x z y = 1

def Arm.flow (k : Arm Y) : Arm Y where
  first := k.first
  give x y := k.first * k.give x y
  more x := k.first * k.more x
  finish x z y := (k.first * k.more x) * k.finish x z y

structure Arm.Valid (a : Arm Y) : Prop where
  root : 0 ≤ a.first
  stop : ∀ x y, 0 ≤ a.give x y
  query : ∀ x, 0 ≤ a.more x
  answer : ∀ x z y, 0 ≤ a.finish x z y
  split : ∀ x, (∑ y, a.give x y) + a.more x = a.first
  endSum : ∀ x z, ∑ y, a.finish x z y = a.more x

structure Plan.Valid (s : Plan Y) : Prop where
  freeNN : ∀ y, 0 ≤ s.free y
  row : s.row.Valid
  col : s.col.Valid
  root : (∑ y, s.free y) + s.row.first + s.col.first = 1

structure Plan.Kernel (s : Plan Y) : Prop where
  freeNN : ∀ y, 0 ≤ s.free y
  row : s.row.Kernel
  col : s.col.Kernel
  root : (∑ y, s.free y) + s.row.first + s.col.first = 1

def Plan.flow (s : Plan Y) : Plan Y := ⟨s.free, s.row.flow, s.col.flow⟩

theorem Arm.Kernel.valid {k : Arm Y} (v : k.Kernel) : k.flow.Valid where
  root := v.root
  stop x y := mul_nonneg v.root (v.stop x y)
  query x := mul_nonneg v.root (v.query x)
  answer x z y := mul_nonneg (mul_nonneg v.root (v.query x)) (v.answer x z y)
  split x := by simp only [flow, ← mul_sum, ← mul_add, v.split, mul_one]
  endSum x z := by simp only [flow, ← mul_sum, v.endSum, mul_one]

theorem Arm.Valid.realize [Nonempty Y] {a : Arm Y} (v : a.Valid) :
    ∃ k : Arm Y, k.Kernel ∧ k.flow = a := by
  let step (x : Bool) : Option Y → ℝ := fun o => o.elim (a.more x) (a.give x)
  have sub (x : Bool) := factor (step x) a.first
    (by rintro (_ | y)
        · exact v.query x
        · exact v.stop x y)
    (by rw [Fintype.sum_option, add_comm]; exact v.split x)
  choose q hq hs he using sub
  choose r hr ht hf using fun x z => factor (a.finish x z) (a.more x)
    (v.answer x z) (v.endSum x z)
  let k : Arm Y := ⟨a.first, fun x y => q x (some y), fun x => q x none, r⟩
  refine ⟨k, ⟨v.root, fun x y => hq x (some y), fun x => hq x none, hr, ?_, ht⟩, ?_⟩
  · intro x
    simpa only [k, Fintype.sum_option, add_comm] using hs x
  · have hmore (x) : a.first * q x none = a.more x := he x none
    have hgive (x y) : a.first * q x (some y) = a.give x y := he x (some y)
    simp only [k, flow, hmore, hgive, hf]

theorem realizable [Nonempty Y] (s : Plan Y) :
    s.Valid ↔ ∃ k : Plan Y, k.Kernel ∧ k.flow = s := by
  constructor
  · intro v
    obtain ⟨r, hr, er⟩ := v.row.realize
    obtain ⟨c, hc, ec⟩ := v.col.realize
    refine ⟨⟨s.free, r, c⟩, ⟨v.freeNN, hr, hc, ?_⟩, ?_⟩
    · exact show (∑ y, s.free y) + r.flow.first + c.flow.first = 1 by
        rw [er, ec]; exact v.root
    · simp only [Plan.flow, er, ec]
  · rintro ⟨k, h, rfl⟩
    exact ⟨h.freeNN, h.row.valid, h.col.valid, h.root⟩

abbrev Table (Y : Type) := Bool → Bool → Y → ℝ
def Plan.law (s : Plan Y) : Table Y := fun i j y =>
  s.free y + s.row.give i y + s.col.give j y +
    s.row.finish i j y + s.col.finish j i y

def Plan.touchI (s : Plan Y) (j : Bool) := s.row.first + s.col.more j
def Plan.touchJ (s : Plan Y) (i : Bool) := s.col.first + s.row.more i
def Plan.cost (s : Plan Y) (i j : Bool) := s.touchI j + s.touchJ i

theorem Plan.Valid.normal {s : Plan Y} (v : s.Valid) (i j : Bool) :
    ∑ y, s.law i j y = 1 := by
  simp only [law, sum_add_distrib, v.row.endSum, v.col.endSum]
  linarith only [v.root, v.row.split i, v.col.split j]

theorem Plan.Valid.positive {s : Plan Y} (v : s.Valid) (i j : Bool) (y : Y) :
    0 ≤ s.law i j y := by
  unfold law
  linarith only [v.freeNN y, v.row.stop i y, v.col.stop j y,
    v.row.answer i j y, v.col.answer j i y]

def peak (t : Bool → Bool → ℝ) :=
  max (max (t false false) (t false true)) (max (t true false) (t true true))

theorem le_peak (t : Bool → Bool → ℝ) (i j : Bool) : t i j ≤ peak t := by
  cases i <;> cases j <;> simp [peak, le_max_iff]

theorem peak_const (c : ℝ) : peak (fun _ _ => c) = c := by simp [peak]

def R (p : Table Y) (i : Bool) (y : Y) := min (p i false y) (p i true y)
def C (p : Table Y) (j : Bool) (y : Y) := min (p false j y) (p true j y)
def common (p : Table Y) (y : Y) := min (R p false y) (R p true y)
def priceI (p : Table Y) (j : Bool) := 1 - ∑ y, C p j y
def priceJ (p : Table Y) (i : Bool) := 1 - ∑ y, R p i y
def separate (p : Table Y) (i j : Bool) := priceI p j + priceJ p i
def capacity (p : Table Y) (i j : Bool) (y : Y) :=
  min (R p i y + C p j y) (p i j y + common p y)
def joint (p : Table Y) (i j : Bool) := 2 - ∑ y, capacity p i j y

/-- Common mass and total variation give the same individual lower bound. -/
theorem overlapTV {f g : Y → ℝ} (hf : ∑ y, f y = 1) (hg : ∑ y, g y = 1) :
    1 - (∑ y, min (f y) (g y)) = (∑ y, |f y - g y|) / 2 := by
  have h (x y : ℝ) : |x - y| = x + y - 2 * min x y := by
    rcases le_total x y with e | e
    · rw [min_eq_left e, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right e, abs_of_nonneg (by linarith)]; ring
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, hf, hg]
  ring

theorem jointExcess (p : Table Y) (i j : Bool) :
    joint p i j = separate p i j +
      ∑ y, max 0 (R p i y + C p j y - (p i j y + common p y)) := by
  have h (x y : ℝ) : min x y = x - max 0 (x - y) := by
    rcases le_total x y with e | e
    · rw [min_eq_left e, max_eq_left (by linarith)]; ring
    · rw [min_eq_right e, max_eq_right (by linarith)]; ring
  have step (y : Y) : capacity p i j y = R p i y + C p j y -
      max 0 (R p i y + C p j y - (p i j y + common p y)) := h _ _
  simp only [joint, step, separate, priceI, priceJ, sum_sub_distrib, sum_add_distrib]
  ring

namespace Plan.Valid
variable {s : Plan Y} (v : s.Valid)

theorem saveRow (i : Bool) (y : Y) : s.free y + s.row.give i y ≤ R s.law i y := by
  have h (j : Bool) : s.free y + s.row.give i y ≤ s.law i j y := by
    unfold law
    linarith only [v.col.stop j y, v.row.answer i j y, v.col.answer j i y]
  exact le_min (h false) (h true)

theorem saveCol (j : Bool) (y : Y) : s.free y + s.col.give j y ≤ C s.law j y := by
  have h (i : Bool) : s.free y + s.col.give j y ≤ s.law i j y := by
    unfold law
    linarith only [v.row.stop i y, v.row.answer i j y, v.col.answer j i y]
  exact le_min (h false) (h true)

theorem boundI (j : Bool) : priceI s.law j ≤ s.touchI j := by
  have h := sum_le_sum (s := univ) (fun y _ => v.saveCol j y)
  rw [sum_add_distrib] at h
  unfold priceI touchI
  linarith only [h, v.root, v.col.split j]

theorem boundJ (i : Bool) : priceJ s.law i ≤ s.touchJ i := by
  have h := sum_le_sum (s := univ) (fun y _ => v.saveRow i y)
  rw [sum_add_distrib] at h
  unfold priceJ touchJ
  linarith only [h, v.root, v.row.split i]

theorem jointCell (i j : Bool) (y : Y) :
    (s.free y + s.row.give i y) + (s.free y + s.col.give j y) ≤
      capacity s.law i j y := by
  refine le_min (add_le_add (v.saveRow i y) (v.saveCol j y)) ?_
  have h (x) : s.free y ≤ R s.law x y :=
    le_trans (le_add_of_nonneg_right (v.row.stop x y)) (v.saveRow x y)
  have hf : s.free y ≤ common s.law y := le_min (h false) (h true)
  unfold law at hf ⊢
  linarith only [hf, v.row.answer i j y, v.col.answer j i y]

/-- Equation (1) for an arbitrary finite answer alphabet. -/
theorem jointBound (i j : Bool) : joint s.law i j ≤ s.cost i j := by
  have h := sum_le_sum (s := univ) (fun y _ => v.jointCell i j y)
  simp only [sum_add_distrib] at h
  unfold joint cost touchI touchJ
  linarith only [h, v.root, v.row.split i, v.col.split j]

end Plan.Valid

/-! A binary output. A single construction handles ties and both placements
of the extrema, without scaling by the range or choosing a preferred corner. -/
namespace Binary

abbrev Grid := Bool → Bool → ℝ

def bern (p : Grid) : Table Bool := fun i j y => if y then p i j else 1 - p i j

def vert (p : Grid) := max |p false false - p true false| |p false true - p true true|
def horiz (p : Grid) := max |p false false - p false true| |p true false - p true true|

theorem binaryCost (x y : ℝ) :
    1 - (min x y + min (1 - x) (1 - y)) = |x - y| := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right h, min_eq_left (by linarith), abs_of_nonneg (by linarith)]
    ring

theorem separateAt (p : Grid) (i j : Bool) :
    separate (bern p) i j =
      |p false j - p true j| + |p i false - p i true| := by
  simp [separate, priceI, priceJ, C, R, Fintype.sum_bool, bern, binaryCost]

theorem peakAdd (u v : Bool → ℝ) :
    peak (fun i j => u j + v i) = max (u false) (u true) + max (v false) (v true) := by
  simp only [peak, max_add_add_right, max_add_add_left]

theorem worstSeparate (p : Grid) :
    peak (separate (bern p)) = vert p + horiz p := by
  simp_rw [show separate (bern p) = (fun i j =>
      |p false j - p true j| + |p i false - p i true|) from
      funext fun i => funext fun j => separateAt p i j]
  exact peakAdd (fun j => |p false j - p true j|) (fun i => |p i false - p i true|)

theorem lower {p : Grid} {s : Plan Bool} (v : s.Valid) (e : s.law = bern p) :
    vert p + horiz p ≤ peak s.cost := by
  rw [← worstSeparate, ← e]
  have h (i j) : separate s.law i j ≤ s.cost i j :=
    add_le_add (v.boundI j) (v.boundJ i)
  exact max_le_max (max_le_max (h _ _) (h _ _)) (max_le_max (h _ _) (h _ _))

theorem existsPeak (p : Grid) : ∃ i j, p i j = peak p := by
  let b (i : Bool) := if p i true ≤ p i false then false else true
  have h (i) : p i (b i) = max (p i false) (p i true) := by
    dsimp only [b]
    split
    · exact (max_eq_left ‹_›).symm
    · exact (max_eq_right (le_of_not_ge ‹_›)).symm
  unfold peak
  rw [← h, ← h]
  rcases le_total (p false (b false)) (p true (b true)) with l | l
  · exact ⟨true, b true, (max_eq_right l).symm⟩
  · exact ⟨false, b false, (max_eq_left l).symm⟩

theorem vertical (p : Grid) (i k j : Bool) : p i j - p k j ≤ vert p := by
  have h : |p false j - p true j| ≤ vert p := by
    cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  cases i <;> cases k <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

theorem horizontal (p : Grid) (i j k : Bool) : p i j - p i k ≤ horiz p := by
  have h : |p i false - p i true| ≤ horiz p := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  cases j <;> cases k <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

/-- A coordinate different from both of two Boolean values forces them equal. -/
theorem two (a b c : Bool) (h : a ≠ b) (k : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Any one-coordinate allocations in these bands leave a feasible two-read
residual. A negative residual would force this cell to be the maximum.
An overfull residual would force it to be the minimum. -/
theorem residual (p : Grid) (l h u v q r : ℝ) (i j a b c d : Bool)
    (el : p a b = l) (eh : p c d = h)
    (vx : ∀ i k j, p i j - p k j ≤ u) (hz : ∀ i j k, p i j - p i k ≤ v)
    (q0 : 0 ≤ q) (q1 : q ≤ h - l - v)
    (r0 : 0 ≤ r) (r1 : r ≤ h - l - u)
    (qr : ∀ z, p i z - l - v ≤ q ∧ q ≤ p i z - l)
    (rc : ∀ z, p z j - l - u ≤ r ∧ r ≤ p z j - l) :
    0 ≤ p i j - l - q - r ∧ p i j - l - q - r ≤ u + v - (h - l) := by
  have span : h - l ≤ u + v := by linarith [vx c a d, hz a d b]
  obtain ⟨qlo, qhi⟩ := qr j
  obtain ⟨rlo, rhi⟩ := rc i
  constructor
  · by_contra bad
    have ia : i ≠ a := by rintro rfl; linarith [(qr b).2]
    have jb : j ≠ b := by rintro rfl; linarith [(rc a).2]
    have ca : c ≠ a := by rintro rfl; linarith [hz c d b]
    have db : d ≠ b := by rintro rfl; linarith [vx c a d]
    have E : p i j = h := by rw [two a i c (Ne.symm ia) (Ne.symm ca),
      two b j d (Ne.symm jb) (Ne.symm db), eh]
    linarith
  · by_contra bad
    have ic : i ≠ c := by rintro rfl; linarith [(qr d).1]
    have jd : j ≠ d := by rintro rfl; linarith [(rc c).1]
    have ca : c ≠ a := by rintro rfl; linarith [hz c d b]
    have db : d ≠ b := by rintro rfl; linarith [vx c a d]
    have E : p i j = l := by rw [two c i a (Ne.symm ic) ca, two d j b (Ne.symm jd) db, el]
    linarith

/-- Success mass of a one-address branch. Its total mass is h-l-w. -/
def share (l h w x y : ℝ) := min (h - l - w) (min x y - l)

theorem shareBands (f : Bool → ℝ) (l h w : ℝ)
    (range : ∀ i, l ≤ f i ∧ f i ≤ h) (size : w ≤ h - l)
    (diff : ∀ i j, f i - f j ≤ w) :
    let q := share l h w (f false) (f true)
    (0 ≤ q ∧ q ≤ h - l - w) ∧ ∀ i, f i - l - w ≤ q ∧ q ≤ f i - l := by
  dsimp only [share]
  have lo := le_min (range false).1 (range true).1
  refine ⟨⟨le_min (by linarith) (by linarith), min_le_left _ _⟩, ?_⟩
  intro i
  constructor
  · have t : f i - w ≤ min (f false) (f true) :=
      le_min (by linarith [diff i false]) (by linarith [diff i true])
    exact le_min (by linarith [(range i).2]) (by linarith)
  · have t : min (f false) (f true) ≤ f i := by
      cases i
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact le_trans (min_le_right _ _) (by linarith)

def splitMass (m x : ℝ) (y : Bool) := if y then x else m - x

theorem splitNN {m x : ℝ} (range : 0 ≤ x ∧ x ≤ m) (y : Bool) :
    0 ≤ splitMass m x y := by
  cases y
  · exact sub_nonneg.mpr range.2
  · exact range.1

theorem splitSum (m x : ℝ) : ∑ y, splitMass m x y = m := by
  simp [Fintype.sum_bool, splitMass]

/-- All the two-read mass visits the row first. Both order probabilities
are chosen before observing the input. -/
def sampler (p : Grid) (l h u v : ℝ) : Plan Bool :=
  let q i := share l h v (p i false) (p i true)
  let r j := share l h u (p false j) (p true j)
  let g := u + v - (h - l)
  ⟨splitMass (1 - (h - l)) l,
   ⟨u, fun i => splitMass (h - l - v) (q i), fun _ => g,
    fun i j => splitMass g (p i j - l - q i - r j)⟩,
   ⟨h - l - u, fun j => splitMass (h - l - u) (r j), fun _ => 0,
    fun _ _ _ => 0⟩⟩

theorem samplerLaw (p : Grid) (l h u v : ℝ) : (sampler p l h u v).law = bern p := by
  funext i j y
  cases y <;> simp only [Plan.law, sampler, bern, splitMass, Bool.false_eq_true,
    if_false, if_true] <;> ring

theorem samplerTouch (p : Grid) (l h u v : ℝ) (i j : Bool) :
    (sampler p l h u v).touchI j = u ∧ (sampler p l h u v).touchJ i = v := by
  simp only [sampler, Plan.touchI, Plan.touchJ]
  constructor <;> ring

theorem samplerValid {p : Grid} (prob : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1)
    {l h : ℝ} (range : ∀ i j, l ≤ p i j ∧ p i j ≤ h)
    {a b c d : Bool} (el : p a b = l) (eh : p c d = h) :
    (sampler p l h (vert p) (horiz p)).Valid := by
  have bd (i j k t) : |p i j - p k t| ≤ h - l := by
    rw [abs_le]
    constructor <;> linarith [(range i j).1, (range i j).2, (range k t).1, (range k t).2]
  have hu : vert p ≤ h - l := max_le (bd _ _ _ _) (bd _ _ _ _)
  have hv : horiz p ≤ h - l := max_le (bd _ _ _ _) (bd _ _ _ _)
  have g : 0 ≤ vert p + horiz p - (h - l) := by
    linarith [vertical p c a d, horizontal p a d b]
  have q (i) := shareBands (p i) l h (horiz p) (range i) hv (horizontal p i)
  have r (j) := shareBands (fun i => p i j) l h (vert p) (fun i => range i j) hu
    (fun i k => vertical p i k j)
  have rem (i j) := residual p l h (vert p) (horiz p) _ _ i j a b c d el eh
    (vertical p) (horizontal p) (q i).1.1 (q i).1.2 (r j).1.1 (r j).1.2
    (q i).2 (r j).2
  have unit : 0 ≤ l ∧ l ≤ 1 - (h - l) := by
    constructor <;> linarith [(prob a b).1, (prob c d).2]
  dsimp only [sampler]
  refine ⟨splitNN unit,
    ⟨by linarith [vertical p a a b], fun i => splitNN (q i).1, fun _ => g,
     fun i j => splitNN (rem i j), ?_, fun _ _ => splitSum _ _⟩,
    ⟨sub_nonneg.mpr hu, fun j => splitNN (r j).1, fun _ => le_rfl, fun _ _ _ => le_rfl,
     ?_, by simp⟩, ?_⟩
  · intro i; rw [splitSum]; ring
  · intro j; rw [splitSum, add_zero]
  · rw [splitSum]; ring

/-- Stronger than minimax attainment. Each address is touched with its
own worst required probability on every input. -/
theorem noConflict (p : Grid) (prob : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) :
    (∀ s : Plan Bool, s.Valid → s.law = bern p → peak (separate (bern p)) ≤ peak s.cost) ∧
    ∃ s : Plan Bool, s.Valid ∧ s.law = bern p ∧ peak s.cost = peak (separate (bern p)) ∧
      ∀ i j, s.touchI j = vert p ∧ s.touchJ i = horiz p := by
  rw [worstSeparate]
  refine ⟨fun _ v e => lower v e, ?_⟩
  obtain ⟨a, b, ha⟩ := existsPeak (fun i j => -p i j)
  obtain ⟨c, d, hc⟩ := existsPeak p
  have range (i j) : p a b ≤ p i j ∧ p i j ≤ p c d := by
    have h := le_peak (fun i j => -p i j) i j
    exact ⟨by linarith, by rw [hc]; exact le_peak _ _ _⟩
  let s := sampler p (p a b) (p c d) (vert p) (horiz p)
  have touches (i j) : s.touchI j = vert p ∧ s.touchJ i = horiz p :=
    samplerTouch _ _ _ _ _ _ _
  refine ⟨s, samplerValid prob range rfl rfl, samplerLaw _ _ _ _ _, ?_, touches⟩
  have cost : s.cost = fun _ _ => vert p + horiz p :=
    funext fun i => funext fun j => congrArg₂ (· + ·) (touches i j).1 (touches i j).2
  rw [cost, peak_const]

end Binary

/-! First emit a fair bit. After this visible event, run a fresh plan that
may depend on the bit. The order of addresses need not be fixed. -/
def fairArm (k : Bool → Arm Y) : Arm (Bool × Y) where
  first := ((k true).first + (k false).first) / 2
  give x w := (k w.1).give x w.2 / 2
  more x := ((k true).more x + (k false).more x) / 2
  finish x z w := (k w.1).finish x z w.2 / 2

def emit (s : Bool → Plan Y) : Plan (Bool × Y) where
  free w := (s w.1).free w.2 / 2
  row := fairArm (fun h => (s h).row)
  col := fairArm (fun h => (s h).col)

theorem fairValid {k : Bool → Arm Y} (v : ∀ h, (k h).Valid) : (fairArm k).Valid where
  root := div_nonneg (add_nonneg (v true).root (v false).root) (by norm_num)
  stop x w := div_nonneg ((v w.1).stop x w.2) (by norm_num)
  query x := div_nonneg (add_nonneg ((v true).query x) ((v false).query x)) (by norm_num)
  answer x z w := div_nonneg ((v w.1).answer x z w.2) (by norm_num)
  split x := by
    simp only [fairArm, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_div]
    linarith only [(v true).split x, (v false).split x]
  endSum x z := by
    simp only [fairArm, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_div,
      (v true).endSum, (v false).endSum, add_div]

theorem emitValid {s : Bool → Plan Y} (v : ∀ h, (s h).Valid) : (emit s).Valid where
  freeNN w := div_nonneg ((v w.1).freeNN w.2) (by norm_num)
  row := fairValid (fun h => (v h).row)
  col := fairValid (fun h => (v h).col)
  root := by
    simp only [emit, fairArm, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_div]
    linarith only [(v true).root, (v false).root]

theorem emitLaw (s : Bool → Plan Y) (i j h : Bool) (y : Y) :
    (emit s).law i j (h, y) = (s h).law i j y / 2 := by
  simp only [Plan.law, emit, fairArm]
  ring

theorem emitCost (s : Bool → Plan Y) (i j : Bool) :
    (emit s).cost i j = ((s true).cost i j + (s false).cost i j) / 2 := by
  simp only [Plan.cost, Plan.touchI, Plan.touchJ, emit, fairArm]
  ring

namespace Pair
abbrev Words := Bool × Bool
def sign (i : Bool) : ℝ := if i then 1 else -1
def mean (a b : ℝ) (i j h : Bool) :=
  if i = j then sign i * a else sign h * b
def target (a b : ℝ) : Table Words := fun i j w =>
  (1 + sign w.2 * mean a b i j w.1) / 4

def side (a b t : ℝ) (h : Bool) : Arm Bool where
  first := (a - b) / 2 + t
  give x y := if y = x then (a - b) / 2 + (if x = h then t else 0) else 0
  more x := if x = h then 0 else t
  finish x z y := if y = z then (if x = h then 0 else t) else 0

/-- Select this address first with probability a/2. Stop after copying
it on the copy branch, or when it matches h on the search branch. -/
def search (a b : ℝ) (h : Bool) := side a b (b / 2) h

def second (a b : ℝ) (h : Bool) : Plan Bool :=
  ⟨fun _ => (1 - a) / 2, search a b h, search a b h⟩

variable {a b : ℝ}

theorem sideValid (ba : b ≤ a) {t : ℝ} (ht : 0 ≤ t) (h : Bool) :
    (side a b t h).Valid := by
  constructor
  · dsimp [side]; linarith
  · intro x y; dsimp only [side]; split_ifs <;> linarith
  · intro x; dsimp only [side]; split <;> linarith
  · intro x z y; dsimp only [side]; split_ifs <;> linarith
  · intro x; cases x <;> simp [side, Fintype.sum_bool] <;> split_ifs <;> ring
  · intro x z; cases z <;> simp [side, Fintype.sum_bool]

theorem searchValid (hb : 0 ≤ b) (ba : b ≤ a) (h : Bool) :
    (search a b h).Valid := sideValid ba (div_nonneg hb (by norm_num)) h

theorem secondValid (hb : 0 ≤ b) (ba : b ≤ a) (ha : a ≤ 1) (h : Bool) :
    (second a b h).Valid := by
  refine ⟨?_, searchValid hb ba h, searchValid hb ba h, ?_⟩
  · intro y; dsimp [second]; linarith
  · simp only [second, search, side, Fintype.sum_bool]; ring

theorem secondLaw (a b : ℝ) (h i j y : Bool) :
    (second a b h).law i j y = (1 + sign y * mean a b i j h) / 2 := by
  cases h <;> cases i <;> cases j <;> cases y <;>
    simp [second, search, side, Plan.law, sign, mean] <;> ring

theorem onlineLaw (a b : ℝ) : (emit (second a b)).law = target a b := by
  funext i j ⟨h,y⟩
  rw [emitLaw, secondLaw]; unfold target; dsimp; ring

theorem onlineCost (a b : ℝ) (i j : Bool) :
    (emit (second a b)).cost i j = a + b / 2 := by
  rw [emitCost]
  cases i <;> cases j <;>
    simp [second, search, side, Plan.cost, Plan.touchI, Plan.touchJ] <;> ring

theorem validLaw (hb : 0 ≤ b) (ba : b ≤ a) (ha : a ≤ 1) :
    (∀ i j w, 0 ≤ target a b i j w) ∧ (∀ i j, ∑ w, target a b i j w = 1) := by
  rw [← onlineLaw]
  have v := emitValid (secondValid hb ba ha)
  exact ⟨v.positive, v.normal⟩

theorem fairFirst (a b : ℝ) (h i j : Bool) :
    ∑ y, target a b i j (h, y) = 1 / 2 := by
  simp [Fintype.sum_bool, target, sign]; ring

def low (a : ℝ) := (1 - a) / 4
def high (a : ℝ) := (1 + a) / 4
def mid (b : ℝ) (w : Words) := (1 + (if w.1 = w.2 then b else -b)) / 4

theorem entry (a b : ℝ) (i j : Bool) (w : Words) :
    target a b i j w =
      if i = j then (if i = w.2 then high a else low a) else mid b w := by
  obtain ⟨h,y⟩ := w
  cases i <;> cases j <;> cases h <;> cases y <;>
    simp [target, mean, sign, high, low, mid, sub_eq_add_neg]

theorem sandwich (hb : 0 ≤ b) (ba : b ≤ a) (w : Words) :
    low a ≤ mid b w ∧ mid b w ≤ high a := by
  unfold low mid high
  split <;> constructor <;> linarith

theorem rowMin (hb : 0 ≤ b) (ba : b ≤ a) (i : Bool) (w : Words) :
    R (target a b) i w = if i = w.2 then mid b w else low a := by
  have h := sandwich hb ba w
  cases i <;> simp [R, entry] <;> split <;>
    first | exact min_eq_left h.1 | exact min_eq_right h.1 |
            exact min_eq_left h.2 | exact min_eq_right h.2

theorem colMin (hb : 0 ≤ b) (ba : b ≤ a) (j : Bool) (w : Words) :
    C (target a b) j w = if j = w.2 then mid b w else low a := by
  have symm (i : Bool) : target a b i j w = target a b j i w := by
    by_cases e : i = j
    · rw [e]
    · simp only [entry, if_neg e, if_neg (Ne.symm e)]
  unfold C
  rw [symm, symm true]
  exact rowMin hb ba j w

theorem allMin (hb : 0 ≤ b) (ba : b ≤ a) (w : Words) :
    common (target a b) w = low a := by
  have h := (sandwich hb ba w).1
  cases e : w.2 <;> simp [common, rowMin hb ba, e, min_eq_left h, min_eq_right h]

theorem individual (hb : 0 ≤ b) (ba : b ≤ a) (i j : Bool) :
    priceI (target a b) j = a / 2 ∧ priceJ (target a b) i = a / 2 := by
  constructor
  · cases j <;> simp [priceI, Fintype.sum_prod_type, Fintype.sum_bool, colMin hb ba,
      mid, low] <;> ring
  · cases i <;> simp [priceJ, Fintype.sum_prod_type, Fintype.sum_bool, rowMin hb ba,
      mid, low] <;> ring

/-- Locate the entire deficit in the one answer (i,i) on diagonal inputs. -/
theorem deficit (hb : 0 ≤ b) (ba : b ≤ a) (i j : Bool) (w : Words) :
    capacity (target a b) i j w = R (target a b) i w + C (target a b) j w -
      (if i = j then (if (i,i) = w then b / 2 else 0) else 0) := by
  unfold capacity
  rw [rowMin hb ba, colMin hb ba, allMin hb ba, entry]
  obtain ⟨h,y⟩ := w
  by_cases eq : i = j
  · subst j
    by_cases iy : i = y
    · subst y
      by_cases ih : i = h
      · subst h
        simp [mid, low, high]
        rw [min_eq_right (by linarith)]; ring
      · simp [mid, low, high, ih, Ne.symm ih]
        linarith
    · simp [iy]
  · have H := (sandwich hb ba (h,y)).1
    simp only [if_neg eq, sub_zero, min_eq_left_iff]
    dsimp only
    split_ifs with e f
    · exact (eq (e.trans f.symm)).elim
    all_goals linarith

theorem separateValue (hb : 0 ≤ b) (ba : b ≤ a) (i j : Bool) :
    separate (target a b) i j = a := by
  obtain ⟨r, c⟩ := individual hb ba i j
  rw [separate, r, c]; ring

theorem jointValue (hb : 0 ≤ b) (ba : b ≤ a) (i j : Bool) :
    joint (target a b) i j = a + (if i = j then b / 2 else 0) := by
  have e := separateValue hb ba i j
  unfold separate priceI priceJ at e
  simp only [joint, deficit hb ba, sum_sub_distrib, sum_add_distrib]
  split_ifs <;> simp only [Fintype.sum_ite_eq, sum_const_zero] <;> linarith

theorem lower {s : Plan Words} (v : s.Valid) (e : s.law = target a b)
    (hb : 0 ≤ b) (ba : b ≤ a) (i j : Bool) :
    a + (if i = j then b / 2 else 0) ≤ s.cost i j := by
  rw [← jointValue hb ba, ← e]
  exact v.jointBound i j

/-- Unrestricted lower bound and attainment with H sent before any read. -/
theorem optimal (hb : 0 ≤ b) (ba : b ≤ a) (ha : a ≤ 1) :
    (∀ s : Plan Words, s.Valid → s.law = target a b → a + b / 2 ≤ peak s.cost) ∧
    ∃ k : Bool → Plan Bool, (∀ h, (k h).Valid) ∧ (emit k).Valid ∧
      (emit k).law = target a b ∧ (∀ i j, (emit k).cost i j = a + b / 2) ∧
      peak (emit k).cost = a + b / 2 := by
  constructor
  · intro s v e
    have h := lower v e hb ba false false
    rw [if_pos rfl] at h
    exact h.trans (le_peak _ _ _)
  · refine ⟨second a b, secondValid hb ba ha, emitValid (secondValid hb ba ha),
      onlineLaw _ _, onlineCost _ _, ?_⟩
    rw [show (emit (second a b)).cost = (fun _ _ => a + b / 2) from
      funext fun i => funext fun j => onlineCost _ _ i j, peak_const]

theorem strict (hb : 0 < b) (ba : b ≤ a) (ha : a ≤ 1) :
    peak (separate (target a b)) < a + b / 2 ∧
    (∃ s : Plan Words, s.Valid ∧ s.law = target a b) ∧
    ∀ s : Plan Words, s.Valid → s.law = target a b → a + b / 2 ≤ peak s.cost := by
  have opt := optimal hb.le ba ha
  refine ⟨?_, ⟨_, emitValid (secondValid hb.le ba ha), onlineLaw a b⟩, opt.1⟩
  rw [show separate (target a b) = (fun _ _ => a) from
    funext fun i => funext fun j => separateValue hb.le ba i j, peak_const]
  linarith

theorem fiveEighths :
    let p := target (1 / 2) (1 / 4)
    (∀ i j, separate p i j = 1 / 2) ∧ (1 / 2 : ℝ) < 5 / 8 ∧
    (∀ s : Plan Words, s.Valid → s.law = p → 5 / 8 ≤ peak s.cost) ∧
    ∃ k : Bool → Plan Bool, (∀ h, (k h).Valid) ∧ (emit k).Valid ∧
      (emit k).law = p ∧ peak (emit k).cost = 5 / 8 := by
  have hb : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have ba : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨lo, k, v, v', law, _, cost⟩ := optimal hb ba (by norm_num)
  have eq : (1 / 2 + 1 / 4 / 2 : ℝ) = 5 / 8 := by norm_num
  rw [eq] at lo cost
  exact ⟨separateValue hb ba, by norm_num, lo, k, v, v', law, cost⟩

/-- TV against the frozen, fair pair. -/
theorem frozenTV (hb : 0 ≤ b) (ba : b ≤ a) (i j : Bool) :
    (∑ w, |target a b i j w - 1 / 4|) / 2 = (if i = j then a else b) / 2 := by
  have dev (r : ℝ) : |(1 + r) / 4 - 1 / 4| = |r| / 4 := by
    rw [show (1 + r) / 4 - 1 / 4 = r / 4 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have mag (i : Bool) : |sign i| = 1 := by cases i <;> norm_num [sign]
  have cell (w : Words) : |target a b i j w - 1 / 4| =
      (if i = j then a else b) / 4 := by
    rw [target, dev, abs_mul, mag, one_mul, mean]
    split <;> rw [abs_mul, mag, one_mul, abs_of_nonneg (by linarith)]
  simp only [cell, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

end Pair

/-! Pointwise and worst-case objectives differ. A public choice of which
mixed input to favor can make (1) tight there as well. -/
namespace Pair

def favor (a b : ℝ) (preferred h : Bool) : Plan Bool :=
  ⟨fun _ => (1 - a) / 2,
   side a b (if preferred = h then b else 0) h,
   side a b (if preferred = h then 0 else b) h⟩

variable {a b : ℝ}
theorem favorValid (hb : 0 ≤ b) (ba : b ≤ a) (ha : a ≤ 1) (k h : Bool) :
    (favor a b k h).Valid := by
  refine ⟨?_, sideValid ba (by split <;> linarith) h, sideValid ba (by split <;> linarith) h, ?_⟩
  · intro y; dsimp [favor]; linarith
  · simp only [favor, side, Fintype.sum_bool]; split <;> ring

theorem favorLaw (a b : ℝ) (k : Bool) :
    (emit (favor a b k)).law = target a b := by
  funext i j ⟨h,y⟩
  rw [emitLaw, ← onlineLaw, emitLaw]
  cases h <;> cases i <;> cases j <;> cases y <;>
    simp [Plan.law, favor, second, search, side] <;> split_ifs <;> ring

theorem pointwise (hb : 0 ≤ b) (ba : b ≤ a) (ha : a ≤ 1) (i j : Bool) :
    ∃ k : Bool → Plan Bool, (∀ h, (k h).Valid) ∧ (emit k).Valid ∧
      (emit k).law = target a b ∧ (emit k).cost i j = joint (target a b) i j := by
  refine ⟨favor a b i, favorValid hb ba ha i, emitValid (favorValid hb ba ha i),
    favorLaw _ _ _, ?_⟩
  rw [jointValue hb ba, emitCost]
  cases i <;> cases j <;> simp [Plan.cost, Plan.touchI, Plan.touchJ, favor, side] <;> ring

/-- The two mixed-row improvements cannot be realized by one plan. -/
theorem mixedTradeoff {s : Plan Words} (v : s.Valid) (e : s.law = target a b)
    (hb : 0 ≤ b) (ba : b ≤ a) :
    2 * a + b ≤ s.cost false true + s.cost true false := by
  have x := lower v e hb ba false false
  have y := lower v e hb ba true true
  simp only [Plan.cost, if_true] at x y ⊢
  linarith

/-- Equal cost on all four inputs is forced at the minimax optimum. -/
theorem flatOptimum {s : Plan Words} (v : s.Valid) (e : s.law = target a b)
    (hb : 0 ≤ b) (ba : b ≤ a) (cap : peak s.cost ≤ a + b / 2) (i j : Bool) :
    s.cost i j = a + b / 2 := by
  have upper (x y) := (le_peak s.cost x y).trans cap
  apply le_antisymm (upper i j)
  have diag (x) : a + b / 2 ≤ s.cost x x := by
    simpa only [if_true] using lower v e hb ba x x
  have mix := mixedTradeoff v e hb ba
  cases i <;> cases j
  · exact diag false
  · linarith [upper true false]
  · linarith [upper false true]
  · exact diag true

theorem incompatible {s : Plan Words} (v : s.Valid) (e : s.law = target a b)
    (hb : 0 < b) (ba : b ≤ a) :
    ¬ (∀ i j, s.cost i j = joint (target a b) i j) := by
  intro h
  have mix := mixedTradeoff v e hb.le ba
  rw [h, h true false, jointValue hb.le ba, jointValue hb.le ba] at mix
  simp at mix
  linarith
end Pair

/-! A mandatory deterministic cache. The reported value may be decoded
from the answer by any fixed map. -/
namespace Cache
variable {K : Type}

def honest (s : Plan Y) (out : Y → K) (key : Bool → Bool → K) :=
  ∀ i j y, s.law i j y ≠ 0 → out y = key i j

theorem forced {s : Plan Y} (v : s.Valid) {out : Y → K} {key : Bool → Bool → K}
    (ok : honest s out key)
    (rows : ∀ i, key i false ≠ key i true) (cols : ∀ j, key false j ≠ key true j)
    (i j : Bool) :
    s.row.more i + s.col.more j = 1 ∧ s.touchI j = 1 ∧ s.touchJ i = 1 ∧ s.cost i j = 2 := by
  have r (y : Y) : s.free y + s.row.give i y = 0 := by
    by_contra e
    have h := lt_of_le_of_ne (add_nonneg (v.freeNN y) (v.row.stop i y)) (Ne.symm e)
    have t := lt_min_iff.mp (lt_of_lt_of_le h (v.saveRow i y))
    exact rows i ((ok i false y (ne_of_gt t.1)).symm.trans (ok i true y (ne_of_gt t.2)))
  have c (y : Y) : s.free y + s.col.give j y = 0 := by
    by_contra e
    have h := lt_of_le_of_ne (add_nonneg (v.freeNN y) (v.col.stop j y)) (Ne.symm e)
    have t := lt_min_iff.mp (lt_of_lt_of_le h (v.saveCol j y))
    exact cols j ((ok false j y (ne_of_gt t.1)).symm.trans (ok true j y (ne_of_gt t.2)))
  have z (y) : s.free y = 0 := by linarith [r y, v.freeNN y, v.row.stop i y]
  have zr := v.row.split i
  have zc := v.col.split j
  have zf := v.root
  have gr (y) : s.row.give i y = 0 := by linarith [r y, z y]
  have gc (y) : s.col.give j y = 0 := by linarith [c y, z y]
  simp only [gr, gc, z, sum_const_zero] at zr zc zf
  unfold Plan.cost Plan.touchI Plan.touchJ
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

open Pair

def write (ε : ℝ) (i j : Bool) := (ε * sign i, ε * sign j)

theorem mandatory {ε : ℝ} (he : 0 < ε) {s : Plan Y} (v : s.Valid) {out : Y → ℝ × ℝ}
    (ok : honest s out (write ε)) (i j : Bool) :
    s.row.more i + s.col.more j = 1 ∧ s.touchI j = 1 ∧ s.touchJ i = 1 ∧ s.cost i j = 2 := by
  have neq : ε * sign false ≠ ε * sign true := by
    simp only [sign, Bool.false_eq_true, if_false, if_true, mul_neg, mul_one]
    linarith
  exact forced v ok (fun _ h => neq (congrArg Prod.snd h)) (fun _ h => neq (congrArg Prod.fst h)) i j

/-- Attainment for any additional finite output, including the two words. -/
def tagged (p : Table Y) : Table (Words × Y) :=
  fun i j w => if (i,j) = w.1 then p i j w.2 else 0

def readAll (p : Table Y) : Plan (Words × Y) :=
  ⟨fun _ => 0, ⟨1, fun _ _ => 0, fun _ => 1, tagged p⟩,
    ⟨0, fun _ _ => 0, fun _ => 0, fun _ _ _ => 0⟩⟩

theorem honestTag {p : Table Y} {s : Plan (Words × Y)} (e : s.law = tagged p) (ε : ℝ) :
    honest s (fun w => write ε w.1.1 w.1.2) (write ε) := by
  rintro i j ⟨t,y⟩ h
  rw [e] at h
  have eq : (i,j) = t := by
    by_contra ne
    exact h (if_neg ne)
  rw [← eq]

theorem attain {p : Table Y} (nn : ∀ i j y, 0 ≤ p i j y) (tot : ∀ i j, ∑ y, p i j y = 1)
    (ε : ℝ) :
    (readAll p).Valid ∧ (readAll p).law = tagged p ∧
    honest (readAll p) (fun w => write ε w.1.1 w.1.2) (write ε) ∧
    (∀ i j y, ∑ t, (readAll p).law i j (t,y) = p i j y) ∧
    ∀ i j, (readAll p).cost i j = 2 := by
  have e : (readAll p).law = tagged p := by
    funext i j w
    simp [readAll, Plan.law]
  refine ⟨?_, e, ?_, ?_, ?_⟩
  · refine ⟨fun _ => le_rfl, ⟨zero_le_one, fun _ _ => le_rfl, fun _ => zero_le_one,
      ?_, by simp [readAll], ?_⟩, ⟨le_rfl, fun _ _ => le_rfl, fun _ => le_rfl,
      fun _ _ _ => le_rfl, by simp [readAll], by simp [readAll]⟩, by simp [readAll]⟩
    · intro i j w
      dsimp [readAll, tagged]; split
      · exact nn i j _
      · exact le_rfl
    · intro i j
      dsimp only [readAll, tagged]
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [Fintype.sum_ite_eq, tot]
  · exact honestTag e ε
  · intro i j y
    rw [e]
    exact Fintype.sum_ite_eq _ (fun _ => p i j y)
  · intro i j; norm_num [Plan.cost, Plan.touchI, Plan.touchJ, readAll]

theorem twoWords {a b ε : ℝ} (hb : 0 ≤ b) (ba : b ≤ a) (ha : a ≤ 1) (he : 0 < ε) :
    (∀ s : Plan (Words × Words), s.Valid → s.law = tagged (target a b) →
      ∀ i j, s.row.more i + s.col.more j = 1 ∧ s.cost i j = 2) ∧
    (∃ s : Plan (Words × Words), s.Valid ∧ s.law = tagged (target a b) ∧
      honest s (fun w => write ε w.1.1 w.1.2) (write ε) ∧ (∀ i j, s.cost i j = 2)) ∧
    a + b / 2 < 2 := by
  obtain ⟨nn, tot⟩ := validLaw hb ba ha
  obtain ⟨v,e,k,_,c⟩ := attain nn tot ε
  refine ⟨?_, ⟨_, v,e,k,c⟩, by linarith⟩
  intro s vs es i j
  have t := mandatory he vs (honestTag es ε) i j
  exact ⟨t.1, t.2.2.2⟩

end Cache

/-! One hidden record at a fixed horizon. The completion space can be
infinite. The first read reveals the entire record. -/
namespace Record
variable {Θ K : Type} [Nonempty Θ]

structure Strategy (Θ Y : Type) where
  skip : Y → ℝ
  read : ℝ
  paid : Θ → Y → ℝ

structure Strategy.Valid (s : Strategy Θ Y) : Prop where
  skipNN : ∀ y, 0 ≤ s.skip y
  root : (∑ y, s.skip y) + s.read = 1
  readNN : 0 ≤ s.read
  paidNN : ∀ t y, 0 ≤ s.paid t y
  branches : ∀ t, ∑ y, s.paid t y = s.read

def Strategy.law (s : Strategy Θ Y) (t : Θ) (y : Y) := s.skip y + s.paid t y

/-- At the root sample an answer or the read action. Only the latter
uses the conditional kernel q, whose normalization includes empty pools. -/
theorem Strategy.Valid.realize [Nonempty Y] {s : Strategy Θ Y} (v : s.Valid) :
    ∃ q : Θ → Y → ℝ, (∀ t y, 0 ≤ q t y) ∧ (∀ t, ∑ y, q t y = 1) ∧
      ∀ t y, s.law t y = s.skip y + s.read * q t y := by
  choose q n r e using fun t => factor (s.paid t) s.read (v.paidNN t) (v.branches t)
  exact ⟨q, n, r, fun t y => by rw [e]; rfl⟩

def floorMass (p : Θ → Y → ℝ) (y : Y) := ⨅ t, p t y
def price (p : Θ → Y → ℝ) := 1 - ∑ y, floorMass p y

variable {p : Θ → Y → ℝ}

theorem floorLe (nn : ∀ t y, 0 ≤ p t y) (t : Θ) (y : Y) : floorMass p y ≤ p t y := by
  have h : BddBelow (Set.range fun s => p s y) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact nn s y
  exact ciInf_le h t

theorem lower {s : Strategy Θ Y} (v : s.Valid) (e : s.law = p) :
    (∀ y, s.skip y ≤ floorMass p y) ∧ price p ≤ s.read := by
  have h (y) : s.skip y ≤ floorMass p y := by
    refine le_ciInf (f := fun t => p t y) (fun t => ?_)
    rw [← e]
    exact le_add_of_nonneg_right (v.paidNN t y)
  have hsum := sum_le_sum (s := univ) (fun y _ => h y)
  refine ⟨h, ?_⟩
  unfold price
  linarith [v.root]

def best (p : Θ → Y → ℝ) : Strategy Θ Y :=
  ⟨floorMass p, price p, fun t y => p t y - floorMass p y⟩

theorem bestValid (nn : ∀ t y, 0 ≤ p t y) (tot : ∀ t, ∑ y, p t y = 1) :
    (best p).Valid := by
  have h (t) : ∑ y, (p t y - floorMass p y) = price p := by
    rw [sum_sub_distrib, tot, price]
  have pos (t y) := sub_nonneg.mpr (floorLe nn t y)
  refine ⟨fun y => le_ciInf (fun t => nn t y), ?_, ?_, pos, h⟩
  · simp [best, price]
  · obtain ⟨t⟩ := ‹Nonempty Θ›
    exact show 0 ≤ price p by rw [← h t]; exact sum_nonneg (fun y _ => pos t y)

def Minimum (p : Θ → Y → ℝ) (c : ℝ) : Prop :=
  (∀ s : Strategy Θ Y, s.Valid → s.law = p → c ≤ s.read) ∧
  ∃ s : Strategy Θ Y, s.Valid ∧ s.law = p ∧ s.read = c

theorem optimal (nn : ∀ t y, 0 ≤ p t y) (tot : ∀ t, ∑ y, p t y = 1) :
    Minimum p (price p) := by
  refine ⟨fun _ v e => (lower v e).2, best p, bestValid nn tot, ?_, rfl⟩
  funext t y
  simp [Strategy.law, best]

variable [Fintype K] [DecidableEq K] (key : Θ → Y → K)

def tagged (p : Θ → Y → ℝ) (t : Θ) (w : Y × K) :=
  if key t w.1 = w.2 then p t w.1 else 0

def varies (y : Y) : Prop := ∃ t u, key t y ≠ key u y

theorem tagNN (nn : ∀ t y, 0 ≤ p t y) (t : Θ) (w : Y × K) : 0 ≤ tagged key p t w := by
  unfold tagged
  split
  · exact nn t _
  · exact le_rfl

theorem tagSum (tot : ∀ t, ∑ y, p t y = 1) (t : Θ) :
    ∑ w, tagged key p t w = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [tagged, Fintype.sum_ite_eq, tot]

open Classical in
theorem cacheCell (nn : ∀ t y, 0 ≤ p t y) (y : Y) :
    (∑ k, floorMass (tagged key p) (y,k)) =
    floorMass p y - if varies key y then floorMass p y else 0 := by
  have nonneg (k) : 0 ≤ floorMass (tagged key p) (y,k) :=
    le_ciInf (fun t => tagNN key nn t (y,k))
  by_cases h : varies key y
  · obtain ⟨t,u,ne⟩ := h
    have z (k) : floorMass (tagged key p) (y,k) = 0 := by
      refine le_antisymm ?_ (nonneg k)
      by_cases e : key t y = k
      · have d : key u y ≠ k := fun a => ne (e.trans a.symm)
        exact (floorLe (tagNN key nn) u (y,k)).trans (le_of_eq (if_neg d))
      · exact (floorLe (tagNN key nn) t (y,k)).trans (le_of_eq (if_neg e))
    rw [if_pos (show varies key y from ⟨t,u,ne⟩)]
    simp [z]
  · obtain ⟨t⟩ := ‹Nonempty Θ›
    have same (u) : key u y = key t y := by
      by_contra ne
      exact h ⟨u,t,ne⟩
    have only (k) : floorMass (tagged key p) (y,k) =
        if key t y = k then floorMass p y else 0 := by
      by_cases e : key t y = k
      · rw [if_pos e]
        unfold floorMass
        apply congrArg iInf
        funext u
        exact if_pos ((same u).trans e)
      · rw [if_neg e]
        exact le_antisymm ((floorLe (tagNN key nn) t (y,k)).trans
          (le_of_eq (if_neg e))) (nonneg k)
    simp only [only, Fintype.sum_ite_eq, if_neg h, sub_zero]

open Classical in
theorem surcharge (nn : ∀ t y, 0 ≤ p t y) (tot : ∀ t, ∑ y, p t y = 1) :
    Minimum p (price p) ∧ Minimum (tagged key p) (price (tagged key p)) ∧
    price (tagged key p) - price p =
      ∑ y, if varies key y then floorMass p y else 0 := by
  refine ⟨optimal nn tot, optimal (tagNN key nn) (tagSum key tot), ?_⟩
  unfold price
  rw [Fintype.sum_prod_type]
  simp only [cacheCell key nn, sum_sub_distrib]
  ring

end Record

/-! The causal example. Exact softmax on a pair of logits (z,-z).
With zero attention scores the second state averages the prompt write
and the zero current write. -/
namespace Network
open Pair Real

def c : ℝ := log 3 / 2
def d : ℝ := log (5 / 3) / 2
def A (ε : ℝ) := tanh (c * ε)
def B (ε : ℝ) := tanh (d * ε ^ 2)
def soft (z : ℝ) (y : Bool) :=
  (if y then exp z else exp (-z)) / (exp z + exp (-z))
def logit (h u v : ℝ) := c * h ^ 2 * (u + v) + d * h * (u - v) ^ 2

def decode (w : ℝ × ℝ) (t : Words) :=
  soft (logit 0 w.1 w.2) t.1 *
  soft (logit (sign t.1) ((w.1 + 0) / 2) ((w.2 + 0) / 2)) t.2

def network (ε : ℝ) : Table Words := fun i j => decode (Cache.write ε i j)

theorem tanhRatio (x : ℝ) :
    tanh x = (exp x - exp (-x)) / (exp x + exp (-x)) := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, div_div_div_cancel_right _ (by norm_num)]

theorem softLaw (z : ℝ) (y : Bool) : soft z y = (1 + sign y * tanh z) / 2 := by
  have h := ne_of_gt (add_pos (exp_pos z) (exp_pos (-z)))
  have t : tanh z * (exp z + exp (-z)) = exp z - exp (-z) :=
    (div_eq_iff h).mp (tanhRatio z).symm |>.symm
  unfold soft
  rw [div_eq_div_iff h (by norm_num)]
  cases y <;> simp [sign] <;> linarith

theorem prompt (u v : ℝ) (y : Bool) : soft (logit 0 u v) y = 1 / 2 := by
  simp [logit, softLaw]

theorem frozen (w : Words) : decode (0,0) w = 1 / 4 := by
  simp [decode, logit, softLaw]; norm_num

theorem nextMean (ε : ℝ) (i j h : Bool) :
    tanh (logit (sign h) ((Cache.write ε i j).1 / 2) ((Cache.write ε i j).2 / 2)) =
      mean (A ε) (B ε) i j h := by
  have score :
      logit (sign h) ((Cache.write ε i j).1 / 2) ((Cache.write ε i j).2 / 2) =
      if i = j then sign i * (c * ε) else sign h * (d * ε ^ 2) := by
    cases i <;> cases j <;> cases h <;> simp [logit, sign, Cache.write] <;> ring
  have odd (k : Bool) (x : ℝ) : tanh (sign k * x) = sign k * tanh x := by
    cases k <;> simp [sign, tanh_neg]
  rw [score, mean, A, B]
  split <;> exact odd _ _

theorem networkLaw (ε : ℝ) : network ε = target (A ε) (B ε) := by
  funext i j w
  unfold network decode target
  rw [prompt, softLaw, add_zero, add_zero, nextMean]
  ring

theorem odds (x : ℝ) : tanh x = (exp (x + x) - 1) / (exp (x + x) + 1) := by
  rw [tanhRatio, ← mul_div_mul_left _ _ (exp_ne_zero x), mul_sub, mul_add,
    ← Real.exp_add, ← Real.exp_add, show x + -x = 0 by ring, exp_zero]

theorem parameters {ε : ℝ} (pos : 0 < ε) (small : ε ≤ 1) :
    0 < B ε ∧ B ε ≤ A ε ∧ A ε < 1 := by
  have dp : 0 < d := div_pos (log_pos (by norm_num)) (by norm_num)
  have le : d ≤ c := by
    unfold d c
    linarith [log_le_log (by norm_num : (0 : ℝ) < 5 / 3) (by norm_num : (5 : ℝ) / 3 ≤ 3)]
  have z : 0 < d * ε ^ 2 := mul_pos dp (pow_pos pos _)
  have w : d * ε ^ 2 ≤ c * ε := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right pos.le small) dp.le).trans
      (mul_le_mul_of_nonneg_right le pos.le)
  have m (x : ℝ) : 0 < exp (x + x) + 1 := add_pos (exp_pos _) zero_lt_one
  unfold A B
  rw [odds, odds]
  refine ⟨div_pos ?_ (m _), (div_le_div_iff (m _) (m _)).mpr ?_,
    (div_lt_one (m _)).mpr (by linarith)⟩
  · have e : exp 0 < exp (d * ε ^ 2 + d * ε ^ 2) := exp_lt_exp.mpr (by linarith)
    rw [exp_zero] at e
    linarith
  · have e : exp (d * ε ^ 2 + d * ε ^ 2) ≤ exp (c * ε + c * ε) :=
      exp_le_exp.mpr (add_le_add w w)
    linarith

theorem exampleLaw : network 1 = target (1 / 2) (1 / 4) := by
  have e (x : ℝ) (hx : 0 < x) : tanh (log x / 2) = (x - 1) / (x + 1) := by
    rw [odds, show log x / 2 + log x / 2 = log x by ring, exp_log hx]
  rw [networkLaw]
  norm_num [A, B, c, d, e 3 (by norm_num), e (5 / 3) (by norm_num)]

end Network

/-- The causal network itself has a strict conflict at every allowed scale. -/
theorem Network.conflict {ε : ℝ} (pos : 0 < ε) (small : ε ≤ 1) :
    peak (separate (Network.network ε)) < Network.A ε + Network.B ε / 2 ∧
    (∀ s : Plan Pair.Words, s.Valid → s.law = Network.network ε →
      Network.A ε + Network.B ε / 2 ≤ peak s.cost) ∧
    ∃ k : Bool → Plan Bool, (∀ h, (k h).Valid) ∧ (emit k).Valid ∧
      (emit k).law = Network.network ε ∧ peak (emit k).cost = Network.A ε + Network.B ε / 2 := by
  obtain ⟨hb,ba,ha⟩ := Network.parameters pos small
  obtain ⟨lo,k,v,u,e,_,c⟩ := Pair.optimal hb.le ba ha.le
  rw [Network.networkLaw]
  exact ⟨(Pair.strict hb ba ha.le).1, lo, k, v, u, e, c⟩

#print axioms realizable
#print axioms overlapTV
#print axioms jointExcess
#print axioms Plan.Valid.boundI
#print axioms Plan.Valid.boundJ
#print axioms Plan.Valid.jointBound
#print axioms Binary.noConflict
#print axioms Pair.validLaw
#print axioms Pair.fairFirst
#print axioms Pair.individual
#print axioms Pair.deficit
#print axioms Pair.jointValue
#print axioms Pair.optimal
#print axioms Pair.strict
#print axioms Pair.fiveEighths
#print axioms Pair.pointwise
#print axioms Pair.mixedTradeoff
#print axioms Pair.flatOptimum
#print axioms Pair.incompatible
#print axioms Pair.frozenTV
#print axioms Cache.mandatory
#print axioms Cache.twoWords
#print axioms Record.Strategy.Valid.realize
#print axioms Record.surcharge
#print axioms Network.frozen
#print axioms Network.exampleLaw
#print axioms Network.conflict

end StatePrice
