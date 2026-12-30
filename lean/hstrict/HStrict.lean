import Mathlib.Data.Real.Archimedean
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Adaptive strictness for three ordered columns

A tree probes coordinates of a fixed word. A lottery samples independently
with probabilities proportional to two nonnegative real weights. All trees
are finite. Costs count every probe, including repeated probes.
-/

noncomputable section
namespace HStrict

/-- Posterior mean under the uniform prior, for a column in minus/plus order. -/
def mean (x y : ℝ) := (y - x) / (x + y)

/-- The six entries are row probabilities. Each column occurs under the prior. -/
structure Target where
  H : ℝ
  L : ℝ
  m : ℝ
  n : ℝ
  T : ℝ
  R : ℝ
  H0 : 0 ≤ H
  L0 : 0 ≤ L
  m0 : 0 ≤ m
  n0 : 0 ≤ n
  T0 : 0 ≤ T
  R0 : 0 ≤ R
  minus : H + m + T = 1
  plus : L + n + R = 1
  uPos : 0 < H + L
  wPos : 0 < m + n
  vPos : 0 < T + R
  uw : mean H L < mean m n
  wv : mean m n < mean T R

theorem det_pos {x y s t : ℝ} (h : 0 < x + y) (k : 0 < s + t)
    (o : mean x y < mean s t) : 0 < x * t - y * s := by
  unfold mean at o
  linarith only [(div_lt_div_iff h k).mp o]

namespace Target
variable (p : Target)

def first (s : Bool) := if s then p.L else p.H
def mid (s : Bool) := if s then p.n else p.m
def last (s : Bool) := if s then p.R else p.T
def gap (s : Bool) := if s then p.R - p.T else p.H - p.L

theorem row_sum (s : Bool) : p.first s + p.mid s + p.last s = 1 := by
  cases s
  · exact p.minus
  · exact p.plus

theorem first_le (s : Bool) : p.first s ≤ 1 := by
  cases s
  · change p.H ≤ 1
    linarith only [p.minus, p.m0, p.T0]
  · change p.L ≤ 1
    linarith only [p.plus, p.n0, p.R0]

theorem last_le (s : Bool) : p.last s ≤ 1 := by
  cases s
  · change p.T ≤ 1
    linarith only [p.minus, p.m0, p.H0]
  · change p.R ≤ 1
    linarith only [p.plus, p.n0, p.L0]

def det := p.H * p.R - p.L * p.T

theorem detPos : 0 < p.det := det_pos p.uPos p.vPos (lt_trans p.uw p.wv)
theorem uwPos : 0 < p.H * p.n - p.L * p.m := det_pos p.uPos p.wPos p.uw
theorem wvPos : 0 < p.m * p.R - p.n * p.T := det_pos p.wPos p.vPos p.wv

/-- Row normalization converts the two adjacent minors into strict gaps. -/
theorem leftGap : 0 < p.H - p.L := by
  have h : p.H - p.L = (p.H * p.n - p.L * p.m) + p.det := by
    unfold det
    linear_combination p.L * p.minus - p.H * p.plus
  rw [h]
  exact add_pos p.uwPos p.detPos

theorem rightGap : 0 < p.R - p.T := by
  have h : p.R - p.T = (p.m * p.R - p.n * p.T) + p.det := by
    unfold det
    linear_combination p.T * p.plus - p.R * p.minus
  rw [h]
  exact add_pos p.wvPos p.detPos

def c := (p.m * p.R - p.n * p.T) / p.det
def d := (p.H * p.n - p.L * p.m) / p.det

theorem cPos : 0 < p.c := div_pos p.wvPos p.detPos
theorem dPos : 0 < p.d := div_pos p.uwPos p.detPos

theorem middle (s : Bool) : p.mid s = p.c * p.first s + p.d * p.last s := by
  unfold c d
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff p.detPos.ne']
  cases s <;> simp only [mid, first, last, det, Bool.false_eq_true, ↓reduceIte] <;> ring

def z := 1 + p.c + p.d
def e := 1 / (2 * p.z)
def a := 1 - (2 - p.T) * p.e
def b := 1 - (2 - p.L) * p.e
def W := (p.a + p.b) + (p.e + p.e)

theorem zGt : 1 < p.z := by
  unfold z
  linarith only [p.cPos, p.dPos]

theorem zPos : 0 < p.z := lt_trans zero_lt_one p.zGt

theorem ePos : 0 < p.e := one_div_pos.mpr (mul_pos zero_lt_two p.zPos)

theorem scale : 2 * p.e * p.z = 1 := by
  rw [mul_right_comm, e, mul_one_div, div_self (mul_pos zero_lt_two p.zPos).ne']

theorem two_e : 2 * p.e = 1 / p.z := (eq_div_iff p.zPos.ne').mpr p.scale

theorem reserve_id : (p.c + p.d) / p.z = 1 - 2 * p.e := by
  rw [p.two_e, eq_sub_iff_add_eq, ← add_div, div_eq_iff p.zPos.ne']
  unfold z
  ring

theorem reserveA : (p.c + p.d) / p.z ≤ p.a := by
  rw [p.reserve_id, a]
  linarith only [mul_nonneg p.T0 p.ePos.le]

theorem reserveB : (p.c + p.d) / p.z ≤ p.b := by
  rw [p.reserve_id, b]
  linarith only [mul_nonneg p.L0 p.ePos.le]

theorem aRoom : p.d / p.z < p.a :=
  lt_of_lt_of_le ((div_lt_div_right p.zPos).mpr (lt_add_of_pos_left _ p.cPos)) p.reserveA

theorem bRoom : p.c / p.z < p.b :=
  lt_of_lt_of_le ((div_lt_div_right p.zPos).mpr (lt_add_of_pos_right _ p.dPos)) p.reserveB

theorem aPos : 0 < p.a := lt_trans (div_pos p.dPos p.zPos) p.aRoom
theorem bPos : 0 < p.b := lt_trans (div_pos p.cPos p.zPos) p.bRoom

/-- Even if both cross entries vanish, the surplus is strictly positive. -/
theorem surplus : 0 < p.W - 1 := by
  have h := div_pos (add_pos p.cPos p.dPos) p.zPos
  rw [p.reserve_id] at h
  unfold W a b
  linarith only [h, mul_nonneg p.T0 p.ePos.le, mul_nonneg p.L0 p.ePos.le]

theorem WPos : 0 < p.W := lt_trans zero_lt_one (sub_pos.mp p.surplus)

theorem success_range : 1 / 2 < 1 / p.W ∧ 1 / p.W < 1 := by
  have h : p.L < 1 := lt_of_lt_of_le (sub_pos.mp p.leftGap) (p.first_le false)
  have t : p.T < 1 := lt_of_lt_of_le (sub_pos.mp p.rightGap) (p.last_le true)
  have w : p.W < 2 := by
    have ht : 0 < 2 - p.L - p.T := by linarith only [h, t]
    unfold W a b
    linarith only [mul_pos ht p.ePos]
  constructor
  · rw [div_lt_div_iff zero_lt_two p.WPos, one_mul, one_mul]
    exact w
  · exact (div_lt_one p.WPos).mpr (sub_pos.mp p.surplus)

theorem eLe : p.e ≤ 1 := by
  have h := div_pos (add_pos p.cPos p.dPos) p.zPos
  rw [p.reserve_id] at h
  linarith only [h]

/-- Disjoint paths to each outcome, before normalization and thinning. -/
def hitU (s : Bool) :=
  p.a * p.first s + p.e * p.first s + p.e * (1 - p.last s) * p.first s
def hitV (s : Bool) :=
  p.b * p.last s + p.e * p.last s + p.e * (1 - p.first s) * p.last s
def reserve (s : Bool) :=
  p.d / p.z * (1 - p.first s) + p.c / p.z * (1 - p.last s)
def misses (s : Bool) :=
  (p.a - p.d / p.z) * (1 - p.first s) + (p.b - p.c / p.z) * (1 - p.last s) +
  p.e * (1 - p.first s) * (1 - p.last s) + p.e * (1 - p.last s) * (1 - p.first s)

theorem reserve_exact (s : Bool) : p.reserve s = p.mid s := by
  unfold reserve
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff p.zPos.ne']
  unfold z
  linear_combination -p.middle s - (p.c + p.d) * p.row_sum s

theorem hits :
    p.hitU false = p.H ∧ p.hitU true = p.L * (1 - p.e * (p.R - p.T)) ∧
    p.hitV false = p.T * (1 - p.e * (p.H - p.L)) ∧ p.hitV true = p.R := by
  simp only [hitU, hitV, first, last, a, b, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by ring, by ring, by ring, by ring⟩

end Target

/-- One extreme, oriented high row first. The weak row is attenuated by k. -/
structure Extreme where
  hi : ℝ
  lo : ℝ
  k : ℝ
  lo0 : 0 ≤ lo
  diff : 0 < hi - lo
  k0 : 0 ≤ k
  k1 : k ≤ 1

namespace Extreme
variable (q : Extreme)

def weak := q.lo * (1 - q.k)
def keep := (q.hi - q.lo) / (q.hi - q.weak)
def deficit := (1 - q.keep) * q.hi

theorem hiPos : 0 < q.hi := lt_of_le_of_lt q.lo0 (sub_pos.mp q.diff)
theorem weak0 : 0 ≤ q.weak := mul_nonneg q.lo0 (sub_nonneg.mpr q.k1)
theorem weakLe : q.weak ≤ q.lo := by
  unfold weak
  linarith only [mul_nonneg q.lo0 q.k0]

theorem stronger : q.hi - q.lo ≤ q.hi - q.weak := sub_le_sub_left q.weakLe _
theorem den : 0 < q.hi - q.weak := lt_of_lt_of_le q.diff q.stronger

/-- The magnitude of the posterior cannot decrease. -/
theorem posterior : mean q.lo q.hi ≤ mean q.weak q.hi := by
  unfold mean
  rw [div_le_div_iff (add_pos_of_nonneg_of_pos q.lo0 q.hiPos)
    (add_pos_of_nonneg_of_pos q.weak0 q.hiPos)]
  linarith only [mul_le_mul_of_nonneg_right q.weakLe q.hiPos.le]

theorem keepPos : 0 < q.keep := div_pos q.diff q.den
theorem keepLe : q.keep ≤ 1 := (div_le_one q.den).mpr q.stronger
theorem deficit0 : 0 ≤ q.deficit := mul_nonneg (sub_nonneg.mpr q.keepLe) q.hiPos.le

theorem high : q.keep * q.hi + q.deficit = q.hi := by
  unfold deficit
  ring

theorem low : q.keep * q.weak + q.deficit = q.lo := by
  have h : q.keep * (q.hi - q.weak) = q.hi - q.lo := div_mul_cancel₀ _ q.den.ne'
  linear_combination q.high - h

theorem boundary (hk : 0 < q.k) :
    (q.keep = 1 ↔ q.lo = 0) ∧ (q.deficit = 0 ↔ q.lo = 0) := by
  have h : q.keep = 1 ↔ q.lo = 0 := by
    rw [keep, div_eq_iff q.den.ne', one_mul, weak]
    constructor
    · intro he
      have z : q.lo * q.k = 0 := by linarith only [he]
      exact (mul_eq_zero.mp z).resolve_right hk.ne'
    · intro he
      rw [he, zero_mul]
  refine ⟨h, ?_⟩
  rw [deficit, mul_eq_zero, or_iff_left q.hiPos.ne', sub_eq_zero, eq_comm, h]

end Extreme

namespace Target
variable (p : Target)

def u : Extreme :=
  ⟨p.H, p.L, p.e * (p.R - p.T), p.L0, p.leftGap, (mul_pos p.ePos p.rightGap).le,
    mul_le_one p.eLe p.rightGap.le (by
      have h : p.R ≤ 1 := p.last_le true
      linarith only [h, p.T0])⟩

def v : Extreme :=
  ⟨p.R, p.T, p.e * (p.H - p.L), p.T0, p.rightGap, (mul_pos p.ePos p.leftGap).le,
    mul_le_one p.eLe p.leftGap.le (by
      have h : p.H ≤ 1 := p.first_le false
      linarith only [h, p.L0])⟩

theorem fillU (s : Bool) : p.u.keep * p.hitU s + p.u.deficit = p.first s := by
  cases s
  · rw [p.hits.1]
    exact p.u.high
  · rw [p.hits.2.1]
    exact p.u.low

theorem fillV (s : Bool) : p.v.keep * p.hitV s + p.v.deficit = p.last s := by
  cases s
  · rw [p.hits.2.2.1]
    exact p.v.low
  · rw [p.hits.2.2.2]
    exact p.v.high

/-- The pool is counted on the input side, independently of what it must pay. -/
def pool (s : Bool) :=
  p.misses s + (1 - p.u.keep) * p.hitU s + (1 - p.v.keep) * p.hitV s

theorem accounts (s : Bool) :
    p.hitU s + p.reserve s + p.hitV s + p.misses s = p.W := by
  unfold hitU reserve hitV misses W
  ring

theorem pool_eq (s : Bool) :
    p.pool s = p.u.deficit + (p.v.deficit + (p.W - 1)) := by
  unfold pool
  linear_combination p.accounts s - p.reserve_exact s - p.fillU s - p.fillV s - p.row_sum s

theorem common_pool : p.pool false = p.pool true ∧ 0 < p.pool false := by
  rw [p.pool_eq false, p.pool_eq true]
  exact ⟨rfl, add_pos_of_nonneg_of_pos p.u.deficit0
    (add_pos_of_nonneg_of_pos p.v.deficit0 p.surplus)⟩

theorem endpointU :
    (p.u.keep = 1 ↔ p.L = 0) ∧ (p.u.deficit = 0 ↔ p.L = 0) :=
  p.u.boundary (mul_pos p.ePos p.rightGap)

theorem endpointV :
    (p.v.keep = 1 ↔ p.T = 0) ∧ (p.v.deficit = 0 ↔ p.T = 0) :=
  p.v.boundary (mul_pos p.ePos p.leftGap)

theorem pool_only_erasure (s : Bool) :
    p.pool s = p.W - 1 ↔ p.L = 0 ∧ p.T = 0 := by
  rw [p.pool_eq, ← p.endpointU.2, ← p.endpointV.2]
  constructor
  · intro h
    exact ⟨by linarith only [h, p.u.deficit0, p.v.deficit0],
           by linarith only [h, p.u.deficit0, p.v.deficit0]⟩
  · rintro ⟨h, k⟩
    rw [h, k, zero_add, zero_add]

/-- Both endpoints can occur together for any h,r in (0,1).
Taking h = r also gives mean zero for the middle letter. -/
def endpoints (h r : ℝ) (h0 : 0 < h) (h1 : h < 1) (r0 : 0 < r) (r1 : r < 1) : Target where
  H := h
  L := 0
  m := 1 - h
  n := 1 - r
  T := 0
  R := r
  H0 := h0.le
  L0 := le_rfl
  m0 := sub_nonneg.mpr h1.le
  n0 := sub_nonneg.mpr r1.le
  T0 := le_rfl
  R0 := r0.le
  minus := by ring
  plus := by ring
  uPos := by rwa [add_zero]
  wPos := add_pos (sub_pos.mpr h1) (sub_pos.mpr r1)
  vPos := by rwa [zero_add]
  uw := by
    unfold mean
    rw [add_zero, div_lt_div_iff h0 (add_pos (sub_pos.mpr h1) (sub_pos.mpr r1))]
    linarith only [mul_pos h0 (sub_pos.mpr r1)]
  wv := by
    unfold mean
    rw [zero_add, div_lt_div_iff (add_pos (sub_pos.mpr h1) (sub_pos.mpr r1)) r0]
    linarith only [mul_pos (sub_pos.mpr h1) r0]

end Target

/-! ## Finite randomized trees and fresh continuation -/

inductive Letter where
  | first | mid | last

inductive Tree (I α : Type) where
  | done (result : α)
  | ask (address : I) (yes no : Tree I α)
  | mix (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) (l r : Tree I α)

namespace Tree
variable {I α β : Type}

/-- Expectation of any real payoff on the leaf. -/
def ev : Tree I α → (I → Bool) → (α → ℝ) → ℝ
  | .done y, _, f => f y
  | .ask i l r, x, f => if x i then l.ev x f else r.ev x f
  | .mix a b _ _ _ l r, x, f => (a * l.ev x f + b * r.ev x f) / (a + b)

def cost : Tree I α → (I → Bool) → ℝ
  | .done _, _ => 0
  | .ask i l r, x => 1 + if x i then l.cost x else r.cost x
  | .mix a b _ _ _ l r, x => (a * l.cost x + b * r.cost x) / (a + b)

def bind : Tree I α → (α → Tree I β) → Tree I β
  | .done y, k => k y
  | .ask i l r, k => .ask i (l.bind k) (r.bind k)
  | .mix a b ha hb h l r, k => .mix a b ha hb h (l.bind k) (r.bind k)

theorem ev_bind (t : Tree I α) (k : α → Tree I β) (x : I → Bool) (f : β → ℝ) :
    (t.bind k).ev x f = t.ev x (fun y => (k y).ev x f) := by
  induction t <;> simp_all only [bind, ev]

/-- The continuation uses fresh coins. Its expected charge is added even
when the prefix's own charge is correlated with its output. -/
theorem cost_bind (t : Tree I α) (k : α → Tree I β) (x : I → Bool) :
    (t.bind k).cost x = t.cost x + t.ev x (fun y => (k y).cost x) := by
  induction t with
  | done => simp [bind, cost, ev]
  | ask i l r hl hr =>
    simp only [bind, cost, ev, hl, hr]
    split <;> ring
  | mix a b ha hb h l r hl hr =>
    simp only [bind, cost, ev, hl, hr]
    ring

theorem cost0 (t : Tree I α) (x : I → Bool) : 0 ≤ t.cost x := by
  induction t with
  | done => exact le_rfl
  | ask i l r hl hr =>
    rw [cost]
    exact add_nonneg zero_le_one (ite_nonneg hl hr)
  | mix a b ha hb h l r hl hr =>
    exact div_nonneg (add_nonneg (mul_nonneg ha hl) (mul_nonneg hb hr)) h.le

theorem ev_const (t : Tree I α) (x : I → Bool) (c : ℝ) :
    t.ev x (fun _ => c) = c := by
  induction t with
  | done => rfl
  | ask i l r hl hr => simp only [ev, hl, hr, ite_self]
  | mix a b ha hb h l r hl hr =>
    rw [ev, hl, hr, div_eq_iff h.ne']
    ring

theorem ev_bounds (t : Tree I α) (x : I → Bool) {f : α → ℝ}
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : 0 ≤ t.ev x f ∧ t.ev x f ≤ 1 := by
  induction t with
  | done z => exact hf z
  | ask i l r hl hr =>
    rw [ev]
    split
    · exact hl
    · exact hr
  | mix a b ha hb h l r hl hr =>
    rw [ev]
    exact ⟨div_nonneg (add_nonneg (mul_nonneg ha hl.1) (mul_nonneg hb hr.1)) h.le,
      (div_le_one h).mpr (add_le_add (mul_le_of_le_one_right ha hl.2)
                                     (mul_le_of_le_one_right hb hr.2))⟩

/-- A single event already gives a lower bound on the probe cost. -/
theorem event_bound (t : Tree I α) (x y : I → Bool) {f : α → ℝ}
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : t.ev x f - t.ev y f ≤ t.cost x := by
  induction t with
  | done => simp [ev, cost]
  | ask i l r _ _ =>
    have hi := ((ask i l r).ev_bounds x hf).2
    have lo := ((ask i l r).ev_bounds y hf).1
    have h : 0 ≤ (if x i then l.cost x else r.cost x) := ite_nonneg (l.cost0 x) (r.cost0 x)
    rw [cost]
    linarith only [hi, lo, h]
  | mix a b ha hb h l r hl hr =>
    rw [ev, ev, cost, ← sub_div, div_le_div_right h]
    linarith only [mul_le_mul_of_nonneg_left hl ha, mul_le_mul_of_nonneg_left hr hb]

def Answers (t : Tree I Bool) (x : I → Bool) (p : ℝ) : Prop :=
  ∀ g : Bool → ℝ, t.ev x g = p * g true + (1 - p) * g false

def select (t : Tree I Bool) (hit miss : Tree I α) : Tree I α :=
  t.bind (fun ok => if ok then hit else miss)

theorem ev_select {t : Tree I Bool} {x : I → Bool} {p : ℝ}
    (h : t.Answers x p) (l r : Tree I α) (f : α → ℝ) :
    (t.select l r).ev x f = p * l.ev x f + (1 - p) * r.ev x f := by
  rw [select, ev_bind, h]
  rfl

theorem cost_select {t : Tree I Bool} {x : I → Bool} {p : ℝ}
    (h : t.Answers x p) (l r : Tree I α) :
    (t.select l r).cost x = t.cost x + (p * l.cost x + (1 - p) * r.cost x) := by
  rw [select, cost_bind, h]
  rfl

theorem ev_mix (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b)
    (l r : Tree I α) (x : I → Bool) (f : α → ℝ) :
    (a + b) * (mix a b ha hb h l r).ev x f = a * l.ev x f + b * r.ev x f := by
  rw [ev, mul_div_cancel₀ _ h.ne']

theorem cost_mix (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b)
    (l r : Tree I α) (x : I → Bool) :
    (a + b) * (mix a b ha hb h l r).cost x = a * l.cost x + b * r.cost x := by
  rw [cost, mul_div_cancel₀ _ h.ne']

end Tree

/-! ## The four procedures and the common private lottery -/

namespace Tree
variable {I α : Type}

/-- Allocate b of a units to l. The remainder goes to r. -/
def share (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hle : b ≤ a)
    (l r : Tree I α) : Tree I α :=
  mix b (a - b) hb (sub_nonneg.mpr hle) (by rwa [add_sub_cancel]) l r

theorem ev_share (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hle : b ≤ a)
    (l r : Tree I α) (x : I → Bool) (f : α → ℝ) :
    a * (share a b ha hb hle l r).ev x f = b * l.ev x f + (a - b) * r.ev x f := by
  rw [share, ev, add_sub_cancel, mul_div_cancel₀ _ ha.ne']

end Tree

namespace Target
open Tree
variable (p : Target) {I : Type}

abbrev Trial (I : Type) := Tree I (Option Letter)

/-- This lottery, including its weights, is identical on the two rows. -/
def refill : Trial I :=
  mix p.u.deficit (p.v.deficit + (p.W - 1)) p.u.deficit0
    (add_nonneg p.v.deficit0 p.surplus.le)
    (add_pos_of_nonneg_of_pos p.u.deficit0 (add_pos_of_nonneg_of_pos p.v.deficit0 p.surplus))
    (.done (some .first))
    (mix p.v.deficit (p.W - 1) p.v.deficit0 p.surplus.le
      (add_pos_of_nonneg_of_pos p.v.deficit0 p.surplus) (.done (some .last)) (.done none))

def thin (q : Extreme) (i : Letter) : Trial I :=
  share 1 q.keep zero_lt_one q.keepPos.le q.keepLe (.done (some i)) p.refill

def missA : Trial I :=
  share p.a (p.d / p.z) p.aPos (div_pos p.dPos p.zPos).le p.aRoom.le
    (.done (some .mid)) p.refill

def missB : Trial I :=
  share p.b (p.c / p.z) p.bPos (div_pos p.cPos p.zPos).le p.bRoom.le
    (.done (some .mid)) p.refill

def choose (A B AB BA : Trial I) : Trial I :=
  mix (p.a + p.b) (p.e + p.e) (add_pos p.aPos p.bPos).le (add_pos p.ePos p.ePos).le
    p.WPos (mix p.a p.b p.aPos.le p.bPos.le (add_pos p.aPos p.bPos) A B)
    (mix p.e p.e p.ePos.le p.ePos.le (add_pos p.ePos p.ePos) AB BA)

/-- No hidden sign or input is available to this constructor. -/
def trial (A B : Tree I Bool) : Trial I :=
  let U := p.thin p.u .first
  let V := p.thin p.v .last
  p.choose (A.select U p.missA) (B.select V p.missB)
    (A.select U (B.select V p.refill)) (B.select V (A.select U p.refill))

theorem choose_ev (A B AB BA : Trial I) (x : I → Bool) (f : Option Letter → ℝ) :
    p.W * (p.choose A B AB BA).ev x f =
    (p.a * A.ev x f + p.b * B.ev x f) + (p.e * AB.ev x f + p.e * BA.ev x f) := by
  rw [choose, W, ev_mix, ev_mix, ev_mix]

theorem choose_cost (A B AB BA : Trial I) (x : I → Bool) :
    p.W * (p.choose A B AB BA).cost x =
    (p.a * A.cost x + p.b * B.cost x) + (p.e * AB.cost x + p.e * BA.cost x) := by
  rw [choose, W, cost_mix, cost_mix, cost_mix]

theorem refill_ev (s : Bool) (x : I → Bool) (f : Option Letter → ℝ) :
    p.pool s * p.refill.ev x f =
    p.u.deficit * f (some .first) + (p.v.deficit * f (some .last) + (p.W - 1) * f none) := by
  rw [p.pool_eq, refill, ev_mix, ev_mix]
  rfl

theorem thin_ev (q : Extreme) (i : Letter) (x : I → Bool) (f : Option Letter → ℝ) :
    (p.thin q i).ev x f = q.keep * f (some i) + (1 - q.keep) * p.refill.ev x f := by
  unfold thin
  rw [← one_mul ((share ..).ev x f), ev_share]
  rfl

theorem missA_ev (x : I → Bool) (f : Option Letter → ℝ) :
    p.a * p.missA.ev x f =
      p.d / p.z * f (some .mid) + (p.a - p.d / p.z) * p.refill.ev x f := by
  rw [missA, ev_share]
  rfl

theorem missB_ev (x : I → Bool) (f : Option Letter → ℝ) :
    p.b * p.missB.ev x f =
      p.c / p.z * f (some .mid) + (p.b - p.c / p.z) * p.refill.ev x f := by
  rw [missB, ev_share]
  rfl

variable {A B : Tree I Bool} {x : I → Bool} {s : Bool}

/-- First account for the actual paths, without using posterior order. -/
theorem paths (ha : A.Answers x (p.first s)) (hb : B.Answers x (p.last s))
    (f : Option Letter → ℝ) :
    p.W * (p.trial A B).ev x f =
      p.hitU s * (p.thin p.u .first).ev x f + p.reserve s * f (some .mid) +
      p.hitV s * (p.thin p.v .last).ev x f + p.misses s * p.refill.ev x f := by
  unfold trial
  rw [choose_ev]
  simp only [ev_select ha, ev_select hb]
  unfold hitU hitV reserve misses
  linear_combination (1 - p.first s) * p.missA_ev x f + (1 - p.last s) * p.missB_ev x f

/-- Equality of laws, expressed on every real test function. -/
theorem trial_law (ha : A.Answers x (p.first s)) (hb : B.Answers x (p.last s))
    (f : Option Letter → ℝ) :
    (p.trial A B).ev x f =
      (p.first s * f (some .first) + p.mid s * f (some .mid) +
       p.last s * f (some .last) + (p.W - 1) * f none) / p.W := by
  rw [eq_div_iff p.WPos.ne', mul_comm, p.paths ha hb, p.thin_ev, p.thin_ev, p.reserve_exact]
  have h := p.refill_ev s x f
  unfold pool at h
  linear_combination h + f (some .first) * p.fillU s + f (some .last) * p.fillV s

def success : Option Letter → ℝ
  | some _ => 1
  | none => 0

theorem trial_success (ha : A.Answers x (p.first s)) (hb : B.Answers x (p.last s)) :
    (p.trial A B).ev x success = 1 / p.W := by
  rw [p.trial_law ha hb]
  simp only [success, mul_one, mul_zero, add_zero, p.row_sum]

/-- Exact unnormalized expected bill for a fixed word. -/
def bill (s : Bool) (ca cb : ℝ) :=
  (p.a * ca + p.b * cb) +
  (p.e * (ca + (1 - p.first s) * cb) + p.e * (cb + (1 - p.last s) * ca))

theorem trial_cost (ha : A.Answers x (p.first s)) (hb : B.Answers x (p.last s)) :
    p.W * (p.trial A B).cost x = p.bill s (A.cost x) (B.cost x) := by
  unfold trial
  rw [choose_cost]
  simp only [cost_select ha, cost_select hb, thin, missA, missB, share, refill,
    cost, mul_zero, add_zero, zero_add, zero_div, bill]

theorem bill_le {ca cb M : ℝ} (s : Bool) (ha : ca ≤ M) (hb : cb ≤ M) :
    p.bill s ca cb ≤ p.bill s M M := by
  have left := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (p.first_le s))
  have right := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (p.last_le s))
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left ha p.aPos.le)
      (mul_le_mul_of_nonneg_left hb p.bPos.le))
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha left) p.ePos.le)
      (mul_le_mul_of_nonneg_left (add_le_add hb right) p.ePos.le))

theorem bill_rows (s : Bool) (M : ℝ) :
    p.bill s M M = (2 - p.e * p.gap s) * M := by
  cases s <;> simp only [bill, a, b, first, last, gap, Bool.false_eq_true, ↓reduceIte] <;> ring

theorem conditional_cost {M : ℝ}
    (ha : A.Answers x (p.first s)) (hb : B.Answers x (p.last s))
    (ca : A.cost x ≤ M) (cb : B.cost x ≤ M) :
    (p.trial A B).cost x ≤ (2 - p.e * p.gap s) * M / p.W := by
  rw [le_div_iff p.WPos, mul_comm, p.trial_cost ha hb, ← p.bill_rows]
  exact p.bill_le s ca cb

def factor := 2 - p.e * min (p.H - p.L) (p.R - p.T)

theorem factor_lt : p.factor < 2 :=
  sub_lt_self _ (mul_pos p.ePos (lt_min p.leftGap p.rightGap))

theorem factor_ge (s : Bool) : 2 - p.e * p.gap s ≤ p.factor := by
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ p.ePos.le
  cases s
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem conditional_strict {M : ℝ}
    (ha : A.Answers x (p.first s)) (hb : B.Answers x (p.last s))
    (ca : A.cost x ≤ M) (cb : B.cost x ≤ M) (hM : 0 < M) :
    (p.trial A B).cost x < 2 * M / p.W := by
  apply lt_of_le_of_lt (p.conditional_cost ha hb ca cb)
  exact (div_lt_div_right p.WPos).mpr
    (mul_lt_mul_of_pos_right (lt_of_le_of_lt (p.factor_ge s) p.factor_lt) hM)

end Target

/-! ## A finite fallback and the worst-input price -/

/-- A row law is specified by its action on all payoffs. -/
abbrev Law (α : Type) := Bool → (α → ℝ) → ℝ

def bitLaw (r : Bool → ℝ) : Law Bool :=
  fun s f => r s * f true + (1 - r s) * f false

def Target.law (p : Target) : Law Letter :=
  fun s f => p.first s * f .first + p.mid s * f .mid + p.last s * f .last

abbrev Word (n : ℕ) := Fin n → Bool

structure Problem (n : ℕ) where
  domain : Set (Word n)
  sign : Word n → Bool
  minus : ∃ x ∈ domain, sign x = false
  plus : ∃ x ∈ domain, sign x = true

namespace Problem
variable {n : ℕ} {α : Type} (G : Problem n) (D : Law α)

/-- Feasible worst-input expected probe caps. -/
def caps : Set ℝ :=
  {C | ∃ t : Tree (Fin n) α, ∀ x ∈ G.domain,
    (∀ f, t.ev x f = D (G.sign x) f) ∧ t.cost x ≤ C}

def price := sInf (G.caps D)

theorem bounded : BddBelow (G.caps D) := by
  refine ⟨0, ?_⟩
  rintro C ⟨t, ht⟩
  obtain ⟨x, hx, _⟩ := G.minus
  exact le_trans (t.cost0 x) (ht x hx).2

theorem price_le {C : ℝ} (hc : C ∈ G.caps D) : G.price D ≤ C :=
  csInf_le (G.bounded D) hc

theorem price_eq_min {C : ℝ} (hc : IsLeast (G.caps D) C) : G.price D = C :=
  le_antisymm (G.price_le D hc.1) (le_csInf ⟨C, hc.1⟩ (fun _ h => hc.2 h))

end Problem

namespace Tree
variable {n : ℕ} {α : Type}

/-- Read the listed addresses and pass their values to the continuation.
The continuation gets false on any addresses absent from the list. -/
def scan : List (Fin n) → (Word n → Tree (Fin n) α) → Tree (Fin n) α
  | [], k => k (fun _ => false)
  | i :: is, k =>
    .ask i (scan is (fun y => k (Function.update y i true)))
           (scan is (fun y => k (Function.update y i false)))

def restrict (is : List (Fin n)) (x : Word n) : Word n :=
  fun i => if i ∈ is then x i else false

theorem scan_run (is : List (Fin n)) (k : Word n → Tree (Fin n) α)
    (x : Word n) (f : α → ℝ) :
    (scan is k).ev x f = (k (restrict is x)).ev x f ∧
    (scan is k).cost x = (is.length : ℝ) + (k (restrict is x)).cost x := by
  induction is generalizing k with
  | nil =>
    have eq : restrict [] x = fun _ => false := by funext j; simp [restrict]
    simp [scan, eq]
  | cons i is ih =>
    have eq : restrict (i :: is) x = Function.update (restrict is x) i (x i) := by
      funext j
      by_cases h : j = i
      · subst j
        simp [restrict]
      · simp [Function.update, restrict, h]
    rw [scan, ev, cost, eq, List.length_cons, Nat.cast_add, Nat.cast_one]
    cases x i <;> simp only [Bool.false_eq_true, ↓reduceIte, (ih _).1, (ih _).2, true_and] <;> ring

end Tree

namespace Target
open Tree
variable (p : Target) {n : ℕ} (G : Problem n) {I : Type}

theorem probs (s : Bool) : 0 ≤ p.first s ∧ 0 < p.mid s ∧ 0 ≤ p.last s := by
  rw [p.middle s]
  cases s
  · exact ⟨p.H0, add_pos_of_pos_of_nonneg (mul_pos p.cPos p.u.hiPos)
      (mul_nonneg p.dPos.le p.T0), p.T0⟩
  · exact ⟨p.L0, add_pos_of_nonneg_of_pos (mul_nonneg p.cPos.le p.L0)
      (mul_pos p.dPos p.v.hiPos), p.R0⟩

/-- Once the sign is known the entire draw is free. -/
def draw (s : Bool) : Tree I Letter :=
  mix (p.first s + p.mid s) (p.last s)
    (add_nonneg (p.probs s).1 (p.probs s).2.1.le) (p.probs s).2.2
    (by rw [p.row_sum]; exact zero_lt_one)
    (mix (p.first s) (p.mid s) (p.probs s).1 (p.probs s).2.1.le
      (add_pos_of_nonneg_of_pos (p.probs s).1 (p.probs s).2.1) (.done .first) (.done .mid))
    (.done .last)

theorem draw_ev (s : Bool) (x : I → Bool) (f : Letter → ℝ) :
    (p.draw s).ev x f = p.law s f := by
  have h : (p.first s + p.mid s + p.last s) * (p.draw s).ev x f = p.law s f := by
    rw [draw, ev_mix, ev_mix]
    rfl
  rwa [p.row_sum, one_mul] at h

theorem feasible : (G.caps p.law).Nonempty := by
  let k : Word n → Tree (Fin n) Letter := fun x => p.draw (G.sign x)
  refine ⟨((List.finRange n).length : ℝ), scan (List.finRange n) k, ?_⟩
  intro x _
  have eq : restrict (List.finRange n) x = x := by
    funext i
    simp [restrict, List.mem_finRange]
  constructor
  · intro f
    rw [(scan_run _ k x f).1, eq]
    exact p.draw_ev _ _ _
  · rw [(scan_run _ k x (fun _ => 0)).2, eq]
    simp [k, draw, cost]

theorem price_pos : 0 < G.price p.law := by
  apply lt_of_lt_of_le p.leftGap
  apply le_csInf (p.feasible G)
  rintro C ⟨t, ht⟩
  obtain ⟨x, hx, sx⟩ := G.minus
  obtain ⟨y, hy, sy⟩ := G.plus
  let f : Letter → ℝ := fun i => match i with
    | .first => 1
    | _ => 0
  have h := t.event_bound x y (f := f) (by intro i; cases i <;> simp [f])
  rw [(ht x hx).1, (ht y hy).1, sx, sy] at h
  simp only [law, f, first, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero] at h
  exact le_trans h (ht x hx).2

/-- Free deterministic grouping of the three letters into two cells. -/
def Cut (r : Bool → ℝ) : Prop :=
  ∃ tag : Letter → Bool, ∀ s f, p.law s (fun i => f (tag i)) = bitLaw r s f

theorem cut_first : p.Cut p.first := by
  let tag : Letter → Bool := fun i => match i with
    | .first => true
    | _ => false
  refine ⟨tag, ?_⟩
  intro s f
  simp only [law, tag, bitLaw]
  linear_combination f false * p.row_sum s

theorem cut_last : p.Cut p.last := by
  let tag : Letter → Bool := fun i => match i with
    | .last => true
    | _ => false
  refine ⟨tag, ?_⟩
  intro s f
  simp only [law, tag, bitLaw]
  linear_combination f false * p.row_sum s

theorem cut_caps {r : Bool → ℝ} (h : p.Cut r) :
    G.caps p.law ⊆ G.caps (bitLaw r) := by
  obtain ⟨tag, he⟩ := h
  rintro C ⟨t, ht⟩
  refine ⟨t.bind (fun i => .done (tag i)), ?_⟩
  intro x hx
  constructor
  · intro f
    rw [ev_bind, (ht x hx).1]
    exact he _ _
  · rw [cost_bind]
    simp only [cost, ev_const, add_zero]
    exact (ht x hx).2

theorem cut_price {r : Bool → ℝ} (h : p.Cut r) :
    G.price (bitLaw r) ≤ G.price p.law := by
  apply le_csInf (p.feasible G)
  exact fun _ hc => G.price_le _ (p.cut_caps G h hc)

theorem cut_above {r : Bool → ℝ} (h : p.Cut r) {M : ℝ}
    (hm : G.price (bitLaw r) < M) : M ∈ G.caps (bitLaw r) := by
  have ne := (p.feasible G).mono (p.cut_caps G h)
  obtain ⟨C, ⟨t, ht⟩, hC⟩ := exists_lt_of_csInf_lt ne hm
  exact ⟨t, fun x hx => ⟨(ht x hx).1, le_trans (ht x hx).2 hC.le⟩⟩

/-- One adaptive trial, followed on erasure only by the given finite tree. -/
def retry (A B : Tree I Bool) (t : Tree I Letter) : Tree I Letter :=
  (p.trial A B).bind (fun o => match o with
    | some i => .done i
    | none => t)

variable {A B : Tree I Bool} {x : I → Bool} {s : Bool}

theorem retry_law (ha : A.Answers x (p.first s)) (hb : B.Answers x (p.last s))
    {t : Tree I Letter} (ht : ∀ f, t.ev x f = p.law s f) (f : Letter → ℝ) :
    (p.retry A B t).ev x f = p.law s f := by
  rw [retry, ev_bind, p.trial_law ha hb, div_eq_iff p.WPos.ne']
  simp only [ev, ht, law]
  ring

theorem retry_cost (ha : A.Answers x (p.first s)) (hb : B.Answers x (p.last s))
    (t : Tree I Letter) :
    p.W * (p.retry A B t).cost x =
      p.bill s (A.cost x) (B.cost x) + (p.W - 1) * t.cost x := by
  rw [retry, cost_bind, p.trial_law ha hb, mul_add, p.trial_cost ha hb,
    mul_div_cancel₀ _ p.WPos.ne']
  simp only [cost, mul_zero, zero_add]

/-- Every feasible cap gives a new feasible cap. No optimal sampler is assumed. -/
theorem retry_cap {M C : ℝ} (hA : M ∈ G.caps (bitLaw p.first))
    (hB : M ∈ G.caps (bitLaw p.last)) (ht : C ∈ G.caps p.law) :
    (p.factor * M + (p.W - 1) * C) / p.W ∈ G.caps p.law := by
  have hM : 0 ≤ M := by
    obtain ⟨x₀, hx, _⟩ := G.minus
    obtain ⟨u, hu⟩ := hA
    exact le_trans (u.cost0 x₀) (hu x₀ hx).2
  obtain ⟨aTest, ha⟩ := hA
  obtain ⟨bTest, hb⟩ := hB
  obtain ⟨t, he⟩ := ht
  refine ⟨p.retry aTest bTest t, ?_⟩
  intro y hy
  have h1 : aTest.Answers y (p.first (G.sign y)) := (ha y hy).1
  have h2 : bTest.Answers y (p.last (G.sign y)) := (hb y hy).1
  refine ⟨p.retry_law h1 h2 (he y hy).1, ?_⟩
  rw [le_div_iff p.WPos, mul_comm, p.retry_cost h1 h2]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (he y hy).2 p.surplus.le)
  apply le_trans (p.bill_le _ (ha y hy).2 (hb y hy).2)
  rw [p.bill_rows]
  exact mul_le_mul_of_nonneg_right (p.factor_ge _) hM

/-- Solve the retry inequality at the infimum without assuming attainment. -/
theorem price_cap {M : ℝ} (hA : M ∈ G.caps (bitLaw p.first))
    (hB : M ∈ G.caps (bitLaw p.last)) : G.price p.law ≤ p.factor * M := by
  have lower : (p.W * G.price p.law - p.factor * M) / (p.W - 1) ≤ G.price p.law := by
    apply le_csInf (p.feasible G)
    intro C hc
    rw [div_le_iff p.surplus]
    have h := G.price_le _ (p.retry_cap G hA hB hc)
    linarith only [(le_div_iff p.WPos).mp h]
  linarith only [(div_le_iff p.surplus).mp lower]

theorem factor_pos : 0 < p.factor := by
  have g : min (p.H - p.L) (p.R - p.T) ≤ 1 :=
    le_trans (min_le_left _ _) (le_trans (sub_le_self _ p.L0) (p.first_le false))
  have h := mul_le_one p.eLe (lt_min p.leftGap p.rightGap).le g
  unfold factor
  linarith only [h]

/-- Only domination at the two extreme cuts is needed, even on different
finite promises. Equality of all binary prices implies both hypotheses. -/
theorem adaptive_strict {m : ℕ} (F : Problem m)
    (hA : G.price (bitLaw p.first) ≤ F.price (bitLaw p.first))
    (hB : G.price (bitLaw p.last) ≤ F.price (bitLaw p.last)) :
    G.price p.law ≤ p.factor * F.price p.law ∧
    p.factor * F.price p.law < 2 * F.price p.law := by
  refine ⟨?_, mul_lt_mul_of_pos_right p.factor_lt (p.price_pos F)⟩
  by_contra! bad
  have h : F.price p.law < G.price p.law / p.factor := by
    rw [lt_div_iff p.factor_pos, mul_comm]
    exact bad
  obtain ⟨M, hM, hM'⟩ := exists_between h
  have ca := p.cut_above G p.cut_first
    (lt_of_le_of_lt (le_trans hA (p.cut_price F p.cut_first)) hM)
  have cb := p.cut_above G p.cut_last
    (lt_of_le_of_lt (le_trans hB (p.cut_price F p.cut_last)) hM)
  have hlt := (lt_div_iff p.factor_pos).mp hM'
  rw [mul_comm] at hlt
  exact (not_lt_of_ge (p.price_cap G ca cb)) hlt

/-- An actual finite exact tree achieves a cap strictly below twice the
reference price, even if neither price is assumed to be a minimum. -/
theorem strict_tree {m : ℕ} (F : Problem m)
    (hA : G.price (bitLaw p.first) ≤ F.price (bitLaw p.first))
    (hB : G.price (bitLaw p.last) ≤ F.price (bitLaw p.last)) :
    ∃ C ∈ G.caps p.law, C < 2 * F.price p.law := by
  obtain ⟨h, h'⟩ := p.adaptive_strict G F hA hB
  exact exists_lt_of_csInf_lt (p.feasible G) (lt_of_le_of_lt h h')

end Target

/-! ## Kernel dependency audit -/

#print axioms Target.middle
#print axioms Target.reserveA
#print axioms Target.reserveB
#print axioms Target.surplus
#print axioms Target.success_range
#print axioms Target.reserve_exact
#print axioms Target.hits
#print axioms Extreme.posterior
#print axioms Extreme.boundary
#print axioms Target.fillU
#print axioms Target.fillV
#print axioms Target.common_pool
#print axioms Target.pool_only_erasure
#print axioms Target.endpoints
#print axioms Tree.cost_bind
#print axioms Target.trial_law
#print axioms Target.trial_success
#print axioms Target.trial_cost
#print axioms Target.bill_rows
#print axioms Target.conditional_strict
#print axioms Target.price_pos
#print axioms Target.retry_cap
#print axioms Target.adaptive_strict
#print axioms Target.strict_tree

end HStrict
end
