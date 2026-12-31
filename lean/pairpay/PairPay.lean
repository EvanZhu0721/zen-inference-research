import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Whole-pair proposals at the disclosure floor

A card and a prefix are bits. A proposal is a prefix and a kind. One of each
kind has mass X or Y *per prefix*. The first request is unconditional. All
counts in a Bill exclude that request until `requests` adds it back.

The probability space used here is discrete. We group failed continuations
by length, retaining the last kind, final open flag, first word, early open
flag and light. The four-way transition is the same at every request.
-/

noncomputable section
namespace PairPay

inductive Kind | dbl | mix deriving DecidableEq
inductive Light | bright | dim deriving DecidableEq
inductive Branch | folded | early deriving DecidableEq
inductive Aim | doubleOnly | anySuffix deriving DecidableEq
open Kind Light Branch Aim

def second (i : Bool) : Kind → Bool
  | dbl => i
  | mix => !i

def UnitProb (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

theorem UnitProb.compl {x : ℝ} (hx : UnitProb x) : UnitProb (1 - x) :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

structure Params where
  d : ℝ
  a : ℝ
  b : ℝ
  d0 : 0 < d
  d1 : d < 1
  b0 : 0 ≤ b
  ba : b < a
  a1 : a ≤ 1

namespace Params
variable (p : Params)

def h := (1 + p.d) / 2
def l := (1 - p.d) / 2
def c := p.l * p.h
def w := (p.a - p.b) * p.l * p.d
def k := p.w / (1 - p.b)
def X := (p.h ^ 2 - p.k) / (1 + p.d)
def Y := (p.c + p.k) / (1 + p.d)
def rStar := 2 * p.Y * p.h ^ 2 / (p.h ^ 2 - p.k)
def price := p.h ^ 2 / p.X

def Capacity : Prop := p.l ^ 2 ≤ p.X ∧ p.c ≤ p.Y
def A : Prop :=
  p.Capacity ∧ p.rStar ≤ min (1 - p.b) (1 - 2 * p.a * p.Y)

theorem h_pos : 0 < p.h := by unfold h; linarith [p.d0]
theorem l_pos : 0 < p.l := by unfold l; linarith [p.d1]
theorem c_pos : 0 < p.c := mul_pos p.l_pos p.h_pos
theorem a_pos : 0 < p.a := p.b0.trans_lt p.ba
theorem b_lt : p.b < 1 := p.ba.trans_le p.a1
theorem denom_pos : 0 < 1 + p.d := by linarith [p.d0]
theorem w_pos : 0 < p.w :=
  mul_pos (mul_pos (sub_pos.mpr p.ba) p.l_pos) p.d0

theorem X_pos (cap : p.Capacity) : 0 < p.X :=
  (pow_pos p.l_pos 2).trans_le cap.1
theorem Y_pos (cap : p.Capacity) : 0 < p.Y := p.c_pos.trans_le cap.2

theorem two_l : 2 * p.l + p.d = 1 := by unfold l; ring
theorem low_sum : p.l ^ 2 + p.c = p.l := by unfold c l h; ring
theorem high_sum : p.h ^ 2 = p.l ^ 2 + p.d := by unfold l h; ring
theorem low_high : p.l + p.d = p.h := by unfold l h; ring

theorem half : p.X + p.Y = 1 / 2 := by
  rw [X, Y, ← add_div, div_eq_iff p.denom_pos.ne']
  unfold c l h
  ring

theorem k_balance : (1 - p.b) * p.k = p.w :=
  mul_div_cancel₀ _ (sub_pos.mpr p.b_lt).ne'

theorem Y_balance : (1 - p.b) * (p.Y - p.c + p.d * p.Y) = p.w := by
  have t : (1 + p.d) * p.Y = p.c + p.k := mul_div_cancel₀ _ p.denom_pos.ne'
  rw [show p.Y - p.c + p.d * p.Y = p.k by linarith, k_balance]

theorem price_alt (cap : p.Capacity) :
    p.price = (1 + p.d) / (1 - p.k / p.h ^ 2) := by
  have hp : 0 < p.h ^ 2 := pow_pos p.h_pos _
  have hx : p.X * (1 + p.d) = p.h ^ 2 - p.k :=
    div_mul_cancel₀ _ p.denom_pos.ne'
  have hk : 0 < p.h ^ 2 - p.k := hx ▸ mul_pos (p.X_pos cap) p.denom_pos
  have ht : 0 < 1 - p.k / p.h ^ 2 :=
    sub_pos.mpr ((div_lt_one hp).mpr (sub_pos.mp hk))
  rw [price, div_eq_div_iff (p.X_pos cap).ne' ht.ne', mul_sub,
    mul_one, mul_div_cancel₀ _ hp.ne', mul_comm (1 + p.d), hx]

/-- The first argument of the four-way sum tells whether the prefix matches
a given bit. Exchanging the reference bit just permutes the two blocks. -/
def q : Kind → ℝ
  | dbl => p.X
  | mix => p.Y

def draw (f : Bool → Kind → ℝ) : ℝ :=
  p.q dbl * f true dbl + p.q mix * f true mix +
  (p.q dbl * f false dbl + p.q mix * f false mix)

theorem proposal (cap : p.Capacity) :
    (∀ z, UnitProb (p.q z)) ∧ p.draw (fun _ _ => 1) = 1 := by
  have hX := p.X_pos cap
  have hY := p.Y_pos cap
  constructor
  · intro z
    cases z <;> simp only [q, UnitProb] <;> constructor <;> linarith [p.half]
  · simp only [draw, q, mul_one]
    linarith [p.half]

/-- Conditional on the cached proposal, before looking at the card. -/
def foldCoin : Kind → ℝ
  | dbl => p.l ^ 2 / p.X
  | mix => p.c / p.Y

def light : Branch → Light → ℝ
  | folded, bright => p.a
  | folded, dim => 1 - p.a
  | early, bright => p.b
  | early, dim => 1 - p.b

/-- Conditional on folded, the light, and the cached kind. -/
def switchCoin : Light → Kind → ℝ
  | bright, mix => p.w / (p.a * p.c)
  | _, _ => 0

theorem mixed_room : p.w < p.a * p.c := by
  have t : p.d < p.h := by linarith [p.low_high, p.l_pos]
  calc
    p.w ≤ p.a * p.l * p.d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sub_le_self _ p.b0) p.l_pos.le) p.d0.le
    _ < p.a * p.l * p.h := mul_lt_mul_of_pos_left t (mul_pos p.a_pos p.l_pos)
    _ = p.a * p.c := mul_assoc _ _ _

theorem decisions (cap : p.Capacity) :
    (∀ z, UnitProb (p.foldCoin z)) ∧
    (∀ s r, UnitProb (p.light s r)) ∧
    (∀ s, p.light s bright + p.light s dim = 1) ∧
    (∀ r z, UnitProb (p.switchCoin r z)) := by
  have ha : UnitProb p.a := ⟨p.a_pos.le, p.a1⟩
  have hb : UnitProb p.b := ⟨p.b0, p.b_lt.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_|_)
    · exact ⟨div_nonneg (sq_nonneg _) (p.X_pos cap).le, (div_le_one (p.X_pos cap)).mpr cap.1⟩
    · exact ⟨div_nonneg p.c_pos.le (p.Y_pos cap).le, (div_le_one (p.Y_pos cap)).mpr cap.2⟩
  · rintro (_|_) (_|_)
    · exact ha
    · exact ha.compl
    · exact hb
    · exact hb.compl
  · rintro (_|_) <;> simp [light]
  · have ht := mul_pos p.a_pos p.c_pos
    have hs : UnitProb (p.w / (p.a * p.c)) :=
      ⟨div_nonneg p.w_pos.le ht.le, (div_le_one ht).mpr p.mixed_room.le⟩
    rintro (_|_) (_|_) <;> first | exact hs | exact ⟨le_rfl, zero_le_one⟩

def stock (s : Branch) (z : Kind) :=
  p.q z * (match s with
    | folded => p.foldCoin z
    | early => 1 - p.foldCoin z)

theorem allocation (cap : p.Capacity) :
    p.stock folded dbl = p.l ^ 2 ∧ p.stock folded mix = p.c ∧
    p.stock early dbl = p.X - p.l ^ 2 ∧ p.stock early mix = p.Y - p.c := by
  simp only [stock, q, foldCoin, mul_sub, mul_one,
    mul_div_cancel₀ _ (p.X_pos cap).ne', mul_div_cancel₀ _ (p.Y_pos cap).ne', and_self]

theorem residual : (p.X - p.l ^ 2) + (p.Y - p.c) = p.d / 2 := by
  linarith [p.half, p.low_sum, p.two_l]

theorem switched (cap : p.Capacity) :
    p.light folded bright * p.stock folded mix * p.switchCoin bright mix = p.w := by
  rw [light, (p.allocation cap).2.1, switchCoin, mul_div_cancel₀ _ (mul_pos p.a_pos p.c_pos).ne']

end Params

/-- A success with a specified kind after n failures. Index zero is reserved
for using the cache. This lemma also allows immediate success (s = 1). -/
def geometric (s v : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 - s) ^ n * v

theorem geometric_sums {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) (v : ℝ) :
    HasSum (geometric s v) (v / s) ∧
    HasSum (fun n : ℕ => (n : ℝ) * geometric s v n) (v / s ^ 2) := by
  have hn := sub_nonneg.mpr hu
  have hl : 1 - s < 1 := sub_lt_self _ hs
  have hg := hasSum_geometric_of_lt_one hn hl
  have hd := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖1 - s‖ < 1 by rwa [Real.norm_of_nonneg hn])
  rw [sub_sub_cancel] at hg hd
  constructor
  · apply (hasSum_nat_add_iff' 1).mp
    simpa [geometric, div_eq_mul_inv, mul_comm] using hg.mul_right v
  · apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one, geometric, mul_zero, sub_zero]
    have hval : ((1 - s) / s ^ 2 + s⁻¹) * v = v / s ^ 2 := by
      field_simp [hs.ne']
      ring
    rw [← hval]
    apply ((hd.add hg).mul_right v).congr_fun
    intro n
    push_cast
    ring

/-- Three different projections of one joint law, all derived by summation.
An atom records the output kind, whether any reading took place, and the
number of extra proposals. A Bill may have total mass less than one. -/
structure Bill where
  atom : Kind → Bool → ℕ → ℝ
  pay : Kind → ℝ
  reads : ℝ
  extra : ℝ
  pay_sum : ∀ z, HasSum (fun n => atom z false n + atom z true n) (pay z)
  read_sum : HasSum (fun n => atom dbl true n + atom mix true n) reads
  extra_sum : HasSum (fun n : ℕ => (n : ℝ) *
    ((atom dbl false n + atom dbl true n) + (atom mix false n + atom mix true n))) extra

namespace Bill
variable (u v : Bill)

def mass := u.pay dbl + u.pay mix
def duration (n : ℕ) := (u.atom dbl false n + u.atom dbl true n) +
  (u.atom mix false n + u.atom mix true n)
def requests := u.mass + u.extra
def Positive : Prop := ∀ z o n, 0 ≤ u.atom z o n

theorem total_sum : HasSum u.duration u.mass := (u.pay_sum dbl).add (u.pay_sum mix)

theorem request_sum : HasSum (fun n : ℕ => ((n : ℝ) + 1) * u.duration n) u.requests := by
  apply (u.total_sum.add u.extra_sum).congr_fun
  intro n
  unfold duration
  ring

theorem pay_nonneg (hu : u.Positive) (z) : 0 ≤ u.pay z :=
  (u.pay_sum z).nonneg fun n => add_nonneg (hu z false n) (hu z true n)

def scale (t : ℝ) : Bill where
  atom z o n := t * u.atom z o n
  pay z := t * u.pay z
  reads := t * u.reads
  extra := t * u.extra
  pay_sum z := ((u.pay_sum z).mul_left t).congr_fun fun n => by ring
  read_sum := (u.read_sum.mul_left t).congr_fun fun n => by ring
  extra_sum := (u.extra_sum.mul_left t).congr_fun fun n => by ring

def plus : Bill where
  atom z o n := u.atom z o n + v.atom z o n
  pay z := u.pay z + v.pay z
  reads := u.reads + v.reads
  extra := u.extra + v.extra
  pay_sum z := ((u.pay_sum z).add (v.pay_sum z)).congr_fun fun n => by ring
  read_sum := (u.read_sum.add v.read_sum).congr_fun fun n => by ring
  extra_sum := (u.extra_sum.add v.extra_sum).congr_fun fun n => by ring

theorem Positive.scale {u : Bill} (hu : u.Positive) {t} (ht : 0 ≤ t) :
    (u.scale t).Positive := fun z o n => mul_nonneg ht (hu z o n)

theorem Positive.plus {u v : Bill} (hu : u.Positive) (hv : v.Positive) :
    (u.plus v).Positive := fun z o n => add_nonneg (hu z o n) (hv z o n)

def keep (k : Kind) (opened : Bool) : Bill where
  atom z o n := if n = 0 then (if z = k ∧ o = opened then 1 else 0) else 0
  pay z := if z = k then 1 else 0
  reads := if opened then 1 else 0
  extra := 0
  pay_sum z := by
    apply (hasSum_ite_eq 0 _).congr_fun
    intro n
    cases opened <;> by_cases e : z = k <;> simp [e]
  read_sum := by
    apply (hasSum_ite_eq 0 _).congr_fun
    intro n
    cases opened <;> cases k <;> simp
  extra_sum := by
    apply hasSum_zero.congr_fun
    intro n
    by_cases e : n = 0 <;> simp [e]

theorem keep_positive (k o) : (keep k o).Positive := by
  intro z j n
  simp only [keep]
  split_ifs <;> norm_num

def empty : Bill := (keep dbl false).scale 0
theorem empty_positive : empty.Positive := (keep_positive _ _).scale le_rfl

end Bill

namespace Params
variable (p : Params)

/-- One proposal, classified relative to the prefix already sent. -/
def accept (t : Aim) (samePrefix : Bool) (z : Kind) : Bool :=
  samePrefix && (t == anySuffix || z == dbl)

def hit (t : Aim) (z : Kind) :=
  p.draw fun m k => if accept t m k ∧ k = z then 1 else 0

def miss (t : Aim) :=
  p.draw fun m k => if accept t m k then 0 else 1

def rate (t : Aim) := p.hit t dbl + p.hit t mix

theorem hits (t) : p.hit t dbl = p.X ∧
    p.hit t mix = (if t = anySuffix then p.Y else 0) := by
  cases t <;> simp [hit, draw, accept, q]

theorem rates : p.rate doubleOnly = p.X ∧ p.rate anySuffix = 1 / 2 := by
  simp [rate, (p.hits _).1, (p.hits _).2, p.half]

theorem misses (t) : p.miss t = 1 - p.rate t := by
  cases t
  · simp [miss, draw, accept, q, p.rates.1]
    linarith [p.half]
  · simp [miss, draw, accept, q, p.rates.2, p.half]
    norm_num

theorem rate_bounds (cap : p.Capacity) (t) : 0 < p.rate t ∧ p.rate t ≤ 1 := by
  cases t
  · rw [p.rates.1]
    exact ⟨p.X_pos cap, ((p.proposal cap).1 dbl).2⟩
  · rw [p.rates.2]
    norm_num

/-- Exact mass for the last proposal to have kind z after n extra requests.
The recursion below removes one actual four-way request at a time. -/
def stop (t : Aim) (z : Kind) := geometric (p.rate t) (p.hit t z)

theorem stop_step (t z n) :
    p.stop t z (n + 1) = p.draw fun m k =>
      if accept t m k then (if n = 0 ∧ k = z then 1 else 0) else p.stop t z n := by
  cases n with
  | zero =>
    cases t <;> simp [stop, geometric, hit, draw, accept]
  | succ n =>
    have hstep : p.stop t z (n + 1 + 1) = p.miss t * p.stop t z (n + 1) := by
      rw [p.misses]
      simp only [stop, geometric, pow_succ]
      ring
    rw [hstep]
    cases t <;> simp [miss, draw, accept] <;> ring

theorem stop_sums (cap : p.Capacity) (t z) :
    HasSum (p.stop t z) (p.hit t z / p.rate t) ∧
    HasSum (fun n : ℕ => (n : ℝ) * p.stop t z n) (p.hit t z / p.rate t ^ 2) :=
  geometric_sums (p.rate_bounds cap t).1 (p.rate_bounds cap t).2 _

theorem wait_sums (cap : p.Capacity) (t) :
    HasSum (fun n => p.stop t dbl n + p.stop t mix n) 1 ∧
    HasSum (fun n : ℕ => (n : ℝ) * (p.stop t dbl n + p.stop t mix n)) (1 / p.rate t) := by
  have hd := p.stop_sums cap t dbl
  have hm := p.stop_sums cap t mix
  have hp := (p.rate_bounds cap t).1.ne'
  constructor
  · have hs := hd.1.add hm.1
    rw [← add_div, show p.hit t dbl + p.hit t mix = p.rate t from rfl, div_self hp] at hs
    exact hs
  · have hs := hd.2.add hm.2
    have hval : p.hit t dbl / p.rate t ^ 2 + p.hit t mix / p.rate t ^ 2 = 1 / p.rate t := by
      rw [← add_div, show p.hit t dbl + p.hit t mix = p.rate t from rfl]
      field_simp [hp]
      ring
    rw [hval] at hs
    exact hs.congr_fun fun n => mul_add _ _ _

def wait (cap : p.Capacity) (t : Aim) : Bill where
  atom z o n := if o then p.stop t z n else 0
  pay z := p.hit t z / p.rate t
  reads := 1
  extra := 1 / p.rate t
  pay_sum z := by simpa using (p.stop_sums cap t z).1
  read_sum := (p.wait_sums cap t).1
  extra_sum := by simpa using (p.wait_sums cap t).2

theorem wait_positive (cap : p.Capacity) (t) : (p.wait cap t).Positive := by
  have hm := sub_nonneg.mpr (p.rate_bounds cap t).2
  intro z o n
  have hz : 0 ≤ p.hit t z := by
    cases z
    · rw [(p.hits t).1]; exact (p.X_pos cap).le
    · rw [(p.hits t).2]; split <;> first | exact (p.Y_pos cap).le | exact le_rfl
  cases o
  · exact le_rfl
  · cases n
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg hm _) hz

theorem wait_pay (cap : p.Capacity) :
    (p.wait cap doubleOnly).pay dbl = 1 ∧ (p.wait cap doubleOnly).pay mix = 0 ∧
    (p.wait cap anySuffix).pay dbl = 2 * p.X ∧ (p.wait cap anySuffix).pay mix = 2 * p.Y := by
  simp [wait, p.rates.1, p.rates.2, (p.hits _).1, (p.hits _).2, (p.X_pos cap).ne']
  constructor <;> ring

/-! ## The policy

All cache labels in an early row are relative to the sent prefix. On this
branch the card has already been opened and determines that prefix. On a
folded row the first possible use of the card is *inside* the switch.
-/

open Bill

def onFold (cap : p.Capacity) (card i : Bool) (r : Light) (z : Kind) : Bill :=
  let s := p.switchCoin r z
  let after := if i = card then p.wait cap doubleOnly else keep z true
  ((keep z false).scale (1 - s)).plus (after.scale s)

def onEarly (cap : p.Capacity) (r : Light) (matchesFirst : Bool) (z : Kind) : Bill :=
  if accept (if r = bright then doubleOnly else anySuffix) matchesFirst z then
    keep z true
  else
    p.wait cap (if r = bright then doubleOnly else anySuffix)

/-- The light is sampled after the private fold decision. It depends on
that flag alone, even conditional on the exact cached proposal. -/
def ticket (s : Branch) (r : Light) (z : Kind) := p.light s r * p.stock s z

theorem fresh (cap : p.Capacity) (s z) :
    (∀ r, p.ticket s r z = p.light s r * p.stock s z) ∧
    p.ticket s bright z + p.ticket s dim z = p.stock s z ∧
    (0 < p.stock s z → ∀ r, p.ticket s r z / p.stock s z = p.light s r) := by
  refine ⟨fun _ => rfl, ?_, fun hs r => ?_⟩
  · rw [ticket, ticket, ← add_mul, (p.decisions cap).2.2.1, one_mul]
  · rw [ticket, mul_div_cancel_right₀ _ hs.ne']

/-- One prefix and report. An early row includes both possible first
bits of the cached proposal. The opposite block cannot be delivered. -/
def row (cap : p.Capacity) (card i : Bool) (s : Branch) (r : Light) : Bill :=
  match s with
  | folded =>
    ((p.onFold cap card i r dbl).scale (p.ticket folded r dbl)).plus
     ((p.onFold cap card i r mix).scale (p.ticket folded r mix))
  | early =>
    if i = card then
      let block := fun m =>
        ((p.onEarly cap r m dbl).scale (p.ticket early r dbl)).plus
         ((p.onEarly cap r m mix).scale (p.ticket early r mix))
      (block true).plus (block false)
    else empty

def receipt (cap : p.Capacity) (card i : Bool) (r : Light) : Bill :=
  (p.row cap card i folded r).plus (p.row cap card i early r)

def byFirst (cap : p.Capacity) (card i : Bool) : Bill :=
  (p.receipt cap card i bright).plus (p.receipt cap card i dim)

def play (cap : p.Capacity) (card : Bool) : Bill :=
  (p.byFirst cap card card).plus (p.byFirst cap card (!card))

theorem ticket_nonneg (cap : p.Capacity) (s r z) : 0 ≤ p.ticket s r z := by
  have hf := (p.decisions cap).1 z
  refine mul_nonneg ((p.decisions cap).2.1 s r).1
    (mul_nonneg ((p.proposal cap).1 z).1 ?_)
  cases s
  · exact hf.1
  · exact hf.compl.1

theorem onFold_positive (cap : p.Capacity) (card i r z) :
    (p.onFold cap card i r z).Positive := by
  have hs := (p.decisions cap).2.2.2 r z
  apply ((keep_positive z false).scale hs.compl.1).plus
  apply Positive.scale _ hs.1
  split
  · exact p.wait_positive cap _
  · exact keep_positive _ _

theorem onEarly_positive (cap : p.Capacity) (r m z) :
    (p.onEarly cap r m z).Positive := by
  unfold onEarly
  split_ifs <;> first | exact keep_positive _ _ | exact p.wait_positive cap _

theorem row_positive (cap : p.Capacity) (card i s r) : (p.row cap card i s r).Positive := by
  have h := p.ticket_nonneg cap
  cases s
  · exact ((p.onFold_positive cap card i r dbl).scale (h _ _ _)).plus
      ((p.onFold_positive cap card i r mix).scale (h _ _ _))
  · by_cases hi : i = card
    · rw [row, if_pos hi]
      have block := fun m => ((p.onEarly_positive cap r m dbl).scale (h early r dbl)).plus
        ((p.onEarly_positive cap r m mix).scale (h early r mix))
      exact (block true).plus (block false)
    · rw [row, if_neg hi]
      exact empty_positive

theorem play_positive (cap : p.Capacity) (card) : (p.play cap card).Positive := by
  have g := fun i r => (p.row_positive cap card i folded r).plus
    (p.row_positive cap card i early r)
  have f := fun i => (g i bright).plus (g i dim)
  exact (f card).plus (f (!card))

/-- A convenient interface to the four projections of a Bill. -/
def Records (u : Bill) (D M R E : ℝ) : Prop :=
  u.pay dbl = D ∧ u.pay mix = M ∧ u.reads = R ∧ u.extra = E

theorem Records.total {u : Bill} {D M R E} (hu : Records u D M R E) :
    u.mass = D + M := by rw [mass, hu.1, hu.2.1]

theorem Records.join {u v : Bill} {d m r e d' m' r' e'}
    (hu : Records u d m r e) (hv : Records v d' m' r' e') :
    Records (u.plus v) (d + d') (m + m') (r + r') (e + e') := by
  simp [Records, plus, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2,
    hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]

/-! ## Deriving the ledger, including opening mass and extra requests -/

theorem wait_stats (cap : p.Capacity) (t) :
    (p.wait cap t).reads = 1 ∧ (p.wait cap t).extra = 1 / p.rate t :=
  ⟨rfl, rfl⟩

theorem folded_bright (cap : p.Capacity) (card i) :
    Records (p.row cap card i folded bright)
      (p.a * p.l ^ 2 + if i = card then p.w else 0)
      (p.a * p.c - if i = card then p.w else 0)
      p.w (if i = card then p.w / p.X else 0) := by
  have ha := p.allocation cap
  have hw := p.wait_pay cap
  have hs := p.wait_stats cap doubleOnly
  rw [← p.switched cap]
  by_cases e : i = card <;>
    simp [Records, row, onFold, e, ticket, light, ha.1, ha.2.1, plus, scale, keep,
      switchCoin, hw.1, hw.2.1, hs.1, hs.2, p.rates.1]
  (repeat' constructor) <;> ring

theorem folded_dim (cap : p.Capacity) (card i) :
    Records (p.row cap card i folded dim)
      ((1 - p.a) * p.l ^ 2) ((1 - p.a) * p.c) 0 0 := by
  have ha := p.allocation cap
  simp [Records, row, onFold, ticket, light, ha.1, ha.2.1, plus, scale, keep, switchCoin]

theorem early_other (cap : p.Capacity) {card i} (e : i ≠ card) (r) :
    Records (p.row cap card i early r) 0 0 0 0 := by
  simp [Records, row, e, empty, scale]

theorem early_bright (cap : p.Capacity) (card) :
    Records (p.row cap card card early bright) (p.b * p.d) 0 (p.b * p.d)
      (p.b * (p.d - p.X + p.l ^ 2) / p.X) := by
  have h := p.allocation cap
  have hw := p.wait_pay cap
  have hs := p.wait_stats cap doubleOnly
  have hd : p.d = 2 * ((p.X - p.l ^ 2) + (p.Y - p.c)) := by linarith [p.residual]
  simp [Records, row, onEarly, accept, ticket, light, h.2.2.1, h.2.2.2, plus, scale,
    keep, hw.1, hw.2.1, hs.1, hs.2, p.rates.1, hd]
  (repeat' constructor) <;> ring

theorem dim_misses (cap : p.Capacity) :
    p.ticket early dim dbl + p.ticket early dim mix = (1 - p.b) * (p.d / 2) := by
  have h := p.allocation cap
  rw [ticket, ticket, h.2.2.1, h.2.2.2, ← mul_add, p.residual, light]

theorem early_dim (cap : p.Capacity) (card) :
    Records (p.row cap card card early dim)
      ((1 - p.b) * p.d - p.w) p.w ((1 - p.b) * p.d) ((1 - p.b) * p.d) := by
  have h := p.allocation cap
  have hw := p.wait_pay cap
  have hs := p.wait_stats cap anySuffix
  have hD : p.ticket early dim dbl = (1 - p.b) * (p.d / 2 - (p.Y - p.c)) := by
    rw [ticket, light, h.2.2.1]
    congr 1
    linarith [p.residual]
  have hM : p.ticket early dim mix = (1 - p.b) * (p.Y - p.c) := by
    rw [ticket, light, h.2.2.2]
  have hX : p.X = 1 / 2 - p.Y := by linarith [p.half]
  rw [← p.Y_balance]
  simp [Records, row, onEarly, accept, hD, hM, plus, scale, keep,
    hw.2.2.1, hw.2.2.2, hs.1, hs.2, p.rates.2, hX]
  (repeat' constructor) <;> ring

/-! ## The delivered law

The light may inform a listener about the first word. The second toss has
its prescribed law even conditional on the first word *and* the light.
-/

def toss (card bit : Bool) : ℝ := if bit = card then p.h else p.l

def firstReport (card i : Bool) (r : Light) :=
  p.l * p.light folded r + if i = card then p.d * p.light early r else 0

theorem row_mass (cap : p.Capacity) (card i r) :
    (p.row cap card i folded r).mass = p.l * p.light folded r ∧
    (p.row cap card i early r).mass =
      if i = card then p.d * p.light early r else 0 := by
  constructor
  · cases r
    · rw [(p.folded_bright cap card i).total, light]
      linarith only [congrArg (p.a * ·) p.low_sum]
    · rw [(p.folded_dim cap card i).total, light]
      rw [← mul_add, p.low_sum, mul_comm]
  · by_cases e : i = card
    · subst i
      cases r
      · rw [(p.early_bright cap card).total, light, if_pos rfl]
        ring
      · rw [(p.early_dim cap card).total, light, if_pos rfl]
        ring
    · rw [(p.early_other cap e r).total, if_neg e, add_zero]

theorem report_mass (cap : p.Capacity) (card i r) :
    (p.receipt cap card i r).mass = p.firstReport card i r := by
  have h := p.row_mass cap card i r
  rw [firstReport, ← h.1, ← h.2]
  simp only [receipt, mass, plus]
  ring

theorem opposite_ne (card : Bool) : (!card) ≠ card := by cases card <;> decide

theorem joint (cap : p.Capacity) (card i r z) :
    (p.receipt cap card i r).pay z = p.firstReport card i r * p.toss card (second i z) := by
  have hf := p.folded_bright cap card i
  have hg := p.folded_dim cap card i
  by_cases e : i = card
  · subst i
    have hr := p.early_bright cap card
    have hs := p.early_dim cap card
    cases r <;> cases z <;>
      simp [receipt, plus, hf.1, hf.2.1, hg.1, hg.2.1, hr.1, hr.2.1, hs.1, hs.2.1,
        firstReport, light, toss, second, opposite_ne, w, c, l, h] <;> ring
  · have ec : (!i) = card := by cases i <;> cases card <;> first | rfl | contradiction
    have hr := p.early_other cap e r
    cases z
    · change (p.row cap card i folded r).pay dbl + (p.row cap card i early r).pay dbl = _
      rw [hr.1]
      cases r <;> simp [hf.1, hg.1, firstReport, light, toss, second, e] <;> ring
    · change (p.row cap card i folded r).pay mix + (p.row cap card i early r).pay mix = _
      rw [hr.2.1]
      cases r <;> simp [hf.2.1, hg.2.1, firstReport, light, toss, second, e, ec, c] <;> ring

theorem conditional (cap : p.Capacity) (card i r z)
    (hp : 0 < (p.receipt cap card i r).mass) :
    (p.receipt cap card i r).pay z / (p.receipt cap card i r).mass =
      p.toss card (second i z) := by
  rw [p.report_mass cap] at hp
  rw [p.joint cap, p.report_mass cap, mul_div_cancel_left₀ _ hp.ne']

theorem first_mass (cap : p.Capacity) (card i) :
    (p.byFirst cap card i).mass = p.toss card i := by
  have e : (p.byFirst cap card i).mass =
      (p.receipt cap card i bright).mass + (p.receipt cap card i dim).mass := by
    simp only [mass, byFirst, plus]
    ring
  rw [e, p.report_mass cap, p.report_mass cap]
  by_cases h : i = card
  · simp [firstReport, light, toss, h, ← p.low_high]
    ring
  · simp [firstReport, light, toss, h]
    ring

theorem pair_law (cap : p.Capacity) (card i z) :
    (p.byFirst cap card i).pay z = p.toss card i * p.toss card (second i z) := by
  have e : p.firstReport card i bright + p.firstReport card i dim = p.toss card i := by
    rw [← p.report_mass cap, ← p.report_mass cap, ← p.first_mass cap card i]
    simp only [mass, byFirst, plus]
    ring
  simp only [byFirst, plus, p.joint cap, ← add_mul, e]

theorem normalized (cap : p.Capacity) (card) : (p.play cap card).mass = 1 := by
  have e : (p.play cap card).mass =
      (p.byFirst cap card card).mass + (p.byFirst cap card (!card)).mass := by
    simp only [mass, play, plus]
    ring
  rw [e, p.first_mass cap, p.first_mass cap, toss, toss, if_pos rfl, if_neg (opposite_ne card)]
  linarith [p.low_high, p.two_l]

/-! ## Disclosure and requests -/

/-- Extra requests come from three disjoint places: a folded switch on
the favored prefix, a bright early miss, or a dim early miss. -/
theorem charges (cap : p.Capacity) (card) :
    (p.play cap card).reads = p.d + 2 * p.w ∧
    (p.play cap card).extra =
      (p.w + p.b * (p.d - p.X + p.l ^ 2)) / p.X + (1 - p.b) * p.d := by
  have e := opposite_ne card
  have same := ((p.folded_bright cap card card).join (p.early_bright cap card)).join
    ((p.folded_dim cap card card).join (p.early_dim cap card))
  have other := ((p.folded_bright cap card (!card)).join (p.early_other cap e bright)).join
    ((p.folded_dim cap card (!card)).join (p.early_other cap e dim))
  have all := same.join other
  unfold play byFirst receipt
  rw [all.2.2.1, all.2.2.2, if_pos (rfl : card = card), if_neg e]
  constructor <;> ring

theorem price_paid (cap : p.Capacity) (card) :
    (p.play cap card).requests = p.price := by
  rw [requests, p.normalized cap, (p.charges cap card).2, price,
    eq_div_iff (p.X_pos cap).ne', add_mul, one_mul, add_mul, div_mul_cancel₀ _ (p.X_pos cap).ne']
  have hx : p.X * (1 + p.d) = p.h ^ 2 - p.k :=
    div_mul_cancel₀ _ p.denom_pos.ne'
  calc
    _ = p.b * p.h ^ 2 + (1 - p.b) * (p.X * (1 + p.d)) + p.w := by
      rw [p.high_sum]
      ring
    _ = p.h ^ 2 := by rw [hx, ← p.k_balance]; ring

/-- The concrete law, including the initial request, is a probability
distribution with the claimed disclosure and cost on each card. -/
theorem attainable (cap : p.Capacity) (card) :
    (∀ i s r, (p.row cap card i s r).Positive) ∧
    (∀ i r z, (p.receipt cap card i r).pay z =
      p.firstReport card i r * p.toss card (second i z)) ∧
    (∀ i z, (p.byFirst cap card i).pay z = p.toss card i * p.toss card (second i z)) ∧
    HasSum (p.play cap card).duration 1 ∧
    HasSum (fun n => (p.play cap card).atom dbl true n + (p.play cap card).atom mix true n)
      (p.d + 2 * p.w) ∧
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * (p.play cap card).duration n) (p.h ^ 2 / p.X) := by
  refine ⟨p.row_positive cap card, p.joint cap card, p.pair_law cap card, ?_, ?_, ?_⟩
  · rw [← p.normalized cap card]
    exact (p.play cap card).total_sum
  · rw [← (p.charges cap card).1]
    exact (p.play cap card).read_sum
  · rw [← price, ← p.price_paid cap card]
    exact (p.play cap card).request_sum

/-- (A) implies the per-card upper bound in both forms of (B).
The restriction on rStar is not needed by the policy. -/
theorem B_of_A (ha : p.A) :
    (∀ card, (p.play ha.1 card).requests = p.h ^ 2 / p.X) ∧
    p.h ^ 2 / p.X = (1 + p.d) / (1 - p.k / p.h ^ 2) :=
  ⟨p.price_paid ha.1, p.price_alt ha.1⟩

/-! ## Exact feasibility test for the initial split

The double constraint is slack. If the mixed constraint fails, the proposed
initial split would assign negative mass to mixed early tickets. This says
nothing about the optimality of other algorithms outside (A).
-/

theorem double_slack : p.l ^ 2 < p.X := by
  have hk : p.k ≤ p.l * p.d := by
    rw [k, div_le_iff (sub_pos.mpr p.b_lt), w, mul_assoc, mul_comm (p.l * p.d)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right p.a1 p.b)
      (mul_pos p.l_pos p.d0).le
  have hl : p.l ^ 2 + p.l < 1 := by linarith [p.two_l, p.d0, p.low_sum, p.c_pos]
  have hd := mul_lt_mul_of_pos_right hl p.d0
  rw [X, lt_div_iff p.denom_pos]
  linarith [p.high_sum]

theorem capacity_iff : p.Capacity ↔ (1 - p.b) * p.h ≤ p.a - p.b := by
  rw [Capacity, and_iff_right p.double_slack.le, Y, le_div_iff p.denom_pos,
    show p.c * (1 + p.d) ≤ p.c + p.k ↔ p.c * p.d ≤ p.k by constructor <;> intro <;> linarith,
    k, le_div_iff (sub_pos.mpr p.b_lt), w, c]
  have ht := mul_pos p.l_pos p.d0
  rw [show p.l * p.h * p.d * (1 - p.b) = (1 - p.b) * p.h * (p.l * p.d) by ring,
    mul_assoc (p.a - p.b), mul_le_mul_right ht]

theorem split_fails (bad : p.a - p.b < (1 - p.b) * p.h) :
    p.Y - p.c < 0 := by
  apply sub_neg.mpr
  exact lt_of_not_ge fun h => bad.not_le (p.capacity_iff.mp ⟨p.double_slack.le, h⟩)

theorem chapter_capacity (ha : p.a = 3 / 4) (hb : p.b = 1 / 4) :
    p.Capacity ↔ p.d ≤ 1 / 3 := by
  rw [p.capacity_iff, ha, hb, h]
  constructor <;> intro <;> linarith

theorem full_bright (ha : p.a = 1) : p.Capacity := by
  rw [p.capacity_iff, ha]
  exact mul_le_of_le_one_right (sub_pos.mpr p.b_lt).le (by linarith [p.low_high, p.two_l, p.d1])

theorem no_early_bright (hb : p.b = 0) : p.Capacity ↔ p.h ≤ p.a := by
  simp only [p.capacity_iff, hb, sub_zero, one_mul]

/-! ## Request-by-request interpretation

The relative coordinate m is true iff the cached proposal starts with
the first word i. Every branch of the policy can be evaluated with the
same absolute proposal kernel. -/

theorem recenter (i : Bool) (f : Bool → Kind → ℝ) :
    p.draw (fun j z => f (j == i) z) = p.draw f := by
  cases i <;> simp [draw]
  ring

/-- Conditional on a particular first proposal (m,k), including the
probabilities of making the split and receiving the indicated report. -/
def afterFirst (cap : p.Capacity) (card i : Bool) (s : Branch) (r : Light)
    (m : Bool) (k : Kind) : Bill :=
  match s with
  | folded => if m then
      ((p.onFold cap card i r k).scale (p.light folded r)).scale (p.foldCoin k)
    else empty
  | early => if i = card then
      ((p.onEarly cap r m k).scale (p.light early r)).scale (1 - p.foldCoin k)
    else empty

theorem first_step (cap : p.Capacity) (card i s r z o n) :
    (p.row cap card i s r).atom z o n =
      p.draw fun j k => (p.afterFirst cap card i s r (j == i) k).atom z o n := by
  rw [p.recenter i (fun m k => (p.afterFirst cap card i s r m k).atom z o n)]
  cases s
  · simp [row, afterFirst, draw, scale, plus, ticket, stock, empty]
    ring
  · by_cases e : i = card <;>
      simp [row, afterFirst, draw, scale, plus, ticket, stock, empty, e]
    ring

theorem wait_zero (cap : p.Capacity) (t z o) :
    (p.wait cap t).atom z o 0 = 0 := by cases o <;> rfl

/-- A completed play with no further request returns the actual cached
pair, including the first bit. This also covers switched but retained M. -/
theorem cache_origin (cap : p.Capacity) (card i s r j k z o)
    (hn : (p.afterFirst cap card i s r (j == i) k).atom z o 0 ≠ 0) :
    j = i ∧ k = z := by
  by_contra bad
  have h : ¬(j = i ∧ z = k) := fun e => bad ⟨e.1, e.2.symm⟩
  apply hn
  cases s
  · by_cases a : j = i
    · have b : z ≠ k := fun e => h ⟨a, e⟩
      by_cases e : i = card <;>
        simp [afterFirst, onFold, plus, scale, a, b, e, keep, p.wait_zero]
    · simp [afterFirst, a, empty, scale]
  · by_cases a : i = card
    · have hs (t) : (if accept t (j == i) k then keep k true else p.wait cap t).atom z o 0 = 0 := by
        split
        · rename_i ht
          have he : j = i := by
            simp only [accept, Bool.and_eq_true, beq_iff_eq] at ht
            exact ht.1
          have hb : z ≠ k := fun e => h ⟨he, e⟩
          simp [keep, hb]
        · exact p.wait_zero cap t z o
      simp only [afterFirst, if_pos a, scale, onEarly, hs, mul_zero]
    · simp [afterFirst, a, empty, scale]

/-- The product kernel on a finite list of absolute proposals. -/
def histories : ℕ → (List (Bool × Kind) → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f => p.draw fun j k => histories n fun xs => f ((j,k) :: xs)

theorem histories_const (n : ℕ) (v : ℝ) : p.histories n (fun _ => v) = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [histories, ih, draw, q, ← add_mul]
    rw [p.half]
    ring

/-- The list ends exactly at the first acceptable proposal, with kind z. -/
def finishes (i : Bool) (t : Aim) (z : Kind) : List (Bool × Kind) → Bool
  | [] => false
  | (j,k) :: xs => if accept t (j == i) k then xs.isEmpty && (k == z)
                   else finishes i t z xs

theorem last_pair (i t z) (xs : List (Bool × Kind)) (hx : finishes i t z xs = true) :
    ∃ ys, xs = ys ++ [(i,z)] := by
  induction xs with
  | nil => contradiction
  | cons jk xs ih =>
    obtain ⟨j,k⟩ := jk
    rw [finishes] at hx
    split at hx
    · rename_i ha
      simp only [accept, Bool.and_eq_true, beq_iff_eq] at ha
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      have e : xs = [] := by cases xs <;> first | rfl | exact False.elim (by cases hx.1)
      exact ⟨[], by simp [e, ha.1, hx.2]⟩
    · obtain ⟨ys,hys⟩ := ih hx
      exact ⟨(j,k) :: ys, by rw [hys]; rfl⟩

theorem stop_histories (i t z n) :
    p.histories n (fun xs => if finishes i t z xs then 1 else 0) = p.stop t z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [histories, p.stop_step]
    conv => rhs; rw [← p.recenter i]
    congr 1
    funext j k
    by_cases ha : accept t (j == i) k = true
    · simp only [finishes, if_pos ha]
      cases n
      · simp [histories]
      · simp [histories, p.histories_const, draw]
    · simp only [finishes, if_neg ha]
      exact ih

/-- Which search would follow a cache miss? Folded switch plays can
only need a double. A dim early miss allows either suffix. -/
def query : Branch → Light → Aim
  | early, dim => anySuffix
  | _, _ => doubleOnly

/-- Conditional mass of entering search after a given first proposal.
In particular no card bit is used to decide to open on a folded switch. -/
def enter (card i : Bool) (s : Branch) (r : Light) (m : Bool) (k : Kind) : ℝ :=
  if i = card then
    match s with
    | folded => if m then p.foldCoin k * (p.light folded r * p.switchCoin r k) else 0
    | early => if accept (query early r) m k then 0 else (1 - p.foldCoin k) * p.light early r
  else 0

/-- With at least one further request, every atom is the entrance weight
times the product-kernel sum over lists certified by `last_pair`. -/
theorem search_origin (cap : p.Capacity) (card i s r m k z o n) :
    (p.afterFirst cap card i s r m k).atom z o (n + 1) =
      p.enter card i s r m k *
        (if o then p.histories (n + 1) (fun xs => if finishes i (query s r) z xs then 1 else 0)
         else 0) := by
  rw [p.stop_histories]
  cases s
  · by_cases e : i = card <;> cases m <;>
      simp [afterFirst, enter, e, onFold, plus, scale, keep, empty, wait, query, mul_assoc]
  · by_cases e : i = card <;> cases r <;>
      simp [afterFirst, enter, e, onEarly, query, scale, empty]
    all_goals split <;> simp [keep, wait, mul_assoc]

end Params

#print axioms geometric_sums
#print axioms Params.proposal
#print axioms Params.decisions
#print axioms Params.fresh
#print axioms Params.switched
#print axioms Params.stop_step
#print axioms Params.stop_sums
#print axioms Params.wait_sums
#print axioms Params.first_step
#print axioms Params.cache_origin
#print axioms Params.last_pair
#print axioms Params.stop_histories
#print axioms Params.search_origin
#print axioms Params.folded_bright
#print axioms Params.folded_dim
#print axioms Params.early_bright
#print axioms Params.early_dim
#print axioms Params.early_other
#print axioms Params.row_mass
#print axioms Params.conditional
#print axioms Params.joint
#print axioms Params.normalized
#print axioms Params.charges
#print axioms Params.attainable
#print axioms Params.B_of_A
#print axioms Params.capacity_iff
#print axioms Params.chapter_capacity
#print axioms Params.full_bright
#print axioms Params.no_early_bright

end PairPay
end
