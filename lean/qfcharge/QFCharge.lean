import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Finite accounting for the first two logical openings

All prices are divided by S. The private observation tree retains the ratio
of the minus and plus masses. Only paths of positive plus probability are
needed. An output can have extra minus mass, even if it has no such paths.
-/

noncomputable section
namespace QFCharge

open Finset

/-- One finite draw. The support may also contain points of weight zero. -/
structure Draw (X : Type) where
  support : Finset X
  weight : X → ℝ
  pos : ∀ x ∈ support, 0 ≤ weight x
  total : ∑ x ∈ support, weight x = 1

namespace Draw
variable {X : Type} (d : Draw X)

def E (f : X → ℝ) := ∑ x ∈ d.support, d.weight x * f x

theorem mono {f g : X → ℝ} (h : ∀ x ∈ d.support, f x ≤ g x) : d.E f ≤ d.E g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (d.pos x hx)

@[simp] theorem const (c : ℝ) : d.E (fun _ => c) = c := by
  unfold E
  rw [← sum_mul, d.total, one_mul]

theorem add (f g : X → ℝ) : d.E (fun x => f x + g x) = d.E f + d.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem sub (f g : X → ℝ) : d.E (fun x => f x - g x) = d.E f - d.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem scale (c : ℝ) (f : X → ℝ) : d.E (fun x => c * f x) = c * d.E f := by
  simp only [E, mul_sum, mul_left_comm c]

theorem upper {f : X → ℝ} {c : ℝ} (h : ∀ x ∈ d.support, f x ≤ c) : d.E f ≤ c :=
  (d.mono (g := fun _ => c) h).trans_eq (d.const c)

def uniform (A : Type) [Fintype A] [Nonempty A] : Draw A where
  support := univ
  weight _ := (Fintype.card A : ℝ)⁻¹
  pos := by
    intro a _
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hc]

def coin (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) : Draw Bool where
  support := univ
  weight s := if s then q else 1 - q
  pos := by
    intro s _
    cases s
    · exact sub_nonneg.mpr hq.2
    · exact hq.1
  total := by simp

theorem coin_E (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (f : Bool → ℝ) :
    (coin q hq).E f = (1-q) * f false + q * f true := by
  simp [E, coin, add_comm]

end Draw

/-- A finite tree of draws, including draws conditional on earlier replies. -/
inductive Law (X : Type) : Type 1
  | sure (x : X)
  | sample {A : Type} (d : Draw A) (k : A → Law X)

namespace Law
variable {X : Type}

def E : Law X → (X → ℝ) → ℝ
  | .sure x, f => f x
  | .sample d k, f => d.E fun a => (k a).E f

variable (L : Law X)
@[simp] theorem const (c : ℝ) : L.E (fun _ => c) = c := by
  induction L with
  | sure => rfl
  | sample d k ih => simp [E, ih]

theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : L.E f ≤ L.E g := by
  induction L with
  | sure x => exact h x
  | sample d k ih => exact d.mono fun a _ => ih a

theorem add (f g : X → ℝ) : L.E (fun x => f x + g x) = L.E f + L.E g := by
  induction L with
  | sure => rfl
  | sample d k ih => simp only [E, ih, Draw.add]

theorem sub (f g : X → ℝ) : L.E (fun x => f x - g x) = L.E f - L.E g := by
  induction L with
  | sure => rfl
  | sample d k ih => simp only [E, ih, Draw.sub]

theorem scale (c : ℝ) (f : X → ℝ) : L.E (fun x => c * f x) = c * L.E f := by
  induction L with
  | sure => rfl
  | sample d k ih => simp only [E, ih, Draw.scale]

theorem sum_E {A : Type} (s : Finset A) (f : A → X → ℝ) :
    L.E (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, L.E (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [sum_insert ha, L.add, ih]

end Law


abbrev Rate := {x : ℝ // 0 ≤ x}

def zero : Rate := ⟨0, le_rfl⟩
def one : Rate := ⟨1, zero_le_one⟩
def prod (x y : Rate) : Rate := ⟨x.val * y.val, mul_nonneg x.property y.property⟩

/-- Supporting lines of a convex, nonincreasing score on nonnegative ratios. -/
structure Score where
  H : Rate → ℝ
  slope : Rate → ℝ
  nonpos : ∀ t, slope t ≤ 0
  below : ∀ t x, H t + slope t * (x.val - t.val) ≤ H x
  start : H one = 0

def Score.line (h : Score) (t x : Rate) := h.H t + h.slope t * (x.val - t.val)

theorem Score.anti (h : Score) {x y : Rate} (hxy : x.val ≤ y.val) : h.H y ≤ h.H x :=
  le_trans (le_add_of_nonneg_right
    (mul_nonneg_of_nonpos_of_nonpos (h.nonpos y) (sub_nonpos.mpr hxy))) (h.below y x)

variable {ι Y : Type} [Fintype ι] [Nonempty ι]

def center (a : ι → Rate) : Rate :=
  ⟨(Draw.uniform ι).E (fun i => (a i).val), by
    exact ((Draw.uniform ι).const 0).symm.le.trans
      ((Draw.uniform ι).mono fun i _ => (a i).property)⟩

theorem mean_line (h : Score) (t : Rate) (a : ι → Rate) :
    (Draw.uniform ι).E (fun i => h.line t (a i)) = h.line t (center a) := by
  unfold Score.line
  rw [Draw.add, Draw.const, Draw.scale, Draw.sub, Draw.const]
  rfl

def gap (h : Score) (a : ι → Rate) :=
  (Draw.uniform ι).E (fun i => h.H (a i)) - h.H (center a)

/-- A strict secant through any three support points rules out equality
in the uniform Jensen bound, even when the mean lies at a different knot. -/
theorem gap_pos (h : Score) (a : ι → Rate) (i j k : ι)
    (corner : (h.H (a j) - h.H (a i)) * ((a k).val - (a j).val) <
              (h.H (a k) - h.H (a j)) * ((a j).val - (a i).val)) :
    0 < gap h a := by
  let t := center a
  have strict : ∃ b, h.line t (a b) < h.H (a b) := by
    by_contra no
    have eq (b : ι) : h.H (a b) = h.line t (a b) :=
      le_antisymm (le_of_not_gt (fun hb => no ⟨b, hb⟩)) (h.below t (a b))
    rw [eq i, eq j, eq k] at corner
    unfold Score.line at corner
    exact (ne_of_lt corner) (by ring)
  obtain ⟨b, hb⟩ := strict
  have m : (Draw.uniform ι).E (fun i => h.line t (a i)) <
      (Draw.uniform ι).E (fun i => h.H (a i)) := by
    refine sum_lt_sum (fun x hx =>
      mul_le_mul_of_nonneg_left (h.below t (a x)) ((Draw.uniform ι).pos x hx)) ?_
    have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact ⟨b, mem_univ b, mul_lt_mul_of_pos_left hb (inv_pos.mpr hc)⟩
  rw [mean_line] at m
  simp only [t, Score.line, sub_self, mul_zero, add_zero] at m
  exact sub_pos.mpr m


inductive Buy (ι : Type)
  | I
  | J (j : ι)
  deriving DecidableEq

inductive Field
  | root
  | child (right : Bool)
  deriving DecidableEq

/-- The first private observation includes the initially completed field.
For J, true denotes the exit of ratio zero. -/
inductive First (ι : Type)
  | I (i : ι) (side : Bool) (initial : Field)
  | J (j : ι) (omega : Bool)

/-- A strict second purchase has a positive margin in the local price check. -/
def strict [DecidableEq ι] : First ι → Buy ι → ℝ
  | .I i _ _, .J j => if i = j then 1 else 0
  | _, _ => 1

/-- The second draw is the conditional distribution of the likelihood
*multiplier*. Its pricing and support conditions are only one-step tests. -/
structure Market (ι : Type) where
  score : Score
  a : ι → Rate
  k : ι → Rate
  q : ℝ
  prob : 0 ≤ q ∧ q ≤ 1
  priceJ : ι → ℝ
  u : ℝ
  margin : ℝ
  second : First ι → Buy ι → Draw Rate
  maxRatio : Rate
  limit : ℝ

namespace Market
variable (m : Market ι)

def p := (Draw.uniform ι).E fun i => m.score.H (m.a i)

def initial : First ι → Rate
  | .I i _ _ => m.a i
  | .J j w => if w then zero else m.k j

def fee : Buy ι → ℝ
  | .I => m.p - 6 * m.u
  | .J j => m.priceJ j

def cost : List (Buy ι × Rate) → ℝ
  | [] => 0
  | (b, _) :: xs => m.fee b + cost xs

/-- Only the last rate of a nonempty suffix affects the full record score. -/
def last (t : Rate) : List (Buy ι × Rate) → Rate
  | [] => t
  | (_, z) :: xs => last z xs

variable [DecidableEq ι]

structure Bounds : Prop where
  unit_nonneg : 0 ≤ m.u
  firstJ : ∀ j, (1 - m.q) * m.score.H (m.k j) + m.q * m.score.H zero ≤ m.priceJ j
  first_small : ∀ o, (m.initial o).val ≤ m.maxRatio.val
  next_small : ∀ o b z, z ∈ (m.second o b).support → z.val ≤ m.maxRatio.val
  room : m.score.H zero - m.score.H (prod m.maxRatio m.maxRatio) ≤ m.limit
  limit_nonneg : 0 ≤ m.limit
  price_floor : ∀ b, m.limit ≤ m.fee b

structure Checks extends m.Bounds : Prop where
  next : ∀ o b, (m.second o b).E (fun z => m.score.H (prod (m.initial o) z)) +
      m.margin * strict o b ≤ m.score.H (m.initial o) + m.fee b

theorem cost_nonneg (c : m.Checks) (xs : List (Buy ι × Rate)) : 0 ≤ m.cost xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (c.limit_nonneg.trans (c.price_floor x.1)) ih

/-- The first later purchase suffices to pay for the entire remaining gain.
No independence or transition law is imposed on these later purchases. -/
theorem suffix_bound (c : m.Checks) (o : First ι) (b : Buy ι)
    (z : Rate) (hz : z ∈ (m.second o b).support) (xs : List (Buy ι × Rate)) :
    m.score.H (last (prod (m.initial o) z) xs) ≤
      m.score.H (prod (m.initial o) z) + m.cost xs := by
  cases xs with
  | nil => simp [last, cost]
  | cons x xs =>
    have h₁ := m.score.anti (x := prod (m.initial o) z) (y := prod m.maxRatio m.maxRatio)
      (mul_le_mul (c.first_small o) (c.next_small o b z hz) z.property m.maxRatio.property)
    have h₂ := m.score.anti (x := zero) (y := last x.2 xs) (last x.2 xs).property
    change m.score.H (last x.2 xs) ≤ m.score.H (prod (m.initial o) z) + (m.fee x.1 + m.cost xs)
    linarith only [h₁, h₂, c.room, c.price_floor x.1, m.cost_nonneg c xs]

end Market

/-- A reply already seen equally often in the two tables cannot acquire
a larger ratio. A reply with exhausted plus count is outside the support. -/
theorem depleted_ratio {a b d M : ℝ} (hd : 0 ≤ d) (h : d < a)
    (hb : b ≤ M * a) (hm : M ≤ 1) : (b - d) / (a - d) ≤ M := by
  apply (div_le_iff (sub_pos.mpr h)).mpr
  have he := mul_le_mul_of_nonneg_right hm hd
  linarith only [hb, he]

structure Result (Y : Type) where
  report : Y
  extra : Finset Field

structure Tail (ι Y : Type) where
  later : List (Buy ι × Rate)
  result : Result Y

/-- At the first observation a deterministic policy stops or chooses the
next purchase. A fresh conditional draw can encode all subsequent randomness. -/
inductive Plan (ι Y : Type)
  | stop (r : Result Y)
  | buy (b : Buy ι) (follow : Rate → Draw (Tail ι Y))

structure Record (ι Y : Type) where
  first : Option (First ι)
  again : Option (Buy ι)
  later : List (Buy ι × Rate)
  ratio : Rate
  result : Result Y

def Plan.run (m : Market ι) (o : First ι) : Plan ι Y → Law (Record ι Y)
  | .stop r => .sure ⟨some o, none, [], m.initial o, r⟩
  | .buy b follow => .sample (m.second o b) fun z =>
      .sample (follow z) fun t =>
        .sure ⟨some o, some b, t.later,
          Market.last (prod (m.initial o) z) t.later, t.result⟩

/-- A block fixes the simulation coins up to the second choice. In the I
case it couples all labels on the same tape and averages over both sides. -/
inductive Block (ι Y : Type)
  | skip (y : Y)
  | J (j : ι) (k : Bool → Plan ι Y)
  | I (f : Field) (k : Bool → ι → Plan ι Y)

def fair := Draw.coin (1/2) (by constructor <;> norm_num)

def Block.run (m : Market ι) : Block ι Y → Law (Record ι Y)
  | .skip y => .sure ⟨none, none, [], one, ⟨y, ∅⟩⟩
  | .J j k => .sample (Draw.coin m.q m.prob) fun w => (k w).run m (.J j w)
  | .I f k => .sample fair fun s =>
      .sample (Draw.uniform ι) fun i => (k s i).run m (.I i s f)

def run (m : Market ι) (d : Draw (Block ι Y)) : Law (Record ι Y) :=
  .sample d (Block.run m)

variable (m : Market ι)

def firstI (x : Record ι Y) : ℝ :=
  match x.first with
  | some (.I ..) => 1
  | _ => 0

def charge (x : Record ι Y) :=
  (match x.first with
   | none => 0
   | some (.I ..) => m.fee .I
   | some (.J j _) => m.fee (.J j)) +
  (match x.again with
   | none => 0
   | some b => m.fee b) + m.cost x.later

variable [DecidableEq ι]

def strictSecond (x : Record ι Y) : ℝ :=
  match x.first, x.again with
  | some o, some b => strict o b
  | _, _ => 0

def deficit (x : Record ι Y) :=
  m.score.H x.ratio + m.margin * strictSecond x - charge m x - 6 * m.u * firstI x


def nominal : First ι → ℝ
  | .I .. => m.p
  | .J j _ => m.priceJ j

theorem deficit_stop (o : First ι) (r : Result Y) :
    deficit m ⟨some o, none, [], m.initial o, r⟩ =
      m.score.H (m.initial o) - nominal m o := by
  cases o <;> simp [deficit, charge, strictSecond, firstI, Market.cost, Market.fee, nominal]
  ring

theorem deficit_buy (o : First ι) (b : Buy ι) (t : Tail ι Y) (z : Rate) :
    deficit m ⟨some o, some b, t.later, z, t.result⟩ =
      m.score.H z + m.margin * strict o b - m.cost t.later - m.fee b - nominal m o := by
  cases o <;> simp [deficit, charge, strictSecond, firstI, Market.fee, nominal] <;> ring

theorem plan_deficit (c : m.Checks) (o : First ι) (k : Plan ι Y) :
    (k.run m o).E (deficit m) ≤ m.score.H (m.initial o) - nominal m o := by
  cases k with
  | stop r => exact (deficit_stop m o r).le
  | buy b follow =>
    rw [Plan.run, Law.E]
    refine le_trans ((m.second o b).mono
      (g := fun z => m.score.H (prod (m.initial o) z) + m.margin * strict o b -
        m.fee b - nominal m o) ?_) ?_
    · intro z hz
      rw [Law.E]
      apply Draw.upper
      intro t _
      rw [Law.E, deficit_buy]
      dsimp only
      exact sub_le_sub_right (sub_le_sub_right (by
        rw [sub_le_iff_le_add, add_right_comm]
        exact add_le_add_right (m.suffix_bound c o b z hz t.later) _) _) _
    · rw [Draw.sub, Draw.const, Draw.sub, Draw.const, Draw.add, Draw.const]
      linarith only [c.next o b]

theorem block_deficit (c : m.Checks) (B : Block ι Y) : (B.run m).E (deficit m) ≤ 0 := by
  cases B with
  | skip y =>
    simp [Block.run, Law.E, deficit, strictSecond, charge, Market.cost, firstI, m.score.start]
  | J j k =>
    rw [Block.run, Law.E]
    refine le_trans (Draw.mono _ (fun w _ => plan_deficit m c (.J j w) (k w))) ?_
    rw [Draw.sub, Draw.coin_E]
    simp only [nominal, Market.initial, if_true, Bool.false_eq_true, if_false, Draw.const]
    exact sub_nonpos.mpr (c.firstJ j)
  | I f k =>
    rw [Block.run, Law.E]
    apply Draw.upper
    intro s _
    rw [Law.E]
    refine le_trans (Draw.mono _ (fun i _ => plan_deficit m c (.I i s f) (k s i))) ?_
    simp only [Market.initial, nominal, Draw.sub, Draw.const]
    exact sub_nonpos.mpr le_rfl

/-- The first I is provisionally given its nominal price. Strict second
choices keep their margin. No conditioning on later completion occurs. -/
theorem expected_charge (c : m.Checks) (d : Draw (Block ι Y)) :
    (run m d).E (fun x => m.score.H x.ratio) + m.margin * (run m d).E strictSecond ≤
      (run m d).E (charge m) + 6 * m.u * (run m d).E firstI := by
  have h : (run m d).E (deficit m) ≤ 0 :=
    d.upper fun B _ => block_deficit m c B
  unfold deficit at h
  rw [Law.sub, Law.scale _ (6 * m.u), Law.sub, Law.add, Law.scale] at h
  linarith only [h]


/-! ## The distinct marked data of the first I -/

/-- In units of e. The initial field is counted once even if listed again. -/
def units (f : Field) (r : Result Y) : ℝ :=
  let data := insert f r.extra
  (if Field.root ∈ data then 2 else 0) +
    (if Field.child false ∈ data then 4 else 0) +
    (if Field.child true ∈ data then 4 else 0)

def unpaid (s : Bool) (f : Field) (r : Result Y) : ℝ :=
  if Field.child s ∈ insert f r.extra then 0 else 1

def marked (x : Record ι Y) : ℝ :=
  match x.first with
  | some (.I _ _ f) => units f x.result
  | _ => 0

def miss (x : Record ι Y) : ℝ :=
  match x.first with
  | some (.I _ s f) => unpaid s f x.result
  | _ => 0

def miss₂ (x : Record ι Y) : ℝ := if x.again.isSome then miss x else 0
def miss₀ (x : Record ι Y) : ℝ := if x.again.isSome then 0 else miss x

theorem miss_split (L : Law (Record ι Y)) : L.E miss = L.E miss₂ + L.E miss₀ := by
  rw [← Law.add]
  have eq : (fun x : Record ι Y => miss₂ x + miss₀ x) = miss := by
    funext x
    unfold miss₂ miss₀
    split <;> simp
  rw [eq]

def owed (x : Record ι Y) := 6 * firstI x - 4 * miss x - marked x

/-- An off-path first guess pays four extra units. A correct guess by
itself pays none beyond the true child. The deviations cancel over sides. -/
def deviation : Field → Bool → ℝ
  | .root, _ => 0
  | .child g, s => if g = s then 2 else -2

theorem field_bound (s : Bool) (f : Field) (r : Result Y) :
    6 - 4 * unpaid s f r - units f r ≤ deviation f s := by
  cases f with
  | root =>
    cases s <;> simp [unpaid, units, deviation] <;> split_ifs <;> norm_num
  | child g =>
    cases g <;> cases s <;> simp [unpaid, units, deviation] <;> split_ifs <;> norm_num

theorem fair_deviation (f : Field) : fair.E (deviation f) = 0 := by
  unfold fair
  rw [Draw.coin_E]
  cases f with
  | root => norm_num [deviation]
  | child g => cases g <;> norm_num [deviation]

/-- Test a plan only on outcomes in its finite support. -/
def Plan.All (o : First ι) (P : Record ι Y → Prop) : Plan ι Y → Prop
  | .stop r => P ⟨some o, none, [], m.initial o, r⟩
  | .buy b follow => ∀ z ∈ (m.second o b).support, ∀ t ∈ (follow z).support,
      P ⟨some o, some b, t.later, Market.last (prod (m.initial o) z) t.later, t.result⟩

theorem Plan.upper (o : First ι) (k : Plan ι Y) {v : Record ι Y → ℝ} {b : ℝ}
    (h : k.All m o fun x => v x ≤ b) : (k.run m o).E v ≤ b := by
  cases k with
  | stop => exact h
  | buy a follow =>
    exact (m.second o a).upper fun z hz => (follow z).upper fun t ht => h z hz t ht

theorem data_side (i : ι) (s : Bool) (f : Field) (k : Plan ι Y) :
    (k.run m (.I i s f)).E owed ≤ deviation f s := by
  apply Plan.upper
  cases k with
  | stop r => simpa [Plan.All, owed, firstI, miss, marked] using field_bound s f r
  | buy b follow =>
    intro _ _ t _
    simpa [owed, firstI, miss, marked] using field_bound s f t.result

theorem data_block (B : Block ι Y) : (B.run m).E owed ≤ 0 := by
  cases B with
  | skip => simp [Block.run, Law.E, owed, firstI, miss, marked]
  | J j k =>
    rw [Block.run, Law.E]
    apply Draw.upper
    intro w _
    apply Plan.upper
    cases k w <;> simp [Plan.All, owed, firstI, miss, marked]
  | I f k =>
    rw [Block.run, Law.E]
    exact (fair.mono (g := deviation f) fun s _ =>
      (Draw.uniform ι).upper fun i _ => data_side m i s f (k s i)).trans_eq (fair_deviation f)

/-- The sole possible deficit in the first I charge is four units of e
times its uncompleted-child mass. This uses the unconditional side law. -/
theorem first_data (d : Draw (Block ι Y)) :
    6 * (run m d).E firstI ≤ (run m d).E marked + 4 * (run m d).E miss := by
  have h : (run m d).E owed ≤ 0 := d.upper fun B _ => data_block m B
  unfold owed at h
  rw [Law.sub, Law.sub, Law.scale, Law.scale] at h
  linarith only [h]


/-! ## What can be chosen before the true child is known? -/

def Plan.action : Plan ι Y → Sum Y (Buy ι)
  | .stop r => .inl r.report
  | .buy b _ => .inr b

def complete (s : Bool) (f : Field) (i : ι) (k : Plan ι Y) :=
  k.All m (.I i s f) fun x => miss x = 0

/-- Pairwise noninterference on a fixed tape and side. If one continuation
can miss the true child, no change of its label can alter the action taken
before that completion. No equality of the later continuation laws is needed. -/
def Blind (s : Bool) (f : Field) (k : ι → Plan ι Y) :=
  ∀ i, ¬ complete m s f i (k i) → ∀ j, (k j).action = (k i).action

def Block.legal : Block ι Y → Prop
  | .I f k => ∀ s, Blind m s f (k s)
  | _ => True

def Legal (d : Draw (Block ι Y)) := ∀ B ∈ d.support, B.legal m

theorem blind_split {s : Bool} {f : Field} {k : ι → Plan ι Y} (h : Blind m s f k) :
    (∀ i, complete m s f i (k i)) ∨
    (∃ b, ∀ i, (k i).action = .inr b) ∨ (∃ y, ∀ i, (k i).action = .inl y) := by
  by_cases all : ∀ i, complete m s f i (k i)
  · exact .inl all
  obtain ⟨i, hi⟩ := not_forall.mp all
  cases he : (k i).action with
  | inl y => exact .inr (.inr ⟨y, fun j => (h i hi j).trans he⟩)
  | inr b => exact .inr (.inl ⟨b, fun j => (h i hi j).trans he⟩)

theorem strict_nonneg (o : First ι) (b : Buy ι) : 0 ≤ strict o b := by
  cases o <;> cases b <;> simp [strict]
  split <;> norm_num

theorem strict_frequency (s : Bool) (f : Field) (b : Buy ι) :
    1 ≤ (Fintype.card ι : ℝ) *
      (Draw.uniform ι).E (fun i => strict (.I i s f) b) := by
  cases b with
  | I =>
    simp only [strict, Draw.const, mul_one]
    exact_mod_cast Fintype.card_pos (α := ι)
  | J j =>
    have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Draw.E, Draw.uniform, strict, hc]

def shortage (x : Record ι Y) := miss₂ x - (Fintype.card ι : ℝ) * strictSecond x

theorem strictSecond_nonneg (x : Record ι Y) : 0 ≤ strictSecond x := by
  unfold strictSecond
  split
  · exact strict_nonneg _ _
  · exact le_rfl

theorem shortage_zero {x : Record ι Y} (h : miss₂ x = 0) : shortage x ≤ 0 := by
  rw [shortage, h]
  exact sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (strictSecond_nonneg x))

theorem shortage_full (s : Bool) (f : Field) (i : ι) (k : Plan ι Y)
    (hc : complete m s f i k) : (k.run m (.I i s f)).E shortage ≤ 0 := by
  apply Plan.upper
  cases k with
  | stop r => exact shortage_zero rfl
  | buy b follow => exact fun z hz t ht => shortage_zero (hc z hz t ht)

theorem shortage_open (s : Bool) (f : Field) (i : ι) (k : Plan ι Y) (b : Buy ι)
    (hb : k.action = .inr b) :
    (k.run m (.I i s f)).E shortage ≤ 1 - (Fintype.card ι : ℝ) * strict (.I i s f) b := by
  apply Plan.upper
  cases k with
  | stop => contradiction
  | buy a follow =>
    have eq : a = b := Sum.inr.inj hb
    subst a
    intro _ _ t _
    apply sub_le_sub_right
    simp [miss₂, miss, unpaid]
    split <;> norm_num

theorem shortage_side (s : Bool) (f : Field) (k : ι → Plan ι Y) (h : Blind m s f k) :
    (Draw.uniform ι).E (fun i => ((k i).run m (.I i s f)).E shortage) ≤ 0 := by
  rcases blind_split m h with hc | ⟨b, hb⟩ | ⟨y, hy⟩
  · exact Draw.upper _ fun i _ => shortage_full m s f i (k i) (hc i)
  · refine le_trans (Draw.mono _ (fun i _ => shortage_open m s f i (k i) b (hb i))) ?_
    rw [Draw.sub, Draw.const, Draw.scale]
    exact sub_nonpos.mpr (strict_frequency s f b)
  · apply Draw.upper
    intro i _
    have hi := hy i
    cases he : k i with
    | stop r => exact shortage_zero rfl
    | buy b follow => simp [he, Plan.action] at hi

/-- The event of an unfinished first I *and* a second opening is measured
on the left. All strict seconds count on the right, including paths that
finish the child later. -/
theorem strict_probability (d : Draw (Block ι Y)) (h : Legal m d) :
    (run m d).E miss₂ ≤ (Fintype.card ι : ℝ) * (run m d).E strictSecond := by
  have e : (run m d).E shortage ≤ 0 := by
    apply d.upper
    intro B hB
    have ok := h B hB
    cases B with
    | skip => exact shortage_zero rfl
    | J j k =>
      rw [Block.run, Law.E]
      apply Draw.upper
      intro w _
      apply Plan.upper
      cases k w with
      | stop r => exact shortage_zero rfl
      | buy b follow => exact fun _ _ _ _ => shortage_zero rfl
    | I f k =>
      rw [Block.run, Law.E]
      exact fair.upper fun s _ => shortage_side m s f (k s) (ok s)
  unfold shortage at e
  rw [Law.sub, Law.scale] at e
  exact sub_nonpos.mp e


/-! ## Loss under projection to the reported output -/

variable (ρ : Y → Rate)

def test (x : Record ι Y) := m.score.line (ρ x.result.report) x.ratio

def leakage (x : Record ι Y) :=
  test m ρ x + gap m.score m.a * miss₀ x - m.score.H x.ratio

theorem leakage_zero {x : Record ι Y} (h : miss₀ x = 0) : leakage m ρ x ≤ 0 := by
  rw [leakage, h, mul_zero, add_zero]
  exact sub_nonpos.mpr (m.score.below _ _)

theorem leakage_full (s : Bool) (f : Field) (i : ι) (k : Plan ι Y)
    (hc : complete m s f i k) : (k.run m (.I i s f)).E (leakage m ρ) ≤ 0 := by
  apply Plan.upper
  cases k with
  | stop r => exact leakage_zero m ρ hc
  | buy b follow => exact fun _ _ _ _ => leakage_zero m ρ rfl

theorem leakage_stop (hg : 0 ≤ gap m.score m.a) (s : Bool) (f : Field) (i : ι)
    (k : Plan ι Y) (y : Y) (hy : k.action = .inl y) :
    (k.run m (.I i s f)).E (leakage m ρ) ≤
      m.score.line (ρ y) (m.a i) + gap m.score m.a - m.score.H (m.a i) := by
  cases k with
  | buy => contradiction
  | stop r =>
    have eq : r.report = y := Sum.inl.inj hy
    subst y
    simp only [Plan.run, Law.E, leakage, test, Market.initial]
    apply sub_le_sub_right
    apply add_le_add_left
    apply mul_le_of_le_one_right hg
    simp [miss₀, miss, unpaid]
    split <;> norm_num

/-- For a common report, the same line is used on every label. Its mean
is at most the score at the mean ratio. All other branches pay pointwise. -/
theorem leakage_side (hg : 0 ≤ gap m.score m.a) (s : Bool) (f : Field)
    (k : ι → Plan ι Y) (h : Blind m s f k) :
    (Draw.uniform ι).E (fun i => ((k i).run m (.I i s f)).E (leakage m ρ)) ≤ 0 := by
  rcases blind_split m h with hc | ⟨b, hb⟩ | ⟨y, hy⟩
  · exact Draw.upper _ fun i _ => leakage_full m ρ s f i (k i) (hc i)
  · apply Draw.upper
    intro i _
    have hi := hb i
    apply Plan.upper
    cases he : k i with
    | stop r => simp [he, Plan.action] at hi
    | buy a follow => exact fun _ _ _ _ => leakage_zero m ρ rfl
  · refine le_trans (Draw.mono _ (fun i _ => leakage_stop m ρ hg s f i (k i) y (hy i))) ?_
    rw [Draw.sub, Draw.add, Draw.const, mean_line, gap]
    have hline : m.score.line (ρ y) (center m.a) ≤ m.score.H (center m.a) :=
      m.score.below _ _
    linarith only [hline]

theorem line_loss (d : Draw (Block ι Y)) (h : Legal m d) (hg : 0 ≤ gap m.score m.a) :
    (run m d).E (test m ρ) + gap m.score m.a * (run m d).E miss₀ ≤
      (run m d).E (fun x => m.score.H x.ratio) := by
  have e : (run m d).E (leakage m ρ) ≤ 0 := by
    apply d.upper
    intro B hB
    have ok := h B hB
    cases B with
    | skip => exact leakage_zero m ρ rfl
    | J j k =>
      rw [Block.run, Law.E]
      apply Draw.upper
      intro w _
      apply Plan.upper
      cases k w with
      | stop r => exact leakage_zero m ρ rfl
      | buy b follow => exact fun _ _ _ _ => leakage_zero m ρ rfl
    | I f k =>
      rw [Block.run, Law.E]
      exact fair.upper fun s _ => leakage_side m ρ hg s f (k s) (ok s)
  unfold leakage at e
  rw [Law.sub, Law.add, Law.scale] at e
  exact sub_nonpos.mp e


theorem Law.nonneg {X : Type} (L : Law X) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ L.E f := (L.const 0).symm.le.trans (L.mono hf)

/-- Extra minus mass may occur at a report of zero plus probability. -/
theorem Law.vanish {X : Type} (L : Law X) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (g : X → ℝ) (hz : L.E f = 0) : L.E (fun x => f x * g x) = 0 := by
  induction L with
  | sure x =>
    change f x = 0 at hz
    exact mul_eq_zero_of_left hz _
  | sample d k ih =>
    rw [Law.E, Draw.E] at hz ⊢
    have he := (sum_eq_zero_iff_of_nonneg
      (fun a ha => mul_nonneg (d.pos a ha) ((k a).nonneg hf))).mp hz
    apply sum_eq_zero
    intro a ha
    rcases mul_eq_zero.mp (he a ha) with h | h
    · exact mul_eq_zero_of_left h _
    · exact mul_eq_zero_of_right _ (ih a h)

variable [DecidableEq Y]

def reports (y : Y) (x : Record ι Y) : ℝ := if x.result.report = y then 1 else 0

/-- The plus law is exact. Only minus mass absolutely continuous with
respect to the plus paths is visible in the tree. The reported ratio can
be arbitrary on outputs of zero plus mass. -/
structure Output (L : Law (Record ι Y)) (P N : Y → ℝ) : Prop where
  plus : ∀ y, L.E (reports y) = P y
  minus : ∀ y, L.E (fun x => reports y x * x.ratio.val) ≤ N y
  ratio : ∀ y, P y ≠ 0 → N y = (ρ y).val * P y

def atReport (y : Y) (x : Record ι Y) :=
  m.score.H (ρ y) * reports y x + m.score.slope (ρ y) *
    (reports y x * x.ratio.val - (ρ y).val * reports y x)

theorem report_bound (L : Law (Record ι Y)) (P N : Y → ℝ) (h : Output ρ L P N) (y : Y) :
    P y * m.score.H (ρ y) ≤ L.E (atReport m ρ y) := by
  have mass : L.E (fun x => reports y x * x.ratio.val) ≤ (ρ y).val * P y := by
    by_cases hp : P y = 0
    · rw [hp, mul_zero]
      exact (L.vanish (f := reports y) (by intro x; unfold reports; split <;> norm_num)
        (fun x => x.ratio.val) ((h.plus y).trans hp)).le
    · exact (h.minus y).trans_eq (h.ratio y hp)
  unfold atReport
  rw [Law.add, Law.scale, Law.scale, Law.sub, Law.scale _ (ρ y).val, h.plus, mul_comm (P y)]
  exact le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
    (m.score.nonpos _) (sub_nonpos.mpr mass))

variable [Fintype Y]

def outputScore (h : Score) (P : Y → ℝ) := ∑ y, P y * h.H (ρ y)

theorem projection (L : Law (Record ι Y)) (P N : Y → ℝ) (h : Output ρ L P N) :
    outputScore ρ m.score P ≤ L.E (test m ρ) := by
  refine le_trans (sum_le_sum (s := univ) (fun y _ => report_bound m ρ L P N h y)) ?_
  rw [← L.sum_E]
  apply L.mono
  intro x
  rw [sum_eq_single x.result.report]
  · simp [atReport, reports, test, Score.line]
  · intro y _ hy
    simp [atReport, reports, Ne.symm hy]
  · simp

/-- Merging other records into any of the same outputs cannot pay back
the Jensen loss from unfinished first-I paths without a second opening. -/
theorem projection_loss (d : Draw (Block ι Y)) (h : Legal m d) (hg : 0 ≤ gap m.score m.a)
    (P N : Y → ℝ) (ho : Output ρ (run m d) P N) :
    outputScore ρ m.score P + gap m.score m.a * (run m d).E miss₀ ≤
      (run m d).E (fun x => m.score.H x.ratio) :=
  le_trans (add_le_add_right (projection m ρ _ P N ho) _) (line_loss m ρ d h hg)


/-! ## Combining the two disjoint charges -/

theorem miss_nonneg (x : Record ι Y) : 0 ≤ miss x := by
  unfold miss
  split
  · unfold unpaid
    split <;> norm_num
  · exact le_rfl

theorem coverage (c : m.Checks) (d : Draw (Block ι Y)) (h : Legal m d)
    (hs : 4 * m.u ≤ m.margin / Fintype.card ι) (hg : 4 * m.u ≤ gap m.score m.a) :
    4 * m.u * (run m d).E miss ≤ m.margin * (run m d).E strictSecond +
      gap m.score m.a * (run m d).E miss₀ := by
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu : 0 ≤ 4 * m.u := mul_nonneg (by norm_num) c.unit_nonneg
  rw [miss_split, mul_add]
  apply add_le_add
  · refine le_trans (mul_le_mul_of_nonneg_left (strict_probability m d h) hu) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff hc).mp hs)
      ((run m d).nonneg strictSecond_nonneg)
  · apply mul_le_mul_of_nonneg_right hg
    apply Law.nonneg
    intro x
    unfold miss₀
    split
    · exact le_rfl
    · exact miss_nonneg x

/-- Main logical inequality. Search fees and completed marked fields enter
separately. In particular the search estimate need only hold in expectation. -/
theorem accounting (c : m.Checks) (d : Draw (Block ι Y)) (h : Legal m d)
    (hs : 4 * m.u ≤ m.margin / Fintype.card ι) (hg : 4 * m.u ≤ gap m.score m.a)
    (P N : Y → ℝ) (ho : Output ρ (run m d) P N) :
    outputScore ρ m.score P ≤ (run m d).E (charge m) + m.u * (run m d).E marked := by
  have hgap := (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) c.unit_nonneg).trans hg
  have a := expected_charge m c d
  have b := mul_le_mul_of_nonneg_left (first_data m d) c.unit_nonneg
  have e := coverage m c d h hs hg
  have l := projection_loss m ρ d h hgap P N ho
  linarith only [a, b, e, l]

/-- A weighted count over all purchases, including repeated purchases. -/
def tally (v : Buy ι → ℝ) (x : Record ι Y) : ℝ :=
  (match x.first with
   | none => 0
   | some (.I ..) => v .I
   | some (.J j _) => v (.J j)) +
  (match x.again with
   | none => 0
   | some b => v b) +
  (x.later.map fun e => v e.1).sum

def countI : Buy ι → ℝ
  | .I => 1
  | .J _ => 0

def direct : Buy ι → ℝ
  | .I => 0
  | .J j => m.priceJ j

theorem charge_split (U : ℝ) (hu : m.p = m.u * (U + 6)) (x : Record ι Y) :
    charge m x = m.u * U * tally countI x + tally (direct m) x := by
  have fee (b : Buy ι) : m.fee b = m.u * U * countI b + direct m b := by
    cases b <;> simp [Market.fee, countI, direct, hu]
    ring
  have tail (xs : List (Buy ι × Rate)) :
      m.cost xs = m.u * U * (xs.map fun e => countI e.1).sum +
        (xs.map fun e => direct m e.1).sum := by
    induction xs with
    | nil => simp [Market.cost]
    | cons e xs ih =>
      simp only [Market.cost, List.map_cons, List.sum_cons, ih, fee]
      ring
  unfold charge tally
  rw [tail]
  cases x.first with
  | none =>
    cases x.again <;> simp [fee]
    ring
  | some o => cases o <;> cases x.again <;> simp [fee] <;> ring


/-! ## A quantitative check for the second purchase

Removing the previously seen tag changes one bin of the table. The
supporting line at zero controls the change without a continuity limit.
-/

theorem Score.line_from_zero (h : Score) (z t : Rate) (hz : z.val ≤ t.val) :
    h.line zero t ≤ h.line z t := by
  by_cases h0 : z.val = 0
  · have he : z = zero := Subtype.ext h0
    rw [he]
  have hp : 0 < z.val := lt_of_le_of_ne z.property (Ne.symm h0)
  have a := h.below zero z
  have b := h.below z zero
  change h.H zero + h.slope zero * (z.val - 0) ≤ h.H z at a
  change h.H z + h.slope z * (0 - z.val) ≤ h.H zero at b
  have hs : h.slope zero ≤ h.slope z := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [a, b]
  have e := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hz)
  change h.H zero + h.slope zero * (t.val - 0) ≤ h.H z + h.slope z * (t.val - z.val)
  linarith only [a, e]

/-- Before deletion the affected bin has plus count n, ratio a. Afterwards
it has plus count n-1, ratio b. Its minus count decreases by exactly one. -/
theorem bin_bound (h : Score) (t a b : Rate) (n : ℝ) (hn : 1 ≤ n)
    (hb : b.val ≤ 1) (he : (n - 1) * b.val = n * a.val - 1) :
    (n - 1) * h.H (prod t b) + h.line zero t ≤ n * h.H (prod t a) := by
  have hx : (prod t b).val ≤ t.val := mul_le_of_le_one_right t.property hb
  have id : (n - 1) * h.H (prod t b) + h.line (prod t b) t =
      n * h.line (prod t b) (prod t a) := by
    unfold Score.line
    simp only [prod]
    have e := congrArg (fun r : ℝ => h.slope (prod t b) * t.val * r) he
    dsimp only [prod] at e
    linarith only [e]
  exact le_trans (add_le_add_left (h.line_from_zero _ t hx) _)
    (id.le.trans (mul_le_mul_of_nonneg_left (h.below _ _) (zero_le_one.trans hn)))

/-- An exact finite measure identity, independent of the score. All bins
other than the removed tag's reply have identical counts and ratios. -/
def Deleted (N : ℝ) (fresh : Law Rate) (rest : Draw Rate) :=
  ∃ (n : ℝ) (a b : Rate), 1 ≤ n ∧ b.val ≤ 1 ∧ (n - 1) * b.val = n * a.val - 1 ∧
    ∀ f : Rate → ℝ, (N - 1) * rest.E f + n * f a = N * fresh.E f + (n - 1) * f b

/-- Bin counts give the update identity by cancelling the unaffected
part of the table. Here a and b are counts, rather than ratios. -/
theorem deleted_of_counts {N a b : ℝ} (ha : 1 < a) (hb : 1 ≤ b) (hba : b ≤ a)
    (fresh : Law Rate) (rest : Draw Rate) (common : (Rate → ℝ) → ℝ)
    (old : ∀ f, N * fresh.E f = common f +
      a * f ⟨b / a, div_nonneg (zero_le_one.trans hb) (zero_le_one.trans ha.le)⟩)
    (new : ∀ f, (N - 1) * rest.E f = common f +
      (a - 1) * f ⟨(b - 1) / (a - 1), div_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha.le)⟩) :
    Deleted N fresh rest := by
  have hp : 0 < a := zero_lt_one.trans ha
  have hq := sub_pos.mpr ha
  refine ⟨a, ⟨b/a, div_nonneg (zero_le_one.trans hb) hp.le⟩,
    ⟨(b-1)/(a-1), div_nonneg (sub_nonneg.mpr hb) hq.le⟩, ha.le, ?_, ?_, ?_⟩
  · exact depleted_ratio zero_le_one ha (by simpa using hba) le_rfl
  · change (a - 1) * ((b - 1)/(a - 1)) = a * (b / a) - 1
    rw [mul_div_cancel₀ _ hq.ne', mul_div_cancel₀ _ hp.ne']
  · intro f
    rw [new f, old f, add_right_comm]

def penalty (h : Score) (N : ℝ) := -h.slope zero / (N - 1)

/-- Uniform one-deletion estimate. The tighter calculation in the proof
has the initial likelihood ratio multiplying the penalty. -/
theorem deletion_bound (h : Score) (t : Rate) (ht : t.val ≤ 1)
    {N : ℝ} (hN : 1 < N) {fresh : Law Rate} {rest : Draw Rate} (hd : Deleted N fresh rest) :
    rest.E (fun z => h.H (prod t z)) ≤
      fresh.E (fun z => h.H (prod t z)) + penalty h N := by
  obtain ⟨n, a, b, hn, hb, he, hd⟩ := hd
  let f := fun z => h.H (prod t z)
  have hi : fresh.E f ≤ h.H zero :=
    (fresh.mono (g := fun _ => h.H zero) (fun z => h.anti (prod t z).property)).trans_eq
      (fresh.const _)
  have c : (N - 1) * rest.E f + n * f a = N * fresh.E f + (n - 1) * f b := hd f
  have g : (n - 1) * f b + (h.H zero + h.slope zero * (t.val - 0)) ≤ n * f a :=
    bin_bound h t a b n hn hb he
  have l := mul_le_mul_of_nonpos_left ht (h.nonpos zero)
  change rest.E f ≤ fresh.E f + -h.slope zero / (N - 1)
  rw [← sub_le_iff_le_add', le_div_iff (sub_pos.mpr hN)]
  linarith only [hi, c, g, l]


def First.kind : First ι → Buy ι
  | .I .. => .I
  | .J j _ => .J j

def Market.fresh : Buy ι → Law Rate
  | .I => .sample (Draw.uniform ι) fun i => .sure (m.a i)
  | .J j => .sample (Draw.coin m.q m.prob) fun w => .sure (if w then zero else m.k j)

def Market.full : Buy ι → ℝ
  | .I => m.p
  | .J j => m.priceJ j

/-- A zero initial ratio absorbs the next multiplier. Otherwise the law
is fresh, or one tag was removed from the very same table. -/
def Update (N : ℝ) (o : First ι) (b : Buy ι) :=
  m.initial o = zero ∨
    (∀ f, (m.second o b).E f = (m.fresh b).E f) ∨
    (o.kind = b ∧ Deleted N (m.fresh b) (m.second o b))

theorem updated_gain (o : First ι) (b : Buy ι) {N : ℝ} (hN : 1 < N)
    (ht : (m.initial o).val ≤ 1) (hu : Update m N o b) :
    (m.second o b).E (fun z => m.score.H (prod (m.initial o) z)) ≤
      (m.fresh b).E (fun z => m.score.H (prod (m.initial o) z)) +
        penalty m.score N * strict o b := by
  have hp : 0 ≤ penalty m.score N :=
    div_nonneg (neg_nonneg.mpr (m.score.nonpos _)) (sub_nonneg.mpr hN.le)
  have hs := mul_nonneg hp (strict_nonneg o b)
  rcases hu with hz | same | ⟨he, hd⟩
  · have prod_zero (z : Rate) : prod zero z = zero := by
      apply Subtype.ext
      exact zero_mul _
    simp only [hz, prod_zero, Draw.const, Law.const]
    exact le_add_of_nonneg_right hs
  · rw [same]
    exact le_add_of_nonneg_right hs
  · have eq : strict o b = 1 := by
      subst b
      cases o <;> rfl
    rw [eq, mul_one]
    exact deletion_bound _ _ ht hN hd

/-- With a double fresh margin, the reserve must pay for both the
one-deletion perturbation and the reduced search fee of a second I.
A tight off-diagonal J incurs neither cost. This supplies Checks.next. -/
theorem next_from_fresh (o : First ι) (b : Buy ι) {N : ℝ} (hN : 1 < N)
    (ht : (m.initial o).val ≤ 1) (hu : Update m N o b)
    (he : 0 ≤ m.u) (reserve : 6 * m.u + penalty m.score N ≤ m.margin)
    (fresh : (m.fresh b).E (fun z => m.score.H (prod (m.initial o) z)) +
      2 * m.margin * strict o b ≤ m.score.H (m.initial o) + m.full b) :
    (m.second o b).E (fun z => m.score.H (prod (m.initial o) z)) +
      m.margin * strict o b ≤ m.score.H (m.initial o) + m.fee b := by
  have price : m.full b ≤ m.fee b + 6 * m.u * strict o b := by
    cases b with
    | I => cases o <;> simp [Market.full, Market.fee, strict]
    | J j =>
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) he) (strict_nonneg o (.J j)))
  have r := mul_le_mul_of_nonneg_right reserve (strict_nonneg o b)
  have g := updated_gain m o b hN ht hu
  linarith only [fresh, price, r, g]


/-- Physical interface. U is the expected slot-search factor. The slot
estimate is used once on the entire plus law, before any event split. -/
theorem lower_bill (base : m.Bounds) {size : ℝ} (hsize : 1 < size)
    (hm : m.maxRatio.val ≤ 1) (update : ∀ o b, Update m size o b)
    (reserve : 6 * m.u + penalty m.score size ≤ m.margin)
    (fresh : ∀ o b, (m.fresh b).E (fun z => m.score.H (prod (m.initial o) z)) +
      2 * m.margin * strict o b ≤ m.score.H (m.initial o) + m.full b)
    (d : Draw (Block ι Y)) (h : Legal m d)
    (hs : 4 * m.u ≤ m.margin / Fintype.card ι) (hg : 4 * m.u ≤ gap m.score m.a)
    (P N : Y → ℝ) (ho : Output ρ (run m d) P N)
    (U search bill : ℝ) (scale : m.p = m.u * (U + 6))
    (slot : m.u * U * (run m d).E (tally countI) ≤ search)
    (disjoint : search + (run m d).E (tally (direct m)) + m.u * (run m d).E marked ≤ bill) :
    outputScore ρ m.score P ≤ bill := by
  have c : m.Checks := {
    toBounds := base
    next := fun o b => next_from_fresh m o b hsize ((base.first_small o).trans hm)
      (update o b) base.unit_nonneg reserve (fresh o b)
  }
  refine le_trans (accounting m ρ c d h hs hg P N ho) ?_
  rw [funext (charge_split m U scale : ∀ x : Record ι Y, _), Law.add, Law.scale]
  exact le_trans (add_le_add_right (add_le_add_right slot _) _) disjoint

/-! ## A limit on conditioning

This is a counterexample in the continuation model. It tests what can be
deduced from blindness alone, without a realizability claim for a reader.
-/

namespace Selection

def point {X : Type} (x : X) : Draw X where
  support := {x}
  weight _ := 1
  pos _ _ := zero_le_one
  total := by simp

/-- The second purchase is always J j. Later data include the true child
exactly on the diagonal. -/
def exampleBlock (j : ι) (y : Y) : Block ι Y :=
  .I .root fun s i => .buy (.J j) fun _ =>
    point ⟨[], ⟨y, if i = j then {.child s} else ∅⟩⟩

theorem legal (j : ι) (y : Y) : (exampleBlock j y).legal m :=
  fun _ _ _ _ => rfl

theorem conditioning_fails (j : ι) (y : Y) (many : 1 < Fintype.card ι) :
    let L := (exampleBlock j y).run m
    0 < L.E miss₂ ∧ L.E (fun x => miss₂ x * strictSecond x) = 0 := by
  have pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have lt : 1 < (Fintype.card ι : ℝ) := by exact_mod_cast many
  have e (s : Bool) (i : ι) :
      unpaid s .root (Y := Y) ⟨y, if i = j then {.child s} else ∅⟩ =
        1 - (if i = j then 1 else 0) := by
    by_cases he : i = j <;> simp [he, unpaid]
  have z (i : ι) : (1 - (if i = j then (1 : ℝ) else 0)) * (if i = j then 1 else 0) = 0 := by
    by_cases he : i = j <;> simp [he]
  dsimp only
  simp only [exampleBlock, Block.run, Plan.run, Law.E, miss₂, Option.isSome_some,
    if_true, miss, strictSecond, strict]
  have pure {X : Type} (x : X) (v : X → ℝ) : (point x).E v = v x := by
    simp [point, Draw.E]
  simp only [pure, e, z, Draw.const]
  rw [Draw.sub, Draw.const]
  have small : (Fintype.card ι : ℝ)⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_one pos).mpr lt
  simpa [Draw.E, Draw.uniform] using sub_pos.mpr small

end Selection


#print axioms gap_pos
#print axioms Market.suffix_bound
#print axioms expected_charge
#print axioms first_data
#print axioms miss_split
#print axioms blind_split
#print axioms strict_frequency
#print axioms strict_probability
#print axioms projection_loss
#print axioms coverage
#print axioms accounting
#print axioms deleted_of_counts
#print axioms deletion_bound
#print axioms next_from_fresh
#print axioms lower_bill
#print axioms Selection.conditioning_fails

end QFCharge
