import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Terminal signals in the reduced three-probe experiment

A frozen private tape gives a depth-two decision tree. The second move may
depend on Y. Only a completion may use X. We change the first move using
the whole tree, before observing Y, and leave every continuation intact.

The price comparison is conditional on each label X. It is generally false
conditional on each hint Y. Both directions use the same tape distribution.
-/

open MeasureTheory
open scoped BigOperators

namespace ProbeMenu

variable {X Y Z : Type}

/-- Pricing law of the hint, supplied even for labels of prior mass zero. -/
structure HintLaw (X Y : Type) [Fintype Y] where
  p : X → Y → ℝ
  nonneg : ∀ x y, 0 ≤ p x y
  total : ∀ x, ∑ y, p x y = 1

inductive Block | A | B

/-- The three completion fees are incremental. Only the Q fee differs by block. -/
structure Prices where
  q : ℝ
  t : ℝ
  a : ℝ
  b : ℝ
  w : ℝ

def Prices.afterQ (c : Prices) : Block → ℝ
  | .A => c.a
  | .B => c.b

/-- A branch either returns a fixed answer or pays to learn the label. -/
inductive Branch (X Z : Type)
  | emit (z : Z)
  | finish (f : X → Z)

def Branch.answer : Branch X Z → X → Z
  | .emit z, _ => z
  | .finish f, x => f x

def Branch.requests : Branch X Z → Bool
  | .emit _ => false
  | .finish _ => true

/-- The tape may also prescribe stopping before the first probe. -/
inductive Plan (X Y Z : Type)
  | stop (z : Z)
  | q (k : Y → Branch X Z)
  | t (k : Y → Branch X Z)

def Plan.output : Plan X Y Z → X → Y → Z
  | .stop z, _, _ => z
  | .q k, x, y | .t k, x, y => (k y).answer x

/-- The finite part of the tree needed for billing. -/
inductive Shape (Y : Type)
  | stop
  | q (E : Finset Y)
  | t (E : Finset Y)
  deriving Fintype

instance : MeasurableSpace (Shape Y) := ⊤

variable [Fintype Y]

def requests (k : Y → Branch X Z) : Finset Y :=
  Finset.univ.filter fun y => (k y).requests

@[simp] theorem mem_requests (k : Y → Branch X Z) (y : Y) :
    y ∈ requests k ↔ (k y).requests = true := by
  simp [requests]

def Plan.shape : Plan X Y Z → Shape Y
  | .stop _ => .stop
  | .q k => .q (requests k)
  | .t k => .t (requests k)

/-- The A-to-B simulator can inspect its own contingent decisions.
It never inspects the actual hint to choose the first probe. -/
def Plan.toB : Plan X Y Z → Plan X Y Z
  | .q k => if (requests k).Nonempty then .t k else .q k
  | .t k => .t k
  | .stop z => .stop z

def Shape.toB : Shape Y → Shape Y
  | .q E => if E.Nonempty then .t E else .q E
  | .t E => .t E
  | .stop => .stop

@[simp] theorem Plan.output_toB (d : Plan X Y Z) (x : X) (y : Y) :
    d.toB.output x y = d.output x y := by
  cases d with
  | q k => by_cases h : (requests k).Nonempty <;> simp [toB, h, output]
  | t | stop => rfl

@[simp] theorem Plan.shape_toB (d : Plan X Y Z) :
    d.toB.shape = d.shape.toB := by
  cases d with
  | q k => by_cases h : (requests k).Nonempty <;> simp [toB, shape, Shape.toB, h]
  | t | stop => rfl

variable [DecidableEq Y]

/-- Realized charge for a particular hint. -/
def Shape.bill (c : Prices) (D : Block) : Shape Y → Y → ℝ
  | .stop, _ => 0
  | .q E, y => c.q + if y ∈ E then c.afterQ D else 0
  | .t E, y => c.t + if y ∈ E then c.w else 0

def Shape.mean (L : HintLaw X Y) (c : Prices) (D : Block) (s : Shape Y) (x : X) : ℝ :=
  ∑ y, L.p x y * s.bill c D y

def HintLaw.mass (L : HintLaw X Y) (x : X) (E : Finset Y) : ℝ :=
  ∑ y ∈ E, L.p x y

variable (L : HintLaw X Y) (c : Prices)

theorem HintLaw.average_fee (x : X) (E : Finset Y) (base fee : ℝ) :
    (∑ y, L.p x y * (base + if y ∈ E then fee else 0)) =
      base + L.mass x E * fee := by
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [← Finset.sum_mul, L.total, one_mul, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.sum_mul]
  rfl

/-- Exact difference on every switched Q tree. -/
theorem Shape.switch_delta (x : X) (E : Finset Y) (hE : E.Nonempty) :
    (Shape.q E).toB.mean L c .B x - (Shape.q E).mean L c .A x =
      c.t - c.q - L.mass x E * (c.a - c.w) := by
  simp only [toB, if_pos hE, mean, bill, Prices.afterQ, L.average_fee]
  ring

/-- Every single hint can pay the entry premium from the completion discount. -/
def Covers : Prop := ∀ x y, c.t - c.q ≤ L.p x y * (c.a - c.w)

theorem Shape.mean_toB (hw : c.w ≤ c.a) (hc : Covers L c) (s : Shape Y) (x : X) :
    s.toB.mean L c .B x ≤ s.mean L c .A x := by
  cases s with
  | stop | t => exact le_rfl
  | q E =>
    by_cases hE : E.Nonempty
    · rw [← sub_nonpos, switch_delta L c x E hE, sub_nonpos]
      obtain ⟨y, hy⟩ := hE
      have hm : L.p x y ≤ L.mass x E :=
        Finset.single_le_sum (fun z _ => L.nonneg x z) hy
      exact (hc x y).trans (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hw))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE]
      simp [toB, mean, bill]

/-- Sharp for this particular transformation. A singleton completion set
already tests the full pointwise condition. -/
theorem Shape.mean_toB_iff (hw : c.w ≤ c.a) :
    (∀ (s : Shape Y) (x : X), s.toB.mean L c .B x ≤ s.mean L c .A x) ↔
      Covers L c := by
  refine ⟨?_, fun hc => mean_toB L c hw hc⟩
  intro h x y
  have h' := sub_nonpos.mpr (h (.q {y}) x)
  rw [switch_delta L c x _ (Finset.singleton_nonempty y), sub_nonpos] at h'
  simpa [HintLaw.mass] using h'

/-- The B-to-A simulator is the identity on the entire tree. -/
theorem Shape.bill_onA (hab : c.a ≤ c.b) (s : Shape Y) (y : Y) :
    s.bill c .A y ≤ s.bill c .B y := by
  cases s with
  | stop | t => exact le_rfl
  | q E =>
    simp only [bill, Prices.afterQ]
    split
    · exact add_le_add_left hab _
    · exact le_rfl

theorem Shape.mean_onA (hab : c.a ≤ c.b) (s : Shape Y) (x : X) :
    s.mean L c .A x ≤ s.mean L c .B x :=
  Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (s.bill_onA c hab y) (L.nonneg x y)

/-- A private tape may have any probability law, including an atomless one.
The same law is used on every input. -/
structure Tape where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]

attribute [instance] Tape.space Tape.prob

/-- Measurability is required only of the finite control decisions and
the realized output on each row. There is no topology requirement on Z. -/
structure Policy (X Y Z : Type) [Fintype Y] [MeasurableSpace Z] where
  tape : Tape
  run : tape.Ω → Plan X Y Z
  control : Measurable fun u => (run u).shape
  response : ∀ x y, Measurable fun u => (run u).output x y

variable [MeasurableSpace Z]

namespace Policy

variable (π : Policy X Y Z)

/-- A single B policy works for every label and hint. -/
def toB : Policy X Y Z where
  tape := π.tape
  run u := (π.run u).toB
  control := by
    simp only [Plan.shape_toB]
    have hm : Measurable (Shape.toB (Y := Y)) := measurable_from_top
    exact hm.comp π.control
  response x y := by
    simp only [Plan.output_toB]
    exact π.response x y

theorem same_output (u : π.tape.Ω) (x : X) (y : Y) :
    (π.toB.run u).output x y = (π.run u).output x y :=
  (π.run u).output_toB x y

noncomputable section

/-- Pushforward of the private tape at a fixed row, even at a null hint. -/
def row (x : X) (y : Y) : Measure Z :=
  π.tape.μ.map fun u => (π.run u).output x y

/-- Conditional output law with the hint sampled from its pricing law. -/
def label (x : X) : Measure Z :=
  ∑ y, ENNReal.ofReal (L.p x y) • π.row x y

theorem row_probability (x : X) (y : Y) : IsProbabilityMeasure (π.row x y) :=
  isProbabilityMeasure_map (π.response x y).aemeasurable

theorem label_probability (x : X) : IsProbabilityMeasure (π.label L x) := by
  have hr (y : Y) : π.row x y Set.univ = 1 := (π.row_probability x y).measure_univ
  constructor
  simp only [label, Measure.finset_sum_apply, Measure.smul_apply, hr, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => L.nonneg x y), L.total, ENNReal.ofReal_one]

@[simp] theorem row_toB (x : X) (y : Y) : π.toB.row x y = π.row x y := by
  simp only [row, toB, Plan.output_toB]

@[simp] theorem label_toB (x : X) : π.toB.label L x = π.label L x := by
  simp only [label, row_toB]

/-- Mean over independent draws of the tape and hint at this label. -/
def cost (D : Block) (x : X) : ℝ :=
  ∫ u, (π.run u).shape.mean L c D x ∂π.tape.μ

/-- Any real bill based on the finite shape is integrable. -/
theorem integrable_control (f : Shape Y → ℝ) :
    Integrable (fun u => f (π.run u).shape) π.tape.μ := by
  obtain ⟨M, hM⟩ := (Set.finite_range (fun s => ‖f s‖)).bddAbove
  have hm : Measurable f := measurable_from_top
  exact (integrable_const M).mono' (hm.comp π.control).aestronglyMeasurable
    (Filter.eventually_of_forall fun u => hM ⟨(π.run u).shape, rfl⟩)

/-- Equivalently, first take the actual mean bill at each row and then
average those row prices with the same weights as the output law. -/
theorem cost_by_hint (D : Block) (x : X) :
    π.cost L c D x =
      ∑ y, L.p x y * ∫ u, (π.run u).shape.bill c D y ∂π.tape.μ := by
  unfold cost Shape.mean
  rw [integral_finset_sum]
  · simp only [integral_mul_left]
  · exact fun y _ => (π.integrable_control (fun s => s.bill c D y)).const_mul (L.p x y)

/-- Forward simulation after integrating over an arbitrary tape law. -/
theorem cost_toB (hw : c.w ≤ c.a) (hc : Covers L c) (x : X) :
    π.toB.cost L c .B x ≤ π.cost L c .A x := by
  apply integral_mono (π.toB.integrable_control (fun s => s.mean L c .B x))
    (π.integrable_control (fun s => s.mean L c .A x))
  intro u
  change (π.run u).toB.shape.mean L c .B x ≤ (π.run u).shape.mean L c .A x
  rw [Plan.shape_toB]
  exact Shape.mean_toB L c hw hc _ x

/-- Reverse simulation on exactly the same tape and decision tree. -/
theorem cost_onA (hab : c.a ≤ c.b) (x : X) :
    π.cost L c .A x ≤ π.cost L c .B x :=
  integral_mono (π.integrable_control (fun s => s.mean L c .A x))
    (π.integrable_control (fun s => s.mean L c .B x))
    (fun _ => Shape.mean_onA L c hab _ x)

end
end Policy

/-- Two ways to test a requested channel K. The row test has no support guard. -/
inductive Test | eachRow | byLabel

def Correct (test : Test) (π : Policy X Y Z) (K : X → Measure Z) : Prop :=
  match test with
  | .eachRow => ∀ x y, π.row x y = K x
  | .byLabel => ∀ x, π.label L x = K x

theorem Policy.correct_toB (π : Policy X Y Z) (test : Test) (K : X → Measure Z) :
    Correct L test π.toB K ↔ Correct L test π K := by
  cases test <;> simp only [Correct, Policy.row_toB, Policy.label_toB]

/-- One witness must realize the whole channel and respect the whole budget
vector. The upper bounds are conditional on X, for either test. -/
def menu (D : Block) (test : Test) : Set ((X → Measure Z) × (X → ℝ)) :=
  {r | ∃ π : Policy X Y Z, Correct L test π r.1 ∧ ∀ x, π.cost L c D x ≤ r.2 x}

/-- For any output space and either correctness test the terminal menus
agree. No prior on X, positivity of all hint weights or finite tape is needed. -/
theorem menu_eq (hw : c.w ≤ c.a) (hab : c.a ≤ c.b) (hc : Covers L c) (test : Test) :
    menu (Z := Z) L c .A test = menu (Z := Z) L c .B test := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨π, hK, hcost⟩
    exact ⟨π.toB, (π.correct_toB L test r.1).mpr hK,
      fun x => (π.cost_toB L c hw hc x).trans (hcost x)⟩
  · rintro ⟨π, hK, hcost⟩
    exact ⟨π, hK, fun x => (π.cost_onA L c hab x).trans (hcost x)⟩

/-! ### Row correctness removes the frequency condition

Each column of a row-correct policy already realizes the full channel.
Fix a cheapest column in expectation over the tape. In that column,
each tape either gives a constant or needs a complete label. Only the
latter tapes are charged, at the common price of a T completion.
-/

/-- Run only the continuation for a fixed hint, on every actual hint. -/
def Branch.replay : Branch X Z → Plan X Y Z
  | .emit z => .stop z
  | .finish f => .t fun _ => .finish f

def Plan.replay (y : Y) : Plan X Y Z → Plan X Y Z
  | .stop z => .stop z
  | .q k | .t k => (k y).replay

def Shape.replay (y : Y) : Shape Y → Shape Y
  | .stop => .stop
  | .q E | .t E => if y ∈ E then .t Finset.univ else .stop

@[simp] theorem Plan.output_replay (d : Plan X Y Z) (x : X) (y z : Y) :
    (d.replay y).output x z = d.output x y := by
  cases d with
  | stop => rfl
  | q k | t k =>
    cases h : k y <;> simp [replay, Branch.replay, output, h, Branch.answer]

@[simp] theorem Plan.shape_replay (d : Plan X Y Z) (y : Y) :
    (d.replay y).shape = d.shape.replay y := by
  cases d with
  | stop => rfl
  | q k | t k =>
    cases h : k y <;>
      simp [replay, Branch.replay, shape, Shape.replay, requests, h, Branch.requests]

theorem Shape.replay_price (hq : 0 ≤ c.q) (ht : 0 ≤ c.t) (hfull : c.t + c.w ≤ c.q + c.a)
    (s : Shape Y) (y z : Y) : (s.replay y).bill c .B z ≤ s.bill c .A y := by
  cases s with
  | stop => exact le_rfl
  | q E | t E =>
    by_cases h : y ∈ E <;>
      simp [replay, h, bill, Prices.afterQ, hfull, hq, ht]

def Policy.replay (π : Policy X Y Z) (y : Y) : Policy X Y Z where
  tape := π.tape
  run u := (π.run u).replay y
  control := by
    simp only [Plan.shape_replay]
    have hm : Measurable (Shape.replay y) := measurable_from_top
    exact hm.comp π.control
  response x z := by
    simp only [Plan.output_replay]
    exact π.response x y

theorem Policy.row_replay (π : Policy X Y Z) (x : X) (y z : Y) :
    (π.replay y).row x z = π.row x y := by
  simp only [Policy.row, replay, Plan.output_replay]

/-- Select the column before the label and the tape are known. Its expected
price depends on the column alone, so one choice handles all labels. -/
theorem Policy.cheapest_replay [Nonempty Y] (π : Policy X Y Z)
    (hq : 0 ≤ c.q) (ht : 0 ≤ c.t) (hfull : c.t + c.w ≤ c.q + c.a) :
    ∃ y, ∀ x, (π.replay y).cost L c .B x ≤ π.cost L c .A x := by
  let g (y : Y) := ∫ u, (π.run u).shape.bill c .A y ∂π.tape.μ
  obtain ⟨y, _, hy⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  refine ⟨y, fun x => ?_⟩
  rw [Policy.cost_by_hint, Policy.cost_by_hint]
  apply Finset.sum_le_sum
  intro z hz
  apply mul_le_mul_of_nonneg_left _ (L.nonneg x z)
  refine le_trans ?_ (hy z hz)
  apply integral_mono ((π.replay y).integrable_control (fun s => s.bill c .B z))
    (π.integrable_control (fun s => s.bill c .A y))
  intro u
  change ((π.run u).replay y).shape.bill c .B z ≤ (π.run u).shape.bill c .A y
  rw [Plan.shape_replay]
  exact Shape.replay_price c hq ht hfull _ y z

theorem row_menu_eq [Nonempty Y] (hq : 0 ≤ c.q) (ht : 0 ≤ c.t)
    (hfull : c.t + c.w ≤ c.q + c.a) (hab : c.a ≤ c.b) :
    menu (Z := Z) L c .A .eachRow = menu (Z := Z) L c .B .eachRow := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨π, hK, hcost⟩
    obtain ⟨y, hy⟩ := π.cheapest_replay L c hq ht hfull
    exact ⟨π.replay y, fun x z => (π.row_replay x y z).trans (hK x y),
      fun x => (hy x).trans (hcost x)⟩
  · rintro ⟨π, hK, hcost⟩
    exact ⟨π, hK, fun x => (π.cost_onA L c hab x).trans (hcost x)⟩

namespace ThreeProbes

noncomputable def law : HintLaw Bool Bool where
  p x y := if x = y then 7 / 8 else 1 / 8
  nonneg x y := by cases x <;> cases y <;> norm_num
  total x := by cases x <;> norm_num [Fintype.sum_bool]

def prices : Prices := ⟨15, 16, 16, 24, 8⟩

/-- At the book prices, row correctness works for every hint law. -/
theorem all_row_menus [Nonempty Y] :
    menu (Z := Z) L prices .A .eachRow = menu (Z := Z) L prices .B .eachRow := by
  apply row_menu_eq <;> norm_num [prices]

theorem covers : Covers law prices := by
  intro x y
  cases x <;> cases y <;> norm_num [law, prices]

/-- Both claims about isolated terminal menus, instantiated at the book prices. -/
theorem menus :
    menu (Z := Z) law prices .A .eachRow = menu (Z := Z) law prices .B .eachRow ∧
    menu (Z := Z) law prices .A .byLabel = menu (Z := Z) law prices .B .byLabel := by
  have hw : prices.w ≤ prices.a := by norm_num [prices]
  have hab : prices.a ≤ prices.b := by norm_num [prices]
  exact ⟨menu_eq law prices hw hab covers _, menu_eq law prices hw hab covers _⟩

/-- A concrete tree that finishes only on true. -/
def oneBranch : Plan Bool Bool Bool :=
  .q fun y => if y then .finish id else .emit false

/-- The premium can be visible on a row, even where the conditional mean
for that label is exactly preserved. The other label strictly benefits. -/
theorem row_price_rises :
    oneBranch.shape.bill prices .A false = 15 ∧
    oneBranch.toB.shape.bill prices .B false = 16 ∧
    oneBranch.toB.shape.mean law prices .B false = oneBranch.shape.mean law prices .A false ∧
    oneBranch.toB.shape.mean law prices .B true < oneBranch.shape.mean law prices .A true := by
  have hs : oneBranch.shape = .q {true} := rfl
  rw [Plan.shape_toB, hs]
  norm_num [Shape.toB, Shape.mean, Shape.bill, Prices.afterQ, prices, law, Fintype.sum_bool]


/-! ### How sharp is the hint probability in the averaged menu?

With symmetric error e strictly between zero and 1/8, even another B
simulator cannot match the one-branch signal within its two budgets.
A linear inequality charges the two possible changes in the answer to
the same tree. All of the initial price is allocated to the true hint.
-/

noncomputable section

def binary (e : ℝ) (he : 0 < e) (hu : e ≤ 1/2) : HintLaw Bool Bool where
  p x y := if x = y then 1 - e else e
  nonneg x y := by simp only; split <;> linarith
  total x := by cases x <;> simp [Fintype.sum_bool]

abbrev Tree := Plan Bool Bool Bool
abbrev Signal := Policy Bool Bool Bool

def bit (z : Bool) : ℝ := if z then 1 else 0

def changeAt (d : Tree) (y : Bool) : ℝ :=
  bit (d.output true y) - bit (d.output false y)

/-- A branch without a completion cannot separate the labels. -/
theorem branch_charge (k : Branch Bool Bool) (v b f : ℝ)
    (hv : 0 ≤ v) (hb : 0 ≤ b) (h : v ≤ b + f) :
    v * (bit (k.answer true) - bit (k.answer false)) ≤
      b + if k.requests then f else 0 := by
  cases k with
  | emit z => simpa [Branch.answer, Branch.requests] using hb
  | finish g =>
    simp only [Branch.answer, Branch.requests, if_true]
    have hbit : bit (g true) - bit (g false) ≤ 1 := by
      cases g true <;> cases g false <;> norm_num [bit]
    exact (mul_le_of_le_one_right hv hbit).trans h

def floorPrice (e : ℝ) := min (15 + 24 * e) (16 + 8 * e)

variable {e : ℝ} (he : 0 < e) (hu : e ≤ 1/2)

/-- A bound on each deterministic tree, before private mixing. -/
theorem tree_bound (hs : e < 1/8) (d : Tree) :
    floorPrice e * ((1 - e) * changeAt d true + e * changeAt d false) ≤
      (1 - e) * d.shape.mean (binary e he hu) prices .B false := by
  have hp : 0 ≤ 1 - e := by linarith
  have hr : 0 ≤ floorPrice e := le_min (by linarith) (by linarith)
  have start (k : Bool → Branch Bool Bool) (b f : ℝ) (hb : 0 ≤ b) (hf : 8 ≤ f)
      (h : floorPrice e ≤ b + e * f) :
      floorPrice e * ((1 - e) * (bit ((k true).answer true) - bit ((k true).answer false))
        + e * (bit ((k false).answer true) - bit ((k false).answer false))) ≤
      (1 - e) * (e * (b + if (k true).requests then f else 0)
        + (1 - e) * (b + if (k false).requests then f else 0)) := by
    have ht := branch_charge (k true) (floorPrice e * (1 - e)) ((1 - e) * b)
      ((1 - e) * e * f) (mul_nonneg hr hp) (mul_nonneg hp hb)
      (by linarith only [mul_le_mul_of_nonneg_left h hp])
    have hsmall : floorPrice e * e ≤ (1 - e) * (1 - e) * f := by
      have hr' : floorPrice e ≤ 17 := (min_le_right _ _).trans (by linarith)
      have hg : 3/4 ≤ 1 - e := by linarith
      have ht' := mul_le_mul (mul_le_mul hg hg (by norm_num) hp) hf (by norm_num)
        (mul_nonneg hp hp)
      linarith only [ht', mul_le_mul_of_nonneg_right hr' he.le, hs]
    have hf' := branch_charge (k false) (floorPrice e * e) 0 ((1 - e) * (1 - e) * f)
      (mul_nonneg hr he.le) le_rfl (by simpa using hsmall)
    have pull (p : Prop) [Decidable p] (a : ℝ) :
        (if p then a * f else 0) = a * (if p then f else 0) := by rw [mul_ite, mul_zero]
    rw [pull] at ht hf'
    linarith only [ht, hf']
  cases d with
  | stop z => simp [changeAt, Plan.output, Plan.shape, Shape.mean, Shape.bill]
  | q k =>
    simp only [changeAt, Plan.output, Plan.shape, Shape.mean, Fintype.sum_bool, binary,
      Bool.false_eq_true, if_false, if_true, Shape.bill, mem_requests, prices, Prices.afterQ]
    exact start k 15 24 (by norm_num) (by norm_num)
      (by rw [mul_comm e]; exact min_le_left _ _)
  | t k =>
    simp only [changeAt, Plan.output, Plan.shape, Shape.mean, Fintype.sum_bool, binary,
      Bool.false_eq_true, if_false, if_true, Shape.bill, mem_requests, prices]
    exact start k 16 8 (by norm_num) (by norm_num)
      (by rw [mul_comm e]; exact min_le_right _ _)

/-- Probability of output true at one row. -/
def yes (π : Signal) (x y : Bool) : ℝ := (π.row x y {true}).toReal

theorem yes_by_label (π : Signal) (x : Bool) :
    (π.label (binary e he hu) x {true}).toReal =
      ∑ y, (binary e he hu).p x y * yes π x y := by
  simp only [Policy.label, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum]
  · simp only [yes, ENNReal.toReal_mul, ENNReal.toReal_ofReal ((binary e he hu).nonneg x _)]
  · intro y _
    haveI := π.row_probability x y
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem yes_integral (π : Signal) (x y : Bool) :
    Integrable (fun u => bit ((π.run u).output x y)) π.tape.μ ∧
    (∫ u, bit ((π.run u).output x y) ∂π.tape.μ) = yes π x y := by
  have hm := π.response x y (measurableSet_singleton true)
  constructor
  · convert (integrable_const (μ := π.tape.μ) (1 : ℝ)).indicator hm using 1
    funext u
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, bit]
  · rw [yes, Policy.row, Measure.map_apply (π.response x y) (measurableSet_singleton true)]
    simpa only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, bit, Pi.one_apply]
      using integral_indicator_one (μ := π.tape.μ) hm

theorem signal_bound (hs : e < 1/8) (π : Signal) :
    floorPrice e * ((1 - e) * (yes π true true - yes π false true) +
      e * (yes π true false - yes π false false)) ≤
    (1 - e) * π.cost (binary e he hu) prices .B false := by
  have hi (y) : Integrable (fun u => changeAt (π.run u) y) π.tape.μ :=
    (yes_integral π true y).1.sub (yes_integral π false y).1
  have hv (y) : (∫ u, changeAt (π.run u) y ∂π.tape.μ) = yes π true y - yes π false y := by
    unfold changeAt
    rw [integral_sub (yes_integral π true y).1 (yes_integral π false y).1,
      (yes_integral π true y).2, (yes_integral π false y).2]
  have h := integral_mono
    ((((hi true).const_mul (1 - e)).add ((hi false).const_mul e)).const_mul (floorPrice e))
    ((π.integrable_control (fun s => s.mean (binary e he hu) prices .B false)).const_mul (1 - e))
    (fun u => tree_bound he hu hs (π.run u))
  simp only [Pi.add_apply, integral_mul_left] at h
  rw [integral_add ((hi true).const_mul (1 - e)) ((hi false).const_mul e)] at h
  simpa only [integral_mul_left, hv, Policy.cost] using h

/-- The deterministic A witness, represented on a one-point tape. -/
def witness : Signal where
  tape := { Ω := Unit, μ := Measure.dirac () }
  run _ := oneBranch
  control := measurable_const
  response _ _ := measurable_const

theorem witness_yes (x y : Bool) : yes witness x y = bit (oneBranch.output x y) := by
  rw [← (yes_integral witness x y).2]
  exact integral_dirac _ ()

theorem witness_cost :
    witness.cost (binary e he hu) prices .A false = 15 + 16 * e := by
  have h : oneBranch.shape = .q {true} := rfl
  simp only [Policy.cost, witness, integral_dirac, h, Shape.mean, Fintype.sum_bool, binary,
    Shape.bill, Prices.afterQ, prices]
  norm_num
  ring

/-- Every B policy reproducing the two averaged laws must overspend at X=false.
The equality of the laws is only used on the singleton event {true}. -/
theorem witness_separates (hs : e < 1/8) (π : Signal)
    (hK : ∀ x, π.label (binary e he hu) x = witness.label (binary e he hu) x) :
    witness.cost (binary e he hu) prices .A false <
      π.cost (binary e he hu) prices .B false := by
  have h (x) := congrArg (fun m : Measure Bool => (m {true}).toReal) (hK x)
  simp only [yes_by_label, Fintype.sum_bool, witness_yes] at h
  have h0 := h false
  have h1 := h true
  norm_num [binary, oneBranch, Plan.output, Branch.answer, bit] at h0 h1
  have hp : 0 < 1 - e := by linarith
  have hy (y) : 0 ≤ yes π false y := ENNReal.toReal_nonneg
  have ht : e * yes π false true = 0 :=
    le_antisymm (by linarith only [h0, mul_nonneg hp.le (hy false)]) (mul_nonneg he.le (hy true))
  have hf : (1 - e) * yes π false false = 0 := by linarith only [h0, ht]
  have hb := signal_bound he hu hs π
  rw [show yes π false true = 0 from (mul_eq_zero.mp ht).resolve_left he.ne',
      show yes π false false = 0 from (mul_eq_zero.mp hf).resolve_left hp.ne',
      sub_zero, sub_zero, h1, mul_comm (floorPrice e)] at hb
  rw [witness_cost]
  exact lt_of_lt_of_le (show 15 + 16 * e < floorPrice e from
    lt_min (by linarith) (by linarith)) ((mul_le_mul_left hp).mp hb)

/-- For symmetric binary hints with positive error at most one half,
the cutoff 1/8 is exact even for the label-averaged Boolean menu alone. -/
theorem averaged_menu_iff :
    menu (Z := Bool) (binary e he hu) prices .A .byLabel =
      menu (Z := Bool) (binary e he hu) prices .B .byLabel ↔ 1/8 ≤ e := by
  constructor
  · intro h
    by_contra! hs
    have ha : (witness.label (binary e he hu), witness.cost (binary e he hu) prices .A) ∈
        menu (binary e he hu) prices .A .byLabel :=
      ⟨witness, fun _ => rfl, fun _ => le_rfl⟩
    rw [h] at ha
    obtain ⟨π, hK, hb⟩ := ha
    exact (witness_separates he hu hs π hK).not_le (hb false)
  · intro hs
    apply menu_eq _ _ (by norm_num [prices]) (by norm_num [prices])
    intro x y
    simp only [binary, prices]
    split <;> linarith

end

end ThreeProbes

end ProbeMenu

#print axioms ProbeMenu.Shape.mean_toB_iff
#print axioms ProbeMenu.Policy.same_output
#print axioms ProbeMenu.Policy.label_probability
#print axioms ProbeMenu.Policy.cost_by_hint
#print axioms ProbeMenu.Policy.cost_toB
#print axioms ProbeMenu.Policy.cost_onA
#print axioms ProbeMenu.Policy.correct_toB
#print axioms ProbeMenu.menu_eq
#print axioms ProbeMenu.row_menu_eq
#print axioms ProbeMenu.ThreeProbes.all_row_menus
#print axioms ProbeMenu.ThreeProbes.menus
#print axioms ProbeMenu.ThreeProbes.row_price_rises
#print axioms ProbeMenu.ThreeProbes.witness_separates
#print axioms ProbeMenu.ThreeProbes.averaged_menu_iff
