import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
noncomputable section
namespace LeanJets

/-!
# Exact first-order allocation for a finite product of addresses

All probabilities are real. An input assigns a value to every address.
A trace reports a set of addresses, including reads on discarded attempts.
The lower bound uses only invariance of the mass on a fixed read set.
The upper bound factors the joint masses into a public lottery and local
probability kernels. No infimum over sampling procedures is used.
-/

variable {I Y K T : Type} {V : I → Type}
abbrev Input (V : I → Type) := (i : I) → V i

def Agree (D : Finset I) (x z : Input V) : Prop := ∀ i ∈ D, x i = z i

/-- This includes a joint law tagged by the final read set itself. A tag
may refine that set provided its mass has the same locality property. -/
structure Trace (V : I → Type) (Y T : Type) where
  read : T → Finset I
  mass : Input V → T → Y → ℝ

variable [Fintype I] [DecidableEq I] [Fintype K] [Fintype T] [Fintype Y]

structure Exact (P : Input V → Y → ℝ) (W : Trace V Y T) : Prop where
  positive : ∀ x j y, 0 ≤ W.mass x j y
  depends : ∀ x z j, Agree (W.read j) x z → ∀ y, W.mass x j y = W.mass z j y
  output : ∀ x y, ∑ j, W.mass x j y = P x y
  total : ∀ x, ∑ y, P x y = 1

/-- Sample a tag, read exactly its addresses, then sample the leaf.
Zero-probability tags still have a normalized conditional law. -/
structure Lottery (W : Trace V Y T) where
  root : T → ℝ
  kernel : Input V → T → Y → ℝ
  rootNN : ∀ j, 0 ≤ root j
  rootOne : ∑ j, root j = 1
  kernelNN : ∀ x j y, 0 ≤ kernel x j y
  kernelOne : ∀ x j, ∑ y, kernel x j y = 1
  localLaw : ∀ x z j, Agree (W.read j) x z → ∀ y, kernel x j y = kernel z j y
  joint : ∀ x j y, root j * kernel x j y = W.mass x j y

theorem factor {P : Input V → Y → ℝ} {W : Trace V Y T}
    (h : Exact P W) (q : Y → ℝ) (hq : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1)
    (r : T → ℝ) (hr : ∀ x j, ∑ y, W.mass x j y = r j) (x₀ : Input V) :
    Nonempty (Lottery W) := by
  have nn (j : T) : 0 ≤ r j := by
    rw [← hr x₀ j]
    exact sum_nonneg fun y _ => h.positive x₀ j y
  refine ⟨⟨r, fun x j y => if r j = 0 then q y else W.mass x j y / r j, nn,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp_rw [← hr x₀]
    rw [sum_comm]
    simp_rw [h.output, h.total]
  · intro x j y
    dsimp only
    split
    · exact hq y
    · exact div_nonneg (h.positive x j y) (nn j)
  · intro x j
    by_cases hz : r j = 0
    · simp [hz, hq1]
    · simp only [if_neg hz, ← Finset.sum_div, hr, div_self hz]
  · intro x z j hag y
    dsimp only
    rw [h.depends x z j hag y]
  · intro x j y
    dsimp only
    split
    next hz =>
      rw [hz, zero_mul]
      refine le_antisymm (h.positive x j y) ?_
      calc
        W.mass x j y ≤ ∑ a, W.mass x j a :=
          single_le_sum (fun a _ => h.positive x j a) (mem_univ y)
        _ = 0 := (hr x j).trans hz
    next hz => exact mul_div_cancel₀ _ hz

/-- A price can depend on the delivered leaf. -/
def bill (W : Trace V Y T) (x : Input V) (f : Y → Finset I → ℝ) : ℝ :=
  ∑ y, ∑ j, f y (W.read j) * W.mass x j y

structure Price (f : Y → Finset I → ℝ) : Prop where
  free : ∀ y, f y ∅ = 0
  mono : ∀ y ⦃D E⦄, D ⊆ E → f y D ≤ f y E

theorem Price.nn {f : Y → Finset I → ℝ} (hf : Price f) (y : Y) (D : Finset I) :
    0 ≤ f y D := by
  rw [← hf.free y]
  exact hf.mono y (empty_subset D)

def gate (A D : Finset I) : ℝ := if Disjoint D A then 0 else 1

theorem gate_price (A : Finset I) : Price (fun _ : Y => gate A) where
  free := by simp [gate]
  mono := by
    intro _ D E h
    by_cases he : Disjoint E A
    · simp [gate, he, Disjoint.mono_left h he]
    · by_cases hd : Disjoint D A <;> simp [gate, hd, he]

@[simp] theorem gate_single (A : Finset I) (i : I) :
    gate A {i} = if i ∈ A then 1 else 0 := by
  by_cases hi : i ∈ A <;> simp [gate, hi]

/-- Subtract the gated mass. What remains depends only on the complement. -/
theorem noHit {P : Input V → Y → ℝ} {W : Trace V Y T}
    (h : Exact P W) (A : Finset I) {x z : Input V} (hz : ∀ i ∉ A, x i = z i)
    (y : Y) :
    P x y - P z y ≤ ∑ j, gate A (W.read j) * W.mass x j y := by
  rw [← h.output, ← h.output, ← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  by_cases hd : Disjoint (W.read j) A
  · have hag : Agree (W.read j) x z :=
      fun i hi => hz i (disjoint_left.mp hd hi)
    simp [h.depends x z j hag y, gate, hd]
  · simpa [gate, hd] using sub_le_self (W.mass x j y) (h.positive z j y)

/-! ## Finite layer argument

Only the singleton charges are needed on the left. The right side can
contain additional compensating masses at the prices of the mixed sets.
-/

def tail {J : Type} [Fintype J] (p w : J → ℝ) (t : ℝ) : ℝ :=
  ∑ j, if t ≤ p j then w j else 0

private theorem step {J : Type} [Fintype J] (p w : J → ℝ) {l m : ℝ}
    (hl : l ≤ m) (gap : ∀ j, l < p j → m ≤ p j) :
    (∑ j, max (p j - l) 0 * w j) =
      (m - l) * tail p w m + ∑ j, max (p j - m) 0 * w j := by
  rw [tail, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : m ≤ p j
  · rw [if_pos h, max_eq_left (sub_nonneg.mpr (hl.trans h)),
      max_eq_left (sub_nonneg.mpr h)]
    ring
  · have hj : p j ≤ l := le_of_not_gt (fun lt => h (gap j lt))
    rw [if_neg h, max_eq_right (sub_nonpos.mpr hj),
      max_eq_right (sub_nonpos.mpr (hj.trans hl))]
    simp

theorem weighted_of_tails {J L : Type} [Fintype J] [Fintype L]
    (p w : J → ℝ) (q v : L → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (h : ∀ t : ℝ, 0 < t → tail p w t ≤ tail q v t) :
    ∑ i, p i * w i ≤ ∑ j, q j * v j := by
  have aux (s : Finset ℝ) (l : ℝ) (hl : 0 ≤ l)
      (hs : ∀ a ∈ s, l < a)
      (h₁ : ∀ i, l < p i → p i ∈ s) (h₂ : ∀ j, l < q j → q j ∈ s) :
      ∑ i, max (p i - l) 0 * w i ≤ ∑ j, max (q j - l) 0 * v j := by
    induction s using Finset.strongInductionOn generalizing l with
    | _ s ih =>
      by_cases ne : s.Nonempty
      · let m := s.min' ne
        have ml := hs m (min'_mem s ne)
        have small (a : ℝ) (ha : a ∈ s) : m ≤ a := min'_le s a ha
        rw [step p w ml.le (fun i hi => small _ (h₁ i hi)),
            step q v ml.le (fun j hj => small _ (h₂ j hj))]
        have hm := hl.trans_lt ml
        refine add_le_add (mul_le_mul_of_nonneg_left (h m hm) (sub_nonneg.mpr ml.le))
          (ih (s.erase m) (erase_ssubset (min'_mem s ne)) m hm.le ?_ ?_ ?_)
        · intro a ha
          obtain ⟨hn, ha'⟩ := mem_erase.mp ha
          exact lt_of_le_of_ne (small a ha') (Ne.symm hn)
        · exact fun i hi => mem_erase.mpr ⟨hi.ne', h₁ i (ml.trans hi)⟩
        · exact fun j hj => mem_erase.mpr ⟨hj.ne', h₂ j (ml.trans hj)⟩
      · have h₃ (i : J) : max (p i - l) 0 = 0 :=
          max_eq_right (sub_nonpos.mpr (le_of_not_gt fun hi => ne ⟨_, h₁ i hi⟩))
        have h₄ (j : L) : max (q j - l) 0 = 0 :=
          max_eq_right (sub_nonpos.mpr (le_of_not_gt fun hj => ne ⟨_, h₂ j hj⟩))
        simp [h₃, h₄]
  let s := (univ.image p ∪ univ.image q).filter (fun a => 0 < a)
  have r := aux s 0 le_rfl (fun _ ha => (mem_filter.mp ha).2)
    (fun i hi => mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem p (mem_univ i)), hi⟩)
    (fun j hj => mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem q (mem_univ j)), hj⟩)
  simpa only [sub_zero, max_eq_left (hp _), max_eq_left (hq _)] using r

/-! ## Signed masses

The parameter is explicit. A mixed coefficient can depend on the whole
input or on just one prescribed set. Repeated occurrences are allowed.
The coefficients need not be likelihood ratios.
-/

structure Jet (V : I → Type) (Y K : Type) where
  q : Y → ℝ
  a : (i : I) → V i → Y → ℝ
  scope : K → Finset I
  b : K → Input V → Y → ℝ

namespace Jet

variable (J : Jet V Y K)

def law (e : ℝ) (x : Input V) (y : Y) : ℝ :=
  J.q y + e * (∑ i, J.a i (x i) y) + e^2 * ∑ k, J.b k x y

/-- Only aggregate normalization is imposed at each degree. -/
structure Balanced : Prop where
  baseNN : ∀ y, 0 ≤ J.q y
  baseOne : ∑ y, J.q y = 1
  linear : ∀ x : Input V, ∑ y, ∑ i, J.a i (x i) y = 0
  mixed : ∀ x, ∑ y, ∑ k, J.b k x y = 0
  depends : ∀ k x z, Agree (J.scope k) x z → ∀ y, J.b k x y = J.b k z y

theorem total (h : J.Balanced) (e : ℝ) (x : Input V) :
    ∑ y, J.law e x y = 1 := by
  simp only [law, sum_add_distrib, ← mul_sum, h.baseOne, h.linear, h.mixed,
    mul_zero, add_zero]

/-- Vary just one component of the product in the aggregate identity. -/
theorem fixed_linear_mass (h : J.Balanced) (i : I) (v w : V i) (x₀ : Input V) :
    ∑ y, J.a i v y = ∑ y, J.a i w y := by
  have test (u : V i) :
      (∑ j ∈ univ.erase i, ∑ y, J.a j (x₀ j) y) + ∑ y, J.a i u y = 0 := by
    let z := Function.update x₀ i u
    have hz := h.linear z
    rw [sum_comm, ← sum_erase_add _ _ (mem_univ i)] at hz
    have eq : ∑ j ∈ univ.erase i, ∑ y, J.a j (z j) y =
        ∑ j ∈ univ.erase i, ∑ y, J.a j (x₀ j) y := by
      refine sum_congr rfl fun j hj => ?_
      rw [show z j = x₀ j from Function.update_noteq (mem_erase.mp hj).1 _ _]
    rw [eq, show z i = u from Function.update_same _ _ _] at hz
    exact hz
  exact add_left_cancel ((test v).trans (test w).symm)

/-- Return the mass imbalance of each mixed component along the public
reference law. This preserves its read set and cancels in the sum. -/
def centered (k : K) (x : Input V) (y : Y) : ℝ :=
  J.b k x y - J.q y * ∑ z, J.b k x z

theorem centered_zero (h : J.Balanced) (k : K) (x : Input V) :
    ∑ y, J.centered k x y = 0 := by
  simp only [centered, sum_sub_distrib, ← sum_mul, h.baseOne, one_mul, sub_self]

theorem centered_sum (h : J.Balanced) (x : Input V) (y : Y) :
    ∑ k, J.centered k x y = ∑ k, J.b k x y := by
  have he : ∑ k, ∑ z, J.b k x z = 0 := by rw [sum_comm, h.mixed]
  simp only [centered, sum_sub_distrib, ← mul_sum, he, mul_zero, sub_zero]

theorem centered_local (h : J.Balanced) (k : K) {x z : Input V}
    (ha : Agree (J.scope k) x z) (y : Y) : J.centered k x y = J.centered k z y := by
  simp only [centered, h.depends k x z ha]

variable [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- An extremizing completion is chosen separately for each leaf. -/
def pick {U : Type} [Fintype U] [Nonempty U] (g : U → ℝ) : U :=
  (exists_min_image univ g univ_nonempty).choose

theorem pick_le {U : Type} [Fintype U] [Nonempty U] (g : U → ℝ) (u : U) :
    g (pick g) ≤ g u :=
  (exists_min_image univ g univ_nonempty).choose_spec.2 u (mem_univ u)

def worst (i : I) (y : Y) := pick fun v => J.a i v y
def low (i : I) (y : Y) := J.a i (J.worst i y) y
def bottom (k : K) (y : Y) := J.centered k (pick fun x => J.centered k x y) y
def top (k : K) (y : Y) := J.centered k (pick fun x => -J.centered k x y) y

theorem low_le (i : I) (y : Y) (v : V i) : J.low i y ≤ J.a i v y :=
  pick_le (fun u => J.a i u y) v

theorem bottom_le (k : K) (x : Input V) (y : Y) :
    J.bottom k y ≤ J.centered k x y :=
  pick_le (fun z => J.centered k z y) x

theorem le_top (k : K) (x : Input V) (y : Y) :
    J.centered k x y ≤ J.top k y :=
  neg_le_neg_iff.mp (pick_le (fun z => -J.centered k z y) x)

def common (e : ℝ) (y : Y) : ℝ :=
  J.q y + e * (∑ i, J.low i y) + e^2 * ∑ k, J.bottom k y

def single (x : Input V) (i : I) (y : Y) := J.a i (x i) y - J.low i y
def repair (x : Input V) (k : K) (y : Y) := J.centered k x y - J.bottom k y
def deficit (x : Input V) (k : K) (y : Y) := J.top k y - J.centered k x y

theorem decompose (h : J.Balanced) (e : ℝ) (x : Input V) (y : Y) :
    J.common e y + ((∑ i, e * J.single x i y) + ∑ k, e^2 * J.repair x k y) =
      J.law e x y := by
  simp only [common, single, repair, law, ← mul_sum, sum_sub_distrib, J.centered_sum h]
  ring

def Room (e : ℝ) : Prop := ∀ y, 0 ≤ J.common e y

abbrev Tag (I K : Type) := Option (I ⊕ K)

def plan (e : ℝ) : Trace V Y (Tag I K) where
  read
    | none => ∅
    | some (.inl i) => {i}
    | some (.inr k) => J.scope k
  mass x t y := match t with
    | none => J.common e y
    | some (.inl i) => e * J.single x i y
    | some (.inr k) => e^2 * J.repair x k y

/-- Even if a different nonnegative repair were supplied, the proposed
singleton events would have to fit under the target at every leaf. -/
def SinglesFit (e : ℝ) : Prop :=
  ∀ x y, (∑ i, e * J.single x i y) ≤ J.law e x y

theorem singles_fit (h : J.Balanced) {e : ℝ} (hc : J.Room e) :
    J.SinglesFit e := by
  intro x y
  rw [← J.decompose h]
  have hr : 0 ≤ ∑ k, e^2 * J.repair x k y :=
    sum_nonneg fun k _ => mul_nonneg (sq_nonneg e) (sub_nonneg.mpr (J.bottom_le k x y))
  exact (le_add_of_nonneg_right hr).trans (le_add_of_nonneg_left (hc y))

/-- Pool the mixed terms into one repair reading the whole product. -/
def pooled : Jet V Y Unit where
  q := J.q
  a := J.a
  scope _ := univ
  b _ x y := ∑ k, J.b k x y

theorem pooled_law (e : ℝ) : J.pooled.law e = J.law e := by
  funext x y
  simp [law, pooled]

theorem pooled_balanced (h : J.Balanced) : J.pooled.Balanced := by
  refine ⟨h.baseNN, h.baseOne, h.linear, ?_, ?_⟩
  · intro x
    simpa [pooled] using h.mixed x
  · intro _ x z ha y
    rw [show x = z from funext fun i => ha i (mem_univ _)]

/-- Pooling permits *any* remaining nonnegative leaf mass. At the input
minimizing the pooled repair, the public branch uses all of this slack. -/
theorem pooled_iff (h : J.Balanced) (e : ℝ) :
    J.pooled.Room e ↔ J.SinglesFit e := by
  have hp := J.pooled_balanced h
  constructor
  · intro hc x y
    have fit := J.pooled.singles_fit hp hc x y
    rw [J.pooled_law] at fit
    exact fit
  · intro fit y
    let z := pick fun x => J.pooled.centered () x y
    have zero : J.pooled.repair z () y = 0 := sub_self _
    have eq := J.pooled.decompose hp e z y
    have unitSum : (∑ k, e^2 * J.pooled.repair z k y) = e^2 * J.pooled.repair z () y := by
      simp
    rw [J.pooled_law, unitSum] at eq
    change J.pooled.common e y + ((∑ i, e * J.single z i y) +
      e^2 * J.pooled.repair z () y) = J.law e z y at eq
    rw [zero, mul_zero, add_zero] at eq
    linarith only [fit z y, eq]

theorem fixed_root (h : J.Balanced) (e : ℝ) (x z : Input V) (t : Tag I K) :
    ∑ y, (J.plan e).mass x t y = ∑ y, (J.plan e).mass z t y := by
  rcases t with _ | (i | k)
  · rfl
  · simp only [plan, single, ← mul_sum, sum_sub_distrib]
    rw [J.fixed_linear_mass h i (x i) (z i) x]
  · simp only [plan, repair, ← mul_sum, sum_sub_distrib, J.centered_zero h]

theorem feasible (h : J.Balanced) {e : ℝ} (he : 0 ≤ e) (hc : J.Room e) :
    Exact (J.law e) (J.plan e) := by
  refine ⟨?_, ?_, ?_, J.total h e⟩
  · intro x t y
    rcases t with _ | (i | k)
    · exact hc y
    · exact mul_nonneg he (sub_nonneg.mpr (J.low_le i y (x i)))
    · exact mul_nonneg (sq_nonneg e) (sub_nonneg.mpr (J.bottom_le k x y))
  · intro x z t ha y
    rcases t with _ | (i | k)
    · rfl
    · have eq := ha i (show i ∈ ({i} : Finset I) by simp)
      simp only [plan, single, eq]
    · simp only [plan, repair, J.centered_local h k ha]
  · intro x y
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    exact J.decompose h e x y

/-- An exact test for these separate minima and this allocation. -/
theorem feasible_iff (h : J.Balanced) {e : ℝ} (he : 0 ≤ e) :
    (Exact (J.law e) (J.plan e) ∧ Nonempty (Lottery (J.plan e))) ↔ J.Room e := by
  constructor
  · intro hh y
    exact hh.1.positive (fun i => J.worst i y) none y
  · intro hc
    have ok := J.feasible h he hc
    let x₀ : Input V := Classical.choice inferInstance
    exact ⟨ok, factor ok J.q h.baseNN h.baseOne
      (fun t => ∑ y, (J.plan e).mass x₀ t y) (fun x => J.fixed_root h e x x₀) x₀⟩

/-- First-order coefficient and two generally different second-order charges. -/
def lead (x : Input V) (f : Y → Finset I → ℝ) : ℝ :=
  ∑ y, ∑ i, f y {i} * J.single x i y

def plus (x : Input V) (f : Y → Finset I → ℝ) : ℝ :=
  ∑ y, ∑ k, f y (J.scope k) * J.repair x k y

def minus (x : Input V) (f : Y → Finset I → ℝ) : ℝ :=
  ∑ y, ∑ k, f y (J.scope k) * J.deficit x k y

theorem plan_bill (e : ℝ) (x : Input V) {f : Y → Finset I → ℝ} (hf : Price f) :
    bill (J.plan e) x f = e * J.lead x f + e^2 * J.plus x f := by
  rw [bill, lead, plus, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [plan, hf.free, zero_mul, zero_add, mul_sum]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

/-! ## Opposite completions and the converse

A different completion may be used for each leaf and price threshold.
Terms supported outside the selected group cancel exactly.
-/

def oppose (x : Input V) (A : Finset I) (y : Y) : Input V :=
  fun i => if i ∈ A then J.worst i y else x i

theorem leaf_gate (h : J.Balanced) {e : ℝ} {W : Trace V Y T}
    (hw : Exact (J.law e) W) (x : Input V) (A : Finset I) (y : Y) :
    ∑ i, gate A {i} * (e * J.single x i y) ≤
      (∑ j, gate A (W.read j) * W.mass x j y) +
      ∑ k, gate A (J.scope k) * (e^2 * J.deficit x k y) := by
  let z := J.oppose x A y
  have outside (i : I) (hi : i ∉ A) : x i = z i := by simp [z, oppose, hi]
  have diff := noHit hw A outside y
  rw [← J.decompose h, ← J.decompose h] at diff
  have lin : (∑ i, gate A {i} * (e * J.single x i y)) =
      (∑ i, e * J.single x i y) - ∑ i, e * J.single z i y := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [single, low, z, oppose, hi]
  have mix : (∑ k, e^2 * J.repair z k y) - (∑ k, e^2 * J.repair x k y) ≤
      ∑ k, gate A (J.scope k) * (e^2 * J.deficit x k y) := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun k _ => ?_
    by_cases hd : Disjoint (J.scope k) A
    · have ha : Agree (J.scope k) x z :=
        fun i hi => outside i (disjoint_left.mp hd hi)
      simp only [gate, hd, if_true, zero_mul, repair, J.centered_local h k ha, sub_self]
      exact le_rfl
    · rw [gate, if_neg hd, one_mul, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg e)
      unfold repair deficit
      linarith only [J.le_top k z y]
  rw [lin]
  linarith only [mix, diff]

/-- A tag touching an address with charge at least t also costs at least t. -/
private theorem gate_tail {f : Y → Finset I → ℝ} (hf : Price f) (y : Y)
    (t : ℝ) (D : Finset I) (w : ℝ) (hw : 0 ≤ w) :
    gate (univ.filter fun i => t ≤ f y {i}) D * w ≤
      if t ≤ f y D then w else 0 := by
  unfold gate
  split
  · rw [zero_mul]
    split <;> simp [hw]
  next hd =>
    obtain ⟨i, hi, hif⟩ := not_disjoint_iff.mp hd
    have ge := (mem_filter.mp hif).2.trans (hf.mono y (singleton_subset_iff.mpr hi))
    rw [if_pos ge, one_mul]

theorem leaf_price (h : J.Balanced) {e : ℝ} {W : Trace V Y T}
    (hw : Exact (J.law e) W) (x : Input V) {f : Y → Finset I → ℝ} (hf : Price f)
    (y : Y) :
    ∑ i, f y {i} * (e * J.single x i y) ≤
      (∑ j, f y (W.read j) * W.mass x j y) +
      ∑ k, f y (J.scope k) * (e^2 * J.deficit x k y) := by
  let p := fun i : I => f y {i}
  let q : T ⊕ K → ℝ := Sum.elim (fun j => f y (W.read j)) (fun k => f y (J.scope k))
  let u := fun i => e * J.single x i y
  let v : T ⊕ K → ℝ := Sum.elim (fun j => W.mass x j y) (fun k => e^2 * J.deficit x k y)
  have hq : ∀ j, 0 ≤ q j := by
    rintro (j | k) <;> exact hf.nn _ _
  have ht (t : ℝ) (_ : 0 < t) : tail p u t ≤ tail q v t := by
    let A := univ.filter fun i => t ≤ p i
    have eq : tail p u t = ∑ i, gate A {i} * (e * J.single x i y) := by
      simp [tail, A, u, ite_mul]
    rw [eq, tail, Fintype.sum_sum_type]
    apply (J.leaf_gate h hw x A y).trans
    exact add_le_add
      (sum_le_sum fun j _ => gate_tail hf y t (W.read j) _ (hw.positive x j y))
      (sum_le_sum fun k _ => gate_tail hf y t (J.scope k) _
        (mul_nonneg (sq_nonneg e) (sub_nonneg.mpr (J.le_top k x y))))
  have r := weighted_of_tails p u q v (fun _ => hf.nn _ _) hq ht
  rw [Fintype.sum_sum_type] at r
  exact r

/-- The converse does not need slack for the construction. -/
theorem lower (h : J.Balanced) {e : ℝ} {W : Trace V Y T}
    (hw : Exact (J.law e) W) (x : Input V) {f : Y → Finset I → ℝ} (hf : Price f) :
    e * J.lead x f - e^2 * J.minus x f ≤ bill W x f := by
  rw [sub_le_iff_le_add, lead, minus, bill, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum, mul_sum]
  simp_rw [mul_left_comm e (f y _), mul_left_comm (e^2) (f y _)]
  exact J.leaf_price h hw x hf y

/-! ## Uniform certificate and feasibility boundary -/

/-- The total width is independent of the actual private input. -/
def width (f : Y → Finset I → ℝ) : ℝ :=
  ∑ y, ∑ k, f y (J.scope k) * (J.top k y - J.bottom k y)

theorem split_width (x : Input V) (f : Y → Finset I → ℝ) :
    J.plus x f + J.minus x f = J.width f := by
  rw [plus, minus, width, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_add, repair, deficit]
  ring

theorem plus_nn (x : Input V) {f : Y → Finset I → ℝ} (hf : Price f) :
    0 ≤ J.plus x f :=
  sum_nonneg fun y _ => sum_nonneg fun k _ =>
    mul_nonneg (hf.nn y _) (sub_nonneg.mpr (J.bottom_le k x y))

theorem minus_nn (x : Input V) {f : Y → Finset I → ℝ} (hf : Price f) :
    0 ≤ J.minus x f :=
  sum_nonneg fun y _ => sum_nonneg fun k _ =>
    mul_nonneg (hf.nn y _) (sub_nonneg.mpr (J.le_top k x y))

theorem competitive (h : J.Balanced) {e : ℝ} {W : Trace V Y T}
    (hw : Exact (J.law e) W) (x : Input V) {f : Y → Finset I → ℝ} (hf : Price f) :
    bill (J.plan e) x f ≤ bill W x f + e^2 * J.width f := by
  rw [J.plan_bill e x hf, ← J.split_width x f, mul_add]
  linarith only [J.lower h hw x hf]

/-- All prices and inputs share the same public draw. The competing trace
can have any finite tag type. Even for a fixed price no infimum is needed. -/
theorem simultaneous (h : J.Balanced) {e : ℝ} (he : 0 ≤ e) (hc : J.Room e) :
    Exact (J.law e) (J.plan e) ∧ Nonempty (Lottery (J.plan e)) ∧
    ∀ x f, Price f →
      bill (J.plan e) x f = e * J.lead x f + e^2 * J.plus x f ∧
      ∀ {L : Type} [Fintype L] (W : Trace V Y L), Exact (J.law e) W →
        e * J.lead x f - e^2 * J.minus x f ≤ bill W x f ∧
        bill (J.plan e) x f ≤ bill W x f + e^2 * J.width f := by
  obtain ⟨ok, draw⟩ := (J.feasible_iff h he).mpr hc
  refine ⟨ok, draw, ?_⟩
  intro x f hf
  refine ⟨J.plan_bill e x hf, ?_⟩
  intro L inst W hw
  exact ⟨J.lower h hw x hf, J.competitive h hw x hf⟩

/-- Permit arbitrary public offsets in the least restrictive version of
this split, keeping the signed summands assigned to their own branches. -/
def Offsets (e : ℝ) : Prop :=
  ∃ (u : I → Y → ℝ) (v : K → Y → ℝ),
    (∀ y, 0 ≤ J.q y - (∑ i, u i y) - ∑ k, v k y) ∧
    (∀ i a y, 0 ≤ u i y + e * J.a i a y) ∧
    (∀ k x y, 0 ≤ v k y + e^2 * J.centered k x y)

theorem offsets_iff {e : ℝ} (he : 0 ≤ e) : J.Offsets e ↔ J.Room e := by
  constructor
  · rintro ⟨u, v, hq, hu, hv⟩ y
    have sa : 0 ≤ (∑ i, u i y) + e * ∑ i, J.low i y := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_nonneg fun i _ => hu i (J.worst i y) y
    have sb : 0 ≤ (∑ k, v k y) + e^2 * ∑ k, J.bottom k y := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_nonneg fun k _ => hv k (pick fun x => J.centered k x y) y
    unfold common
    linarith only [sa, sb, hq y]
  · intro hc
    refine ⟨fun i y => -(e * J.low i y), fun k y => -(e^2 * J.bottom k y), ?_, ?_, ?_⟩
    · intro y
      simpa only [common, sum_neg_distrib, ← mul_sum, sub_neg_eq_add] using hc y
    · intro i a y
      rw [neg_add_eq_sub]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (J.low_le i y a) he)
    · intro k x y
      rw [neg_add_eq_sub]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (J.bottom_le k x y) (sq_nonneg e))

def size (y : Y) := |∑ i, J.low i y| + |∑ k, J.bottom k y| + 1

theorem size_pos (y : Y) : 0 < J.size y :=
  add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg _) (abs_nonneg _)) one_pos

theorem room_of_budget {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1)
    (hq : ∀ y, e * J.size y ≤ J.q y) : J.Room e := by
  intro y
  let a := ∑ i, J.low i y
  let b := ∑ k, J.bottom k y
  have ha := mul_le_mul_of_nonneg_left (neg_le_abs a) he
  have hb := mul_le_mul_of_nonneg_left (neg_le_abs b) (sq_nonneg e)
  have h2 : e^2 ≤ e := by simpa [pow_two] using mul_le_mul_of_nonneg_left he1 he
  have hb' := mul_le_mul_of_nonneg_right h2 (abs_nonneg b)
  have hq' : e * (|a| + |b| + 1) ≤ J.q y := hq y
  change 0 ≤ J.q y + e * a + e^2 * b
  linarith only [ha, hb, hb', hq', he]

/-- A common positive radius for a fixed table of coefficients. -/
theorem small_room (h : J.Balanced) (hp : ∀ y, 0 < J.q y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 ≤ e → e ≤ δ → J.Room e := by
  have ne : Nonempty Y := by
    by_contra hn
    have hn' : (univ : Finset Y) = ∅ :=
      eq_empty_iff_forall_not_mem.mpr (fun y _ => hn ⟨y⟩)
    have hq := h.baseOne
    rw [hn', sum_empty] at hq
    exact zero_ne_one hq
  let r := fun y => J.q y / J.size y
  let m := pick r
  refine ⟨min 1 (r m), lt_min one_pos (div_pos (hp m) (J.size_pos m)), ?_⟩
  intro e he hd
  refine J.room_of_budget he (le_min_iff.mp hd).1 ?_
  intro y
  exact (le_div_iff (J.size_pos y)).mp ((le_min_iff.mp hd).2.trans (pick_le r y))

/-! ## Group prices, with errors only on touching terms -/

def rate (i : I) : ℝ :=
  ∑ y, (J.a i (Classical.choice inferInstance) y - J.low i y)

theorem single_rate (h : J.Balanced) (x : Input V) (i : I) :
    ∑ y, J.single x i y = J.rate i := by
  simp only [single, rate, sum_sub_distrib]
  rw [J.fixed_linear_mass h i (x i) (Classical.choice inferInstance) x]

theorem group_lead (h : J.Balanced) (x : Input V) (A : Finset I) :
    J.lead x (fun _ => gate A) = ∑ i ∈ A, J.rate i := by
  rw [lead, sum_comm]
  simp only [← mul_sum, J.single_rate h]
  simp only [gate_single, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  simp

theorem group_plus (h : J.Balanced) (x : Input V) (A : Finset I) :
    J.plus x (fun _ => gate A) = ∑ k, gate A (J.scope k) * (-(∑ y, J.bottom k y)) := by
  rw [plus, sum_comm]
  simp only [← mul_sum, repair, sum_sub_distrib, J.centered_zero h, zero_sub]

theorem group_minus (h : J.Balanced) (x : Input V) (A : Finset I) :
    J.minus x (fun _ => gate A) = ∑ k, gate A (J.scope k) * (∑ y, J.top k y) := by
  rw [minus, sum_comm]
  simp only [← mul_sum, deficit, sum_sub_distrib, J.centered_zero h, sub_zero]

/-- A single majorant works on both sides, without a factor of two.
The majorant concerns the components after mass rebalancing. -/
def touchBudget (A : Finset I) (B : K → Y → ℝ) :=
  ∑ k, gate A (J.scope k) * ∑ y, B k y

theorem group_bounds (h : J.Balanced) {e : ℝ} {W : Trace V Y T}
    (hw : Exact (J.law e) W) (x : Input V) (A : Finset I)
    (B : K → Y → ℝ) (hb : ∀ k z y, |J.centered k z y| ≤ B k y) :
    e * (∑ i ∈ A, J.rate i) - e^2 * J.touchBudget A B ≤ bill W x (fun _ => gate A) ∧
    bill (J.plan e) x (fun _ => gate A) ≤
      e * (∑ i ∈ A, J.rate i) + e^2 * J.touchBudget A B := by
  have hg : Price (fun _ : Y => gate A) := gate_price A
  have gn (D : Finset I) : 0 ≤ gate A D := by unfold gate; split <;> simp
  rw [← J.group_lead h x A, J.plan_bill e x hg]
  constructor
  · apply le_trans _ (J.lower h hw x hg)
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg e)
    rw [J.group_minus h]
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (gn _)
    exact (le_abs_self _).trans (hb k (pick fun z => -J.centered k z y) y)
  · apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg e)
    rw [J.group_plus h]
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (gn _)
    rw [← sum_neg_distrib]
    refine sum_le_sum fun y _ => ?_
    exact (neg_le_abs _).trans (hb k (pick fun z => J.centered k z y) y)

/-- An affine table that is nonnegative on the whole product needs no
extra room hypothesis. Its common part is itself an attained leaf value. -/
theorem affine_optimal [IsEmpty K] (h : J.Balanced) {e : ℝ} (he : 0 ≤ e)
    (hp : ∀ x y, 0 ≤ J.law e x y) :
    Exact (J.law e) (J.plan e) ∧ Nonempty (Lottery (J.plan e)) ∧
    ∀ x f, Price f → bill (J.plan e) x f = e * J.lead x f ∧
      ∀ {L : Type} [Fintype L] (W : Trace V Y L), Exact (J.law e) W →
        bill (J.plan e) x f ≤ bill W x f := by
  have hc : J.Room e := by
    intro y
    simpa only [common, law, low, sum_of_isEmpty] using hp (fun i => J.worst i y) y
  obtain ⟨ok, draw, bound⟩ := J.simultaneous h he hc
  refine ⟨ok, draw, ?_⟩
  intro x f hf
  obtain ⟨eq, opt⟩ := bound x f hf
  constructor
  · simpa [plus] using eq
  · intro L inst W hw
    simpa [width] using (opt W hw).2

/-! ## Scalar scores and endpoints

For a score representation, centering of each scalar coefficient follows
from the aggregate linear condition and two independent endpoint choices.
-/

structure Scalar (θ : (i : I) → V i → ℝ) (s : I → Y → ℝ) : Prop where
  form : ∀ i v y, J.a i v y = θ i v * s i y
  bound : ∀ i v, |θ i v| ≤ 1
  left : ∀ i, ∃ v, θ i v = -1
  right : ∀ i, ∃ v, θ i v = 1

variable {θ : (i : I) → V i → ℝ} {s : I → Y → ℝ}

theorem scalar_low (hs : J.Scalar θ s) (i : I) (y : Y) :
    J.low i y = -|s i y| := by
  apply le_antisymm
  · rcases le_total 0 (s i y) with hp | hn
    · obtain ⟨v, hv⟩ := hs.left i
      simpa only [hs.form i v y, hv, neg_one_mul, abs_of_nonneg hp] using J.low_le i y v
    · obtain ⟨v, hv⟩ := hs.right i
      simpa only [hs.form i v y, hv, one_mul, abs_of_nonpos hn, neg_neg] using J.low_le i y v
  · have h := mul_le_mul_of_nonneg_right (hs.bound i (J.worst i y)) (abs_nonneg (s i y))
    rw [← abs_mul, one_mul] at h
    rw [low, hs.form]
    exact (abs_le.mp h).1

theorem scalar_single (hs : J.Scalar θ s) (x : Input V) (i : I) (y : Y) :
    J.single x i y = |s i y| + θ i (x i) * s i y := by
  rw [single, hs.form, J.scalar_low hs, sub_neg_eq_add, add_comm]

theorem scalar_zero (h : J.Balanced) (hs : J.Scalar θ s) (i : I) :
    ∑ y, s i y = 0 := by
  obtain ⟨u, hu⟩ := hs.left i
  obtain ⟨v, hv⟩ := hs.right i
  have hz := J.fixed_linear_mass h i u v (Classical.choice inferInstance)
  simp only [hs.form, hu, hv, neg_one_mul, one_mul, sum_neg_distrib] at hz
  linarith only [hz]

theorem scalar_rate (h : J.Balanced) (hs : J.Scalar θ s) (i : I) :
    J.rate i = ∑ y, |s i y| := by
  rw [← J.single_rate h (Classical.choice inferInstance)]
  simp only [J.scalar_single hs, sum_add_distrib, ← mul_sum, J.scalar_zero h hs, mul_zero,
    add_zero]

theorem score_rate (h : J.Balanced) (μ : I → ℝ) (hn : ∀ i, 0 ≤ μ i)
    (g : I → Y → ℝ) (hs : J.Scalar θ (fun i y => μ i * J.q y * g i y)) (i : I) :
    J.rate i = μ i * ∑ y, J.q y * |g i y| := by
  rw [J.scalar_rate h hs, mul_sum]
  exact sum_congr rfl fun y _ => by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hn i) (h.baseNN y)), mul_assoc]

end Jet

/-! ## Path coefficients for affine rows

The first letter of a word is the address at the latest selected time.
A predictable test may use all directions up to, but excluding, time n.
No independence between times or between addresses is assumed.
-/

namespace Path

structure Rows (I Y : Type) where
  q : Y → ℝ
  μ : I → ℝ
  u : ℕ → I → Y → ℝ

variable (R : Rows I Y)

def Past (n : ℕ) (f : Y → ℝ) : Prop :=
  ∀ y z, (∀ t < n, ∀ i, R.u t i y = R.u t i z) → f y = f z

structure Valid : Prop where
  qNN : ∀ y, 0 ≤ R.q y
  qOne : ∑ y, R.q y = 1
  μNN : ∀ i, 0 ≤ R.μ i
  μOne : ∑ i, R.μ i = 1
  bounded : ∀ t i y, |R.u t i y| ≤ 1
  mean : ∀ n i f, Past R n f → ∑ y, R.q y * f y * R.u n i y = 0

/-- Recursion over time, splitting according to the use of the last row. -/
def coeff : (n k : ℕ) → (Fin k → I) → Y → ℝ
  | _, 0, _, _ => 1
  | 0, _+1, _, _ => 0
  | n+1, k+1, w, y =>
      coeff n (k+1) w y + R.u n (w 0) y * coeff n k (fun i => w i.succ) y

@[simp] theorem coeff_nil (n : ℕ) (w : Fin 0 → I) (y : Y) : coeff R n 0 w y = 1 := by
  cases n <;> rfl

theorem past_coeff (n k : ℕ) (w : Fin k → I) : Past R n (coeff R n k w) := by
  induction n generalizing k with
  | zero =>
    cases k <;> intro y z _ <;> rfl
  | succ n ih =>
    cases k with
    | zero => intro y z _; rfl
    | succ k =>
      intro y z eq
      have prior := fun t (lt : t < n) => eq t (Nat.lt_succ_of_lt lt)
      rw [coeff, coeff, ih _ w y z prior, eq n (Nat.lt_succ_self n),
        ih k (fun i => w i.succ) y z prior]

theorem mean_coeff (h : Valid R) (n k : ℕ) (w : Fin (k+1) → I) :
    ∑ y, R.q y * coeff R n (k+1) w y = 0 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    have hz := h.mean n (w 0) _ (past_coeff R n k (fun i => w i.succ))
    simp only [coeff, mul_add, sum_add_distrib, ih, zero_add]
    convert hz using 1
    exact sum_congr rfl fun y _ => by ring

theorem square_coeff (h : Valid R) (n k : ℕ) (w : Fin k → I) :
    ∑ y, R.q y * (coeff R n k w y)^2 ≤ (n.choose k : ℝ) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [coeff, h.qOne]
  | succ n ih =>
    cases k with
    | zero => simp [h.qOne]
    | succ k =>
      let a := coeff R n (k+1) w
      let b := coeff R n k (fun i => w i.succ)
      let u := R.u n (w 0)
      have hz : ∑ y, R.q y * (a y * b y) * u y = 0 := by
        apply h.mean n (w 0) (fun y => a y * b y)
        exact fun y z eq => congrArg₂ (· * ·)
          (past_coeff R n (k+1) w y z eq)
          (past_coeff R n k (fun i => w i.succ) y z eq)
      have hs (y : Y) :
          R.q y * (a y + u y * b y)^2 ≤ R.q y * (a y)^2 + R.q y * (b y)^2 +
            2 * (R.q y * (a y * b y) * u y) := by
        have hu : (u y)^2 ≤ 1 := by
          have hb : |u y| ≤ 1 := h.bounded _ _ _
          nlinarith only [abs_le.mp hb |>.1, abs_le.mp hb |>.2]
        have hd := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hu (sq_nonneg (b y))) (h.qNN y)
        linarith only [hd]
      apply (sum_le_sum fun y (_ : y ∈ univ) => hs y).trans
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero,
        Nat.choose_succ_succ, Nat.cast_add, add_comm (↑(n.choose k) : ℝ)]
      exact add_le_add (ih _ w) (ih k (fun i => w i.succ))

/-- A pointwise bound for reserving public mass. The smaller square-root
bound below is used to charge mixed branches after summing over leaves. -/
theorem point_coeff (h : Valid R) (n k : ℕ) (w : Fin k → I) (y : Y) :
    |coeff R n k w y| ≤ (n.choose k : ℝ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [coeff]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff, Nat.choose_succ_succ, Nat.cast_add, add_comm (↑(n.choose k) : ℝ)]
      apply (abs_add _ _).trans
      refine add_le_add (ih _ w) ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h.bounded _ _ _)).trans
        (ih k (fun i => w i.succ))

theorem abs_coeff (h : Valid R) (n k : ℕ) (w : Fin k → I) :
    ∑ y, R.q y * |coeff R n k w y| ≤ Real.sqrt (n.choose k) := by
  let a := coeff R n k w
  let m := ∑ y, R.q y * |a y|
  have hv : 0 ≤ ∑ y, R.q y * (a y)^2 - 2*m * (∑ y, R.q y * |a y|) +
      m^2 * ∑ y, R.q y := by
    rw [mul_sum _ R.q (m^2), mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_nonneg fun y _ => ?_
    have hy := mul_nonneg (h.qNN y) (sq_nonneg (|a y| - m))
    rw [sub_sq, sq_abs] at hy
    linarith only [hy]
  rw [h.qOne] at hv
  have hm : m^2 ≤ ∑ y, R.q y * (a y)^2 := by
    change 0 ≤ (∑ y, R.q y * (a y)^2) - 2*m * m + m^2 * 1 at hv
    linarith only [hv]
  exact Real.le_sqrt_of_sq_le (hm.trans (square_coeff R h n k w))

def prodAt {k : ℕ} (a : I → ℝ) (w : Fin k → I) := ∏ j, a (w j)

theorem word_sum (a : I → ℝ) (k : ℕ) :
    ∑ w : Fin k → I, prodAt a w = (∑ i, a i)^k := by
  simpa only [prodAt, prod_const, card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (fun (_ : Fin k) (i : I) => a i)).symm

theorem word_hit (h : Valid R) (A : Finset I) (k : ℕ) :
    ∑ w : Fin k → I, gate A (univ.image w) * prodAt R.μ w =
      1 - (1 - ∑ i ∈ A, R.μ i)^k := by
  let a := fun i => if i ∈ A then (0 : ℝ) else R.μ i
  have ha : ∑ i, a i = 1 - ∑ i ∈ A, R.μ i := by
    rw [eq_sub_iff_add_eq, ← h.μOne, ← sum_add_sum_compl A R.μ, add_comm]
    congr 1
    rw [← show univ.filter (fun i => i ∉ A) = Aᶜ by ext; simp, sum_filter]
    simp [a]
  have one (w : Fin k → I) :
      gate A (univ.image w) * prodAt R.μ w = prodAt R.μ w - prodAt a w := by
    by_cases hd : Disjoint (univ.image w) A
    · have eq : prodAt a w = prodAt R.μ w := by
        exact prod_congr rfl fun j _ => if_neg
          (disjoint_left.mp hd (mem_image_of_mem w (mem_univ j)))
      simp [gate, hd, eq]
    · obtain ⟨i, hi, hiA⟩ := not_disjoint_iff.mp hd
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      have eq : prodAt a w = 0 := prod_eq_zero hj (if_pos hiA)
      simp [gate, hd, eq]
  simp only [one, sum_sub_distrib, word_sum, h.μOne, ha, one_pow]

/-- Split a nonempty word into its last-time address and its earlier word. -/
def prepend (i : I) {k : ℕ} (w : Fin k → I) : Fin (k+1) → I :=
  Fin.cons (α := fun _ => I) i w

theorem sum_words (k : ℕ) (f : (Fin (k+1) → I) → ℝ) :
    ∑ w, f w = ∑ i, ∑ w : Fin k → I, f (prepend i w) := by
  let E : (I × (Fin k → I)) ≃ (Fin (k+1) → I) :=
    { toFun := fun z => prepend z.1 z.2
      invFun := fun w => (w 0, fun j => w j.succ)
      left_inv := by intro z; simp [prepend]
      right_inv := fun w => Fin.cons_self_tail (α := fun _ => I) w }
  rw [← E.sum_comp f, Fintype.sum_prod_type]
  rfl

def layer (n k : ℕ) (a : I → ℝ) (y : Y) :=
  ∑ w : Fin k → I, prodAt a w * coeff R n k w y

def row (t : ℕ) (a : I → ℝ) (y : Y) := ∑ i, a i * R.u t i y

@[simp] theorem layer_nil (n : ℕ) (a : I → ℝ) (y : Y) : layer R n 0 a y = 1 := by
  simpa only [layer, coeff_nil, mul_one, pow_zero] using word_sum a 0

theorem layer_step (n k : ℕ) (a : I → ℝ) (y : Y) :
    layer R (n+1) (k+1) a y =
      layer R n (k+1) a y + row R n a y * layer R n k a y := by
  unfold layer
  simp only [coeff, mul_add, sum_add_distrib]
  congr 1
  rw [sum_words, row, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [prodAt, Fin.prod_univ_succ]
  simp only [prepend, Fin.cons_zero, Fin.cons_succ, prodAt]
  ring

theorem layer_high (h : Valid R) (n k : ℕ) (hlt : n < k) (a : I → ℝ) (y : Y) :
    layer R n k a y = 0 := by
  exact sum_eq_zero fun w _ => by
    have hz := point_coeff R h n k w y
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, abs_nonpos_iff] at hz
    rw [hz, mul_zero]

theorem expansion (h : Valid R) (n : ℕ) (e : ℝ) (a : I → ℝ) (y : Y) :
    ∏ t ∈ range n, (1 + e * row R t a y) =
      ∑ k ∈ range (n+1), e^k * layer R n k a y := by
  induction n with
  | zero => simp
  | succ n ih =>
    let f := fun k => e^k * layer R n k a y
    have base : (∑ k ∈ range (n+1), e^(k+1) * layer R n (k+1) a y) + 1 =
        ∑ k ∈ range (n+1), f k := by
      have hb := sum_range_succ' f (n+1)
      rw [sum_range_succ f (n+1)] at hb
      simpa [f, layer_high R h n (n+1) (Nat.lt_succ_self n)] using hb.symm
    have tailEq : (∑ k ∈ range (n+1), e^(k+1) * (row R n a y * layer R n k a y)) =
        e * row R n a y * ∑ k ∈ range (n+1), f k := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_succ]
      dsimp only [f]
      ring
    rw [prod_range_succ, ih, sum_range_succ' (fun k => e^k * layer R (n+1) k a y)]
    simp only [pow_zero, layer_nil, one_mul, layer_step, mul_add, sum_add_distrib, tailEq]
    rw [add_right_comm, base]
    dsimp only [f]
    ring

def score (n : ℕ) (i : I) (y : Y) := ∑ t ∈ range n, R.u t i y

theorem layer_one (n : ℕ) (a : I → ℝ) (y : Y) :
    layer R n 1 a y = ∑ i, a i * score R n i y := by
  induction n with
  | zero => simp [layer, coeff, score]
  | succ n ih =>
    rw [layer_step R n 0, layer_nil, mul_one, ih]
    simp only [score, sum_range_succ, mul_add, sum_add_distrib, row]

theorem score_zero (h : Valid R) (n : ℕ) (i : I) :
    ∑ y, R.q y * score R n i y = 0 := by
  simp only [score, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  simpa using h.mean t i (fun _ => 1) (fun _ _ _ => rfl)

theorem score_abs (h : Valid R) (n : ℕ) (i : I) (y : Y) : |score R n i y| ≤ n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := range n) (fun t _ => h.bounded t i y)

/-- A horizon of n+1 has mixed lengths 2 through n+1. -/
abbrev Packet (I : Type) (n : ℕ) := (j : Fin n) × (Fin (j.val+2) → I)

theorem packets (n : ℕ) (F : (j : ℕ) → (Fin (j+2) → I) → ℝ) :
    ∑ p : Packet I n, F p.1.val p.2 =
      ∑ j ∈ range n, ∑ w : Fin (j+2) → I, F j w := by
  rw [← univ_sigma_univ, sum_sigma]
  exact Fin.sum_univ_eq_sum_range (fun j => ∑ w, F j w) n

variable (θ : (i : I) → V i → ℝ)

def values (x : Input V) (i : I) := R.μ i * θ i (x i)

def target (n : ℕ) (d : ℝ) (x : Input V) (y : Y) :=
  R.q y * ∏ t ∈ range n, (1 + d * row R t (values R θ x) y)

def mixed (n : ℕ) (d : ℝ) (j : ℕ) (w : Fin (j+2) → I) (x : Input V) (y : Y) :=
  d^j * prodAt (values R θ x) w * (R.q y * coeff R (n+1) (j+2) w y)

def table (n : ℕ) (d : ℝ) : Jet V Y (Packet I n) where
  q := R.q
  a i v y := θ i v * (R.μ i * R.q y * score R (n+1) i y)
  scope p := univ.image p.2
  b p := mixed R θ n d p.1.val p.2

theorem table_law (h : Valid R) (n : ℕ) (d : ℝ) :
    (table R θ n d).law d = target R θ (n+1) d := by
  funext x y
  let a := values R θ x
  have lin : (∑ i, (table R θ n d).a i (x i) y) = R.q y * layer R (n+1) 1 a y := by
    rw [layer_one, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [table, a, values]
    ring
  have high : d^2 * (∑ p, (table R θ n d).b p x y) =
      R.q y * ∑ j ∈ range n, d^(j+2) * layer R (n+1) (j+2) a y := by
    rw [show (∑ p, (table R θ n d).b p x y) = _ from
      packets (I := I) n (fun j w => mixed R θ n d j w x y), mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [layer, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [mixed, pow_add]
    dsimp only [a]
    ring
  let f := fun k => d^k * layer R (n+1) k a y
  rw [Jet.law, lin, high, target, expansion R h]
  have eq : ∑ k ∈ range (n+1+1), f k =
      (∑ j ∈ range n, f (j+2)) + f 1 + f 0 := by
    rw [sum_range_succ' f (n+1), sum_range_succ' (fun j => f (j+1)) n]
  change R.q y + d * (R.q y * layer R (n+1) 1 a y) + _ = R.q y * ∑ k ∈ range (n+1+1), f k
  rw [eq]
  simp only [f, pow_zero, pow_one, layer_nil]
  ring

theorem mixed_zero (h : Valid R) (n : ℕ) (d : ℝ) (p : Packet I n) (x : Input V) :
    ∑ y, (table R θ n d).b p x y = 0 := by
  simp only [table, mixed, ← mul_sum, mean_coeff R h, mul_zero]

theorem table_balanced (h : Valid R) (n : ℕ) (d : ℝ) :
    (table R θ n d).Balanced := by
  refine ⟨h.qNN, h.qOne, ?_, ?_, ?_⟩
  · intro x
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    simp only [table, mul_assoc, ← mul_sum, score_zero R h, mul_zero]
  · intro x
    rw [sum_comm]
    exact sum_eq_zero fun p _ => mixed_zero R θ h n d p x
  · intro p x z ha y
    have eq : prodAt (values R θ x) p.2 = prodAt (values R θ z) p.2 := by
      refine prod_congr rfl fun j hj => ?_
      rw [values, values, ha (p.2 j) (mem_image_of_mem p.2 hj)]
    simp only [table, mixed, eq]

structure Box : Prop where
  bound : ∀ i v, |θ i v| ≤ 1
  left : ∀ i, ∃ v, θ i v = -1
  right : ∀ i, ∃ v, θ i v = 1

theorem scalar_table (b : Box θ) (n : ℕ) (d : ℝ) :
    (table R θ n d).Scalar θ (fun i y => R.μ i * R.q y * score R (n+1) i y) :=
  ⟨fun _ _ _ => rfl, b.bound, b.left, b.right⟩

theorem weight_nn (h : Valid R) {k : ℕ} (w : Fin k → I) :
    0 ≤ prodAt R.μ w := prod_nonneg fun _ _ => h.μNN _

theorem weight_le (h : Valid R) (b : Box θ) {k : ℕ} (w : Fin k → I) (x : Input V) :
    |prodAt (values R θ x) w| ≤ prodAt R.μ w := by
  rw [prodAt, abs_prod]
  refine prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
  rw [values, abs_mul, abs_of_nonneg (h.μNN _)]
  exact mul_le_of_le_one_right (h.μNN _) (b.bound _ _)

/-- Budget of one packet, before its outer d squared. -/
def cap (n : ℕ) (d : ℝ) (j : ℕ) (w : Fin (j+2) → I) (y : Y) :=
  d^j * prodAt R.μ w * (R.q y * |coeff R (n+1) (j+2) w y|)

def envelope (n : ℕ) (d : ℝ) (p : Packet I n) := cap R n d p.1.val p.2

theorem envelope_ok (h : Valid R) (b : Box θ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (p : Packet I n) (x : Input V) (y : Y) :
    |(table R θ n d).centered p x y| ≤ envelope R n d p y := by
  rw [Jet.centered, mixed_zero R θ h, mul_zero, sub_zero]
  simp only [table, mixed, abs_mul, abs_of_nonneg (h.qNN y), abs_of_nonneg (pow_nonneg hd _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weight_le R θ h b p.2 x) (pow_nonneg hd _))
    (mul_nonneg (h.qNN _) (abs_nonneg _))

def error (n : ℕ) (d : ℝ) (A : Finset I) :=
  ∑ j ∈ range n, (1 - (1 - ∑ i ∈ A, R.μ i)^(j+2)) * d^(j+2) *
    Real.sqrt ((n+1).choose (j+2))

theorem packet_charge (h : Valid R) (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (j : ℕ) (A : Finset I) :
    d^2 * (∑ w : Fin (j+2) → I, gate A (univ.image w) * ∑ y, cap R n d j w y) ≤
      (1 - (1 - ∑ i ∈ A, R.μ i)^(j+2)) * d^(j+2) *
        Real.sqrt ((n+1).choose (j+2)) := by
  rw [← word_hit R h A, mul_sum, sum_mul, sum_mul]
  refine sum_le_sum fun w _ => ?_
  have gn : 0 ≤ gate A (univ.image w) := by unfold gate; split <;> simp
  simp only [cap, ← mul_sum]
  have hw := mul_le_mul_of_nonneg_left (abs_coeff R h (n+1) (j+2) w)
    (mul_nonneg (pow_nonneg hd j) (weight_nn R h w))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw gn) (sq_nonneg d)).trans
  rw [pow_add]
  exact le_of_eq (by ring)

theorem budget (h : Valid R) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (A : Finset I) :
    d^2 * (table R θ n d).touchBudget A (envelope R n d) ≤ error R n d A := by
  have eq : (table R θ n d).touchBudget A (envelope R n d) =
      ∑ j ∈ range n, ∑ w : Fin (j+2) → I, gate A (univ.image w) * ∑ y, cap R n d j w y :=
    packets n (fun j w => gate A (univ.image w) * ∑ y, cap R n d j w y)
  rw [eq, mul_sum]
  exact sum_le_sum fun j _ => packet_charge R h n hd j A

theorem point_layer (h : Valid R) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (j : ℕ) (y : Y) :
    d^2 * (∑ w : Fin (j+2) → I, cap R n d j w y) ≤
      R.q y * (d^(j+2) * ((n+1).choose (j+2) : ℝ)) := by
  have hw (w : Fin (j+2) → I) : cap R n d j w y ≤
      d^j * prodAt R.μ w * (R.q y * ((n+1).choose (j+2) : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (point_coeff R h (n+1) (j+2) w y) (h.qNN y))
      (mul_nonneg (pow_nonneg hd j) (weight_nn R h w))
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => hw w) (sq_nonneg d)).trans
  rw [← sum_mul, ← mul_sum, word_sum, h.μOne, one_pow, pow_add]
  exact le_of_eq (by ring)

theorem binomial_tail (n : ℕ) (d : ℝ) :
    (d+1)^(n+1) = (∑ j ∈ range n, d^(j+2) * ((n+1).choose (j+2) : ℝ)) +
      d * ((n+1 : ℕ) : ℝ) + 1 := by
  rw [add_pow, sum_range_succ', sum_range_succ']
  simp

variable [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- This sufficient test controls *pointwise* mass, not only expected cost. -/
theorem path_room (h : Valid R) (b : Box θ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (slack : (d+1)^(n+1) ≤ 2) : (table R θ n d).Room d := by
  intro y
  let J := table R θ n d
  have lin : -(∑ i, J.low i y) ≤ R.q y * ((n+1 : ℕ) : ℝ) := by
    rw [← sum_neg_distrib]
    have hi (i : I) : -J.low i y ≤ R.μ i * (R.q y * ((n+1 : ℕ) : ℝ)) := by
      rw [Jet.scalar_low J (scalar_table R θ b n d), neg_neg, abs_mul,
        abs_of_nonneg (mul_nonneg (h.μNN i) (h.qNN y)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (score_abs R h (n+1) i y)
        (mul_nonneg (h.μNN i) (h.qNN y))
    apply (sum_le_sum fun i _ => hi i).trans
    rw [← sum_mul, h.μOne, one_mul]
  have mix : d^2 * (-(∑ p, J.bottom p y)) ≤
      R.q y * ∑ j ∈ range n, d^(j+2) * ((n+1).choose (j+2) : ℝ) := by
    have hb (p : Packet I n) : -J.bottom p y ≤ envelope R n d p y :=
      (neg_le_abs _).trans (envelope_ok R θ h b n hd p
        (Jet.pick fun x => J.centered p x y) y)
    rw [← sum_neg_distrib]
    apply (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => hb p) (sq_nonneg d)).trans
    rw [show (∑ p, envelope R n d p y) = _ from
      packets n (fun j w => cap R n d j w y), mul_sum, mul_sum]
    exact sum_le_sum fun j _ => point_layer R h n hd j y
  rw [binomial_tail] at slack
  change 0 ≤ R.q y + d * (∑ i, J.low i y) + d^2 * ∑ p, J.bottom p y
  linarith only [mix, mul_le_mul_of_nonneg_left lin hd,
    mul_le_mul_of_nonneg_left slack (h.qNN y)]

def leading (n : ℕ) (d : ℝ) (A : Finset I) :=
  d * ∑ i ∈ A, R.μ i * ∑ y, R.q y * |score R (n+1) i y|

theorem path_bounds (h : Valid R) (b : Box θ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    {W : Trace V Y T} (hw : Exact (target R θ (n+1) d) W) (x : Input V) (A : Finset I) :
    leading R n d A - error R n d A ≤ bill W x (fun _ => gate A) ∧
    bill ((table R θ n d).plan d) x (fun _ => gate A) ≤
      leading R n d A + error R n d A := by
  let J := table R θ n d
  have hj := table_balanced R θ h n d
  have hw' : Exact (J.law d) W := by rw [table_law R θ h]; exact hw
  have price := J.group_bounds hj hw' x A (envelope R n d) (envelope_ok R θ h b n hd)
  have eq : leading R n d A = d * ∑ i ∈ A, J.rate i := by
    unfold leading
    congr 1
    exact sum_congr rfl fun i _ =>
      (J.score_rate hj R.μ h.μNN (score R (n+1)) (scalar_table R θ b n d) i).symm
  rw [eq]
  have le := budget R θ h n hd A
  exact ⟨(sub_le_sub_left le _).trans price.1, price.2.trans (add_le_add_left le _)⟩

/-- A matching lower bound for arbitrary amplitudes admitting an exact trace.
Here the candidate plan need not be feasible. -/
theorem path_lower (h : Valid R) (b : Box θ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    {W : Trace V Y T} (hw : Exact (target R θ (n+1) d) W) (x : Input V) (A : Finset I) :
    leading R n d A - error R n d A ≤ bill W x (fun _ => gate A) :=
  (path_bounds R θ h b n hd hw x A).1

theorem score_as_coeff (n : ℕ) (i : I) (y : Y) :
    score R n i y = coeff R n 1 (fun _ => i) y := by
  induction n with
  | zero => simp [score, coeff]
  | succ n ih =>
    rw [score, sum_range_succ, ← score, ih, coeff, coeff_nil, mul_one]

theorem leading_le (h : Valid R) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (A : Finset I) :
    leading R n d A ≤ (∑ i ∈ A, R.μ i) * (d * Real.sqrt (n+1)) := by
  rw [leading, mul_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hi : ∑ y, R.q y * |score R (n+1) i y| ≤ Real.sqrt (n+1) := by
    simp only [score_as_coeff]
    simpa using abs_coeff R h (n+1) 1 (fun _ => i)
  rw [mul_left_comm d]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hd) (h.μNN i)

/-- The polynomial majorant for the count, including the multiplicity
factor from a union bound on each ordered word. -/
def countError (n : ℕ) (d : ℝ) :=
  ∑ j ∈ range n, ((j+2 : ℕ) : ℝ) * d^(j+2) * Real.sqrt ((n+1).choose (j+2))

theorem error_le (h : Valid R) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (A : Finset I) :
    error R n d A ≤ (∑ i ∈ A, R.μ i) * countError n d := by
  let m := ∑ i ∈ A, R.μ i
  have hm : m ≤ 1 := (sum_le_univ_sum_of_nonneg h.μNN).trans_eq h.μOne
  rw [error, countError, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hb : 1 - (1 - m)^(j+2) ≤ m * ((j+2 : ℕ) : ℝ) := by
    have bw := one_add_mul_le_pow (show (-2 : ℝ) ≤ -m by linarith only [hm]) (j+2)
    rw [← sub_eq_add_neg] at bw
    linarith only [bw]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (pow_nonneg hd (j+2))) (Real.sqrt_nonneg _)).trans
  exact le_of_eq (by simp only [m, mul_assoc])

def count (A D : Finset I) := ∑ i ∈ A, gate {i} D

theorem count_card (A D : Finset I) : count A D = ((A ∩ D).card : ℝ) := by
  have eq (i : I) : gate {i} D = if i ∈ D then 1 else 0 := by
    by_cases hi : i ∈ D <;> simp [gate, hi]
  simp only [count, eq, sum_boole]
  rw [show A.filter (fun i => i ∈ D) = A ∩ D by ext; simp]

theorem bill_count (W : Trace V Y T) (x : Input V) (A : Finset I) :
    bill W x (fun _ => count A) = ∑ i ∈ A, bill W x (fun _ => gate {i}) := by
  simp only [bill, count, sum_mul]
  rw [sum_comm (s := A)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem hit_le_count {P : Input V → Y → ℝ} {W : Trace V Y T} (hw : Exact P W)
    (x : Input V) (A : Finset I) :
    bill W x (fun _ => gate A) ≤ bill W x (fun _ => count A) := by
  refine sum_le_sum fun y _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right ?_ (hw.positive x j y)
  change gate A (W.read j) ≤ count A (W.read j)
  rw [count_card, gate]
  split
  · exact Nat.cast_nonneg _
  next hd =>
    obtain ⟨i, hi, ha⟩ := not_disjoint_iff.mp hd
    have hs : 1 ≤ (A ∩ W.read j).card := card_pos.mpr ⟨i, mem_inter.mpr ⟨ha, hi⟩⟩
    exact_mod_cast hs

theorem count_upper (h : Valid R) (b : Box θ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (ok : Exact (target R θ (n+1) d) ((table R θ n d).plan d)) (x : Input V)
    (A : Finset I) :
    bill ((table R θ n d).plan d) x (fun _ => count A) ≤
      leading R n d A + (∑ i ∈ A, R.μ i) * countError n d := by
  rw [bill_count, leading, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi := (path_bounds R θ h b n hd ok x {i}).2.trans
    (add_le_add_left (error_le R h n hd {i}) _)
  simpa only [leading, sum_singleton] using hi

/-- One public lottery for the actual product law, all inputs and groups.
It reads each selected coordinate exactly once. There is no oracle cost claim. -/
theorem path_simultaneous (h : Valid R) (b : Box θ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (slack : (d+1)^(n+1) ≤ 2) :
    let W := (table R θ n d).plan d
    Exact (target R θ (n+1) d) W ∧ Nonempty (Lottery W) ∧
    ∀ x A, leading R n d A - error R n d A ≤ bill W x (fun _ => gate A) ∧
      bill W x (fun _ => gate A) ≤ leading R n d A + error R n d A ∧
      bill W x (fun _ => gate A) ≤ bill W x (fun _ => count A) ∧
      bill W x (fun _ => count A) ≤
        leading R n d A + (∑ i ∈ A, R.μ i) * countError n d := by
  obtain ⟨ok, draw⟩ := ((table R θ n d).feasible_iff (table_balanced R θ h n d) hd).mpr
    (path_room R θ h b n hd slack)
  rw [table_law R θ h] at ok
  refine ⟨ok, draw, ?_⟩
  intro x A
  have both := path_bounds R θ h b n hd ok x A
  exact ⟨both.1, both.2, hit_le_count ok x A, count_upper R θ h b n hd ok x A⟩

/-! ## Explicit scale bounds

The cost estimate uses the larger square-root window. Feasibility of
the separate branches uses a pointwise condition on the product.
-/

private theorem fact_bound (j : ℕ) : 4^j ≤ (j+2).factorial := by
  induction j with
  | zero => decide
  | succ j ih =>
    cases j with
    | zero => decide
    | succ j =>
      rw [pow_succ, Nat.factorial_succ, mul_comm]
      exact Nat.mul_le_mul (by omega) ih

private theorem geometric (n : ℕ) :
    ∑ j ∈ range n, ((j+2 : ℕ) : ℝ) * (1/2 : ℝ)^j ≤ 6 := by
  have full : ∑ j ∈ range n, ((j+2 : ℕ) : ℝ) * (1/2 : ℝ)^j =
      6 - (2*n+6) * (1/2 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      push_cast
      ring
  rw [full]
  exact sub_le_self _ (by positivity)

private theorem term_bound (N j : ℕ) (d : ℝ) (hr : (N : ℝ) * d^2 ≤ 1) :
    d^(j+2) * Real.sqrt (N.choose (j+2)) ≤ (1/2 : ℝ)^j * (N * d^2) := by
  have natBound : 4^j * N.choose (j+2) ≤ N^(j+2) := by
    apply (Nat.mul_le_mul_right _ (fact_bound j)).trans
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact N.descFactorial_le_pow _
  have scale : (4 : ℝ)^j * (N.choose (j+2) : ℝ) ≤ (N : ℝ)^(j+2) := by
    exact_mod_cast natBound
  have ht : 0 ≤ (N : ℝ) * d^2 := by positivity
  have hs : (d^(j+2) * Real.sqrt (N.choose (j+2)) * 2^j)^2 ≤ ((N : ℝ) * d^2)^2 := by
    calc
      _ = (d^2)^(j+2) * (4^j * (N.choose (j+2) : ℝ)) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
            ← pow_mul, ← pow_mul, Nat.mul_comm (j+2), Nat.mul_comm j, pow_mul, pow_mul]
          ring
      _ ≤ (d^2)^(j+2) * (N : ℝ)^(j+2) :=
        mul_le_mul_of_nonneg_left scale (pow_nonneg (sq_nonneg d) _)
      _ = (N * d^2)^j * (N * d^2)^2 := by rw [← mul_pow, mul_comm (d^2), pow_add]
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _)
        (by simpa using pow_le_pow_left ht hr j)
  rw [one_div, inv_pow, mul_comm _ ((N : ℝ) * d^2), ← div_eq_mul_inv,
    le_div_iff (by positivity : (0:ℝ) < 2^j)]
  exact (Real.le_sqrt_of_sq_le hs).trans_eq (Real.sqrt_sq ht)

theorem quadratic (n : ℕ) (d : ℝ) (hr : (n+1 : ℝ) * d^2 ≤ 1) :
    countError n d ≤ 6 * ((n+1 : ℝ) * d^2) := by
  have hr' : ((n+1 : ℕ) : ℝ) * d^2 ≤ 1 := by simpa using hr
  have major := mul_le_mul_of_nonneg_right (geometric n)
    (show 0 ≤ ((n+1 : ℕ) : ℝ) * d^2 by positivity)
  rw [sum_mul] at major
  rw [← show ((n+1 : ℕ) : ℝ) = (n+1 : ℝ) by simp]
  apply le_trans _ major
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (term_bound (n+1) j d hr') (Nat.cast_nonneg _)

theorem slack_of_linear (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (small : (n+1 : ℝ) * d ≤ 1/2) : (d+1)^(n+1) ≤ 2 := by
  have hd1 : d ≤ 1 := by
    linarith only [small, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd]
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -d by linarith only [hd1]) (n+1)
  push_cast at hb
  have ht : (1/2 : ℝ) ≤ (1 + -d)^(n+1) := by linarith only [small, hb]
  have hpow : ((d+1) * (1 + -d))^(n+1) ≤ 1 := by
    have hp := mul_nonneg (by linarith only [hd] : 0 ≤ d+1)
      (by linarith only [hd1] : 0 ≤ 1 + -d)
    have hl : (d+1) * (1 + -d) ≤ 1 := by linarith only [sq_nonneg d]
    simpa using pow_le_pow_left hp hl (n+1)
  rw [mul_pow] at hpow
  linarith only [hpow, mul_le_mul_of_nonneg_left ht (pow_nonneg (by linarith only [hd] :
    0 ≤ d+1) (n+1))]

theorem row_abs (h : Valid R) (b : Box θ) (t : ℕ) (x : Input V) (y : Y) :
    |row R t (values R θ x) y| ≤ 1 := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← h.μOne]
  refine sum_le_sum fun i _ => ?_
  rw [values, abs_mul, abs_mul, abs_of_nonneg (h.μNN i)]
  exact (mul_le_of_le_one_right (mul_nonneg (h.μNN _) (abs_nonneg _))
    (h.bounded _ _ _)).trans (mul_le_of_le_one_right (h.μNN _) (b.bound _ _))

theorem target_pos (h : Valid R) (b : Box θ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1)
    (x : Input V) (y : Y) (hp : 0 < R.q y) : 0 < target R θ n d x y := by
  apply mul_pos hp
  refine prod_pos fun t _ => ?_
  have ht := mul_le_mul_of_nonneg_left (abs_le.mp (row_abs R θ h b t x y)).1 hd
  linarith only [ht, hd1]

end Path

/-! ## Failure within the affine row model

Take three independent fair signs under the reference law. Both private
addresses shift every row in the same direction. Opposite private values
cancel, but their singleton residuals on the all-positive path are too
large to fit. An exact sampler may redistribute some of the singleton mass.
-/
namespace Conflict

open Path

abbrev Leaf := Fin 3 → Bool

def sign (v : Bool) : ℝ := if v then 1 else -1

def rows : Rows Bool Leaf where
  q _ := 1/8
  μ _ := 1/2
  u t _ y := if h : t < 3 then sign (y ⟨t, h⟩) else 0

def param (_ : Bool) (v : Bool) := sign v

theorem box : Box param := by
  refine ⟨?_, fun _ => ⟨false, rfl⟩, fun _ => ⟨true, rfl⟩⟩
  intro i v
  cases v <;> norm_num [param, sign]

def flip (i : Fin 3) (y : Leaf) : Leaf :=
  fun j => if j = i then !(y j) else y j

theorem valid : Valid rows := by
  constructor
  · intro y
    norm_num [rows]
  · norm_num [rows, Leaf, Fintype.card_fun]
  · intro i
    norm_num [rows]
  · norm_num [rows, Fintype.sum_bool]
  · intro t i y
    by_cases ht : t < 3
    · cases h : y ⟨t, ht⟩ <;> norm_num [rows, ht, h, sign]
    · simp [rows, ht]
  · intro t i f hf
    by_cases ht : t < 3
    · let j : Fin 3 := ⟨t, ht⟩
      have inv : Function.Involutive (flip j) := by
        intro y
        funext k
        by_cases he : k = j <;> simp [flip, he]
      let E : Leaf ≃ Leaf := ⟨flip j, flip j, inv, inv⟩
      let g := fun y => rows.q y * f y * rows.u t i y
      have opposite (y : Leaf) : g (E y) = -g y := by
        have old : f (flip j y) = f y := by
          apply hf
          intro s hs a
          have hs' := hs.trans ht
          have ne : (⟨s, hs'⟩ : Fin 3) ≠ j := fun he => hs.ne (congrArg Fin.val he)
          simp [rows, hs', flip, ne]
        change rows.q _ * f (flip j y) * rows.u t i (flip j y) = -g y
        rw [old]
        cases hy : y j <;> simp [rows, ht, g, flip, sign, j] at hy ⊢ <;> simp [hy]
      have he := E.sum_comp g
      simp_rw [opposite, sum_neg_distrib] at he
      change ∑ y, g y = 0
      linarith only [he]
    · simp [rows, ht]

/-- At the cancelling input the proposed two singletons together request
3/16 although the target has only 1/8 on this leaf. -/
theorem overdraft :
    let J := table rows param 2 (1/2)
    let x : Bool → Bool := fun i => i
    let y : Leaf := fun _ => true
    (∑ i, (1/2 : ℝ) * J.single x i y) = 3/16 ∧ J.law (1/2) x y = 1/8 := by
  let J := table rows param 2 (1/2)
  let x : Bool → Bool := fun i => i
  let y : Leaf := fun _ => true
  have hs := J.scalar_single (scalar_table rows param box 2 (1/2)) x
  have f : (range 3).filter (fun i => i < 3) = range 3 := by ext; simp
  constructor
  · change (∑ i, (1/2 : ℝ) * J.single x i y) = 3/16
    simp only [hs]
    norm_num [score, rows, x, y, param, sign, Fintype.sum_bool, f]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3/16)]
    norm_num
  · rw [table_law rows param valid]
    norm_num [target, row, values, rows, x, y, param, sign, Fintype.sum_bool]

/-- The allowed regime d ≤ 1/2 and d√N ≤ 1 does not suffice for a split
retaining each entire singleton residual, even with arbitrary repairs. -/
theorem failure :
    let J := table rows param 2 (1/2)
    (1/2 : ℝ)^2 * 3 ≤ 1 ∧ J.Balanced ∧ (∀ x y, 0 < J.law (1/2) x y) ∧
    ¬ J.SinglesFit (1/2) ∧ ¬ J.Offsets (1/2) := by
  let J := table rows param 2 (1/2)
  have h := table_balanced rows param valid 2 (1/2)
  have eq := table_law rows param valid 2 (1/2)
  have miss : ¬ J.SinglesFit (1/2) := by
    intro fit
    have le := fit (fun i => i) (fun _ => true)
    rw [overdraft.1, overdraft.2] at le
    norm_num at le
  refine ⟨by norm_num, h, ?_, miss, ?_⟩
  · intro z a
    rw [eq]
    exact target_pos rows param valid box 3 (by norm_num) (by norm_num) z a
      (by norm_num [rows])
  · intro split
    exact miss (J.singles_fit h ((J.offsets_iff (by norm_num : (0 : ℝ) ≤ 1/2)).mp split))

end Conflict
end LeanJets

#print axioms LeanJets.factor
#print axioms LeanJets.weighted_of_tails
#print axioms LeanJets.Jet.fixed_linear_mass
#print axioms LeanJets.Jet.feasible_iff
#print axioms LeanJets.Jet.offsets_iff
#print axioms LeanJets.Jet.small_room
#print axioms LeanJets.Jet.simultaneous
#print axioms LeanJets.Jet.affine_optimal
#print axioms LeanJets.Jet.group_bounds
#print axioms LeanJets.Jet.score_rate
#print axioms LeanJets.Jet.pooled_iff
#print axioms LeanJets.Conflict.overdraft
#print axioms LeanJets.Conflict.valid
#print axioms LeanJets.Conflict.failure
#print axioms LeanJets.Path.square_coeff
#print axioms LeanJets.Path.table_law
#print axioms LeanJets.Path.leading_le
#print axioms LeanJets.Path.path_lower
#print axioms LeanJets.Path.path_simultaneous
#print axioms LeanJets.Path.quadratic
#print axioms LeanJets.Path.slack_of_linear
