import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Inverting a finite channel before sampling

Rows are inputs. A kernel acts on each output column on the left.
Costs below count fixed coordinates of actual weighted subcubes.
-/

noncomputable section
open Finset
namespace FlipPartition

section Rows
variable {X Y : Type*} [Fintype X] [Fintype Y]

def Law (Q : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ Q x y) ∧ ∀ x, ∑ y, Q x y = 1

theorem Law.le_one {Q : X → Y → ℝ} (hQ : Law Q) (x : X) (y : Y) :
    Q x y ≤ 1 :=
  (single_le_sum (f := Q x) (fun z _ => hQ.1 x z) (mem_univ y)).trans_eq (hQ.2 x)

/-- A signed kernel can be applied to an entire table. -/
def applyRows (K : X → X → ℝ) (Q : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  ∑ z, K x z * Q z y

theorem preserves_total {K : X → X → ℝ} (hK : ∀ x, ∑ z, K x z = 1)
    {Q : X → Y → ℝ} (hQ : Law Q) (x : X) :
    ∑ y, applyRows K Q x y = 1 := by
  unfold applyRows
  rw [sum_comm]
  simp only [← mul_sum, hQ.2, mul_one, hK]

variable [DecidableEq X]

def Inverts (A B : X → X → ℝ) : Prop :=
  ∀ x z, ∑ t, A x t * B t z = if z = x then 1 else 0

theorem undo {A B : X → X → ℝ} (h : Inverts A B) (Q : X → Y → ℝ) :
    applyRows A (applyRows B Q) = Q := by
  funext x y
  unfold applyRows
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, h _ _, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    if_true]

/-- Exact row norm as a bound with a saturating test column. -/
def SharpRow (w : X → ℝ) (d : ℝ) : Prop :=
  (∀ f : X → ℝ, (∀ z, |f z| ≤ 1) → |∑ z, w z * f z| ≤ d) ∧
  ∃ f : X → ℝ, (∀ z, |f z| ≤ 1) ∧ ∑ z, w z * f z = d

theorem sharp_row (w : X → ℝ) : SharpRow w (∑ z, |w z|) := by
  constructor
  · intro f hf
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro z _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf z)
  · refine ⟨fun z => if 0 ≤ w z then 1 else -1, ?_, ?_⟩
    · intro z
      dsimp only
      split <;> simp
    · apply sum_congr rfl
      intro z _
      dsimp only
      split
      · next h => simp [abs_of_nonneg h]
      · next h => simp [abs_of_neg (lt_of_not_ge h)]

def shift (K : X → X → ℝ) (x z : X) : ℝ := K x z - if z = x then 1 else 0

theorem shift_total {K : X → X → ℝ} (hK : ∀ x, ∑ z, K x z = 1) (x : X) :
    ∑ z, shift K x z = 0 := by
  simp [shift, sum_sub_distrib, hK]

theorem shift_abs {K : X → X → ℝ} (x : X) (hd : 1 ≤ K x x) :
    ∑ z, |shift K x z| = (∑ z, |K x z|) - 1 := by
  have h : ∀ z, |shift K x z| = |K x z| - if z = x then 1 else 0 := by
    intro z
    by_cases hz : z = x
    · subst z
      simp [shift, abs_of_nonneg (sub_nonneg.mpr hd),
        abs_of_nonneg (zero_le_one.trans hd)]
    · simp [shift, hz]
  simp [h, sum_sub_distrib]

/-- A zero-sum row sees only the variation of a column about its midpoint. -/
theorem column_error {K : X → X → ℝ} (hK : ∀ x, ∑ z, K x z = 1)
    (Q : X → Y → ℝ) (x : X) (y : Y) {l u : ℝ}
    (band : ∀ z, l ≤ Q z y ∧ Q z y ≤ u) :
    |applyRows K Q x y - Q x y| ≤ (∑ z, |shift K x z|) * ((u - l) / 2) := by
  have he : ∑ z, shift K x z * (Q z y - (u+l)/2) =
      applyRows K Q x y - Q x y := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, shift_total hK, zero_mul, sub_zero]
    simp [shift, sub_mul, sum_sub_distrib, ite_mul, applyRows]
  rw [← he, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro z _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(band z).1],
    by linarith [(band z).2]⟩) (abs_nonneg _)

/-- A baseline can vary with the answer. This also permits unused columns. -/
theorem dominates {K : X → X → ℝ} (hK : ∀ x, ∑ z, K x z = 1)
    (Q : X → Y → ℝ) (l u : Y → ℝ) (band : ∀ x y, l y ≤ Q x y ∧ Q x y ≤ u y)
    {β : ℝ} (hb : 0 ≤ β)
    (budget : ∀ x y, (∑ z, |shift K x z|) * ((u y - l y) / 2) ≤ β * l y)
    (x : X) (y : Y) : (1 - β) * Q x y ≤ applyRows K Q x y := by
  have h := (column_error hK Q x y (fun z => band z y)).trans (budget x y)
  linarith [(abs_le.mp h).1, mul_le_mul_of_nonneg_left (band x y).1 hb]

end Rows

/-! ## Independent flips, with a separate error rate at each coordinate -/

abbrev Cube (ι : Type*) := ι → Bool

def bit (p : ℝ) (a b : Bool) : ℝ := if a = b then 1 - p else p

def ibit (p : ℝ) (a b : Bool) : ℝ :=
  (if a = b then 1 - p else -p) / (1 - 2*p)

theorem bit_cancel {p : ℝ} (hp : p < 1/2) (a b : Bool) :
    ∑ t, bit p a t * ibit p t b = if b = a then 1 else 0 := by
  have hn : 1 - 2*p ≠ 0 := by linarith
  cases a <;> cases b <;> simp [Fintype.sum_bool, bit, ibit] <;> field_simp <;> ring

theorem ibit_total {p : ℝ} (hp : p < 1/2) (a : Bool) :
    ∑ t, ibit p a t = 1 := by
  have hn : 1 - 2*p ≠ 0 := by linarith
  cases a <;> simp [Fintype.sum_bool, ibit] <;> field_simp <;> ring

theorem ibit_abs {p : ℝ} (h0 : 0 ≤ p) (hp : p < 1/2) (a : Bool) :
    ∑ t, |ibit p a t| = 1 / (1 - 2*p) := by
  have h1 : 0 < 1 - 2*p := by linarith
  have h2 : 0 < 1 - p := by linarith
  cases a <;> simp [Fintype.sum_bool, ibit, abs_div, abs_of_pos h1, abs_of_pos h2,
    abs_of_nonneg h0, ← add_div]

section Flip
variable {ι : Type*} [Fintype ι]

def Rates (p : ι → ℝ) : Prop := ∀ i, 0 ≤ p i ∧ p i < 1/2

def flip (p : ι → ℝ) (x z : Cube ι) : ℝ := ∏ i, bit (p i) (x i) (z i)

def invFlip (p : ι → ℝ) (x z : Cube ι) : ℝ := ∏ i, ibit (p i) (x i) (z i)

def gain (p : ι → ℝ) : ℝ := ∏ i, 1 / (1 - 2*p i)

variable [DecidableEq ι] {p : ι → ℝ}

theorem flip_law (hp : Rates p) : Law (flip p) := by
  constructor
  · intro x z
    apply prod_nonneg
    intro i _
    unfold bit
    split <;> linarith [(hp i).1, (hp i).2]
  · intro x
    unfold flip
    rw [← Fintype.prod_sum (fun i t => bit (p i) (x i) t)]
    apply prod_eq_one
    intro i _
    cases x i <;> simp [Fintype.sum_bool, bit]

theorem inv_total (hp : Rates p) (x : Cube ι) : ∑ z, invFlip p x z = 1 := by
  unfold invFlip
  rw [← Fintype.prod_sum (fun i t => ibit (p i) (x i) t)]
  exact prod_eq_one fun i _ => ibit_total (hp i).2 _

theorem inv_right (hp : Rates p) : Inverts (flip p) (invFlip p) := by
  intro x z
  unfold flip invFlip
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i t => bit (p i) (x i) t * ibit (p i) t (z i))]
  have h : (∀ i, z i = x i) ↔ z = x := ⟨fun h => funext h, fun h i => congrFun h i⟩
  simp_rw [fun i => bit_cancel (hp i).2 (x i) (z i)]
  rw [Fintype.prod_boole]
  simp only [h]

theorem inv_left (hp : Rates p) : Inverts (invFlip p) (flip p) := by
  intro x z
  have h := inv_right hp z x
  trans (if x = z then 1 else 0)
  · refine Eq.trans (sum_congr rfl ?_) h
    intro t _
    rw [mul_comm]
    simp only [flip, invFlip, bit, ibit, eq_comm]
  · by_cases hx : x = z
    · simp [hx]
    · simp [hx, Ne.symm hx]

theorem inv_diagonal (hp : Rates p) (x : Cube ι) : 1 ≤ invFlip p x x := by
  have h : ∀ i, 1 ≤ ibit (p i) (x i) (x i) := by
    intro i
    simp only [ibit, if_true]
    rw [le_div_iff (by linarith [(hp i).2] : 0 < 1 - 2 * p i)]
    linarith [(hp i).1]
  simpa [invFlip] using prod_le_prod (s := univ) (fun (_ : ι) _ => zero_le_one' ℝ)
    (fun i _ => h i)

theorem inv_abs (hp : Rates p) (x : Cube ι) :
    ∑ z, |invFlip p x z| = gain p := by
  unfold invFlip gain
  simp_rw [abs_prod]
  rw [← Fintype.prod_sum (fun i t => |ibit (p i) (x i) t|)]
  exact prod_congr rfl fun i _ => ibit_abs (hp i).1 (hp i).2 _

theorem inv_shift_abs (hp : Rates p) (x : Cube ι) :
    ∑ z, |shift (invFlip p) x z| = gain p - 1 := by
  rw [shift_abs _ (inv_diagonal hp x), inv_abs hp]

theorem inverse_norms (hp : Rates p) (x : Cube ι) :
    SharpRow (invFlip p x) (gain p) ∧ SharpRow (shift (invFlip p) x) (gain p - 1) := by
  constructor
  · rw [← inv_abs hp x]
    exact sharp_row _
  · rw [← inv_shift_abs hp x]
    exact sharp_row _

/-- The bound used for homogeneous flips in §4. -/
theorem uniform_gain (ι : Type*) [Fintype ι] (ξ : ℝ) :
    gain (fun _ : ι => ξ) = 1 / (1 - 2*ξ) ^ Fintype.card ι := by
  simp [gain, prod_const, div_pow]

theorem small_gain (ι : Type*) [Fintype ι] {ξ : ℝ} (h0 : 0 ≤ ξ) (hξ : ξ < 1/2)
    (h : Fintype.card ι * ξ ≤ (1 : ℝ)/4) :
    gain (fun _ : ι => ξ) - 1 ≤ 4 * Fintype.card ι * ξ := by
  rw [uniform_gain, sub_le_iff_le_add, div_le_iff (pow_pos (by linarith : 0 < 1-2*ξ) _)]
  have hpow := one_add_mul_le_pow (a := -(2 * ξ)) (by linarith) (Fintype.card ι)
  rw [← sub_eq_add_neg] at hpow
  have hnon : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hm : 0 ≤ (Fintype.card ι : ℝ) * ξ := mul_nonneg hnon h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by linarith))
  nlinarith [mul_nonneg hm (sub_nonneg.mpr h)]

end Flip

/-! ## Fractional partitions

A cell fixes the coordinates marked 'some'. A point is the cell fixing every
coordinate. Each coefficient is indexed by both a cell and an answer.
-/

abbrev Cell (ι : Type*) := ι → Option Bool

section Partition
variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]

def point (z : Cube ι) : Cell ι := fun i => some (z i)

def hit (s : Cell ι) (x : Cube ι) : ℝ :=
  if ∀ i, s i = none ∨ s i = some (x i) then 1 else 0

def width (s : Cell ι) : ℝ := (univ.filter (fun i => s i ≠ none)).card

theorem hit_point (z x : Cube ι) : hit (point z) x = if z = x then 1 else 0 := by
  have h : (∀ i, z i = x i) ↔ z = x := ⟨fun h => funext h, fun h i => congrFun h i⟩
  simp [hit, point, h]

theorem point_width (z : Cube ι) : width (point z) = Fintype.card ι := by
  simp [width, point]

def mass (θ : Cell ι → Y → ℝ) (x : Cube ι) (y : Y) : ℝ := ∑ s, θ s y * hit s x

def cost (θ : Cell ι → Y → ℝ) (x : Cube ι) : ℝ :=
  ∑ y, ∑ s, θ s y * (hit s x * width s)

def feasible (Q : Cube ι → Y → ℝ) : Set ℝ :=
  {b | ∃ θ : Cell ι → Y → ℝ, (∀ s y, 0 ≤ θ s y) ∧ mass θ = Q ∧ ∀ x, cost θ x ≤ b}

def F (Q : Cube ι → Y → ℝ) : ℝ := sInf (feasible Q)

/-- Scale an existing table and add a separate singleton for each residual entry. -/
def fill (a : ℝ) (θ : Cell ι → Y → ℝ) (R : Cube ι → Y → ℝ) (s : Cell ι) (y : Y) : ℝ :=
  a * θ s y + ∑ z, if point z = s then R z y else 0

variable {Q Q' R : Cube ι → Y → ℝ} {θ : Cell ι → Y → ℝ} {a b β : ℝ}

theorem fill_nonneg (ha : 0 ≤ a) (ht : ∀ s y, 0 ≤ θ s y) (hr : ∀ x y, 0 ≤ R x y)
    (s : Cell ι) (y : Y) : 0 ≤ fill a θ R s y := by
  refine add_nonneg (mul_nonneg ha (ht s y)) (sum_nonneg ?_)
  intro z _
  split
  · exact hr z y
  · exact le_rfl

theorem fill_sum (a : ℝ) (θ : Cell ι → Y → ℝ) (R : Cube ι → Y → ℝ)
    (y : Y) (g : Cell ι → ℝ) :
    ∑ s, fill a θ R s y * g s = a * (∑ s, θ s y * g s) + ∑ z, R z y * g (point z) := by
  simp only [fill, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  congr 1
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem fill_mass (a : ℝ) (θ : Cell ι → Y → ℝ) (R : Cube ι → Y → ℝ)
    (x : Cube ι) (y : Y) : mass (fill a θ R) x y = a * mass θ x y + R x y := by
  unfold mass
  rw [fill_sum a θ R y (fun s => hit s x)]
  simp [hit_point, mul_ite]

theorem fill_cost (a : ℝ) (θ : Cell ι → Y → ℝ) (R : Cube ι → Y → ℝ)
    (x : Cube ι) : cost (fill a θ R) x = a * cost θ x + (∑ y, R x y) * Fintype.card ι := by
  unfold cost
  simp_rw [fun y => fill_sum a θ R y (fun s => hit s x * width s)]
  simp [hit_point, point_width, ite_mul, mul_ite, sum_add_distrib, mul_sum, sum_mul]

theorem feasible_nonempty (hQ : Law Q) : (feasible Q).Nonempty := by
  let θ₀ : Cell ι → Y → ℝ := fun _ _ => 0
  refine ⟨Fintype.card ι, fill 0 θ₀ Q, fill_nonneg le_rfl (fun _ _ => le_rfl) hQ.1, ?_, ?_⟩
  · funext x y
    simp [fill_mass]
  · intro x
    simp [fill_cost, hQ.2]

theorem feasible_nonneg (hb : b ∈ feasible Q) : 0 ≤ b := by
  obtain ⟨θ, ht, _, hc⟩ := hb
  refine le_trans ?_ (hc (fun _ => false))
  refine sum_nonneg fun y _ => sum_nonneg fun s _ => mul_nonneg (ht s y) (mul_nonneg ?_ ?_)
  · unfold hit
    split <;> simp
  · exact Nat.cast_nonneg _

theorem F_nonneg (hQ : Law Q) : 0 ≤ F Q :=
  le_csInf (feasible_nonempty hQ) fun _ hb => feasible_nonneg hb

theorem F_le (hb : b ∈ feasible Q) : F Q ≤ b :=
  csInf_le ⟨0, fun _ h => feasible_nonneg h⟩ hb

/-- The total residual mass is β on every input, even when β = 0 or β = 1. -/
theorem transfer_table (hQ : Law Q) (hQ' : Law Q') (hβ : β ≤ 1)
    (hdom : ∀ x y, (1 - β) * Q x y ≤ Q' x y) (hb : b ∈ feasible Q) :
    (1 - β) * b + β * Fintype.card ι ∈ feasible Q' := by
  obtain ⟨θ, ht, hm, hc⟩ := hb
  let R := fun x y => Q' x y - (1 - β) * Q x y
  have hr : ∀ x, ∑ y, R x y = β := by
    intro x
    simp only [R, sum_sub_distrib, ← mul_sum, hQ.2, hQ'.2]
    ring
  have ha := sub_nonneg.mpr hβ
  refine ⟨fill (1 - β) θ R, fill_nonneg ha ht (fun x y => sub_nonneg.mpr (hdom x y)), ?_, ?_⟩
  · funext x y
    rw [fill_mass, hm]
    exact add_sub_cancel _ _
  · intro x
    rw [fill_cost, hr]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hc x) ha) _

/-- Infimum transfer, without assuming an optimizer. -/
theorem transfer_F (hQ : Law Q) (hQ' : Law Q') (hβ : β ≤ 1)
    (hdom : ∀ x y, (1 - β) * Q x y ≤ Q' x y) :
    F Q' ≤ (1 - β) * F Q + β * Fintype.card ι := by
  have aux := fun b hb => F_le (transfer_table hQ hQ' hβ hdom (b := b) hb)
  rcases hβ.eq_or_lt with rfl | hlt
  · obtain ⟨b, hb⟩ := feasible_nonempty hQ
    simpa using aux b hb
  · have hpos := sub_pos.mpr hlt
    rw [← sub_le_iff_le_add, mul_comm (1 - β), ← div_le_iff hpos]
    apply le_csInf (feasible_nonempty hQ)
    intro b hb
    rw [div_le_iff hpos, mul_comm b, sub_le_iff_le_add]
    exact aux b hb

end Partition

/-! ## From positive margins to exact laws and bounds on F -/

section Calibration
variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    {A B : Cube ι → Cube ι → ℝ} {Q : Cube ι → Y → ℝ} {β : ℝ}

/-- All four conclusions refer to the same explicit table BQ. -/
structure Calibrated (A B : Cube ι → Cube ι → ℝ) (Q : Cube ι → Y → ℝ) (β : ℝ) : Prop where
  law : Law (applyRows B Q)
  recovers : applyRows A (applyRows B Q) = Q
  floor : ∀ x y, (1 - β) * Q x y ≤ applyRows B Q x y
  price : F (applyRows B Q) ≤ (1 - β) * F Q + β * Fintype.card ι

theorem calibrate (hAB : Inverts A B) (hB : ∀ x, ∑ z, B x z = 1) (hQ : Law Q)
    (l u : Y → ℝ) (band : ∀ x y, l y ≤ Q x y ∧ Q x y ≤ u y)
    (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (h : ∀ x y, (∑ z, |shift B x z|) * ((u y - l y) / 2) ≤ β * l y) :
    Calibrated A B Q β := by
  have hd := dominates hB Q l u band h0 h
  have hl : Law (applyRows B Q) :=
    ⟨fun x y => (mul_nonneg (sub_nonneg.mpr h1) (hQ.1 x y)).trans (hd x y),
      preserves_total hB hQ⟩
  exact ⟨hl, undo hAB Q, hd, transfer_F hQ hl h1 hd⟩

theorem Calibrated.additive (hc : Calibrated A B Q β) (hQ : Law Q) (h0 : 0 ≤ β) :
    F (applyRows B Q) ≤ F Q + β * Fintype.card ι := by
  linarith [hc.price, mul_nonneg h0 (F_nonneg hQ)]

theorem Calibrated.positive (hc : Calibrated A B Q β) (h1 : β < 1)
    (x : Cube ι) (y : Y) (hq : 0 < Q x y) : 0 < applyRows B Q x y :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr h1) hq) (hc.floor x y)

theorem flip_calibrate {p : ι → ℝ} (hp : Rates p) (hQ : Law Q)
    (l u : Y → ℝ) (band : ∀ x y, l y ≤ Q x y ∧ Q x y ≤ u y)
    (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (h : ∀ y, (gain p - 1) * ((u y - l y) / 2) ≤ β * l y) :
    Calibrated (flip p) (invFlip p) Q β := by
  refine calibrate (inv_right hp) (inv_total hp) hQ l u band h0 h1 ?_
  intro x y
  rw [inv_shift_abs hp]
  exact h y

/-- With a common lower margin, the coarser paper bound works for every alphabet. -/
theorem margin_calibrate {p : ι → ℝ} (hp : Rates p) (hQ : Law Q)
    {ρ : ℝ} (hr : 0 ≤ ρ) (base : ∀ x y, ρ ≤ Q x y) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (h : gain p - 1 ≤ β * ρ) : Calibrated (flip p) (invFlip p) Q β := by
  refine flip_calibrate hp hQ (fun _ => ρ) (fun _ => 1)
    (fun x y => ⟨base x y, hQ.le_one x y⟩) h0 h1 ?_
  intro y
  let x : Cube ι := fun _ => false
  have hn : 0 ≤ gain p - 1 := by
    rw [← inv_shift_abs hp x]
    exact sum_nonneg fun _ _ => abs_nonneg _
  exact (mul_le_of_le_one_right hn (by linarith : (1 - ρ)/2 ≤ 1)).trans h

theorem uniform_calibrate (hQ : Law Q) {ρ ξ : ℝ} (hr : 0 < ρ)
    (base : ∀ x y, ρ ≤ Q x y) (hξ : 0 ≤ ξ) (hlt : ξ < 1/2)
    (hsmall : Fintype.card ι * ξ ≤ (1 : ℝ)/4)
    (hb : 4 * Fintype.card ι * ξ / ρ ≤ 1) :
    Calibrated (flip (fun _ : ι => ξ)) (invFlip (fun _ : ι => ξ)) Q
      (4 * Fintype.card ι * ξ / ρ) := by
  have h0 : 0 ≤ 4 * (Fintype.card ι : ℝ) * ξ :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hξ
  refine margin_calibrate (fun _ => ⟨hξ, hlt⟩) hQ hr.le base (div_nonneg h0 hr.le) hb ?_
  rw [div_mul_cancel₀ _ hr.ne']
  exact small_gain ι hξ hlt hsmall

theorem gain_mono {p q : ι → ℝ} (hp : Rates p) (hq : Rates q) (h : ∀ i, p i ≤ q i) :
    gain p ≤ gain q := by
  apply prod_le_prod
  · intro i _
    exact div_nonneg zero_le_one (by linarith [(hp i).2])
  · intro i _
    exact one_div_le_one_div_of_le (by linarith [(hq i).2]) (by linarith [h i])

/-- Every strictly positive finite law has a whole neighborhood of valid
independent calibrations. No fixed lower bound across dimensions is used. -/
theorem positive_neighborhood [Nonempty Y] (hQ : Law Q) (hpos : ∀ x y, 0 < Q x y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ι → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ δ) →
      Calibrated (flip p) (invFlip p) Q (1/2) ∧ ∀ x y, 0 < applyRows (invFlip p) Q x y := by
  obtain ⟨⟨x₀, y₀⟩, _, hmin⟩ := exists_min_image univ
    (fun xy : Cube ι × Y => Q xy.1 xy.2) univ_nonempty
  let ρ := Q x₀ y₀
  have hr : 0 < ρ := hpos _ _
  have hr1 : ρ ≤ 1 := hQ.le_one _ _
  have base : ∀ x y, ρ ≤ Q x y := fun x y => hmin (x, y) (mem_univ _)
  let m : ℝ := Fintype.card ι
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let δ := ρ / (8*(m+1))
  have hd : 0 < 8*(m+1) := by linarith
  have hδ : 0 < δ := div_pos hr hd
  have hmul : δ * (8*(m+1)) = ρ := div_mul_cancel₀ _ hd.ne'
  have hlt : δ < 1/2 := (div_lt_iff hd).mpr (by linarith)
  have he : 4 * (Fintype.card ι : ℝ) * δ ≤ (1/2) * ρ := by
    change 4 * m * δ ≤ (1/2) * ρ
    linarith
  have hs : (Fintype.card ι : ℝ) * δ ≤ 1/4 := by linarith
  refine ⟨δ, hδ, ?_⟩
  intro p h
  have hp : Rates p := fun i => ⟨(h i).1, (h i).2.trans_lt hlt⟩
  have hu : Rates (fun _ : ι => δ) := fun _ => ⟨hδ.le, hlt⟩
  have hg := gain_mono hp hu (fun i => (h i).2)
  have hc := margin_calibrate hp hQ hr.le base (β := 1/2) (by norm_num) (by norm_num)
    ((sub_le_sub_right hg 1).trans ((small_gain ι hδ.le hlt hs).trans he))
  exact ⟨hc, fun x y => hc.positive (by norm_num) x y (hpos x y)⟩

end Calibration

/-! ## A free answer, or one use of a whole noisy table -/

section Branch
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Pay r to observe the channel once and use R at the observed row.
The remaining unconditional output masses c are independent of the input. -/
structure Branch (A : X → X → ℝ) (Q : X → Y → ℝ) (c : Y → ℝ) (r : ℝ)
    (R : X → Y → ℝ) : Prop where
  free : ∀ y, 0 ≤ c y
  paid : 0 ≤ r
  total : (∑ y, c y) + r = 1
  residual : Law R
  exact_law : ∀ x y, c y + r * applyRows A R x y = Q x y

theorem affine_rows {A : X → X → ℝ} (hA : ∀ x, ∑ z, A x z = 1)
    {T R : X → Y → ℝ} {c : Y → ℝ} {r : ℝ} (h : ∀ x y, c y + r * R x y = T x y)
    (x : X) (y : Y) : c y + r * applyRows A R x y = applyRows A T x y := by
  have he : ∀ z, A x z * T z y = A x z * c y + r * (A x z * R z y) := by
    intro z
    rw [← h z y]
    ring
  simp only [applyRows, he, sum_add_distrib, ← sum_mul, hA, one_mul, ← mul_sum]

/-- A zero paid probability is allowed. In that case every residual entry
vanishes and any row law can be used on the unreachable branch. -/
theorem split_baseline {A : X → X → ℝ} (hA : ∀ x, ∑ z, A x z = 1)
    {T : X → Y → ℝ} (hT : Law T) {c : Y → ℝ} {r : ℝ}
    (hc : ∀ y, 0 ≤ c y) (hr : 0 ≤ r) (ht : (∑ y, c y) + r = 1)
    (h : ∀ x y, c y ≤ T x y) : ∃ R, Branch A (applyRows A T) c r R := by
  have hs : ∀ x, ∑ y, (T x y - c y) = r := by
    intro x
    rw [sum_sub_distrib, hT.2]
    linarith
  rcases hr.eq_or_lt with hz | hp
  · refine ⟨T, hc, hr, ht, hT, affine_rows hA ?_⟩
    intro x y
    have hh := single_le_sum (f := fun z => T x z - c z)
      (fun z _ => sub_nonneg.mpr (h x z)) (mem_univ y)
    rw [hs, ← hz] at hh
    rw [← hz, zero_mul, add_zero]
    exact le_antisymm (h x y) (sub_nonpos.mp hh)
  · let R := fun x y => (T x y - c y) / r
    refine ⟨R, hc, hr, ht, ⟨fun x y => div_nonneg (sub_nonneg.mpr (h x y)) hr, ?_⟩,
      affine_rows hA ?_⟩
    · intro x
      change ∑ y, (T x y - c y) / r = 1
      rw [← sum_div, hs, div_self hp.ne']
    · intro x y
      change c y + r * ((T x y - c y) / r) = T x y
      rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel]

theorem Branch.deconvolve [DecidableEq X] {A B : X → X → ℝ}
    {Q R : X → Y → ℝ} {c : Y → ℝ} {r : ℝ}
    (hb : Branch A Q c r R) (hBA : Inverts B A) (hB : ∀ x, ∑ z, B x z = 1)
    (x : X) (y : Y) : c y + r * R x y = applyRows B Q x y := by
  have h := affine_rows hB hb.exact_law x y
  rw [undo hBA] at h
  exact h

end Branch

def freeBinary (u v ε : ℝ) (y : Bool) : ℝ := if y then u - ε else 1 - v - ε

section Binary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} {Q : Cube ι → Bool → ℝ} {u v ε : ℝ}

theorem binary_floor (hp : Rates p) (hQ : Law Q)
    (band : ∀ x, u ≤ Q x true ∧ Q x true ≤ v)
    (he : (gain p - 1) * ((v - u)/2) ≤ ε) (x : Cube ι) (y : Bool) :
    freeBinary u v ε y ≤ applyRows (invFlip p) Q x y := by
  have hd := column_error (inv_total hp) Q x true band
  rw [inv_shift_abs hp] at hd
  have h1 := abs_le.mp (hd.trans he)
  have h2 := preserves_total (inv_total hp) hQ x
  rw [Fintype.sum_bool] at h2
  cases y <;> simp [freeBinary] <;> linarith [(band x).1, (band x).2]

/-- The probabilities may vary anywhere in [u,v]. The two-level case is included. -/
theorem binary_exact (hp : Rates p) (hQ : Law Q) (huv : u ≤ v)
    (band : ∀ x, u ≤ Q x true ∧ Q x true ≤ v)
    (he : (gain p - 1) * ((v - u)/2) ≤ ε) (hu : ε ≤ u) (hv : ε ≤ 1-v) :
    ∃ R, Branch (flip p) Q (freeBinary u v ε) (v-u+2*ε) R := by
  have hc : ∀ y, 0 ≤ freeBinary u v ε y := by
    intro y
    cases y <;> simp [freeBinary] <;> linarith
  have hg : 0 ≤ gain p - 1 := by
    rw [← inv_shift_abs hp (fun _ => false)]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have he0 := (mul_nonneg hg (show 0 ≤ (v-u)/2 by linarith)).trans he
  have hf := binary_floor hp hQ band he
  have ht : Law (applyRows (invFlip p) Q) :=
    ⟨fun x y => (hc y).trans (hf x y), preserves_total (inv_total hp) hQ⟩
  have hsum : (∑ y, freeBinary u v ε y) + (v-u+2*ε) = 1 := by
    simp [Fintype.sum_bool, freeBinary]
    ring
  have h := split_baseline (flip_law hp).2 ht hc (by linarith : 0 ≤ v-u+2*ε) hsum hf
  rw [undo (inv_right hp)] at h
  exact h

/-- The common-margin construction in §4, with explicit paid probability. -/
theorem binary_paper (hQ : Law Q) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (band : ∀ x, u ≤ Q x true ∧ Q x true ≤ v)
    {ξ : ℝ} (h0 : 0 ≤ ξ) (hlt : ξ < 1/2) (hs : Fintype.card ι * ξ ≤ (1 : ℝ)/4)
    (he : 4 * Fintype.card ι * ξ ≤ ε) (he1 : ε ≤ u) (he0 : ε ≤ 1-v) :
    ∃ R, Branch (flip (fun _ : ι => ξ)) Q (freeBinary u v ε) (v-u+2*ε) R := by
  have hp : Rates (fun _ : ι => ξ) := fun _ => ⟨h0, hlt⟩
  have hg : 0 ≤ gain (fun _ : ι => ξ) - 1 := by
    rw [← inv_shift_abs hp (fun _ => false)]
    exact sum_nonneg fun _ _ => abs_nonneg _
  exact binary_exact hp hQ huv band
    ((mul_le_of_le_one_right hg (by linarith : (v-u)/2 ≤ 1)).trans
      ((small_gain ι h0 hlt hs).trans he)) he1 he0

end Binary

/-! ## A worst case for the fixed channel

The parity sign is an eigenfunction of the signed inverse. Its two extreme
rows simultaneously test both endpoint constraints and the branch price.
-/

def signBit (b : Bool) : ℝ := if b then -1 else 1

def parity {ι : Type*} [Fintype ι] (x : Cube ι) : ℝ := ∏ i, signBit (x i)

def witness (ι : Type*) [Fintype ι] (u v : ℝ) (x : Cube ι) (y : Bool) : ℝ :=
  let t := (u+v)/2 + ((v-u)/2) * parity x
  if y then t else 1-t

section Parity
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {u v : ℝ}

theorem parity_values (x : Cube ι) : parity x = 1 ∨ parity x = -1 := by
  have h : |parity x| = 1 := by
    unfold parity
    rw [abs_prod]
    apply prod_eq_one
    intro i _
    cases x i <;> simp [signBit]
  rcases le_total 0 (parity x) with h0 | h0
  · left
    rwa [abs_of_nonneg h0] at h
  · right
    rw [abs_of_nonpos h0] at h
    linarith

theorem parity_both (i : ι) :
    parity (fun _ : ι => false) = 1 ∧ parity (fun j => if j = i then true else false) = -1 := by
  constructor
  · simp [parity, signBit]
  · unfold parity
    rw [prod_eq_single i]
    · simp [signBit]
    · intro j _ hj
      simp [hj, signBit]
    · simp

theorem parity_eigen (p : ι → ℝ) (x : Cube ι) :
    ∑ z : Cube ι, invFlip p x z * parity z = gain p * parity x := by
  unfold invFlip parity gain
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => ibit (p i) (x i) b * signBit b)]
  apply prod_congr rfl
  intro i _
  cases x i <;> simp [Fintype.sum_bool, ibit, signBit] <;> ring

theorem witness_two (u v : ℝ) (x : Cube ι) :
    witness ι u v x true = u ∨ witness ι u v x true = v := by
  rcases parity_values x with h | h
  · right
    simp [witness, h]
    ring
  · left
    simp [witness, h]
    ring

theorem witness_law (ι : Type*) [Fintype ι] (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    Law (witness ι u v) := by
  constructor
  · intro x y
    have h := witness_two u v x
    cases y <;> simp [witness] at h ⊢ <;> rcases h with h | h <;> linarith
  · intro x
    simp [Fintype.sum_bool, witness]

theorem witness_inverse (hp : Rates p) (u v : ℝ) (x : Cube ι) :
    applyRows (invFlip p) (witness ι u v) x true =
      (u+v)/2 + ((v-u)/2) * (gain p * parity x) := by
  have aux : ∀ z, invFlip p x z * witness ι u v z true =
      invFlip p x z * ((u+v)/2) + ((v-u)/2) * (invFlip p x z * parity z) := by
    intro z
    simp [witness]
    ring
  simp only [applyRows, aux, sum_add_distrib, ← sum_mul, ← mul_sum, inv_total hp, one_mul,
    parity_eigen]

/-- For this one two-level law, *every* implementation of the same branch form
requires both margins, and must use the channel with probability at least D(v-u). -/
theorem witness_obstruction (i : ι) (hp : Rates p) {c : Bool → ℝ} {r : ℝ}
    {R : Cube ι → Bool → ℝ} (hb : Branch (flip p) (witness ι u v) c r R) :
    (gain p - 1) * ((v-u)/2) ≤ min u (1-v) ∧ gain p * (v-u) ≤ r := by
  let x : Cube ι := fun _ => false
  let z : Cube ι := fun j => if j = i then true else false
  have hx : parity x = 1 := (parity_both i).1
  have hz : parity z = -1 := (parity_both i).2
  have high := hb.deconvolve (inv_left hp) (inv_total hp) x true
  have low := hb.deconvolve (inv_left hp) (inv_total hp) z true
  rw [witness_inverse hp, hx] at high
  rw [witness_inverse hp, hz] at low
  have hsum := hb.total
  rw [Fintype.sum_bool] at hsum
  have h0 := mul_nonneg hb.paid (hb.residual.1 z true)
  have h1 := mul_le_of_le_one_right hb.paid (hb.residual.le_one x true)
  constructor
  · exact le_min (by linarith [hb.free true]) (by linarith [hb.free false])
  · linarith

/-- Exact feasibility threshold and optimal worst paid fraction for this architecture. -/
theorem binary_threshold (i : ι) (hp : Rates p) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (b : ℝ) :
    (∀ Q : Cube ι → Bool → ℝ, Law Q → (∀ x, u ≤ Q x true ∧ Q x true ≤ v) →
      ∃ c r R, Branch (flip p) Q c r R ∧ r ≤ b) ↔
    (gain p - 1) * ((v-u)/2) ≤ min u (1-v) ∧ gain p * (v-u) ≤ b := by
  constructor
  · intro h
    have hband : ∀ x, u ≤ witness ι u v x true ∧ witness ι u v x true ≤ v := by
      intro x
      rcases witness_two u v x with hx | hx
      · exact ⟨hx.ge, hx.le.trans huv⟩
      · exact ⟨huv.trans hx.ge, hx.le⟩
    obtain ⟨c, r, R, hb, hr⟩ := h _ (witness_law ι hu huv hv) hband
    have hw := witness_obstruction i hp hb
    exact ⟨hw.1, hw.2.trans hr⟩
  · rintro ⟨he, hb⟩ Q hQ band
    obtain ⟨R, hR⟩ := binary_exact hp hQ huv band le_rfl
      (le_min_iff.mp he).1 (le_min_iff.mp he).2
    exact ⟨_, _, R, hR, by linarith⟩

end Parity

/-! ## Disjoint physical blocks and the likelihood columns of reconstruct §1

A site contributes the factor d^k for a mismatch at goal k. In the text d
is exp(-ℓ). All sites share the same d and drift λ. The transfer uses one
integer goal k at every site of a selected block and zero off those blocks.
-/

abbrev Blocks (ι κ : Type) := ι → Cube κ

def parityBit {κ : Type} [Fintype κ] (a : Cube κ) : Bool :=
  if parity a = 1 then false else true

def parities {ι κ : Type} [Fintype κ] (a : Blocks ι κ) : Cube ι :=
  fun i => parityBit (a i)

def siteError (d : ℝ) (k : ℕ) : ℝ := d^k / (1 + d^k)

def blockError (κ : Type) [Fintype κ] (η : ℝ) : ℝ :=
  (1 - (1 - 2*η) ^ Fintype.card κ) / 2

section Block
variable {κ : Type} [Fintype κ] [DecidableEq κ] {d η : ℝ} {k : ℕ}

theorem site_odds (h : 0 ≤ d) (k : ℕ) : (1 - siteError d k) * d^k = siteError d k := by
  have hn : 0 < 1 + d^k := add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg h _)
  unfold siteError
  field_simp [hn.ne']

theorem site_rates (h : 0 ≤ d) (hl : d^k < 1) :
    0 ≤ siteError d k ∧ siteError d k < 1/2 := by
  have h0 := pow_nonneg h k
  have hn : 0 < 1 + d^k := by linarith
  exact ⟨div_nonneg h0 hn.le, (div_lt_iff hn).mpr (by linarith)⟩

theorem block_rates (κ : Type) [Fintype κ] (h0 : 0 ≤ η) (h1 : η < 1/2) :
    0 ≤ blockError κ η ∧ blockError κ η < 1/2 := by
  have ha : 0 < 1 - 2 * η := by linarith
  have hb : 1 - 2 * η ≤ 1 := by linarith
  have hc := pow_le_one (Fintype.card κ) ha.le hb
  have hd := pow_pos ha (Fintype.card κ)
  unfold blockError
  constructor <;> linarith

theorem parity_moment (η : ℝ) (a : Cube κ) :
    ∑ b, flip (fun _ => η) a b * parity b =
      (1 - 2*η) ^ Fintype.card κ * parity a := by
  unfold flip parity
  rw [show (1 - 2*η) ^ Fintype.card κ = ∏ _ : κ, (1 - 2*η) by simp]
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i t => bit η (a i) t * signBit t)]
  apply prod_congr rfl
  intro i _
  cases a i <;> simp [Fintype.sum_bool, bit, signBit] <;> ring

theorem parity_channel (h0 : 0 ≤ η) (h1 : η < 1/2) (a : Cube κ) (g : Bool) :
    ∑ b, flip (fun _ => η) a b * (if parityBit b = g then 1 else 0) =
      bit (blockError κ η) (parityBit a) g := by
  have hi : ∀ b : Cube κ, (if parityBit b = g then (1 : ℝ) else 0) =
      (1 + parity b * signBit g) / 2 := by
    intro b
    rcases parity_values b with hb | hb <;> cases g <;> norm_num [parityBit, hb, signBit]
  have ht := (flip_law (p := fun _ : κ => η) (fun _ => ⟨h0, h1⟩)).2 a
  simp only [hi, ← mul_div_assoc, mul_add, mul_one, ← mul_assoc, ← sum_div,
    sum_add_distrib, ← sum_mul, ht, parity_moment]
  rcases parity_values a with ha | ha <;> cases g <;>
    norm_num [parityBit, ha, bit, blockError, signBit] <;> ring

def oneBlock (d : ℝ) (k : ℕ) (a b : Cube κ) : ℝ :=
  ∏ j, if a j = b j then 1 else d^k

theorem normalized_block (hd : 0 ≤ d) (k : ℕ) (a b : Cube κ) :
    (1 - siteError d k) ^ Fintype.card κ * oneBlock d k a b =
      flip (fun _ => siteError d k) a b := by
  unfold oneBlock flip
  rw [show (1 - siteError d k) ^ Fintype.card κ = ∏ _ : κ, (1 - siteError d k) by simp,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases hj : a j = b j <;> simp [hj, bit, site_odds hd]

def localGoal (k : ℕ) (s : Option Bool) : ℕ := if s = none then 0 else k

def centerWeight (η : ℝ) (s : Option Bool) (b : Cube κ) : ℝ :=
  match s with
  | none => if b = (fun _ => false) then 1 else 0
  | some g => (1 - η) ^ Fintype.card κ * (if parityBit b = g then 1 else 0)

theorem center_nonneg (h1 : η < 1/2) (s : Option Bool) (b : Cube κ) :
    0 ≤ centerWeight η s b := by
  cases s with
  | none => simp only [centerWeight]; split <;> simp
  | some g =>
    apply mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - η) _)
    split <;> simp

theorem block_sum (hd : 0 ≤ d) (hl : d^k < 1) (s : Option Bool) (a : Cube κ) :
    ∑ b, centerWeight (siteError d k) s b * oneBlock d (localGoal k s) a b =
      ∑ t, bit (blockError κ (siteError d k)) (parityBit a) t *
        (if s = none ∨ s = some t then 1 else 0) := by
  cases s with
  | none =>
    simp [centerWeight, oneBlock, localGoal, Fintype.sum_bool, bit]
    cases parityBit a <;> simp
  | some g =>
    have hs := site_rates hd hl
    simp only [centerWeight, localGoal, Option.some_ne_none, false_or, Option.some.injEq, if_false]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    rw [← parity_channel hs.1 hs.2 a g]
    apply sum_congr rfl
    intro b _
    rw [← normalized_block hd k a b]
    split <;> simp

end Block

section Columns
variable {ι κ Y : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype Y] {d drift : ℝ} {k : ℕ}

/-- General unnormalized product and general charge, including nonuniform goals. -/
def K (d : ℝ) (goals : ι → κ → ℕ) (b a : Blocks ι κ) : ℝ :=
  ∏ i, ∏ j, if a i j = b i j then 1 else d ^ goals i j

def charge (drift : ℝ) (goals : ι → κ → ℕ) : ℝ :=
  ∑ i, ∑ j, (goals i j : ℝ) / drift

def budgets (d drift : ℝ) (P : Blocks ι κ → Y → ℝ) : Set ℝ :=
  {b | ∃ (J : Type) (_ : Fintype J) (α : J → Y → ℝ) (g : J → ι → κ → ℕ)
      (center : J → Blocks ι κ),
    (∀ j y, 0 ≤ α j y) ∧
    (∀ a y, ∑ j, α j y * K d (g j) (center j) a = P a y) ∧
    ∀ a, ∑ y, ∑ j, α j y * K d (g j) (center j) a * charge drift (g j) ≤ b}

def L (d drift : ℝ) (P : Blocks ι κ → Y → ℝ) : ℝ := sInf (budgets d drift P)

theorem budgets_lower (hd : 0 ≤ d) (hw : 0 < drift) (P : Blocks ι κ → Y → ℝ) :
    BddBelow (budgets d drift P) := by
  refine ⟨0, ?_⟩
  rintro b ⟨J, inst, α, g, center, hα, _, hb⟩
  refine le_trans ?_ (hb (fun _ _ => false))
  refine sum_nonneg fun y _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hα j y) ?_) ?_
  · apply prod_nonneg
    intro i _
    apply prod_nonneg
    intro t _
    split
    · exact zero_le_one
    · exact pow_nonneg hd _
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) hw.le

def cellGoals (κ : Type) (k : ℕ) (s : Cell ι) : ι → κ → ℕ := fun i _ => localGoal k (s i)

def rate (κ : Type) [Fintype κ] (d : ℝ) (k : ℕ) : ι → ℝ :=
  fun _ => blockError κ (siteError d k)

def scale (κ : Type) [Fintype κ] (drift : ℝ) (k : ℕ) : ℝ :=
  (Fintype.card κ : ℝ) * (k / drift)

theorem charge_cell (κ : Type) [Fintype κ] (drift : ℝ) (k : ℕ) (s : Cell ι) :
    charge drift (cellGoals κ k s) = width s * scale κ drift k := by
  unfold charge width
  rw [← sum_boole, sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hi : s i = none <;> simp [cellGoals, localGoal, hi, scale]

def coefficient (d : ℝ) (k : ℕ) (θ : Cell ι → Y → ℝ) (s : Cell ι)
    (b : Blocks ι κ) (y : Y) : ℝ :=
  θ s y * ∏ i, centerWeight (siteError d k) (s i) (b i)

theorem cell_mass (hd : 0 ≤ d) (hl : d^k < 1) (θ : Cell ι → Y → ℝ)
    (s : Cell ι) (a : Blocks ι κ) (y : Y) :
    ∑ b, coefficient d k θ s b y * K d (cellGoals κ k s) b a =
      ∑ z, flip (rate κ d k) (parities a) z * (θ s y * hit s z) := by
  have hh : ∀ z : Cube ι, hit s z =
      ∏ i, (if s i = none ∨ s i = some (z i) then (1 : ℝ) else 0) := by
    intro z
    rw [Fintype.prod_boole]
    rfl
  have eq : (∑ b : Blocks ι κ, ∏ i, centerWeight (siteError d k) (s i) (b i) *
        oneBlock d (localGoal k (s i)) (a i) (b i)) =
      ∑ z, flip (rate κ d k) (parities a) z * hit s z := by
    simp_rw [hh, flip, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i b => centerWeight (siteError d k) (s i) b *
      oneBlock d (localGoal k (s i)) (a i) b)]
    simp_rw [fun i => block_sum hd hl (s i) (a i)]
    rw [Fintype.prod_sum]
    rfl
  calc
    _ = θ s y * (∑ z, flip (rate κ d k) (parities a) z * hit s z) := by
      rw [← eq, mul_sum]
      apply sum_congr rfl
      intro b _
      unfold coefficient
      rw [mul_assoc, prod_mul_distrib]
      rfl
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem column_mass (hd : 0 ≤ d) (hl : d^k < 1) (θ : Cell ι → Y → ℝ)
    (a : Blocks ι κ) (y : Y) :
    ∑ s, ∑ b, coefficient d k θ s b y * K d (cellGoals κ k s) b a =
      applyRows (flip (rate κ d k)) (mass θ) (parities a) y := by
  simp_rw [fun s => cell_mass hd hl θ s a y]
  rw [sum_comm]
  simp only [applyRows, mass, mul_sum]

theorem column_cost (hd : 0 ≤ d) (hl : d^k < 1) (θ : Cell ι → Y → ℝ)
    (a : Blocks ι κ) (drift : ℝ) :
    ∑ y, ∑ s, ∑ b, coefficient d k θ s b y * K d (cellGoals κ k s) b a *
      charge drift (cellGoals κ k s) =
    (∑ z, flip (rate κ d k) (parities a) z * cost θ z) * scale κ drift k := by
  simp_rw [← sum_mul, fun s y => cell_mass hd hl θ s a y, charge_cell]
  simp only [cost, mul_sum, sum_mul]
  rw [sum_comm (f := fun z y => ∑ s, flip (rate κ d k) (parities a) z *
    (θ s y * (hit s z * width s)) * scale κ drift k)]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  simp only [mul_assoc]

end Columns

section Transfer
variable {ι κ Y : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype Y] {d drift b β : ℝ} {k : ℕ} {Q : Cube ι → Y → ℝ}

theorem rate_valid (ι κ : Type) [Fintype κ] (hd : 0 ≤ d) (hl : d^k < 1) :
    Rates (ι := ι) (rate κ d k) := by
  have h := site_rates hd hl
  exact fun _ => block_rates κ h.1 h.2

theorem scale_nonneg (κ : Type) [Fintype κ] (hw : 0 < drift) (k : ℕ) :
    0 ≤ scale κ drift k := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) hw.le)

/-- Transfer an actual fractional table to a finite collection of physical columns. -/
theorem lift_table (κ : Type) [Fintype κ] [DecidableEq κ] (hd : 0 ≤ d)
    (hl : d^k < 1) (hw : 0 < drift) (hb : b ∈ feasible Q) :
    b * scale κ drift k ∈ budgets d drift
      (fun a : Blocks ι κ => applyRows (flip (rate κ d k)) Q (parities a)) := by
  obtain ⟨θ, ht, hm, hc⟩ := hb
  refine ⟨Cell ι × Blocks ι κ, inferInstance, fun j => coefficient d k θ j.1 j.2,
    fun j => cellGoals κ k j.1, Prod.snd, ?_, ?_, ?_⟩
  · intro j y
    exact mul_nonneg (ht j.1 y)
      (prod_nonneg fun _ _ => center_nonneg (site_rates hd hl).2 _ _)
  · intro a y
    rw [Fintype.sum_prod_type]
    simpa only [hm] using column_mass hd hl θ a y
  · intro a
    simp only [Fintype.sum_prod_type]
    rw [column_cost hd hl θ a drift]
    apply mul_le_mul_of_nonneg_right _ (scale_nonneg κ hw k)
    have hp := flip_law (rate_valid ι κ hd hl)
    calc
      _ ≤ ∑ z, flip (rate κ d k) (parities a) z * b :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hc z) (hp.1 _ _)
      _ = b := by rw [← sum_mul, hp.2, one_mul]

/-- Equation (9), including the outer infimum over all finite column tables. -/
theorem lift_F (κ : Type) [Fintype κ] [DecidableEq κ] (hd : 0 ≤ d)
    (hl : d^k < 1) (hw : 0 < drift) (hQ : Law Q) :
    L d drift (fun a : Blocks ι κ => applyRows (flip (rate κ d k)) Q (parities a)) ≤
      F Q * scale κ drift k := by
  let P := fun a : Blocks ι κ => applyRows (flip (rate κ d k)) Q (parities a)
  have aux : ∀ b ∈ feasible Q, L d drift P ≤ b * scale κ drift k :=
    fun _ hb => csInf_le (budgets_lower hd hw P) (lift_table κ hd hl hw hb)
  rcases (scale_nonneg κ hw k).eq_or_lt with hz | hp
  · obtain ⟨b, hb⟩ := feasible_nonempty hQ
    simpa only [← hz, mul_zero, P] using aux b hb
  · rw [← div_le_iff hp]
    exact le_csInf (feasible_nonempty hQ) fun b hb => (div_le_iff hp).mpr (aux b hb)

/-- No smoothing of the target law remains after applying the signed inverse. -/
theorem calibrated_columns (κ : Type) [Fintype κ] [DecidableEq κ] (hd : 0 ≤ d)
    (hl : d^k < 1) (hw : 0 < drift)
    (hc : Calibrated (flip (rate κ d k)) (invFlip (rate κ d k)) Q β) :
    L d drift (fun a : Blocks ι κ => Q (parities a)) ≤
      ((1-β) * F Q + β * Fintype.card ι) * scale κ drift k := by
  have h := lift_F κ hd hl hw hc.law
  rw [hc.recovers] at h
  exact h.trans (mul_le_mul_of_nonneg_right hc.price (scale_nonneg κ hw k))

/-- End-to-end column bound with only primitive rate and probability hypotheses. -/
theorem inverse_columns (κ : Type) [Fintype κ] [DecidableEq κ] (hd : 0 ≤ d)
    (hl : d^k < 1) (hw : 0 < drift) (hQ : Law Q)
    (l u : Y → ℝ) (band : ∀ x y, l y ≤ Q x y ∧ Q x y ≤ u y)
    (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (h : ∀ y, (gain (ι := ι) (rate κ d k) - 1) * ((u y - l y) / 2) ≤ β * l y) :
    L d drift (fun a : Blocks ι κ => Q (parities a)) ≤
      ((1-β) * F Q + β * Fintype.card ι) * scale κ drift k :=
  calibrated_columns κ hd hl hw (flip_calibrate (rate_valid ι κ hd hl) hQ l u band h0 h1 h)

end Transfer

/-! ## The common-support check

The elementary baseline allows a different one-step mismatch ratio at
each site. The same large integer goal is used at every site.
-/

theorem positive_columns {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Nonempty Y]
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i ∧ d i < 1) {Q : Cube ι → Y → ℝ}
    (hQ : Law Q) (hpos : ∀ x y, 0 < Q x y) :
    ∃ N : ℕ, 0 < N ∧ ∀ k ≥ N, ∃ α : Cube ι → Y → ℝ, (∀ z y, 0 < α z y) ∧
      ∀ x y, ∑ z, α z y * (∏ i, if x i = z i then 1 else (d i)^k) = Q x y := by
  obtain ⟨δ, hδ, hcal⟩ := positive_neighborhood hQ hpos
  choose n hn using fun i => exists_pow_lt_of_lt_one hδ (hd i).2
  refine ⟨univ.sup n + 1, Nat.succ_pos _, ?_⟩
  intro k hk
  let p := fun i => siteError (d i) k
  have hpow : ∀ i, (d i)^k < δ := by
    intro i
    have hnk : n i ≤ k :=
      (le_sup (f := n) (mem_univ i)).trans ((Nat.le_succ _).trans hk)
    exact (pow_le_pow_of_le_one (hd i).1 (hd i).2.le hnk).trans_lt (hn i)
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ δ := by
    intro i
    have ha := pow_nonneg (hd i).1 k
    have hb : 0 < 1 + (d i)^k := by linarith
    exact ⟨div_nonneg ha hb.le, (div_le_iff hb).mpr
      (by linarith [hpow i, mul_nonneg hδ.le ha])⟩
  obtain ⟨hc, ht⟩ := hcal p hp
  let c := ∏ i, (1 - p i)
  have hcp : 0 < c := by
    apply prod_pos
    intro i _
    refine sub_pos.mpr ((div_lt_iff (by linarith [pow_nonneg (hd i).1 k] :
      0 < 1 + (d i)^k)).mpr ?_)
    linarith
  have he : ∀ x z : Cube ι, c * (∏ i, if x i = z i then 1 else (d i)^k) = flip p x z := by
    intro x z
    dsimp only [c, flip]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : x i = z i
    · simp [bit, hi]
    · simp [bit, hi, p, site_odds (hd i).1]
  refine ⟨fun z y => c * applyRows (invFlip p) Q z y, fun z y => mul_pos hcp (ht z y), ?_⟩
  intro x y
  refine Eq.trans ?_ (congrFun (congrFun hc.recovers x) y)
  unfold applyRows
  apply sum_congr rfl
  intro z _
  rw [← he x z]
  ring

/-- One zero forces the entire output column to vanish for any feasible
finite table with strictly positive mismatch ratio. -/
theorem support_rigid {ι κ Y : Type} [Fintype ι] [Fintype κ] [Fintype Y]
    {P : Blocks ι κ → Y → ℝ} {d drift b : ℝ} (hd : 0 < d)
    (hb : b ∈ budgets d drift P) {a : Blocks ι κ} {y : Y} (hz : P a y = 0)
    (a' : Blocks ι κ) : P a' y = 0 := by
  obtain ⟨J, inst, α, g, center, hα, hm, _⟩ := hb
  have hk : ∀ j, 0 < K d (g j) (center j) a := by
    intro j
    apply prod_pos
    intro i _
    apply prod_pos
    intro t _
    split
    · exact zero_lt_one
    · exact pow_pos hd _
  have hzero : ∀ j, α j y = 0 := by
    intro j
    have h := single_le_sum (f := fun t => α t y * K d (g t) (center t) a)
      (fun t _ => mul_nonneg (hα t y) (hk t).le) (mem_univ j)
    rw [hm, hz] at h
    exact le_antisymm (le_of_mul_le_mul_right (by simpa using h :
      α j y * K d (g j) (center j) a ≤ 0 * K d (g j) (center j) a) (hk j)) (hα j y)
  rw [← hm]
  simp [hzero]

/-! ## Kernel dependency audit -/

#print axioms undo
#print axioms column_error
#print axioms inv_left
#print axioms inv_right
#print axioms inverse_norms
#print axioms small_gain
#print axioms transfer_table
#print axioms transfer_F
#print axioms calibrate
#print axioms Calibrated.additive
#print axioms flip_calibrate
#print axioms uniform_calibrate
#print axioms positive_neighborhood
#print axioms binary_exact
#print axioms binary_paper
#print axioms witness_obstruction
#print axioms binary_threshold
#print axioms parity_channel
#print axioms column_mass
#print axioms column_cost
#print axioms lift_table
#print axioms lift_F
#print axioms inverse_columns
#print axioms positive_columns
#print axioms support_rigid

end FlipPartition
