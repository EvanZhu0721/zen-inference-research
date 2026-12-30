import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Instances.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two-stage composition and the interval test

Finite experiments carry their actual probability rows. The Boolean sign is
false for minus and true for plus. A second alphabet can depend on the first
letter. All charges are evaluated on the entire record, including erasures.
-/

noncomputable section
open Finset
namespace PeComp

/-- Null columns are allowed. -/
structure Table where
  A : Type
  [finite : Fintype A]
  row : Bool → A → ℝ
  nonneg (s i) : 0 ≤ row s i
  total (s) : ∑ i, row s i = 1

attribute [instance] Table.finite

variable (Φ : ℝ → ℝ)

def mass (m p : ℝ) := (m + p) / 2
def post (m p : ℝ) := (p - m) / (m + p)
def cell (m p : ℝ) := mass m p * Φ (post m p)

def price (E : Table) := ∑ i, cell Φ (E.row false i) (E.row true i)

def generator (t : ℝ) := (1 + t) / 2 * Φ ((t - 1) / (t + 1))

/-- The singular coefficient is specified explicitly, as in §9. -/
def fTerm (m p : ℝ) :=
  if m = 0 then p * (Φ 1 / 2) else m * generator Φ (p / m)

def fDiv (E : Table) := ∑ i, fTerm Φ (E.row false i) (E.row true i)

theorem fTerm_eq_cell {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) :
    fTerm Φ m p = cell Φ m p := by
  unfold fTerm cell mass post
  by_cases h : m = 0
  · subst m
    by_cases e : p = 0
    · simp [e]
    simp only [if_true, zero_add, sub_zero, div_self e]
    ring
  rw [if_neg h]
  have hs : 0 < m + p := add_pos_of_pos_of_nonneg (lt_of_le_of_ne hm (Ne.symm h)) hp
  have hd : p / m + 1 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (div_nonneg hp hm) one_pos)
  have hr : (p / m - 1) / (p / m + 1) = (p - m) / (m + p) := by
    rw [div_eq_div_iff hd hs.ne']
    have hpm := div_mul_cancel₀ p h
    linear_combination 2 * hpm
  unfold generator
  rw [hr, ← mul_assoc]
  congr 1
  field_simp [h]
  ring

theorem fDiv_eq_price (E : Table) : fDiv Φ E = price Φ E :=
  sum_congr rfl fun i _ => fTerm_eq_cell Φ (E.nonneg false i) (E.nonneg true i)

theorem post_mem {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) :
    post m p ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold post
  rcases (add_nonneg hm hp).eq_or_lt with he | hs
  · rw [← he, div_zero]
    constructor <;> linarith
  exact ⟨(le_div_iff hs).2 (by linarith), (div_le_iff hs).2 (by linarith)⟩

theorem mass_mul_post {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) :
    mass m p * post m p = (p - m) / 2 := by
  unfold mass post
  by_cases h : m + p = 0
  · rw [show p - m = 0 by linarith]
    simp
  field_simp [h]
  ring

theorem cell_of_centered (a x : ℝ) :
    cell Φ (a * (1 - x)) (a * (1 + x)) = a * Φ x := by
  unfold cell mass post
  rw [show a * (1 - x) + a * (1 + x) = 2 * a by ring,
      show a * (1 + x) - a * (1 - x) = x * (2 * a) by ring]
  by_cases ha : a = 0
  · simp [ha]
  rw [mul_div_cancel_right₀ x (mul_ne_zero two_ne_zero ha)]
  ring

/-- The zero multiplier convention holds even if the input column is null. -/
theorem cell_scale (r m p : ℝ) : cell Φ (r * m) (r * p) = r * cell Φ m p := by
  by_cases hr : r = 0
  · simp [hr, cell, mass]
  unfold cell mass post
  rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ hr]
  ring


/-! ## Conditional drift and the full record -/

/-- Equation (10), expressed first by multiplying the two rows. -/
def drift (x : ℝ) (E : Table) :=
  (∑ i, cell Φ ((1 - x) * E.row false i) ((1 + x) * E.row true i)) - Φ x

theorem updated_cell (x : ℝ) {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) :
    cell Φ ((1 - x) * m) ((1 + x) * p) =
    mass m p * (1 + x * post m p) * Φ ((x + post m p) / (1 + x * post m p)) := by
  have h := mass_mul_post hm hp
  have hs : (1 - x) * m + (1 + x) * p = 2 * mass m p * (1 + x * post m p) := by
    unfold mass at *
    linear_combination -2 * x * h
  have hd : (1 + x) * p - (1 - x) * m = 2 * mass m p * (x + post m p) := by
    unfold mass at *
    linear_combination -2 * h
  unfold cell
  unfold mass post at *
  rw [hs, hd]
  by_cases hz : 2 * ((m + p) / 2) = 0
  · rw [hz, show (m + p) / 2 = 0 by linarith]
    simp
  rw [mul_div_mul_left _ _ hz]
  ring

theorem drift_eq_update (x : ℝ) (E : Table) :
    drift Φ x E =
    (∑ i, let m := E.row false i
          let p := E.row true i
          mass m p * (1 + x * post m p) * Φ ((x + post m p) / (1 + x * post m p))) - Φ x := by
  unfold drift
  congr 1
  exact sum_congr rfl fun i _ => updated_cell Φ x (E.nonneg false i) (E.nonneg true i)

theorem drift_zero (hΦ : Φ 0 = 0) (E : Table) : drift Φ 0 E = price Φ E := by
  simp [drift, price, hΦ]

theorem drift_minus (E : Table) : drift Φ (-1) E = 0 := by
  have h (i : E.A) :
      cell Φ ((1 - -1) * E.row false i) ((1 + -1) * E.row true i) = E.row false i * Φ (-1) := by
    simpa [mul_comm] using cell_of_centered Φ (E.row false i) (-1)
  unfold drift
  simp only [h]
  rw [← sum_mul, E.total, one_mul, sub_self]

theorem drift_plus (E : Table) : drift Φ 1 E = 0 := by
  have h (i : E.A) :
      cell Φ ((1 - 1) * E.row false i) ((1 + 1) * E.row true i) = E.row true i * Φ 1 := by
    simpa [mul_comm] using cell_of_centered Φ (E.row true i) 1
  unfold drift
  simp only [h]
  rw [← sum_mul, E.total, one_mul, sub_self]

/-- Freshness given the sign and the first letter. -/
def joint (E : Table) (F : E.A → Table) : Table where
  A := Σ i, (F i).A
  row s z := E.row s z.1 * (F z.1).row s z.2
  nonneg s z := mul_nonneg (E.nonneg s z.1) ((F z.1).nonneg s z.2)
  total s := by
    rw [← univ_sigma_univ, sum_sigma]
    simp only [← mul_sum, Table.total, mul_one]

theorem branch_price {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) (F : Table) :
    (∑ j, cell Φ (m * F.row false j) (p * F.row true j)) =
    cell Φ m p + mass m p * drift Φ (post m p) F := by
  have ha := mass_mul_post hm hp
  have hn : mass m p * (1 - post m p) = m := by
    unfold mass at *
    linarith
  have ht : mass m p * (1 + post m p) = p := by
    unfold mass at *
    linarith
  unfold drift
  rw [mul_sub, mul_sum]
  have hs : cell Φ m p = mass m p * Φ (post m p) := rfl
  rw [hs, add_sub_cancel]
  apply sum_congr rfl
  intro j _
  rw [← cell_scale, ← mul_assoc, ← mul_assoc, hn, ht]

theorem price_joint (E : Table) (F : E.A → Table) :
    price Φ (joint E F) = price Φ E +
      ∑ i, mass (E.row false i) (E.row true i) *
        drift Φ (post (E.row false i) (E.row true i)) (F i) := by
  change (∑ z : Σ i, (F i).A, cell Φ (E.row false z.1 * (F z.1).row false z.2)
    (E.row true z.1 * (F z.1).row true z.2)) = _
  rw [← univ_sigma_univ, sum_sigma]
  unfold price
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => branch_price Φ (E.nonneg false i) (E.nonneg true i) (F i)


/-! ## Flagged erasure -/

def erase (E : Table) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : Table where
  A := Option E.A
  row s := fun
    | none => 1 - r
    | some i => r * E.row s i
  nonneg s i := by
    cases i with
    | none => exact sub_nonneg.mpr hr.2
    | some j => exact mul_nonneg hr.1 (E.nonneg s j)
  total s := by
    rw [Fintype.sum_option]
    change 1 - r + (∑ j, r * E.row s j) = 1
    rw [← mul_sum, E.total, mul_one, sub_add_cancel]

theorem price_erase (hΦ : Φ 0 = 0) (E : Table) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    price Φ (erase E r hr) = r * price Φ E := by
  have hn : cell Φ (1 - r) (1 - r) = 0 := by simp [cell, post, hΦ]
  unfold price
  erw [Fintype.sum_option (α := E.A)]
  change cell Φ (1 - r) (1 - r) +
    (∑ j, cell Φ (r * E.row false j) (r * E.row true j)) = _
  rw [hn, zero_add, mul_sum]
  exact sum_congr rfl fun _ _ => cell_scale Φ r _ _

theorem drift_erase (E : Table) (x : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    drift Φ x (erase E r hr) = r * drift Φ x E := by
  unfold drift
  erw [Fintype.sum_option (α := E.A)]
  change cell Φ ((1 - x) * (1 - r)) ((1 + x) * (1 - r)) +
    (∑ j, cell Φ ((1 - x) * (r * E.row false j)) ((1 + x) * (r * E.row true j))) - Φ x = _
  have hs (j : E.A) :
      cell Φ ((1 - x) * (r * E.row false j)) ((1 + x) * (r * E.row true j)) =
      r * cell Φ ((1 - x) * E.row false j) ((1 + x) * E.row true j) := by
    rw [mul_left_comm (1 - x), mul_left_comm (1 + x), cell_scale]
  rw [mul_comm (1 - x), mul_comm (1 + x), cell_of_centered]
  simp only [hs, ← mul_sum]
  ring

/-- A bound in (11) when both x and the price are nonzero. -/
def slope (x : ℝ) (E : Table) := (drift Φ x E - price Φ E) / (x * price Φ E)

theorem drift_of_slope {x : ℝ} (hx : x ≠ 0) {E : Table} (hp : 0 < price Φ E) :
    drift Φ x E = (1 + x * slope Φ x E) * price Φ E := by
  have he := div_mul_cancel₀ (drift Φ x E - price Φ E) (mul_ne_zero hx hp.ne')
  unfold slope
  linarith

theorem dilution_ratio {E : Table} {p : ℝ} (hp : 0 < p) (he : p ≤ price Φ E) :
    p / price Φ E ∈ Set.Icc (0 : ℝ) 1 := by
  have ht := hp.trans_le he
  exact ⟨div_nonneg hp.le ht.le, (div_le_iff ht).2 (by rwa [one_mul])⟩

def dilute (E : Table) (p : ℝ) (hp : 0 < p) (he : p ≤ price Φ E) :=
  erase E (p / price Φ E) (dilution_ratio Φ hp he)

theorem price_dilute (hΦ : Φ 0 = 0) {E : Table} {p : ℝ} (hp : 0 < p) (he : p ≤ price Φ E) :
    price Φ (dilute Φ E p hp he) = p := by
  unfold dilute
  rw [price_erase Φ hΦ, div_mul_cancel₀ _ (hp.trans_le he).ne']

theorem drift_dilute {E : Table} {p x : ℝ} (hp : 0 < p) (he : p ≤ price Φ E) (hx : x ≠ 0) :
    drift Φ x (dilute Φ E p hp he) = (1 + x * slope Φ x E) * p := by
  unfold dilute
  rw [drift_erase, drift_of_slope Φ hx (hp.trans_le he), mul_left_comm,
      div_mul_cancel₀ _ (hp.trans_le he).ne']


/-! ## The first purchase and the two bills -/

structure Opposite (x y : ℝ) : Prop where
  left : -1 ≤ x
  neg : x < 0
  pos : 0 < y
  right : y ≤ 1

def aMinus (x y : ℝ) := y / (y - x)
def aPlus (x y : ℝ) := -x / (y - x)

variable {x y : ℝ}

theorem weights (h : Opposite x y) :
    0 < aMinus x y ∧ 0 < aPlus x y ∧ aMinus x y + aPlus x y = 1 ∧
      aMinus x y * x = -(aPlus x y * y) := by
  have hd := sub_pos.mpr (h.neg.trans h.pos)
  unfold aMinus aPlus
  refine ⟨div_pos h.pos hd, div_pos (neg_pos.mpr h.neg) hd, ?_, ?_⟩
  · rw [← add_div, ← sub_eq_add_neg, div_self hd.ne']
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← neg_div]
    ring

def density (s : Bool) (x : ℝ) := if s then 1 + x else 1 - x

theorem density_nonneg (s : Bool) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ density s z := by
  cases s <;> simp [density] <;> linarith [hz.1, hz.2]

def first (h : Opposite x y) : Table where
  A := Bool
  row s i := if i then aPlus x y * density s y else aMinus x y * density s x
  nonneg s i := by
    obtain ⟨ha, hb, _⟩ := weights h
    cases i
    · exact mul_nonneg ha.le (density_nonneg s ⟨h.left, by linarith [h.neg]⟩)
    · exact mul_nonneg hb.le (density_nonneg s ⟨by linarith [h.pos], h.right⟩)
  total s := by
    obtain ⟨_, _, hs, hd⟩ := weights h
    rw [Fintype.sum_bool]
    cases s <;> simp only [density, if_true, Bool.false_eq_true, if_false] <;> linarith

theorem centered_coords {a : ℝ} (ha : 0 < a) (z : ℝ) :
    mass (a * (1 - z)) (a * (1 + z)) = a ∧ post (a * (1 - z)) (a * (1 + z)) = z := by
  unfold mass post
  constructor
  · ring
  · rw [show a * (1 - z) + a * (1 + z) = 2 * a by ring,
        show a * (1 + z) - a * (1 - z) = z * (2 * a) by ring,
        mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero ha.ne')]

theorem price_first (h : Opposite x y) :
    price Φ (first h) = aMinus x y * Φ x + aPlus x y * Φ y := by
  unfold price
  erw [Fintype.sum_bool]
  change cell Φ (aPlus x y * (1 - y)) (aPlus x y * (1 + y)) +
    cell Φ (aMinus x y * (1 - x)) (aMinus x y * (1 + x)) = _
  rw [cell_of_centered, cell_of_centered, add_comm]

/-- With Φ(0) = 0 these are two distinct supporting slopes at zero.
For a piecewise affine charge one may take the adjacent slopes. -/
theorem price_first_pos {l r : ℝ} (hlr : l < r)
    (hl : ∀ z ∈ Set.Icc (-1 : ℝ) 0, l * z ≤ Φ z)
    (hr : ∀ z ∈ Set.Icc (0 : ℝ) 1, r * z ≤ Φ z)
    (h : Opposite x y) : 0 < price Φ (first h) := by
  obtain ⟨ha, hb, _, hd⟩ := weights h
  rw [price_first]
  calc
    0 < aPlus x y * y * (r - l) := mul_pos (mul_pos hb h.pos) (sub_pos.mpr hlr)
    _ = aMinus x y * (l * x) + aPlus x y * (r * y) := by linear_combination -l * hd
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hl x ⟨h.left, h.neg.le⟩) ha.le)
      (mul_le_mul_of_nonneg_left (hr y ⟨h.pos.le, h.right⟩) hb.le)

def fork (L R : Table) (b : Bool) : Table := if b then R else L

theorem price_first_joint (h : Opposite x y) (L R : Table) :
    price Φ (joint (first h) (fork L R)) =
    price Φ (first h) + aMinus x y * drift Φ x L + aPlus x y * drift Φ y R := by
  obtain ⟨ha, hb, _⟩ := weights h
  obtain ⟨ma, pa⟩ := centered_coords ha x
  obtain ⟨mb, pb⟩ := centered_coords hb y
  rw [price_joint]
  erw [Fintype.sum_bool]
  change price Φ (first h) + (mass (aPlus x y * (1 - y)) (aPlus x y * (1 + y)) *
    drift Φ (post (aPlus x y * (1 - y)) (aPlus x y * (1 + y))) R +
    mass (aMinus x y * (1 - x)) (aMinus x y * (1 + x)) *
    drift Φ (post (aMinus x y * (1 - x)) (aMinus x y * (1 + x))) L) = _
  rw [ma, pa, mb, pb]
  ring

def bill (E : Table) (F : E.A → Table) (s : Bool) :=
  price Φ E + ∑ i, E.row s i * price Φ (F i)

theorem bill_first (h : Opposite x y) (L R : Table) (s : Bool) :
    bill Φ (first h) (fork L R) s = price Φ (first h) +
    (aPlus x y * density s y * price Φ R + aMinus x y * density s x * price Φ L) := by
  unfold bill
  erw [Fintype.sum_bool]
  rfl

theorem bill_flat (E : Table) (F : E.A → Table) {p : ℝ}
    (hf : ∀ i, price Φ (F i) = p) (s : Bool) :
    bill Φ E F s = price Φ E + p := by
  simp only [bill, hf, ← sum_mul, E.total, one_mul]


/-! ## Conflict certificates -/

/-- Exact excess for any common positive target up to the cheaper price. -/
theorem equalized_gap (h : Opposite x y) {L R : Table} {p : ℝ} (hp : 0 < p)
    (hl : p ≤ price Φ L) (hr : p ≤ price Φ R) :
    price Φ (joint (first h) (fork (dilute Φ L p hp hl) (dilute Φ R p hp hr))) -
      (price Φ (first h) + p) =
    p * aPlus x y * y * (slope Φ y R - slope Φ x L) := by
  obtain ⟨_, _, hs, hd⟩ := weights h
  rw [price_first_joint, drift_dilute Φ hp hl h.neg.ne, drift_dilute Φ hp hr h.pos.ne']
  linear_combination p * hs + p * slope Φ x L * hd

/-- Both conditional divergences coincide. The complete record strictly
exceeds the §9 bound and also the expected charge under either sign. -/
theorem conflict_record (hΦ : Φ 0 = 0) (h : Opposite x y) {L R : Table}
    (hl : 0 < price Φ L) (hr : 0 < price Φ R) (hc : slope Φ x L < slope Φ y R) :
    let p := min (price Φ L) (price Φ R)
    ∃ F : (first h).A → Table, (∀ i, fDiv Φ (F i) = p) ∧
      (∀ s, bill Φ (first h) F s = fDiv Φ (first h) + p) ∧
      fDiv Φ (joint (first h) F) - (fDiv Φ (first h) + p) =
        p * aPlus x y * y * (slope Φ y R - slope Φ x L) ∧
      fDiv Φ (first h) + p < fDiv Φ (joint (first h) F) := by
  let p := min (price Φ L) (price Φ R)
  have hp : 0 < p := lt_min hl hr
  have hL : p ≤ price Φ L := min_le_left _ _
  have hR : p ≤ price Φ R := min_le_right _ _
  let F := fork (dilute Φ L p hp hL) (dilute Φ R p hp hR)
  have hF (i : Bool) : price Φ (F i) = p := by
    cases i
    · exact price_dilute Φ hΦ hp hL
    · exact price_dilute Φ hΦ hp hR
  refine ⟨F, ?_⟩
  simp only [fDiv_eq_price]
  have hgap := equalized_gap Φ h hp hL hR
  refine ⟨hF, bill_flat Φ (first h) F hF, hgap, sub_pos.mp ?_⟩
  rw [show price Φ (joint (first h) F) - (price Φ (first h) + p) = _ from hgap]
  exact mul_pos (mul_pos (mul_pos hp (weights h).2.1) h.pos) (sub_pos.mpr hc)

/-- A bound for every common upper bound is equivalent to using the
largest second divergence. Each normalized first table has a letter. -/
def Composes : Prop :=
  ∀ (E : Table) (F : E.A → Table) (p : ℝ), (∀ i, fDiv Φ (F i) ≤ p) →
    fDiv Φ (joint E F) ≤ fDiv Φ E + p

def TwoBills : Prop :=
  ∀ (E : Table) (F : E.A → Table),
    price Φ (joint E F) ≤ max (bill Φ E F false) (bill Φ E F true)

theorem conflict_not_composes (hΦ : Φ 0 = 0) (h : Opposite x y) {L R : Table}
    (hl : 0 < price Φ L) (hr : 0 < price Φ R) (hc : slope Φ x L < slope Φ y R) :
    ¬ Composes Φ := by
  intro bound
  obtain ⟨F, hf, _, _, hs⟩ := conflict_record Φ hΦ h hl hr hc
  exact hs.not_le (bound (first h) F _ fun i => (hf i).le)

theorem twoBills_imply_composes (h : TwoBills Φ) : Composes Φ := by
  intro E F p hp
  simp only [fDiv_eq_price] at hp ⊢
  apply (h E F).trans
  have hb (s : Bool) : bill Φ E F s ≤ price Φ E + p := by
    apply add_le_add_left
    calc
      _ ≤ ∑ i, E.row s i * p :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i) (E.nonneg s i)
      _ = p := by rw [← sum_mul, E.total, one_mul]
  exact max_le (hb false) (hb true)


/-! ## Buying on a single reply, equation (12) -/

def stop : Table where
  A := Unit
  row _ _ := 1
  nonneg _ _ := zero_le_one
  total _ := by simp

theorem price_stop (hΦ : Φ 0 = 0) : price Φ stop = 0 := by
  change (∑ _ : Unit, cell Φ 1 1) = 0
  simp [cell, post, hΦ]

theorem drift_stop (x : ℝ) : drift Φ x stop = 0 := by
  change (∑ _ : Unit, cell Φ ((1 - x) * 1) ((1 + x) * 1)) - Φ x = 0
  simpa using sub_eq_zero.mpr (cell_of_centered Φ 1 x)

open Classical in
def onlyAt (E : Table) (i : E.A) (G : Table) (j : E.A) : Table :=
  if j = i then G else stop

theorem price_onlyAt (E : Table) (i : E.A) (G : Table) :
    price Φ (joint E (onlyAt E i G)) =
    price Φ E + mass (E.row false i) (E.row true i) *
      drift Φ (post (E.row false i) (E.row true i)) G := by
  classical
  rw [price_joint, sum_eq_single i]
  · simp [onlyAt]
  · intro j _ h
    simp [onlyAt, h, drift_stop]
  · simp

theorem bill_onlyAt (hΦ : Φ 0 = 0) (E : Table) (i : E.A) (G : Table) (s : Bool) :
    bill Φ E (onlyAt E i G) s = price Φ E + E.row s i * price Φ G := by
  classical
  unfold bill
  rw [sum_eq_single i]
  · simp [onlyAt]
  · intro j _ h
    simp [onlyAt, h, price_stop Φ hΦ]
  · simp

theorem one_reply (hΦ : Φ 0 = 0) (E : Table) (i : E.A) (G : Table) :
    let a := mass (E.row false i) (E.row true i)
    let z := post (E.row false i) (E.row true i)
    let b := bill Φ E (onlyAt E i G)
    (b true - b false) / 2 = a * z * price Φ G ∧
    price Φ (joint E (onlyAt E i G)) =
      (b false + b true) / 2 + a * (drift Φ z G - price Φ G) := by
  dsimp only
  rw [bill_onlyAt Φ hΦ, bill_onlyAt Φ hΦ, price_onlyAt,
      mass_mul_post (E.nonneg false i) (E.nonneg true i)]
  unfold mass
  constructor <;> ring


/-! ## The interval

X and I may be the finite knots and items, or arbitrary sets.
A needed positive-price item supplies both endpoint bounds at the poles.
-/

def Feasible (X : Set ℝ) (I : Set Table) : Prop :=
  ∃ c ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ X, ∀ E ∈ I,
    drift Φ x E ≤ (1 + c * x) * price Φ E

def Conflict (X : Set ℝ) (I : Set Table) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, Opposite x y ∧ ∃ L ∈ I, ∃ R ∈ I,
    0 < price Φ L ∧ 0 < price Φ R ∧ slope Φ x L < slope Φ y R

theorem lower_iff {E : Table} {c : ℝ} (hy : 0 < y) (hp : 0 < price Φ E) :
    drift Φ y E ≤ (1 + c * y) * price Φ E ↔ slope Φ y E ≤ c := by
  unfold slope
  rw [div_le_iff (mul_pos hy hp)]
  constructor <;> intro h <;> linarith

theorem upper_iff {E : Table} {c : ℝ} (hx : x < 0) (hp : 0 < price Φ E) :
    drift Φ x E ≤ (1 + c * x) * price Φ E ↔ c ≤ slope Φ x E := by
  unfold slope
  rw [le_div_iff_of_neg (mul_neg_of_neg_of_pos hx hp)]
  constructor <;> intro h <;> linarith

theorem pole_slopes {E : Table} (hp : 0 < price Φ E) :
    slope Φ 1 E = -1 ∧ slope Φ (-1) E = 1 := by
  simp [slope, drift_minus, drift_plus, hp.ne']

variable {X : Set ℝ} {I : Set Table}

theorem feasible_no_conflict (hf : Feasible Φ X I) : ¬ Conflict Φ X I := by
  obtain ⟨c, _, h⟩ := hf
  rintro ⟨x, hx, y, hy, ho, L, hl, R, hr, hL, hR, hs⟩
  have h₁ := (lower_iff Φ ho.pos hR).mp (h y hy R hr)
  have h₂ := (upper_iff Φ ho.neg hL).mp (h x hx L hl)
  exact hs.not_le (h₁.trans h₂)

/-- The sign restrictions on X and the poles matter. We allow zero prices
only when their own inequalities hold, independently of c. -/
theorem feasible_of_no_conflict (hΦ : Φ 0 = 0)
    (hX : X ⊆ Set.Icc (-1 : ℝ) 1) (hm : -1 ∈ X) (hp : 1 ∈ X)
    (hn : ∀ E ∈ I, 0 ≤ price Φ E)
    (hz : ∀ E ∈ I, price Φ E = 0 → ∀ x ∈ X, drift Φ x E ≤ 0)
    (h : ¬ Conflict Φ X I) : Feasible Φ X I := by
  by_cases hex : ∃ E ∈ I, 0 < price Φ E
  · obtain ⟨E, he, he'⟩ := hex
    let S := {l : ℝ | ∃ y ∈ X, 0 < y ∧ ∃ R ∈ I, 0 < price Φ R ∧ slope Φ y R = l}
    have hmin : -1 ∈ S := ⟨1, hp, one_pos, E, he, he', (pole_slopes Φ he').1⟩
    have upper (x : ℝ) (hx : x ∈ X) (hx' : x < 0) (L : Table) (hl : L ∈ I)
        (hL : 0 < price Φ L) : ∀ l ∈ S, l ≤ slope Φ x L := by
      rintro _ ⟨y, hy, hy', R, hr, hR, rfl⟩
      exact le_of_not_gt fun hc => h ⟨x, hx, y, hy,
        ⟨(hX hx).1, hx', hy', (hX hy).2⟩, L, hl, R, hr, hL, hR, hc⟩
    have hub := upper (-1) hm neg_one_lt_zero E he he'
    rw [(pole_slopes Φ he').2] at hub
    have hb : BddAbove S := ⟨1, fun _ => hub _⟩
    have hne : S.Nonempty := ⟨-1, hmin⟩
    refine ⟨sSup S, ⟨le_csSup hb hmin, csSup_le hne hub⟩, ?_⟩
    intro z hZ G hg
    rcases (hn G hg).eq_or_lt with heq | hg'
    · rw [← heq, mul_zero]
      exact hz G hg heq.symm z hZ
    rcases lt_trichotomy z 0 with hnz | rfl | hpz
    · exact (upper_iff Φ hnz hg').mpr (csSup_le hne (upper z hZ hnz G hg hg'))
    · simp [drift_zero Φ hΦ]
    · exact (lower_iff Φ hpz hg').mpr (le_csSup hb ⟨z, hZ, hpz, G, hg, hg', rfl⟩)
  · refine ⟨0, ⟨neg_one_lt_zero.le, zero_le_one⟩, ?_⟩
    intro z hZ G hg
    have heq := le_antisymm (le_of_not_gt fun h' => hex ⟨G, hg, h'⟩) (hn G hg)
    rw [heq, mul_zero]
    exact hz G hg heq z hZ

/-- In particular the finite test of §3.1, without any ordering or
nonemptiness hypothesis on the list of items. -/
theorem empty_iff_conflict (hΦ : Φ 0 = 0)
    (hX : X ⊆ Set.Icc (-1 : ℝ) 1) (hm : -1 ∈ X) (hp : 1 ∈ X)
    (hi : ∀ E ∈ I, 0 < price Φ E) :
    ¬ Feasible Φ X I ↔ Conflict Φ X I := by
  constructor
  · intro h
    exact of_not_not fun hc => h (feasible_of_no_conflict Φ hΦ hX hm hp
      (fun E he => (hi E he).le) (fun E he hz => ((hi E he).ne' hz).elim) hc)
  · exact fun hc hf => feasible_no_conflict Φ hf hc

theorem empty_refutes_composition (hΦ : Φ 0 = 0)
    (hX : X ⊆ Set.Icc (-1 : ℝ) 1) (hm : -1 ∈ X) (hp : 1 ∈ X)
    (hi : ∀ E ∈ I, 0 < price Φ E) (hempty : ¬ Feasible Φ X I) : ¬ Composes Φ := by
  obtain ⟨_, _, _, _, ho, _, _, _, _, hL, hR, hc⟩ :=
    (empty_iff_conflict Φ hΦ hX hm hp hi).mp hempty
  exact conflict_not_composes Φ hΦ ho hL hR hc


/-! ## Equivalence on all finite tables

No shape condition on Φ is needed. Composition itself excludes negative
prices and restricts what a zero-price purchase can do.
-/

theorem composes_nonneg (h : Composes Φ) (E : Table) : 0 ≤ price Φ E := by
  have ho : Opposite (-1) 1 := ⟨le_rfl, neg_one_lt_zero, one_pos, le_rfl⟩
  have hb := h (first ho) (fork E E) (fDiv Φ E) (by
    intro i
    change Bool at i
    cases i <;> exact le_rfl)
  rw [fDiv_eq_price, fDiv_eq_price, fDiv_eq_price, price_first_joint,
      drift_minus, drift_plus] at hb
  linarith

theorem composes_zero (hΦ : Φ 0 = 0) (h : Composes Φ) {E : Table}
    (he : price Φ E = 0) (hz : x ∈ Set.Icc (-1 : ℝ) 1) : drift Φ x E ≤ 0 := by
  have test (u v : ℝ) (ho : Opposite u v) (L R : Table)
      (hl : price Φ L = 0) (hr : price Φ R = 0) :
      aMinus u v * drift Φ u L + aPlus u v * drift Φ v R ≤ 0 := by
    have hb := h (first ho) (fork L R) 0 (by
      intro i
      rw [fDiv_eq_price]
      change Bool at i
      cases i
      · exact hl.le
      · exact hr.le)
    rw [fDiv_eq_price, fDiv_eq_price, price_first_joint] at hb
    linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have ho : Opposite x 1 := ⟨hz.1, hx, one_pos, le_rfl⟩
    have hb := test x 1 ho E stop he (price_stop Φ hΦ)
    rw [drift_stop, mul_zero, add_zero] at hb
    exact le_of_not_gt fun hd => (mul_pos (weights ho).1 hd).not_le hb
  · rw [drift_zero Φ hΦ, he]
  · have ho : Opposite (-1) x := ⟨le_rfl, neg_one_lt_zero, hx, hz.2⟩
    have hb := test (-1) x ho stop E (price_stop Φ hΦ) he
    rw [drift_stop, mul_zero, zero_add] at hb
    exact le_of_not_gt fun hd => (mul_pos (weights ho).2.1 hd).not_le hb

theorem composes_feasible (hΦ : Φ 0 = 0) (h : Composes Φ) :
    Feasible Φ (Set.Icc (-1) 1) Set.univ := by
  apply feasible_of_no_conflict Φ hΦ (Set.Subset.refl _)
    ⟨le_rfl, neg_one_lt_zero.le.trans zero_le_one⟩
    ⟨neg_one_lt_zero.le.trans zero_le_one, le_rfl⟩
    (fun E _ => composes_nonneg Φ h E) (fun _ _ he _ => composes_zero Φ hΦ h he)
  rintro ⟨_, _, _, _, ho, _, _, _, _, hL, hR, hc⟩
  exact conflict_not_composes Φ hΦ ho hL hR hc h

theorem reweight (c : ℝ) {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) :
    mass m p * (1 + c * post m p) = (1 - c) / 2 * m + (1 + c) / 2 * p := by
  have h := mass_mul_post hm hp
  unfold mass at *
  linear_combination c * h

theorem prior_bill (c : ℝ) (E : Table) (F : E.A → Table)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ G : Table, drift Φ x G ≤ (1 + c * x) * price Φ G) :
    price Φ (joint E F) ≤
      (1 - c) / 2 * bill Φ E F false + (1 + c) / 2 * bill Φ E F true := by
  rw [price_joint]
  have hi (i : E.A) :
      mass (E.row false i) (E.row true i) *
        drift Φ (post (E.row false i) (E.row true i)) (F i) ≤
      (1 - c) / 2 * (E.row false i * price Φ (F i)) +
        (1 + c) / 2 * (E.row true i * price Φ (F i)) := by
    have hm := E.nonneg false i
    have hp := E.nonneg true i
    have ha : 0 ≤ mass (E.row false i) (E.row true i) :=
      div_nonneg (add_nonneg hm hp) (by norm_num)
    apply (mul_le_mul_of_nonneg_left (h _ (post_mem hm hp) (F i)) ha).trans
    rw [← mul_assoc, reweight c hm hp, add_mul, mul_assoc, mul_assoc]
  apply (add_le_add_left (sum_le_sum (s := univ) (fun i _ => hi i)) (price Φ E)).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold bill
  exact le_of_eq (by ring)

theorem prior_le_max {c u v : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - c) / 2 * u + (1 + c) / 2 * v ≤ max u v := by
  rcases le_total u v with he | he
  · rw [max_eq_right he]
    linarith [mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr he)]
  · rw [max_eq_left he]
    linarith [mul_nonneg (show 0 ≤ 1 + c by linarith [hc.1]) (sub_nonneg.mpr he)]

theorem feasible_twoBills (hf : Feasible Φ (Set.Icc (-1) 1) Set.univ) :
    TwoBills Φ := by
  obtain ⟨c, hc, h⟩ := hf
  intro E F
  exact (prior_bill Φ c E F (fun x hx G => h x hx G (Set.mem_univ G))).trans (prior_le_max hc)

theorem composes_iff_interval (hΦ : Φ 0 = 0) :
    Composes Φ ↔ Feasible Φ (Set.Icc (-1) 1) Set.univ :=
  ⟨composes_feasible Φ hΦ, fun hf => twoBills_imply_composes Φ (feasible_twoBills Φ hf)⟩

theorem composes_iff_twoBills (hΦ : Φ 0 = 0) : Composes Φ ↔ TwoBills Φ :=
  ⟨fun h => feasible_twoBills Φ (composes_feasible Φ hΦ h), twoBills_imply_composes Φ⟩


/-! ## From full records to arbitrary finite output channels -/

/-- A shared stochastic kernel, independent of the sign. -/
def Garbles (E G : Table) : Prop :=
  ∃ K : E.A → G.A → ℝ, (∀ i j, 0 ≤ K i j) ∧ (∀ i, ∑ j, K i j = 1) ∧
    ∀ s j, G.row s j = ∑ i, E.row s i * K i j

/-- Finite Jensen in unnormalized row coordinates. -/
theorem cell_sum_le (hc : ConvexOn ℝ (Set.Icc (-1) 1) Φ)
    {α : Type} [Fintype α] {m p : α → ℝ} (hm : ∀ i, 0 ≤ m i) (hp : ∀ i, 0 ≤ p i) :
    cell Φ (∑ i, m i) (∑ i, p i) ≤ ∑ i, cell Φ (m i) (p i) := by
  let a := fun i => mass (m i) (p i)
  let z := fun i => post (m i) (p i)
  let A := ∑ i, a i
  let Z := post (∑ i, m i) (∑ i, p i)
  have ha (i) : 0 ≤ a i := div_nonneg (add_nonneg (hm i) (hp i)) (by norm_num)
  have hs : mass (∑ i, m i) (∑ i, p i) = A := by
    dsimp only [A, a, mass]
    rw [← sum_div, sum_add_distrib]
  have hz : ∑ i, a i * z i = A * Z := by
    dsimp only [z, a, Z]
    rw [← hs, mass_mul_post (sum_nonneg fun i _ => hm i) (sum_nonneg fun i _ => hp i)]
    simp only [fun i => mass_mul_post (hm i) (hp i), ← sum_div, sum_sub_distrib]
  unfold cell
  rw [hs]
  change A * Φ Z ≤ ∑ i, a i * Φ (z i)
  have hA : 0 ≤ A := sum_nonneg fun i _ => ha i
  rcases hA.eq_or_lt with h | h
  · have hi := (sum_eq_zero_iff_of_nonneg fun i _ => ha i).mp h.symm
    simp [← h, fun i => hi i (mem_univ i)]
  have hw : ∑ i, A⁻¹ * a i = 1 := by rw [← mul_sum, inv_mul_cancel h.ne']
  have hj := hc.map_sum_le (p := z) (fun i _ => mul_nonneg (inv_nonneg.mpr h.le) (ha i))
    hw (fun i _ => post_mem (hm i) (hp i))
  simp only [smul_eq_mul, mul_assoc, ← mul_sum, hz, inv_mul_cancel_left₀ h.ne'] at hj
  exact (mul_le_mul_of_nonneg_left hj h.le).trans_eq (mul_inv_cancel_left₀ h.ne' _)

/-- Incoming row weights m and p include the entire history. -/
def value (m p : ℝ) (E : Table) :=
  ∑ i, cell Φ (m * E.row false i) (p * E.row true i)

theorem value_garbles (hc : ConvexOn ℝ (Set.Icc (-1) 1) Φ)
    {E G : Table} (hg : Garbles E G) {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) :
    value Φ m p G ≤ value Φ m p E := by
  obtain ⟨K, hk, ht, he⟩ := hg
  have hi (j : G.A) :
      cell Φ (m * G.row false j) (p * G.row true j) ≤
        ∑ i, K i j * cell Φ (m * E.row false i) (p * E.row true i) := by
    rw [he, he, mul_sum, mul_sum]
    apply (cell_sum_le Φ hc
      (fun i => mul_nonneg hm (mul_nonneg (E.nonneg false i) (hk i j)))
      (fun i => mul_nonneg hp (mul_nonneg (E.nonneg true i) (hk i j)))).trans
    exact le_of_eq (sum_congr rfl fun i _ => by
      rw [← cell_scale, mul_comm (K i j), mul_comm (K i j), mul_assoc, mul_assoc])
  unfold value
  apply (sum_le_sum (s := univ) fun j _ => hi j).trans
  rw [sum_comm]
  simp only [← sum_mul, ht, one_mul, le_refl]


/-! ## Finite trees and the sequential bill (4) -/

def chargeNode (E : Table) (b : E.A → Bool → ℝ) (s : Bool) :=
  price Φ E + ∑ i, E.row s i * b i s

/-- A finite derivation supplies a strategy with the indicated output rows
and expected costs by sign. A one-letter purchase implements stopping for
free. A purchase with equal rows implements a free lottery. -/
inductive Runs (Φ : ℝ → ℝ) : Table → (Bool → ℝ) → Prop where
  | single (E : Table) : Runs Φ E (fun _ => price Φ E)
  | buy (E : Table) (F : E.A → Table) (b : E.A → Bool → ℝ)
      (sub : ∀ i, Runs Φ (F i) (b i)) : Runs Φ (joint E F) (chargeNode Φ E b)
  | report {E G : Table} {b : Bool → ℝ} (sub : Runs Φ E b) (hg : Garbles E G) :
      Runs Φ G b

def Sequential : Prop :=
  ∀ (G : Table) (b : Bool → ℝ), Runs Φ G b → price Φ G ≤ max (b false) (b true)

theorem free_lottery (hΦ : Φ 0 = 0) (E : Table) (he : E.row false = E.row true) :
    Runs Φ E (fun _ => 0) := by
  have hz : price Φ E = 0 := by simp [price, he, cell, post, hΦ]
  simpa only [hz] using Runs.single (Φ := Φ) E

theorem value_joint (m p : ℝ) (E : Table) (F : E.A → Table) :
    value Φ m p (joint E F) =
      ∑ i, value Φ (m * E.row false i) (p * E.row true i) (F i) := by
  change (∑ z : Σ i, (F i).A, cell Φ (m * (E.row false z.1 * (F z.1).row false z.2))
    (p * (E.row true z.1 * (F z.1).row true z.2))) = _
  rw [← univ_sigma_univ, sum_sigma]
  simp only [value, mul_assoc]

theorem value_single (c : ℝ)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ G : Table, drift Φ x G ≤ (1 + c * x) * price Φ G)
    (E : Table) {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) :
    value Φ m p E ≤ cell Φ m p +
      ((1 - c) / 2 * m * price Φ E + (1 + c) / 2 * p * price Φ E) := by
  unfold value
  rw [branch_price Φ hm hp, ← add_mul, ← reweight c hm hp, mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (h _ (post_mem hm hp) E)
    (div_nonneg (add_nonneg hm hp) (by norm_num))) _

/-- The invariant uses unnormalized likelihoods for both signs. At an
unreachable node both likelihoods may be zero. -/
theorem value_runs (hc : ConvexOn ℝ (Set.Icc (-1) 1) Φ) (c : ℝ)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ G : Table, drift Φ x G ≤ (1 + c * x) * price Φ G)
    {G : Table} {b : Bool → ℝ} (hr : Runs Φ G b)
    {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) :
    value Φ m p G ≤ cell Φ m p +
      ((1 - c) / 2 * m * b false + (1 + c) / 2 * p * b true) := by
  induction hr generalizing m p with
  | single E => exact value_single Φ c h E hm hp
  | report _ hg ih => exact (value_garbles Φ hc hg hm hp).trans (ih hm hp)
  | buy E F b _ ih =>
    rw [value_joint]
    have hs := sum_le_sum (s := univ) (fun i _ =>
      ih i (mul_nonneg hm (E.nonneg false i)) (mul_nonneg hp (E.nonneg true i)))
    apply hs.trans
    rw [sum_add_distrib, sum_add_distrib]
    apply (add_le_add_right (value_single Φ c h E hm hp) _).trans
    simp only [chargeNode, mul_assoc, ← mul_sum]
    exact le_of_eq (by ring)

theorem feasible_sequential (hΦ : Φ 0 = 0) (hc : ConvexOn ℝ (Set.Icc (-1) 1) Φ)
    (hf : Feasible Φ (Set.Icc (-1) 1) Set.univ) : Sequential Φ := by
  obtain ⟨c, hw, h⟩ := hf
  intro G b hr
  have hv := value_runs Φ hc c (fun x hx E => h x hx E (Set.mem_univ E)) hr one_pos.le one_pos.le
  have hz : cell Φ 1 1 = 0 := by simp [cell, post, hΦ]
  simp only [value, one_mul, hz, zero_add, mul_one] at hv
  exact hv.trans (prior_le_max hw)

theorem sequential_twoBills (h : Sequential Φ) : TwoBills Φ := by
  intro E F
  exact h _ _ (.buy E F (fun i _ => price Φ (F i)) (fun i => .single (F i)))

theorem composes_iff_sequential (hΦ : Φ 0 = 0) (hc : ConvexOn ℝ (Set.Icc (-1) 1) Φ) :
    Composes Φ ↔ Sequential Φ :=
  ⟨fun h => feasible_sequential Φ hΦ hc (composes_feasible Φ hΦ h),
    fun h => twoBills_imply_composes Φ (sequential_twoBills Φ h)⟩


/-! ## Maximum, convex generator and singular coefficient -/

theorem table_nonempty (E : Table) : (univ : Finset E.A).Nonempty := by
  by_contra hn
  have he := E.total false
  rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at he
  exact zero_ne_one he

theorem composes_iff_max :
    Composes Φ ↔ ∀ (E : Table) (F : E.A → Table),
      ∃ i, (∀ j, fDiv Φ (F j) ≤ fDiv Φ (F i)) ∧
        fDiv Φ (joint E F) ≤ fDiv Φ E + fDiv Φ (F i) := by
  constructor
  · intro h E F
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => fDiv Φ (F j)) (table_nonempty E)
    exact ⟨i, fun j => hi j (mem_univ j), h E F _ (fun j => hi j (mem_univ j))⟩
  · intro h E F p hp
    obtain ⟨i, _, hi⟩ := h E F
    exact hi.trans (add_le_add_left (hp i) _)

theorem generator_one (hΦ : Φ 0 = 0) : generator Φ 1 = 0 := by
  simp [generator, hΦ]

theorem generator_cell {t : ℝ} (ht : 0 ≤ t) : generator Φ t = cell Φ 1 t := by
  simpa [fTerm] using fTerm_eq_cell Φ zero_le_one ht

theorem generator_convex (hc : ConvexOn ℝ (Set.Icc (-1) 1) Φ) :
    ConvexOn ℝ (Set.Ici 0) (generator Φ) := by
  refine ⟨convex_Ici _, ?_⟩
  intro u hu v hv a b ha hb hs
  simp only [Set.mem_Ici] at hu hv
  simp only [smul_eq_mul, generator_cell Φ hu, generator_cell Φ hv,
    generator_cell Φ (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv))]
  let m : Bool → ℝ := fun s => if s then a else b
  let p : Bool → ℝ := fun s => if s then a * u else b * v
  have hm (s) : 0 ≤ m s := by cases s <;> simp [m, ha, hb]
  have hp (s) : 0 ≤ p s := by
    cases s
    · exact mul_nonneg hb hv
    · exact mul_nonneg ha hu
  have hi := cell_sum_le Φ hc hm hp
  have hscale (r z : ℝ) : cell Φ r (r * z) = r * cell Φ 1 z := by
    simpa using cell_scale Φ r 1 z
  simpa only [Fintype.sum_bool, m, p, if_true, Bool.false_eq_true, if_false, hs, hscale] using hi

open Filter Topology

/-- Right-end continuity identifies the stated singular coefficient with
the recession limit in the usual definition of an f-divergence. -/
theorem generator_recession (hc : ContinuousWithinAt Φ (Set.Icc (-1) 1) 1) :
    Tendsto (fun t => generator Φ t / t) atTop (𝓝 (Φ 1 / 2)) := by
  have hs : Tendsto (fun t : ℝ => 2 / (t + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hz : Tendsto (fun t : ℝ => (t - 1) / (t + 1)) atTop
      (𝓝[Set.Icc (-1 : ℝ) 1] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hl := hs.const_sub 1
      rw [sub_zero] at hl
      apply hl.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h := (add_pos_of_nonneg_of_pos ht one_pos).ne'
      field_simp [h]
      ring
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simpa only [post, add_comm (1 : ℝ) t] using post_mem zero_le_one ht
  have ht : Tendsto (fun t : ℝ => (1 + t⁻¹) / 2) atTop (𝓝 (1 / 2)) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1).div_const 2
  have hf := ht.mul (hc.tendsto.comp hz)
  rw [show (1 : ℝ) / 2 * Φ 1 = Φ 1 / 2 by ring] at hf
  apply hf.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht'
  have ht0 := (one_pos.trans_le ht').ne'
  simp only [Function.comp_apply, generator]
  field_simp [ht0]
  ring


/-! ## Stress test: dropping the positive-price condition

The hinge below has no strict kink at zero. Its two items on the actual
knots have prices zero and 1/4. The first item violates (11) even though
the positive-price slope test finds no conflicting pair.
-/

namespace ZeroPrice

def hinge (z : ℝ) := max 0 (z - 1 / 2)
def knots : Set ℝ := {-1, 0, 1 / 2, 1}
def freeItem := first (x := -1) (y := 1 / 2) ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
def reveal := first (x := -1) (y := 1) ⟨le_rfl, neg_one_lt_zero, one_pos, le_rfl⟩
def items : Set Table := {freeItem, reveal}

theorem hinge_convex : ConvexOn ℝ (Set.Icc (-1) 1) hinge := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ a b ha hb hs
  simp only [smul_eq_mul, hinge]
  refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _))
    (mul_nonneg hb (le_max_left _ _))) ?_
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  linarith

theorem freeItem_test :
    price hinge freeItem = 0 ∧ drift hinge (1 / 2) freeItem = 1 / 4 := by
  unfold price drift
  erw [Fintype.sum_bool, Fintype.sum_bool]
  have hr (s i : Bool) : freeItem.row s i =
      if i then aPlus (-1) (1/2) * density s (1/2) else aMinus (-1) (1/2) * density s (-1) :=
    rfl
  norm_num [hr, aMinus, aPlus, density, cell, mass, post, hinge]

theorem reveal_test (x : ℝ) :
    price hinge reveal = 1 / 4 ∧ drift hinge x reveal = (1 + x) * (1 / 4) - hinge x := by
  have hr (s i : Bool) : reveal.row s i =
      if i then aPlus (-1) 1 * density s 1 else aMinus (-1) 1 * density s (-1) := rfl
  have hp : cell hinge 0 (1 + x) = (1 + x) * (1 / 4) := by
    have h := cell_scale hinge (1 + x) 0 1
    rw [mul_zero, mul_one] at h
    rw [h]
    norm_num [cell, mass, post, hinge]
  have hm : cell hinge (1 - x) 0 = 0 := by
    have h := cell_scale hinge (1 - x) 1 0
    rw [mul_zero, mul_one] at h
    rw [h]
    norm_num [cell, mass, post, hinge]
  constructor
  · unfold price
    erw [Fintype.sum_bool]
    norm_num [hr, aMinus, aPlus, density, cell, mass, post, hinge]
  · unfold drift
    erw [Fintype.sum_bool]
    norm_num [hr, aMinus, aPlus, density, hp, hm]

theorem missed_by_positive_pairs :
    ¬ Feasible hinge knots items ∧ ¬ Conflict hinge knots items ∧ ¬ Composes hinge := by
  have hempty : ¬ Feasible hinge knots items := by
    rintro ⟨c, _, h⟩
    have ht := h (1 / 2) (by simp [knots]) freeItem (by simp [items])
    rw [freeItem_test.1, freeItem_test.2, mul_zero] at ht
    norm_num at ht
  refine ⟨hempty, ?_, ?_⟩
  · have hf : Feasible hinge knots {reveal} := by
      refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
      intro z _ G hg
      have he : G = reveal := hg
      rw [he, (reveal_test z).1, (reveal_test z).2, one_mul]
      exact sub_le_self _ (le_max_left _ _)
    have only (E : Table) (he : E ∈ items) (hp : 0 < price hinge E) : E = reveal := by
      rcases he with h | h
      · rw [h, freeItem_test.1] at hp
        exact (lt_irrefl _ hp).elim
      · exact h
    rintro ⟨u, hu, v, hv, ho, L, hl, R, hr, hL, hR, hs⟩
    exact feasible_no_conflict hinge hf
      ⟨u, hu, v, hv, ho, L, only L hl hL, R, only R hr hR, hL, hR, hs⟩
  · intro h
    have ht := composes_zero hinge (by norm_num [hinge]) h freeItem_test.1
      (x := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [freeItem_test.2] at ht
    norm_num at ht

end ZeroPrice


/-! ## Dependency audit -/

#print axioms fDiv_eq_price
#print axioms generator_convex
#print axioms generator_recession
#print axioms drift_eq_update
#print axioms price_joint
#print axioms price_dilute
#print axioms drift_dilute
#print axioms weights
#print axioms price_first_pos
#print axioms equalized_gap
#print axioms conflict_record
#print axioms one_reply
#print axioms empty_iff_conflict
#print axioms empty_refutes_composition
#print axioms composes_iff_max
#print axioms composes_iff_interval
#print axioms composes_iff_twoBills
#print axioms value_runs
#print axioms composes_iff_sequential
#print axioms ZeroPrice.missed_by_positive_pairs

end PeComp

end
