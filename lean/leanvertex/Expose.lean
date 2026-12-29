import Common
import Mathlib.Analysis.Convex.Extreme

/-!
# Forcing a common-marginal vertex

A constant price per output is a lower bound for every unit plan.
The surplus in a cell is split among exactly the outputs that must
avoid it. The resulting costs expose the prescribed support face.
-/

noncomputable section
open Finset
open scoped Classical

namespace Matched

variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]

/-- Complementarity for arbitrary output-dependent floors. No relation
between the marginals of different plans is needed here. -/
theorem plan_complementarity {v c : Y → I → J → ℝ} {a : Y → ℝ}
    (hn : ∀ y i j, 0 ≤ v y i j) (hm : ∀ y, ∑ i, ∑ j, v y i j = 1)
    (hc : ∀ y i j, a y ≤ c y i j) :
    (∑ y, a y) ≤ (∑ y, ∑ i, ∑ j, v y i j * c y i j) ∧
    ((∑ y, ∑ i, ∑ j, v y i j * c y i j) = ∑ y, a y ↔
      ∀ y i j, a y < c y i j → v y i j = 0) := by
  let gap (e : Y × I × J) :=
    v e.1 e.2.1 e.2.2 * (c e.1 e.2.1 e.2.2 - a e.1)
  have hg : ∀ e ∈ univ, 0 ≤ gap e := by
    rintro ⟨y, i, j⟩ _
    exact mul_nonneg (hn y i j) (sub_nonneg.mpr (hc y i j))
  have total : (∑ e, gap e) =
      (∑ y, ∑ i, ∑ j, v y i j * c y i j) - ∑ y, a y := by
    simp only [Fintype.sum_prod_type, gap, mul_sub, sum_sub_distrib,
      ← sum_mul, hm, one_mul]
  constructor
  · rw [← sub_nonneg, ← total]
    exact sum_nonneg hg
  · rw [← sub_eq_zero, ← total, sum_eq_zero_iff_of_nonneg hg]
    constructor
    · intro hz y i j hlt
      exact (mul_eq_zero.mp (hz (y, i, j) (mem_univ _))).resolve_right (sub_pos.mpr hlt).ne'
    · rintro hz ⟨y, i, j⟩ _
      change v y i j * (c y i j - a y) = 0
      rcases (hc y i j).eq_or_lt with he | hlt
      · rw [he, sub_self, mul_zero]
      · rw [hz y i j hlt, zero_mul]

/-- Clipping preserves a matrix whose entries lie in a common interval
of the form [a, a + a]. Neither minimum has to attain a. -/
theorem clipped_of_band [Nonempty I] [Nonempty J] {p : I → J → ℝ} {a : ℝ}
    (hl : ∀ i j, a ≤ p i j) (hu : ∀ i j, p i j ≤ a + a) :
    clipped p = p := by
  funext i j
  apply min_eq_left
  exact (hu i j).trans (add_le_add (le_inf' _ _ (fun t _ => hl i t))
    (le_inf' _ _ (fun s _ => hl s j)))

/-- The outputs that exclude an input pair from their supports. -/
def missingOutputs (w : Y → I → J → ℝ) (i : I) (j : J) : Finset Y :=
  univ.filter fun y => w y i j = 0

/-- Give every answer the same floor and split one more copy equally
among the missing outputs in that cell. -/
def exposingTable (w : Y → I → J → ℝ) (y : Y) (i : I) (j : J) : ℝ :=
  let a := 1 / ((Fintype.card Y : ℝ) + 1)
  a + if w y i j = 0 then a / (missingOutputs w i j).card else 0

variable {w : Y → I → J → ℝ}

/-- The strict excess identifies precisely the missing outputs. -/
theorem exposing_cell (i : I) (j : J) (h : ∃ y, w y i j = 0) :
    let k : ℝ := Fintype.card Y
    let p := exposingTable w
    (∑ y, p y i j) = 1 ∧
    ∀ y, 0 < p y i j ∧ 1 / (k + 1) ≤ p y i j ∧ p y i j ≤ 2 / (k + 1) ∧
      (1 / (k + 1) < p y i j ↔ w y i j = 0) := by
  let k : ℝ := Fintype.card Y
  let a := 1 / (k + 1)
  let m : ℝ := (missingOutputs w i j).card
  have hm : 1 ≤ m := by
    obtain ⟨y, hy⟩ := h
    have hs : 0 < (missingOutputs w i j).card :=
      card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
    change (1 : ℝ) ≤ ((missingOutputs w i j).card : ℝ)
    exact_mod_cast Nat.succ_le_of_lt hs
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have hk : 0 < k + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have ha : 0 < a := one_div_pos.mpr hk
  have hs : 0 < a / m := div_pos ha hm'
  have hs' : a / m ≤ a := div_le_self ha.le hm
  constructor
  · change (∑ y, (a + if w y i j = 0 then a / m else 0)) = 1
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, card_univ]
    change k * a + m * (a / m) = 1
    rw [mul_div_cancel₀ _ hm'.ne', ← add_one_mul, mul_div_cancel₀ _ hk.ne']
  · intro y
    change 0 < a + _ ∧ a ≤ a + _ ∧ a + _ ≤ 2 / (k + 1) ∧ (a < a + _ ↔ _)
    have two : (2 : ℝ) / (k + 1) = a + a := by
      rw [show (2 : ℝ) = 1 + 1 from one_add_one_eq_two.symm, add_div]
    rw [two]
    by_cases hy : w y i j = 0
    · simp only [if_pos hy]
      exact ⟨add_pos ha hs, le_add_of_nonneg_right hs.le, add_le_add_left hs' a,
        iff_of_true (lt_add_of_pos_right _ hs) hy⟩
    · simp only [if_neg hy, add_zero]
      exact ⟨ha, le_rfl, le_add_of_nonneg_right ha.le, iff_of_false (lt_irrefl _) hy⟩

private theorem floor_sum (Y : Type) [Fintype Y] :
    let k : ℝ := Fintype.card Y
    (∑ _y : Y, 1 / (k + 1)) = k / (k + 1) := by
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]

/-- The lower bound and the entire equality face. The reference array
w need not itself be feasible for this description of the face. -/
theorem exposing_complementarity (hz : ∀ i j, ∃ y, w y i j = 0)
    {v : Y → I → J → ℝ} (hv : Common v) :
    let k : ℝ := Fintype.card Y
    let p := exposingTable w
    k / (k + 1) ≤ (∑ y, ∑ i, ∑ j, v y i j * p y i j) ∧
    ((∑ y, ∑ i, ∑ j, v y i j * p y i j) = k / (k + 1) ↔
      ∀ y i j, w y i j = 0 → v y i j = 0) := by
  let k : ℝ := Fintype.card Y
  let a : Y → ℝ := fun _ => 1 / (k + 1)
  have floor (y : Y) (i : I) (j : J) : a y ≤ exposingTable w y i j :=
    ((exposing_cell i j (hz i j)).2 y).2.1
  have excess (y : Y) (i : I) (j : J) :
      a y < exposingTable w y i j ↔ w y i j = 0 :=
    ((exposing_cell i j (hz i j)).2 y).2.2.2
  have total : (∑ y, a y) = k / (k + 1) := floor_sum Y
  have h := plan_complementarity hv.1 hv.2.1 floor
  simp only [total, excess] at h
  exact h

theorem exposing_clipped [Nonempty I] [Nonempty J]
    (hz : ∀ i j, ∃ y, w y i j = 0) :
    (fun y => clipped (exposingTable w y)) = exposingTable w := by
  funext y
  apply clipped_of_band (fun i j => ((exposing_cell i j (hz i j)).2 y).2.1)
  intro i j
  rw [← add_div, one_add_one_eq_two]
  exact ((exposing_cell i j (hz i j)).2 y).2.2.1

/-- Direct interface for a caller with a support uniqueness proof. -/
theorem expose_of_support_unique (hw : Common w) (hz : ∀ i j, ∃ y, w y i j = 0)
    (hu : ∀ v, Common v → (∀ y i j, w y i j = 0 → v y i j = 0) → v = w) :
    let k : ℝ := Fintype.card Y
    let p := exposingTable w
    (∑ y, ∑ i, ∑ j, w y i j * p y i j) = k / (k + 1) ∧
    Tests p (k / (k + 1)) ∧
    ∀ v, Common v → ((∑ y, ∑ i, ∑ j, v y i j * p y i j) = k / (k + 1) ↔ v = w) := by
  have cost := (exposing_complementarity hz hw).2.mpr fun _ _ _ h => h
  refine ⟨cost, fun _ hv => (exposing_complementarity hz hv).1, ?_⟩
  intro v hv
  constructor
  · intro h
    exact hu v hv ((exposing_complementarity hz hv).2.mp h)
  · rintro rfl
    exact cost

section Vertices

variable [Nonempty I] [Nonempty J] [Nonempty Y]

/-- Choose one positive step valid at every coordinate. Zero entries of
v impose no bound. The cap of 1/2 leaves a positive residual mass. -/
private theorem common_scale {v : Y → I → J → ℝ} (hw : Common w) (hv : Common v)
    (hs : ∀ y i j, w y i j = 0 → v y i j = 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ y i j, t * v y i j ≤ w y i j := by
  let bound (e : Y × I × J) :=
    if v e.1 e.2.1 e.2.2 = 0 then (1 : ℝ) else w e.1 e.2.1 e.2.2 / v e.1 e.2.1 e.2.2
  have hb : 0 < univ.inf' univ_nonempty bound := by
    apply (lt_inf'_iff _).mpr
    rintro ⟨y, i, j⟩ _
    change 0 < if v y i j = 0 then 1 else w y i j / v y i j
    split
    · exact zero_lt_one
    · rename_i h
      exact div_pos ((hw.1 y i j).lt_of_ne (Ne.symm (mt (hs y i j) h)))
        ((hv.1 y i j).lt_of_ne (Ne.symm h))
  refine ⟨min (1 / 2) (univ.inf' univ_nonempty bound), lt_min (half_pos zero_lt_one) hb,
    (min_le_left _ _).trans_lt (half_lt_self zero_lt_one), ?_⟩
  intro y i j
  by_cases h : v y i j = 0
  · rw [h, mul_zero]
    exact hw.1 y i j
  · apply (le_div_iff ((hv.1 y i j).lt_of_ne (Ne.symm h))).mp
    have hi := inf'_le bound (mem_univ (y, i, j))
    simp only [bound, if_neg h] at hi
    exact (min_le_right _ _).trans hi

/-- Subtract a subplan of mass t and renormalize all outputs together. -/
private theorem common_remainder {v : Y → I → J → ℝ} (hw : Common w) (hv : Common v)
    {t : ℝ} (ht : t < 1) (hle : ∀ y i j, t * v y i j ≤ w y i j) :
    Common (fun y i j => (w y i j - t * v y i j) / (1 - t)) := by
  have hpos := sub_pos.mpr ht
  refine ⟨fun y i j => div_nonneg (sub_nonneg.mpr (hle y i j)) hpos.le, ?_, ?_, ?_⟩
  · intro y
    simp only [← sum_div, sum_sub_distrib, ← mul_sum, hw.2.1, hv.2.1,
      mul_one, div_self hpos.ne']
  · intro y z i
    simp only [← sum_div, sum_sub_distrib, ← mul_sum, hw.2.2.1 y z i, hv.2.2.1 y z i]
  · intro y z j
    simp only [← sum_div, sum_sub_distrib, ← mul_sum, hw.2.2.2 y z j, hv.2.2.2 y z j]

/-- A common-marginal family is extreme exactly when its zero pattern
determines it among feasible families. The forward direction extrapolates
from v through w to the normalized remainder. -/
theorem common_vertex_iff (hw : Common w) :
    w ∈ Set.extremePoints ℝ {v : Y → I → J → ℝ | Common v} ↔
    ∀ v, Common v → (∀ y i j, w y i j = 0 → v y i j = 0) → v = w := by
  constructor
  · intro he v hv hs
    obtain ⟨t, ht, ht', hle⟩ := common_scale hw hv hs
    have hpos := sub_pos.mpr ht'
    refine (he.2 hv (common_remainder hw hv ht' hle) ?_).1
    refine ⟨t, 1 - t, ht, hpos, add_sub_cancel _ _, ?_⟩
    funext y i j
    change t * v y i j + (1 - t) * ((w y i j - t * v y i j) / (1 - t)) = w y i j
    rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel]
  · intro hu
    refine ⟨hw, ?_⟩
    intro v hv u hu' hseg
    obtain ⟨a, b, ha, hb, _, he⟩ := hseg
    have hz (y : Y) (i : I) (j : J) (h : w y i j = 0) :
        v y i j = 0 ∧ u y i j = 0 := by
      have hsum : a * v y i j + b * u y i j = 0 := by rw [← h, ← he]; rfl
      have hv0 : a * v y i j = 0 := le_antisymm
        ((le_add_of_nonneg_right (mul_nonneg hb.le (hu'.1 y i j))).trans hsum.le)
        (mul_nonneg ha.le (hv.1 y i j))
      rw [hv0, zero_add] at hsum
      exact ⟨(mul_eq_zero.mp hv0).resolve_left ha.ne', (mul_eq_zero.mp hsum).resolve_left hb.ne'⟩
    exact ⟨hu v hv (fun y i j h => (hz y i j h).1), hu u hu' (fun y i j h => (hz y i j h).2)⟩

/-- A cell present in every plan of a vertex forces the point mass
there for every output. This is the trivial case in the text. -/
theorem vertex_shared_cell
    (he : w ∈ Set.extremePoints ℝ {v : Y → I → J → ℝ | Common v}) (i : I) (j : J) :
    (∀ y, w y i j ≠ 0) ↔ w = fun _ r s => if (r, s) = (i, j) then 1 else 0 := by
  constructor
  · intro h
    let d : Y → I → J → ℝ := fun _ r s => if (r, s) = (i, j) then 1 else 0
    have hd : Common d := by
      refine ⟨?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      · intro _ r s
        exact ite_nonneg zero_le_one le_rfl
      · intro y
        have hm : (∑ e : I × J, if e = (i, j) then (1 : ℝ) else 0) = 1 := by simp
        rw [Fintype.sum_prod_type] at hm
        exact hm
    symm
    apply (common_vertex_iff he.1).mp he d hd
    intro y r s hz
    apply if_neg
    rintro heq
    cases heq
    exact h y hz
  · intro h y
    simp [h]

/-- Every nontrivial vertex can be forced. The table is unchanged by
the very clipping operation used in the common-marginal theorem. -/
theorem expose_vertex
    (he : w ∈ Set.extremePoints ℝ {v : Y → I → J → ℝ | Common v})
    (hz : ∀ i j, ∃ y, w y i j = 0) :
    let k : ℝ := Fintype.card Y
    ∃ p : Y → I → J → ℝ,
      (∀ i j, ∑ y, p y i j = 1) ∧
      (∀ y i j, 0 < p y i j ∧ 1 / (k + 1) ≤ p y i j ∧ p y i j ≤ 2 / (k + 1)) ∧
      (fun y => clipped (p y)) = p ∧
      (∑ y, ∑ i, ∑ j, w y i j * p y i j) = k / (k + 1) ∧
      Tests p (k / (k + 1)) ∧
      ∀ v, Common v → ((∑ y, ∑ i, ∑ j, v y i j * p y i j) = k / (k + 1) ↔ v = w) := by
  have hw : Common w := he.1
  refine ⟨exposingTable w, fun i j => (exposing_cell i j (hz i j)).1, ?_,
    exposing_clipped hz, expose_of_support_unique hw hz ((common_vertex_iff hw).mp he)⟩
  intro y i j
  obtain ⟨hp, hl, hu, _⟩ := (exposing_cell i j (hz i j)).2 y
  exact ⟨hp, hl, hu⟩

/-- Converse at the stated floor. Even without an upper bound or a
clipping hypothesis, a unique attainer of the raw cost must be an
extreme point and must miss every cell for at least one output. -/
theorem forced_vertex {p : Y → I → J → ℝ} (hw : Common w)
    (hp : ∀ i j, ∑ y, p y i j = 1)
    (hl : ∀ y i j, 1 / ((Fintype.card Y : ℝ) + 1) ≤ p y i j)
    (hc : (∑ y, ∑ i, ∑ j, w y i j * p y i j) =
      (Fintype.card Y : ℝ) / ((Fintype.card Y : ℝ) + 1))
    (hu : ∀ v, Common v → (∑ y, ∑ i, ∑ j, v y i j * p y i j) =
      (Fintype.card Y : ℝ) / ((Fintype.card Y : ℝ) + 1) → v = w) :
    w ∈ Set.extremePoints ℝ {v : Y → I → J → ℝ | Common v} ∧
    ∀ i j, ∃ y, w y i j = 0 := by
  let k : ℝ := Fintype.card Y
  let a : Y → ℝ := fun _ => 1 / (k + 1)
  have total : (∑ y, a y) = k / (k + 1) := floor_sum Y
  have avoid := (plan_complementarity (a := a) hw.1 hw.2.1 hl).2.mp (hc.trans total.symm)
  constructor
  · apply (common_vertex_iff hw).mpr
    intro v hv hs
    apply hu v hv
    rw [← total]
    exact (plan_complementarity (a := a) hv.1 hv.2.1 hl).2.mpr
      fun y i j h => hs y i j (avoid y i j h)
  · intro i j
    by_contra h
    have he (y : Y) : p y i j = a y := by
      apply le_antisymm _ (hl y i j)
      exact le_of_not_gt fun ht => h ⟨y, avoid y i j ht⟩
    have hsum := hp i j
    simp only [he, total] at hsum
    have hk : 0 < k + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    exact ((div_lt_one hk).mpr (lt_add_of_pos_right k zero_lt_one)).ne hsum

end Vertices

#print axioms plan_complementarity
#print axioms clipped_of_band
#print axioms exposing_cell
#print axioms exposing_complementarity
#print axioms exposing_clipped
#print axioms expose_of_support_unique
#print axioms common_vertex_iff
#print axioms vertex_shared_cell
#print axioms expose_vertex
#print axioms forced_vertex

end Matched
