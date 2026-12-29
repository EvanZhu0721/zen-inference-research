import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose

/-!
Eliminate the two leaf flows in monograph/checks/commitment.py, keeping
both a and t fixed. Each class may have its own finite leaf type.
-/

namespace Erasure

open Finset

/-- Split common leaves proportionally between two specified totals. -/
private theorem split_common {Z : Type} [Fintype Z] {q : Z → ℝ} {F G : ℝ}
    (hq : ∀ z, 0 ≤ q z) (hF : 0 ≤ F) (hG : 0 ≤ G) (h : F + G ≤ ∑ z, q z) :
    ∃ f g : Z → ℝ, (∀ z, 0 ≤ f z ∧ 0 ≤ g z ∧ f z + g z ≤ q z) ∧
      (∑ z, f z) = F ∧ (∑ z, g z) = G := by
  have hn : 0 ≤ ∑ z, q z := sum_nonneg fun z _ => hq z
  rcases hn.eq_or_lt with hz | hp
  · have hF0 := le_antisymm ((le_add_of_nonneg_right hG).trans (h.trans hz.ge)) hF
    have hG0 := le_antisymm ((le_add_of_nonneg_left hF).trans (h.trans hz.ge)) hG
    refine ⟨fun _ => 0, fun _ => 0, fun z => ⟨le_rfl, le_rfl, ?_⟩, ?_, ?_⟩
    · simpa using hq z
    · simp [hF0]
    · simp [hG0]
  · let Q := ∑ z, q z
    refine ⟨fun z => F / Q * q z, fun z => G / Q * q z, ?_, ?_, ?_⟩
    · intro z
      refine ⟨mul_nonneg (div_nonneg hF hn) (hq z), mul_nonneg (div_nonneg hG hn) (hq z), ?_⟩
      rw [← add_mul, ← add_div]
      exact mul_le_of_le_one_left (hq z) ((div_le_one hp).mpr h)
    · rw [← mul_sum, div_mul_cancel₀ _ hp.ne']
    · rw [← mul_sum, div_mul_cancel₀ _ hp.ne']

private theorem residual_iff {a t m e : ℝ} :
    t ≤ m - (1 - e) * a ↔ a + t ≤ m + e * a := by
  rw [sub_mul, one_mul, le_sub_iff_add_le, ← add_sub_assoc, sub_le_iff_le_add, add_comm t a]

variable {Y : Type} [Fintype Y] {e r : ℝ} {m c a : Y → ℝ}
variable {I : Type} [Fintype I] [Nonempty I] {Z : Y → Type} [∀ y, Fintype (Z y)]

/-- Exact projection of the nonnegative f,g program onto (a,t). On erasure,
f follows a commitment and g comes from the paths that waited. The minimum
over inputs is taken *after* summation for m and *before* summation for c. -/
theorem history_iff (P : I → (y : Y) → Z y → ℝ) (he : 0 ≤ e)
    (hP : ∀ i y z, 0 ≤ P i y z) (a t : Y → ℝ) :
    let m y := univ.inf' univ_nonempty (fun i => ∑ z, P i y z)
    let c y := ∑ z, univ.inf' univ_nonempty (fun i => P i y z)
    (∃ f g : (y : Y) → Z y → ℝ,
      (∀ y, 0 ≤ a y) ∧
      (∀ y z, 0 ≤ f y z ∧ 0 ≤ g y z) ∧
      (∀ y, ∑ z, f y z ≤ e * a y) ∧
      (∑ y, e * a y) + (∑ y, ∑ z, g y z) ≤ e ∧
      (∀ i y, a y + (∑ z, g y z) ≤ ∑ z, P i y z) ∧
      (∀ i y z, f y z + g y z ≤ P i y z) ∧
      (∀ y, t y = ∑ z, (f y z + g y z))) ↔
    (∀ y, 0 ≤ a y ∧ a y ≤ m y) ∧
    (∀ y, 0 ≤ t y ∧ t y ≤ min (c y) (m y - (1 - e) * a y)) ∧
    (∑ y, max (t y) (e * a y)) ≤ e := by
  intro m c
  constructor
  · rintro ⟨f, g, ha, hfg, hf, hbudget, hrow, hleaf, ht⟩
    have hg (y : Y) : 0 ≤ ∑ z, g y z := sum_nonneg fun z _ => (hfg y z).2
    have hclass (y : Y) : a y + (∑ z, g y z) ≤ m y :=
      le_inf' _ _ fun i _ => hrow i y
    have hbound (y : Y) : t y ≤ e * a y + ∑ z, g y z := by
      rw [ht y, sum_add_distrib]
      exact add_le_add_right (hf y) _
    refine ⟨fun y => ⟨ha y, (le_add_of_nonneg_right (hg y)).trans (hclass y)⟩, ?_, ?_⟩
    · intro y
      refine ⟨?_, le_min ?_ (residual_iff.mpr ?_)⟩
      · rw [ht y]
        exact sum_nonneg fun z _ => add_nonneg (hfg y z).1 (hfg y z).2
      · rw [ht y]
        exact sum_le_sum fun z _ => le_inf' _ _ fun i _ => hleaf i y z
      · calc
          a y + t y ≤ a y + (e * a y + ∑ z, g y z) := add_le_add_left (hbound y) _
          _ = a y + (∑ z, g y z) + e * a y := by rw [add_comm (e * a y), add_assoc]
          _ ≤ m y + e * a y := add_le_add_right (hclass y) _
    · rw [← sum_add_distrib] at hbudget
      exact (sum_le_sum fun y _ => max_le (hbound y) (le_add_of_nonneg_right (hg y))).trans hbudget
  · rintro ⟨ha, ht, hbudget⟩
    -- Give commitments priority. The required waiting mass G is then minimal.
    let F y := min (t y) (e * a y)
    let G y := max (t y) (e * a y) - e * a y
    have htotal (y : Y) : F y + G y = t y := by
      dsimp only [F, G]
      rw [← add_sub_assoc, min_add_max, add_sub_cancel_right]
    have hclass (y : Y) : a y + G y ≤ m y := by
      dsimp only [G]
      rw [← add_sub_assoc, sub_le_iff_le_add, ← max_add_add_left]
      exact max_le (residual_iff.mp ((ht y).2.trans (min_le_right _ _)))
        (add_le_add_right (ha y).2 _)
    let q (y : Y) (z : Z y) := univ.inf' univ_nonempty (fun i => P i y z)
    have hsplit (y : Y) :
        ∃ f g : Z y → ℝ, (∀ z, 0 ≤ f z ∧ 0 ≤ g z ∧ f z + g z ≤ q y z) ∧
          (∑ z, f z) = F y ∧ (∑ z, g z) = G y :=
      split_common (fun z => le_inf' _ _ fun i _ => hP i y z)
        (le_min (ht y).1 (mul_nonneg he (ha y).1))
        (sub_nonneg.mpr (le_max_right _ _))
        ((htotal y).le.trans ((ht y).2.trans (min_le_left _ _)))
    choose f g hfg hf hg using hsplit
    refine ⟨f, g, fun y => (ha y).1, fun y z => ⟨(hfg y z).1, (hfg y z).2.1⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      rw [hf y]
      exact min_le_right _ _
    · rw [← sum_add_distrib]
      simp_rw [hg, G, add_sub_cancel]
      exact hbudget
    · intro i y
      rw [hg y]
      exact (hclass y).trans (inf'_le (fun j => ∑ z, P j y z) (mem_univ i))
    · intro i y z
      exact (hfg y z).2.2.trans (inf'_le (fun j => P j y z) (mem_univ i))
    · intro y
      rw [sum_add_distrib, hf y, hg y, htotal]

/-- Subprobability rows supply the bounds required by the fixed-a problem. -/
theorem history_bounds (P : I → (y : Y) → Z y → ℝ) (hP : ∀ i y z, 0 ≤ P i y z)
    (hrow : ∀ i, (∑ y, ∑ z, P i y z) ≤ 1) :
    let m y := univ.inf' univ_nonempty (fun i => ∑ z, P i y z)
    let c y := ∑ z, univ.inf' univ_nonempty (fun i => P i y z)
    (∀ y, 0 ≤ c y ∧ c y ≤ m y) ∧ (∑ y, m y) ≤ 1 := by
  intro m c
  constructor
  · intro y
    constructor
    · exact sum_nonneg fun z _ => le_inf' _ _ fun i _ => hP i y z
    · exact le_inf' _ _ fun i _ =>
        sum_le_sum fun z _ => inf'_le (fun j => P j y z) (mem_univ i)
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact (sum_le_sum fun y _ =>
      inf'_le (fun j => ∑ z, P j y z) (mem_univ i)).trans (hrow i)

/-- The two orders of taking minima and summing agree for a single leaf. -/
theorem single_leaf_eq (P : I → (y : Y) → Z y → ℝ) (y : Y) [Unique (Z y)] :
    (∑ z, univ.inf' univ_nonempty (fun i => P i y z)) =
      univ.inf' univ_nonempty (fun i => ∑ z, P i y z) := by
  simp only [Fintype.sum_unique]

/-- With one input, one class and one leaf of mass one, (2) admits t = 0
even for a = 1. This violates the floor imposed by immediate completion. -/
theorem singleton_gap (he : 0 < e) :
    let P : Unit → Unit → Unit → ℝ := fun _ _ _ => 1
    let m y := univ.inf' univ_nonempty (fun i => ∑ z, P i y z)
    let c y := ∑ z, univ.inf' univ_nonempty (fun i => P i y z)
    let a : Unit → ℝ := fun _ => 1
    let t : Unit → ℝ := fun _ => 0
    (∀ i, (∑ y, ∑ z, P i y z) = 1) ∧
    (∀ y, 0 ≤ a y ∧ a y ≤ m y) ∧
    (∀ y, 0 ≤ t y ∧ t y ≤ min (c y) (m y - (1 - e) * a y)) ∧
    (∑ y, max (t y) (e * a y)) ≤ e ∧
    (∃ y, c y = m y ∧ t y < e * a y) := by
  simp [univ_unique, inf'_singleton, sub_sub_cancel, le_min_iff, he, he.le]

/-- If a class with c = m misses its forced-completion floor, then a feasible
strict improvement exists at the same a. Thus each minimizer meets all such
floors, in particular the ones for classes consisting of a single leaf. -/
theorem improve_forced {t : Y → ℝ} (he1 : e ≤ 1)
    (ha : ∀ y, 0 ≤ a y ∧ a y ≤ m y)
    (ht : ∀ y, 0 ≤ t y ∧ t y ≤ min (c y) (m y - (1 - e) * a y))
    (hb : (∑ y, max (t y) (e * a y)) ≤ e)
    (hmiss : ∃ y, c y = m y ∧ t y < e * a y) :
    ∃ v : Y → ℝ, (∀ y, 0 ≤ v y ∧ v y ≤ min (c y) (m y - (1 - e) * a y)) ∧
      (∑ y, max (v y) (e * a y)) ≤ e ∧
      (∀ y, c y = m y → e * a y ≤ v y) ∧ e - (∑ y, v y) < e - (∑ y, t y) := by
  let v y := max (t y) (min (c y) (e * a y))
  have htv (y : Y) : t y ≤ v y := le_max_left _ _
  have hfloor (y : Y) (hy : c y = m y) : e * a y ≤ v y := by
    have hle : e * a y ≤ c y := by
      rw [hy]
      exact (mul_le_of_le_one_left (ha y).1 he1).trans (ha y).2
    exact (le_min hle le_rfl).trans (le_max_right _ _)
  refine ⟨v, ?_, ?_, hfloor, ?_⟩
  · intro y
    refine ⟨(ht y).1.trans (htv y), max_le (ht y).2 (min_le_min_left _ ?_)⟩
    rw [sub_mul, one_mul, le_sub_iff_add_le, add_sub_cancel]
    exact (ha y).2
  · refine (sum_le_sum ?_).trans hb
    intro y _
    exact max_le (max_le (le_max_left _ _) ((min_le_right _ _).trans (le_max_right _ _)))
      (le_max_right _ _)
  · obtain ⟨y, hy, hlt⟩ := hmiss
    exact sub_lt_sub_left (sum_lt_sum (fun x _ => htv x)
      ⟨y, mem_univ y, hlt.trans_le (hfloor y hy)⟩) e

#print axioms history_iff
#print axioms history_bounds
#print axioms single_leaf_eq
#print axioms singleton_gap
#print axioms improve_forced

end Erasure
