import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
For fixed early masses, the minimum read cost in (2) is attained at (3).
All sums use unconditional masses. No nonemptiness of the class set is needed.
-/

namespace Erasure

open Finset

variable {Y : Type} [Fintype Y] {e r : ℝ} {m c a : Y → ℝ}

/-- Interpolate in a box to realize a specified total. The first branch also
covers a box with no slack, including the empty product. -/
private theorem sum_between {l u : Y → ℝ} {s : ℝ} (hlu : ∀ y, l y ≤ u y)
    (hl : ∑ y, l y ≤ s) (hu : s ≤ ∑ y, u y) :
    ∃ t : Y → ℝ, (∀ y, l y ≤ t y ∧ t y ≤ u y) ∧ ∑ y, t y = s := by
  rcases hl.eq_or_lt with h | h
  · exact ⟨l, fun y => ⟨le_rfl, hlu y⟩, h⟩
  have hd : 0 < (∑ y, u y) - ∑ y, l y := sub_pos.mpr (h.trans_le hu)
  let p := (s - ∑ y, l y) / ((∑ y, u y) - ∑ y, l y)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr h.le) hd.le
  have hp1 : p ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hu _)
  refine ⟨fun y => l y + p * (u y - l y), ?_, ?_⟩
  · intro y
    have hy := sub_nonneg.mpr (hlu y)
    exact ⟨le_add_of_nonneg_right (mul_nonneg hp hy),
      (add_le_add_left (mul_le_of_le_one_left hy hp1) _).trans_eq (add_sub_cancel _ _)⟩
  · dsimp only [p]
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, div_mul_cancel₀ _ hd.ne', add_sub_cancel]

/-- Equation (3), with the feasible set and the objective of (2) explicit. -/
theorem sharp_fill (he : 0 ≤ e) (he1 : e ≤ 1) (hc : ∀ y, 0 ≤ c y)
    (ha : ∀ y, 0 ≤ a y ∧ a y ≤ m y) (hm : ∑ y, m y ≤ 1) :
    IsLeast {h : ℝ | ∃ t : Y → ℝ,
      (∀ y, 0 ≤ t y ∧ t y ≤ min (c y) (m y - (1 - e) * a y)) ∧
      (∑ y, max (t y) (e * a y)) ≤ e ∧ h = e - (∑ y, t y)}
      (max (∑ y, max (e * a y - c y) 0)
        (e - (∑ y, c y) + ∑ y, max (c y - m y + (1 - e) * a y) 0)) := by
  -- The upper probability bound is redundant in this fixed-a algebra.
  clear he1
  let l y := min (c y) (e * a y)
  let u y := min (c y) (m y - (1 - e) * a y)
  let b y := max (e * a y - c y) 0
  have hl : ∀ y, 0 ≤ l y := fun y => le_min (hc y) (mul_nonneg he (ha y).1)
  have hlu : ∀ y, l y ≤ u y := by
    intro y
    apply min_le_min_left
    rw [sub_mul, one_mul, le_sub_iff_add_le, add_sub_cancel]
    exact (ha y).2
  -- The initial fill l and the unavoidable shortfall b partition each commitment.
  have hpart : ∀ y, l y + b y = e * a y := by
    intro y
    symm
    apply (sub_eq_iff_eq_add').mp
    dsimp only [l, b]
    rw [← max_sub_sub_left, sub_self]
  have hbudget : (∑ y, l y) + ∑ y, b y ≤ e := by
    rw [← sum_add_distrib]
    simp_rw [hpart]
    rw [← mul_sum]
    exact mul_le_of_le_one_right he ((sum_le_sum (fun y _ => (ha y).2)).trans hm)
  -- Express the second term in (3) as the cost of filling all capacities.
  have hcap : e - (∑ y, c y) + (∑ y, max (c y - m y + (1 - e) * a y) 0) =
      e - ∑ y, u y := by
    have hdiff : ∀ y, max (c y - m y + (1 - e) * a y) 0 = c y - u y := by
      intro y
      dsimp only [u]
      rw [← max_sub_sub_left, sub_self, max_comm (0 : ℝ), sub_add_eq_add_sub,
        sub_sub_eq_add_sub]
    simp_rw [hdiff]
    rw [sum_sub_distrib, ← add_sub_assoc, sub_add_cancel]
  rw [hcap]
  constructor
  · -- Fill to the smaller of the two bounds on total completion.
    have hsum : ∑ y, l y ≤ ∑ y, u y := sum_le_sum (fun y _ => hlu y)
    have hlo : (∑ y, l y) ≤ e - max (∑ y, b y) (e - ∑ y, u y) :=
      le_sub_comm.mpr (max_le (le_sub_iff_add_le'.mpr hbudget) (sub_le_sub_left hsum e))
    obtain ⟨t, ht, htotal⟩ := sum_between hlu hlo (sub_le_comm.mpr (le_max_right _ _))
    refine ⟨t, fun y => ⟨(hl y).trans (ht y).1, (ht y).2⟩, ?_, ?_⟩
    · calc
        ∑ y, max (t y) (e * a y) ≤ ∑ y, (t y + b y) := by
          refine sum_le_sum fun y _ => max_le (le_add_of_nonneg_right (le_max_right _ _)) ?_
          exact (hpart y).symm.le.trans (add_le_add_right (ht y).1 _)
        _ ≤ e := by
          rw [sum_add_distrib, htotal]
          exact le_sub_iff_add_le.mp (sub_le_sub_left (le_max_left _ _) e)
    · rw [htotal, sub_sub_cancel]
  · -- Every feasible t pays both the unavoidable shortfall and the capacity bound.
    rintro h ⟨t, ht, hbudget_t, rfl⟩
    apply max_le
    · calc
        ∑ y, max (e * a y - c y) 0 ≤ ∑ y, (max (t y) (e * a y) - t y) := by
          refine sum_le_sum fun y _ => max_le ?_ (sub_nonneg.mpr (le_max_left _ _))
          exact sub_le_sub (le_max_right _ _) ((ht y).2.trans (min_le_left _ _))
        _ ≤ e - ∑ y, t y := by
          rw [sum_sub_distrib]
          exact sub_le_sub_right hbudget_t _
    · exact sub_le_sub_left (sum_le_sum (fun y _ => (ht y).2)) e

#print axioms sharp_fill

end Erasure
