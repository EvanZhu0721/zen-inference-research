import Frame

/-!
Lower bounds for equation (5) of `monograph/derivations/zero-read.md`.
All masses are unconditional. The first two inequalities apply to any table.
-/

open Finset

namespace Matched

variable {Y : Type} [Fintype Y] {A : Y → ℝ} {x : ℝ}

section
variable {I J : Type} {P : I → J → Y → ℝ}

/-- At two cells, swapping the columns preserves the sum of the two
early-stop masses for each answer. Either pairing can bound that sum. -/
theorem Reserve.two_cell_bound (hx : Reserve P A x)
    (i i' : I) (j j' : J) (cost : Y → ℝ)
    (hcost : ∀ y, P i j y + P i' j' y ≤ cost y ∨ P i j' y + P i' j y ≤ cost y) :
    2 * (1 - x) ≤ ∑ y, cost y := by
  obtain ⟨_, r, c, _, _, cap, early⟩ := hx
  have lower := add_le_add (early i j) (early i' j')
  simp only [← sum_add_distrib] at lower
  rw [two_mul]
  refine lower.trans (sum_le_sum ?_)
  intro y _
  rcases hcost y with hd | hs
  · linarith only [hd, cap y i j, cap y i' j']
  · linarith only [hs, cap y i j', cap y i' j]

/-- Bound each row mass and column mass separately, using witnesses that
can vary by answer. Each cap has already paid the immediate mass once. -/
theorem Reserve.cross_bound (hx : Reserve P A x)
    (i : I) (j : J) (row : Y → I) (col : Y → J) :
    1 - x + (∑ y, A y) ≤ ∑ y, (P i (col y) y + P (row y) j y) := by
  obtain ⟨_, r, c, hr, hc, cap, early⟩ := hx
  have lower := add_le_add_right (early i j) (∑ y, A y)
  simp only [← sum_add_distrib] at lower
  refine lower.trans (sum_le_sum ?_)
  intro y _
  linarith only [cap y i (col y), cap y (row y) j, hr y (row y), hc y (col y)]

end

variable {v B : Option Y → Y → ℝ} {D : Option Y → Option Y → Y → ℝ}
    {a : Y} {h t u : ℝ}

/-- Every reserve pays at least the prescribed raw price, using just
the rectangle on `none` and `some a`. -/
theorem Frame.reserve_t_le (hf : Frame v B D a)
    (hx : Reserve (arranged v B D h t u) A x) : t ≤ x := by
  let cost (i : Option Y) (y : Y) := arranged v B D h t u i i y - t * D i i y
  have hk : (Fintype.card Y : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨a⟩).ne'
  have total (i : Option Y) : ∑ y, cost i y = 1 - t := by
    simp only [cost, arranged, add_sub_cancel_right, sum_add_distrib, ← mul_sum,
      hf.vsum, hf.bsum, sum_const, card_univ, nsmul_eq_mul, add_zero, mul_one]
    rw [mul_div_cancel₀ _ hk, div_mul_cancel₀ _ hk]
    ring
  have bound := hx.two_cell_bound none (some a) none (some a)
      (fun y => cost none y + cost (some a) y) (by
    intro y
    by_cases hy : y = a
    · subst y
      right
      apply le_of_eq
      simp only [cost, arranged, add_sub_cancel_right, hf.left, hf.right]
      ring
    · left
      simp only [cost, hf.top y hy, hf.bottom y hy, mul_zero, sub_zero, le_refl])
  rw [sum_add_distrib, total, total] at bound
  linarith only [bound]

/-- The two cells with zero signed and repair contributions for each answer
limit the early-stop mass at the origin. -/
theorem Frame.reserve_shift_le (hf : Frame v B D a)
    (hx : Reserve (arranged v B D h t u) A x) : u - h + (∑ y, A y) ≤ x := by
  have hk : (Fintype.card Y : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨a⟩).ne'
  have bound := hx.cross_bound none none some some
  simp only [arranged, hf.origin, hf.debt, hf.left, hf.right, hf.row, add_zero,
    add_right_neg, mul_zero, sum_add_distrib, ← mul_sum, hf.bsum, sum_const,
    card_univ, nsmul_eq_mul, mul_one, mul_div_cancel₀ _ hk] at bound
  linarith only [bound]

/-- Both lower bounds in (2) for the family (5), for every immediate allocation.
The numerical restrictions (1) are unnecessary for this implication. -/
theorem Frame.reserve_lower (hf : Frame v B D a)
    (hx : Reserve (arranged v B D h t u) A x) :
    t ≤ x ∧ u - h + (∑ y, A y) ≤ x :=
  ⟨hf.reserve_t_le hx, hf.reserve_shift_le hx⟩

end Matched

#print axioms Matched.Reserve.two_cell_bound
#print axioms Matched.Reserve.cross_bound
#print axioms Matched.Frame.reserve_t_le
#print axioms Matched.Frame.reserve_shift_le
#print axioms Matched.Frame.reserve_lower
