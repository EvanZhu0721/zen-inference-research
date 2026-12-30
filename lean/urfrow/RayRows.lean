import RayDefs

/-!
# One varying child of a finite gate

In every summand the varying coordinate occurs either once or not at all.
The two possibilities are determined by membership in the product index set.
Erasing a factor works even when the factor is zero.
-/

namespace Unread
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

namespace RayRows

private theorem prod_without {i : I} {l m : I → V}
    (agree : ∀ j, j ≠ i → l j = m j) (s : Finset I) (y : Bits I) :
    (∏ j ∈ s.erase i, l j (y j)) = ∏ j ∈ s.erase i, m j (y j) := by
  refine prod_congr rfl ?_
  intro j hj
  rw [agree j (mem_erase.mp hj).1]

/-- Covers both the full product and a product missing a different child. -/
private theorem split_term {i : I} {m l r : I → V} {a b : ℝ}
    (h : Slice i m l r a b) {s : Finset I} (hi : i ∈ s) (y : Bits I) (c : ℝ) :
    c * (∏ j ∈ s, m j (y j)) =
      a * (c * ∏ j ∈ s, l j (y j)) + b * (c * ∏ j ∈ s, r j (y j)) := by
  rw [← mul_prod_erase s (fun j => m j (y j)) hi,
      ← mul_prod_erase s (fun j => l j (y j)) hi,
      ← mul_prod_erase s (fun j => r j (y j)) hi,
      prod_without h.left s y, prod_without h.right s y, h.change]
  simp only [combination, add_mul, mul_add, mul_assoc]
  rw [mul_left_comm c a, mul_left_comm c b]

/-- The outside coefficients depend only on the other children. -/
theorem coef_congr (w : Law I) (b : Bool) {i : I} {l m : I → V}
    (agree : ∀ j, j ≠ i → l j = m j) :
    coef w l b i = coef w m b i := by
  funext t
  unfold coef
  refine sum_congr rfl ?_
  intro y _
  rw [prod_without agree univ y]

/-- Pairing the outside coefficients with the omitted pair recovers the row mass.
This identity holds for arbitrary real weights and arbitrary real pairs. -/
theorem inner_coef_eq_rowMass (w : Law I) (m : I → V) (b : Bool) (i : I) :
    inner (coef w m b i) (m i) = rowMass w m b := by
  unfold inner coef rowMass
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro y _
  rw [← prod_erase_mul univ (fun j => m j (y j)) (mem_univ i)]
  cases hy : y i <;> simp [hy, mul_assoc]

/-- Exact finite change in one child. No remainder or limiting argument is needed. -/
theorem rowMass_sub (w : Law I) (b : Bool) {i : I} {l m : I → V}
    (agree : ∀ j, j ≠ i → l j = m j) :
    rowMass w l b - rowMass w m b = inner (coef w m b i) (l i - m i) := by
  rw [← inner_coef_eq_rowMass w l b i, ← inner_coef_eq_rowMass w m b i,
      coef_congr w b agree]
  simp only [inner, Pi.sub_apply, mul_sub, add_sub_add_comm]

/-- Omitting another child leaves the zero factor in the product. -/
theorem zero_child (w : Law I) (m : I → V) (b : Bool) {i : I} (hi : m i = 0) :
    rowMass w m b = 0 ∧ ∀ k, k ≠ i → coef w m b k = 0 := by
  constructor
  · rw [← inner_coef_eq_rowMass w m b i, hi]
    simp [inner]
  · intro k hk
    funext t
    have hmem : i ∈ univ.erase k := mem_erase.mpr ⟨Ne.symm hk, mem_univ i⟩
    unfold coef
    refine sum_eq_zero ?_
    intro y _
    rw [← mul_prod_erase _ (fun j => m j (y j)) hmem, hi]
    simp

/-- A zero pair kills the row mass but can leave a whole unit of outside weight.
Take all other likelihoods equal to one. This works for every probability law. -/
theorem zero_pair {w : Law I} (h : Probability w) (b : Bool) (i : I) :
    let m : I → V := fun j _ => if j = i then 0 else 1
    rowMass w m b = 0 ∧ coef w m b i false + coef w m b i true = 1 := by
  intro m
  have hi : m i = 0 := by
    funext _
    simp [m]
  have same : coef w m b i = coef w (fun _ _ => 1) b i := by
    apply coef_congr
    intro j hj
    simp [m, hj]
  refine ⟨(zero_child w m b hi).1, ?_⟩
  rw [same]
  simpa [inner, rowMass, h.total] using inner_coef_eq_rowMass w (fun _ _ => 1) b i

/-- Only the sign of the weights is needed for the two positivity fields. -/
theorem row_rules_of_nonneg {w : Law I} (hw : ∀ b y, 0 ≤ w b y) : RowRules w where
  row_nn := by
    intro m hm b
    exact sum_nonneg fun y _ => mul_nonneg (hw b y) (prod_nonneg fun j _ => hm j (y j))
  coef_nn := by
    intro m hm b i t
    unfold coef
    refine sum_nonneg ?_
    intro y _
    split
    · exact mul_nonneg (hw b y) (prod_nonneg fun j _ => hm j (y j))
    · exact le_rfl
  row := by
    intro i m l r a b h
    funext u
    simp only [rowMass, combination, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => split_term h (mem_univ i) y (w u y)
  same := by
    intro i m l r a b h u
    exact ⟨coef_congr w u h.left, coef_congr w u h.right⟩
  other := by
    intro i m l r a b h u k hki
    funext t
    simp only [coef, combination, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro y _
    by_cases ht : y k = t
    · simp only [if_pos ht]
      exact split_term h (mem_erase.mpr ⟨Ne.symm hki, mem_univ i⟩) y (w u y)
    · simp [ht]

end RayRows

variable {w : Law I}

/-- The row rules for a finite gate, including rows of zero mass. -/
theorem row_rules (h : Probability w) : RowRules w :=
  RayRows.row_rules_of_nonneg h.nn

end Unread

#print axioms Unread.RayRows.coef_congr
#print axioms Unread.RayRows.inner_coef_eq_rowMass
#print axioms Unread.RayRows.rowMass_sub
#print axioms Unread.RayRows.zero_child
#print axioms Unread.RayRows.zero_pair
#print axioms Unread.RayRows.row_rules_of_nonneg
#print axioms Unread.row_rules
