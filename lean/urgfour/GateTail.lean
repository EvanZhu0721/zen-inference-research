import GateModels
import Mathlib.Tactic.Ring

/-!
# The four-child correction

The only nonlinear dependence on one tail pair is through its minimum.
We isolate the coefficient and compute the exact slack in a weighted split.
The two weights need not sum to one.
-/

noncomputable section
namespace Unread

/-- The weighted sum of minima is a lower bound on both new entries. -/
theorem near_combination_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : V) :
    a * near u + b * near v ≤ near (combination a b u v) := by
  unfold near combination
  exact le_min
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb))
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb))

/-- Opposite residuals of the two fixed pairs. -/
def tail4Coeff (y z : V) : ℝ :=
  (y false - near y) * (z true - near z) +
  (y true - near y) * (z false - near z)

theorem tail4Coeff_nonneg (y z : V) : 0 ≤ tail4Coeff y z := by
  unfold tail4Coeff near
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _)))
    (mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) (sub_nonneg.mpr (min_le_left _ _)))

theorem tail4_rotate (x y z : V) : tail4 x y z = tail4 y z x := by
  unfold tail4
  ring

/-- Collect the two linear terms and the single minimum in the first pair. -/
theorem tail4_decompose (x y z : V) :
    tail4 x y z =
      (near y * z true + near z * y true - near y * near z) * x false +
      (near y * z false + near z * y false - near y * near z) * x true +
      tail4Coeff y z * near x := by
  unfold tail4 term4 mixed tail4Coeff
  ring

/-- An identity for arbitrary real inputs, before taking signs. -/
theorem tail4_gap (a b : ℝ) (u v y z : V) :
    tail4 (combination a b u v) y z - (a * tail4 u y z + b * tail4 v y z) =
      tail4Coeff y z * (near (combination a b u v) - (a * near u + b * near v)) := by
  simp only [tail4_decompose, combination]
  ring

theorem tail4_concave {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v y z : V) :
    a * tail4 u y z + b * tail4 v y z ≤ tail4 (combination a b u v) y z := by
  rw [← sub_nonneg, tail4_gap]
  exact mul_nonneg (tail4Coeff_nonneg y z) (sub_nonneg.mpr (near_combination_le ha hb u v))

private theorem tail4_slice {i : Fin 4} {m l r : Fin 4 → V} {a b : ℝ}
    (s : Slice i m l r a b) (hi : i ≠ 0) :
    a * tail4 (l 1) (l 2) (l 3) + b * tail4 (r 1) (r 2) (r 3) ≤
      tail4 (m 1) (m 2) (m 3) := by
  obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals simp (disch := decide) only [s.left, s.right, s.change]
  · exact tail4_concave s.ha s.hb _ _ _ _
  · rw [tail4_rotate _ (l 2), tail4_rotate _ (r 2), tail4_rotate _ (combination _ _ _ _)]
    exact tail4_concave s.ha s.hb _ _ _ _
  · rw [← tail4_rotate (l 3), ← tail4_rotate (r 3), ← tail4_rotate (combination _ _ _ _)]
    exact tail4_concave s.ha s.hb _ _ _ _

/-- A head split is linear. On a tail split the head mass preserves the sign
of the tail inequality, and the unanimous product is linear. -/
theorem D4_concave : ConcaveEach D4 := by
  intro i m l r a b s j
  by_cases hi : i = 0
  · subst i
    simp (disch := decide) only [D4, s.left, s.right, s.change, combination]
    exact le_of_eq (by ring)
  have h0 : 0 ≤ 177 * m 0 j := by
    rw [← s.left 0 (Ne.symm hi)]
    exact mul_nonneg (by norm_num) (s.lhs 0 j)
  have ht := mul_le_mul_of_nonneg_left (tail4_slice s hi) h0
  simp only [D4, s.left 0 (Ne.symm hi), s.right 0 (Ne.symm hi)]
  refine le_trans ?_ (div_le_div_of_nonneg_right (add_le_add (le_refl _) ht) (by norm_num))
  obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals
    simp (disch := decide) only [s.left, s.right, s.change, combination]
    exact le_of_eq (by ring)

theorem D4_initial (b : Bool) :
    D4 (fun _ _ => 1) b = (Fintype.card (Fin 4) : ℝ) * 1 - 45 / 14 := by
  norm_num [D4, tail4, term4, mixed, near]

/-- A sharp sign test. Opposite fixed tails kill the unanimous product.
Splitting the remaining tail into the two pure rays exposes the head mass. -/
theorem D4_head_sign (h : V) (j : Bool) :
    D4 ![h, vec 1 0, vec 1 0, vec 0 1] j + D4 ![h, vec 0 1, vec 1 0, vec 0 1] j ≤
      D4 ![h, combination 1 1 (vec 1 0) (vec 0 1), vec 1 0, vec 0 1] j ↔ 0 ≤ h j := by
  cases j <;> norm_num [D4, tail4, term4, mixed, near, vec, combination] <;>
    constructor <;> intro hle <;> linarith

#print axioms tail4_gap
#print axioms D4_concave
#print axioms D4_initial
#print axioms D4_head_sign

end Unread
