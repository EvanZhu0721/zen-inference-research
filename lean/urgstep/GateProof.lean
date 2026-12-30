import RayStep
import ExpandTri
import ExpandFour
import CheckTri
import CheckFour
import GateLaw
import GateProduct
import GateTail
import RayPoly
import Mathlib.Tactic.Linarith

/-!
# Two finite grids give actual gate steps

The gate tables use unnormalized masses. Rescale both sides of the
comparison, apply it in both orientations, and release the grid points
one coordinate at a time.
-/

noncomputable section
namespace Unread.Table

variable {A B d z r P Q N M : ℝ}

private theorem min_scale (hr : 0 ≤ r) (x y : ℝ) :
    min (x/r) (y/r) = min x y / r := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hr)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hr)]

private theorem max_scale (hr : 0 ≤ r) (x : ℝ) :
    max (x/r) 0 = max x 0 / r := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_left (div_nonneg h hr)]
  · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h hr), zero_div]

theorem test_div (hr : 0 ≤ r) (h : test d z A B P Q N M) :
    test d z A B (P/r) (Q/r) (N/r) (M/r) := by
  have ex : excess z (P/r) (Q/r) = excess z P Q / r := by
    rw [excess, ← sub_div, max_scale hr, ← mul_div_assoc, min_scale hr]
    rfl
  unfold test
  rw [min_scale hr, ex, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    ← mul_div_assoc, ← add_div, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right h.1 hr, div_le_div_of_nonneg_right h.2 hr⟩

@[simp] private theorem flip_twice (x : V) : flip (flip x) = x := by
  funext b
  simp [flip]

private theorem flip_rays {R U : ℝ} {x : V} (h : rays R U x) : rays R U (flip x) := by
  have eq (u v : ℝ) : flip (vec u v) = vec v u := by funext b; cases b <;> rfl
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rw [eq] <;> simp [rays]

theorem grid_three {k A B : ℝ} (hb : 0 ≤ nextB k A B) (h : table3 k A B) :
    ThreeGrid k A B := by
  unfold ThreeGrid price3
  apply grid_by_tests w3_prob (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hb
  intro m hm b
  have a := expand_three k A B m false
  have c := expand_three k A B m true
  simp only [Bool.false_eq_true, ↓reduceIte] at a c
  change test 2 1 (nextA k A B) (nextB k A B)
    (rowMass w3 m b) (rowMass w3 m (!b))
    (net w3 (price3 A B) (D3 k A B) m b) (net w3 (price3 A B) (D3 k A B) m (!b))
  cases b <;> simp only [Bool.not_false, Bool.not_true, a.1, a.2, c.1, c.2]
  · exact test_div (by norm_num) (h _ _ _ (hm 0) (hm 1) (hm 2))
  · have t := h _ _ _ (flip_rays (hm 0)) (flip_rays (hm 1)) (flip_rays (hm 2))
    simp only [flip_twice] at t
    exact test_div (by norm_num) t

theorem grid_four : FourGrid := by
  unfold FourGrid price4
  apply grid_by_tests w4_prob (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  intro m hm b
  have a := expand_four m false
  have c := expand_four m true
  simp only [Bool.false_eq_true, ↓reduceIte] at a c
  change test (7/2) (2/3) (45/14) ((45/14)*(5/48))
    (rowMass w4 m b) (rowMass w4 m (!b))
    (net w4 (price4 1) D4 m b) (net w4 (price4 1) D4 m (!b))
  cases b <;> simp only [Bool.not_false, Bool.not_true, a.1, a.2, c.1, c.2]
  · exact test_div (by norm_num) (table4_valid _ _ _ _ (hm 0) (hm 1) (hm 2) (hm 3))
  · have t := table4_valid _ _ _ _ (flip_rays (hm 0)) (flip_rays (hm 1))
      (flip_rays (hm 2)) (flip_rays (hm 3))
    simp only [flip_twice] at t
    exact test_div (by norm_num) t

end Unread.Table
namespace Unread

theorem step_three {k A B : ℝ} (hk : 0 ≤ k) (hu : k ≤ 1/4)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 8*B ≤ A) :
    Step w3 (D3 k A B) (price3 A B) (price3 (nextA k A B) (nextB k A B))
      A (nextA k A B) := by
  have hpos : 0 ≤ nextB k A B := by
    unfold nextB
    nlinarith [mul_nonneg hk hb]
  have hle : nextB k A B ≤ nextA k A B := by
    unfold nextA nextB
    nlinarith [mul_le_mul_of_nonneg_right hu hb]
  exact hinge_gate w3_prob (D3_initial k A B) (D3_concave hk hb)
    (U := 1) (R := 2) (by norm_num) (by norm_num) (by norm_num) hb
    (by norm_num) (by norm_num) hpos hle
    (Table.grid_three hpos (Table.table3_valid_interval hk hu ha hb hc))

theorem step_four :
    Step w4 D4 (price4 1) (price4 (45/14)) 1 (45/14) := by
  unfold price4
  exact hinge_gate w4_prob D4_initial D4_concave
    (U := 3) (R := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Table.grid_four

theorem step_four_scaled (a : ℝ) (ha : 0 ≤ a) :
    Step w4 (fun m b => a * D4 m b) (price4 a)
      (price4 (a*(45/14))) a (a*(45/14)) := by
  have h := step_four
  unfold price4 at h ⊢
  simpa only [one_mul, mul_one, mul_assoc] using scale_unit_hinge_step h a ha

end Unread

#print axioms Unread.step_three
#print axioms Unread.step_four_scaled
