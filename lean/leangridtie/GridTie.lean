import Grid

/-! Weighted ties of two independent finite grid laws.
The proof uses the two one-step tail inequalities directly. -/

open Finset
namespace Switch.Cut

variable {I O : Type} [Fintype I] [Fintype O]

/-- A tail difference collects every atom at a given height, including duplicates. -/
private theorem gridTie_atom (a : I → ℝ) (h : I → ℕ) (m : ℕ) :
    gridTail a h m - gridTail a h (m + 1) = ∑ i, if h i = m then a i else 0 := by
  unfold gridTail
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (h i) m with hi | hi | hi
  · simp [not_le_of_gt hi, hi.ne, not_le_of_gt (Nat.lt_succ_of_lt hi)]
  · simp [hi]
  · simp [hi.le, Nat.succ_le_of_lt hi, hi.ne']

/-- Regroup a finite weighted sum by height. Only this law needs a cutoff. -/
private theorem gridTie_collect (b : O → ℝ) (k : O → ℕ) {n : ℕ}
    (hn : ∀ j, k j < n) (f : ℕ → ℝ) :
    (∑ m ∈ range n, f m * (gridTail b k m - gridTail b k (m + 1))) =
      ∑ j, f (k j) * b j := by
  simp only [gridTie_atom, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq, if_pos (mem_range.mpr (hn j))]

/-- The error in the telescoping lower bound is a product of tail slacks. -/
private theorem gridTie_step {t : ℝ} (ht : 0 < t) (A B : ℕ → ℝ) (m : ℕ) :
    t ^ m * (A m - A (m + 1)) * (B m - B (m + 1)) =
      (1 - 1/t) * (t ^ m * A m * B m - t ^ (m + 1) * A (m + 1) * B (m + 1)) +
        (t ^ m / t) * (A m - t * A (m + 1)) * (B m - t * B (m + 1)) := by
  rw [pow_succ]
  field_simp [ht.ne']
  ring

/-- The product-law expectation of the common value on ties is at least 1 - 1/t. -/
theorem grid_tie {t : ℝ} (ht : 1 < t) (a : I → ℝ) (b : O → ℝ)
    (ha : Repeat.Prob a) (hb : Repeat.Prob b) (h : I → ℕ) (k : O → ℕ)
    (hx : ∀ j, t * gridTail a h (j+1) ≤ gridTail a h j)
    (hy : ∀ j, t * gridTail b k (j+1) ≤ gridTail b k j) :
    1-1/t ≤ ∑ i, ∑ j, if h i = k j then (t ^ h i) * a i * b j else 0 := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  let A := gridTail a h
  let B := gridTail b k
  let F := fun m : ℕ => t ^ m * A m * B m
  let n := univ.sup k + 1
  have hn : ∀ j, k j < n := fun j => Nat.lt_succ_of_le (le_sup (mem_univ j))
  have ha0 : A 0 = 1 := by simp [A, gridTail, ha.total]
  have hb0 : B 0 = 1 := by simp [B, gridTail, hb.total]
  have hbn : B n = 0 := by
    exact sum_eq_zero fun j _ => if_neg (not_le_of_gt (hn j))
  calc
    1-1/t = ∑ m ∈ range n, (1-1/t) * (F m - F (m + 1)) := by
      rw [← mul_sum, sum_range_sub']
      simp [F, ha0, hb0, hbn]
    _ ≤ ∑ m ∈ range n, t ^ m * (A m - A (m + 1)) * (B m - B (m + 1)) := by
      refine sum_le_sum fun m _ => ?_
      rw [gridTie_step ht0 A B m]
      exact le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (div_nonneg (pow_nonneg ht0.le m) ht0.le) (sub_nonneg.mpr (hx m)))
        (sub_nonneg.mpr (hy m)))
    _ = ∑ j, t ^ k j * (A (k j) - A (k j + 1)) * b j :=
      gridTie_collect b k hn (fun m => t ^ m * (A m - A (m + 1)))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [gridTie_atom, mul_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases hij : h i = k j <;> simp [hij]

#print axioms grid_tie

end Switch.Cut
