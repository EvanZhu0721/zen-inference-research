import Grid

/-! The gap at the middle grid point pays at least the weighted tie
probability. A one-sided inequality avoids analyzing the non-tied records. -/

noncomputable section
open Finset
namespace Switch.Cut

variable {I O : Type} [Fintype I] [Fintype O]

theorem grid_center (p : EndLaw I) (q : EndLaw O) {t d : ℝ}
    (hd : 0 ≤ d) (h : I → ℕ) (k : O → ℕ)
    (hp : ∀ i, 0 < p.A i → p.M i = t ^ h i * p.A i)
    (hq : ∀ j, 0 < q.A j → q.M j = t ^ k j * q.A j) :
    d * (∑ i, ∑ j, if h i = k j then (t ^ h i) * p.A i * q.A j else 0) ≤
      overlap p q 1 1 -
      (overlap p q (1+d) (1-d) + overlap p q (1-d) (1+d))/2 := by
  unfold overlap
  simp only [mul_sum, ← sum_add_distrib, sum_div, ← sum_sub_distrib, one_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let x := p.M i * q.A j
  let y := p.A i * q.M j
  have hz : 0 ≤ min x y -
      (min ((1-d)*x) ((1+d)*y) + min ((1+d)*x) ((1-d)*y))/2 := by
    rw [sub_nonneg, le_min_iff]
    constructor
    · linarith only [min_le_left ((1-d)*x) ((1+d)*y), min_le_left ((1+d)*x) ((1-d)*y)]
    · linarith only [min_le_right ((1-d)*x) ((1+d)*y), min_le_right ((1+d)*x) ((1-d)*y)]
  rw [mul_assoc (1-d), mul_assoc (1+d), mul_assoc (1+d), mul_assoc (1-d)]
  split
  next he =>
    rcases (p.prob.nn i).eq_or_lt with hi|hi
    · refine le_trans ?_ hz
      simp [← hi]
    rcases (q.prob.nn j).eq_or_lt with hj|hj
    · refine le_trans ?_ hz
      simp [← hj]
    have heq : y = x := by
      dsimp [x,y]
      rw [hp _ hi, hq _ hj, he]
      ring
    have hx : 0 ≤ x := mul_nonneg (le_trans hi.le (p.dom i)) hj.le
    have hlt : (1-d)*x ≤ (1+d)*x := mul_le_mul_of_nonneg_right (by linarith) hx
    rw [← hp _ hi]
    change d*x ≤ min x y - (min ((1-d)*x) ((1+d)*y) + min ((1+d)*x) ((1-d)*y))/2
    rw [heq,min_self,min_eq_left hlt,min_eq_right hlt]
    exact le_of_eq (by ring)
  next =>
    rw [mul_zero]
    exact hz

end Switch.Cut
