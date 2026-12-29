import Grid

/-! The +1 endpoint in the upper comparison for a single change point. -/

open Finset

namespace Switch.Cut

variable {I O : Type} [Fintype I] [Fintype O]

/-- The scaled left tail starts at one and cannot increase. -/
private theorem gridEdge_tail (p : EndLaw I) {t : ℝ} (ht : 1 ≤ t) (h : I → ℕ)
    (step : ∀ j, t * gridTail p.A h (j+1) ≤ gridTail p.A h j) (n : ℕ) :
    t ^ n * gridTail p.A h n ≤ 1 := by
  induction n with
  | zero => simp [gridTail, p.prob.total]
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (step n) (pow_nonneg (zero_le_one.trans ht) n)).trans ih

/-- A capped power gains one full grid interval or zero. Equality at the
upper end counts as a full interval, including the first interval at n = 0. -/
private theorem gridEdge_increment {t : ℝ} (ht : 1 ≤ t) (a : ℝ) (m n : ℕ) :
    a * (min (t ^ (m+1)) (t ^ (n+1)) - min (t ^ (m+1)) (t ^ n)) =
      (t-1) * (t ^ n * (if n ≤ m then a else 0)) := by
  by_cases h : n ≤ m
  · rw [if_pos h, min_eq_right (pow_le_pow_right ht (Nat.succ_le_succ h)),
        min_eq_right (pow_le_pow_right ht (Nat.le_succ_of_le h)), pow_succ]
    ring
  · have hm : m+1 ≤ n := Nat.succ_le_of_lt (lt_of_not_ge h)
    rw [if_neg h, min_eq_left (pow_le_pow_right ht (Nat.le_succ_of_le hm)),
        min_eq_left (pow_le_pow_right ht hm)]
    simp

/-- Write l = 1-d, u = 1+d. After scaling both minima by their outer
coefficients they share a cap at t^(m+1). No ratio is taken at a null atom. -/
private theorem gridEdge_atom {t l u a b M N : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l)
    (hu : u = l * t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : a ≤ M) (hN : b ≤ N)
    (m n : ℕ) (hm : 0 < a → M = t ^ m * a) (hn : 0 < b → N = t ^ n * b) :
    u * min (l * M * b) (u * a * N) - l * min (u * M * b) (l * a * N) =
      (u-l) * l * b * (t ^ n * (if n ≤ m then a else 0) +
        t ^ (n+1) * (if n+1 ≤ m then a else 0)) := by
  have hu0 : 0 ≤ u := hu.symm ▸ mul_nonneg hl (zero_le_one.trans ht)
  rcases ha.eq_or_lt with h | ha'
  · have hM0 := ha.trans hM
    subst a
    simp [min_eq_right (mul_nonneg (mul_nonneg hl hM0) hb),
          min_eq_right (mul_nonneg (mul_nonneg hu0 hM0) hb)]
  rcases hb.eq_or_lt with h | hb'
  · have hN0 := hb.trans hN
    subst b
    simp [min_eq_left (mul_nonneg (mul_nonneg hu0 ha) hN0),
          min_eq_left (mul_nonneg (mul_nonneg hl ha) hN0)]
  calc
    _ = l ^ 2 * b * (a * (min (t ^ (m+1)) (t ^ (n+1+1)) -
                              min (t ^ (m+1)) (t ^ n))) := by
        have hc : 0 ≤ l ^ 2 * b * a := mul_nonneg (mul_nonneg (sq_nonneg _) hb) ha
        rw [hm ha', hn hb', mul_min_of_nonneg _ _ hu0, mul_min_of_nonneg _ _ hl,
            ← mul_assoc (l ^ 2 * b), mul_sub, mul_min_of_nonneg _ _ hc,
            mul_min_of_nonneg _ _ hc, hu]
        simp only [pow_succ]
        congr 2 <;> ring
    _ = _ := by
        rw [← sub_add_sub_cancel _ (min (t ^ (m+1)) (t ^ (n+1))) _, mul_add a,
            gridEdge_increment ht, gridEdge_increment ht, hu]
        ring

/-- The +1 endpoint bound in the orientation of `overlap`.
Only the left side needs the tail recursion. -/
theorem grid_edge (p : EndLaw I) (q : EndLaw O) {d : ℝ} (hd : 0 < d) (h1 : d < 1)
    (hp : Lattice (base d) p) (hq : Lattice (base d) q) :
    (1+d)*overlap p q (1+d) (1-d) - (1-d)*overlap p q (1-d) (1+d) ≤ 4*d*(1-d) := by
  obtain ⟨h, hm, step⟩ := hp
  obtain ⟨k, hn, _⟩ := hq
  have ht := (base_gt hd h1).le
  have hl := sub_pos.mpr h1
  have hu : 1+d = (1-d) * base d := by
    rw [base, mul_div_cancel₀ _ hl.ne']
  have tail := gridEdge_tail p ht h step
  simp only [overlap, mul_sum, ← sum_sub_distrib]
  rw [sum_comm]
  calc
    _ = ∑ j, ((1+d)-(1-d)) * (1-d) * q.A j *
          (base d ^ k j * gridTail p.A h (k j) +
           base d ^ (k j+1) * gridTail p.A h (k j+1)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [gridTail, gridTail, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        exact gridEdge_atom ht hl.le hu (p.prob.nn i) (q.prob.nn j)
          (p.dom i) (q.dom j) (h i) (k j) (hm i) (hn j)
    _ ≤ ∑ j, (4*d*(1-d)) * q.A j := by
        refine sum_le_sum fun j _ => ?_
        have hc : 0 ≤ ((1+d)-(1-d)) * (1-d) * q.A j :=
          mul_nonneg (mul_nonneg (by linarith) hl.le) (q.prob.nn j)
        exact (mul_le_mul_of_nonneg_left (add_le_add (tail (k j)) (tail (k j+1))) hc).trans
          (le_of_eq (by ring))
    _ = _ := by rw [← mul_sum, q.prob.total, mul_one]

#print axioms grid_edge

end Switch.Cut
