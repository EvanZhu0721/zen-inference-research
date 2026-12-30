import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Fair sign extensions of an even-moment score

This file checks the scalar and finite-sum comparisons in §2 of “Four halves
suffice”. The two alternatives use the same residual variance. Their average
has weights exactly 1/2, even when the two alternatives coincide.
-/

open Finset

namespace Zen.HalfCost

/-- The adjacent binomial identity, with subtraction in the reals. -/
private theorem choose_step {n j : ℕ} (hj : j ≤ n) :
    (n.choose (j + 1) : ℝ) * (j + 1) = n.choose j * ((n : ℝ) - j) := by
  have e := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq n j)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj] at e
  exact e

/-- Two steps in the even row for one step in the ordinary row. -/
private theorem even_choose_step {l h : ℕ} (hh : h < l) :
    ((2 * l).choose (2 * (h + 1)) : ℝ) * (2 * h + 1) * (h + 1) =
      (2 * l).choose (2 * h) * ((l : ℝ) - h) * (2 * (l : ℝ) - 2 * h - 1) := by
  have e₀ := choose_step (n := 2 * l) (j := 2 * h) (by omega)
  have e₁ := choose_step (n := 2 * l) (j := 2 * h + 1) (by omega)
  push_cast at e₀ e₁
  rw [show 2 * (h + 1) = 2 * h + 1 + 1 by omega]
  calc
    _ = ((2 * l).choose (2 * h + 1 + 1) : ℝ) * (2 * h + 1 + 1) * (2 * h + 1) / 2 := by
      ring
    _ = ((2 * l).choose (2 * h + 1) : ℝ) * (2 * h + 1) * (2 * l - (2 * h + 1)) / 2 := by
      rw [e₁]
      ring
    _ = _ := by rw [e₀]; ring

/-- The coefficient ratio in §2, including the empty product when h = 0. -/
theorem coefficient_ratio {l h : ℕ} (hh : h ≤ l) :
    ((2 * l).choose (2 * h) : ℝ) / l.choose h =
      ∏ q ∈ range h, (2 * (l : ℝ) - 2 * q - 1) / (2 * q + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hl : h < l := hh
    have p : 0 < (l.choose h : ℝ) := by exact_mod_cast Nat.choose_pos hl.le
    have ps : 0 < (l.choose (h + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hh
    rw [prod_range_succ, ← ih hl.le, div_mul_div_comm]
    apply (div_eq_div_iff ps.ne' (by positivity)).2
    apply mul_right_cancel₀ (show (h : ℝ) + 1 ≠ 0 by positivity)
    calc
      _ = ((2 * l).choose (2 * (h + 1)) : ℝ) * (2 * h + 1) * (h + 1) * l.choose h := by
        ring
      _ = ((2 * l).choose (2 * h) : ℝ) * (2 * l - 2 * h - 1) *
          (l.choose h * ((l : ℝ) - h)) := by rw [even_choose_step hl]; ring
      _ = _ := by rw [← choose_step hl.le]; ring

/-- Bound every factor by the same real constant. -/
theorem coefficient_ratio_le {l h : ℕ} {c : ℝ} (hh : h ≤ l) (hc : 2 * (l : ℝ) - 1 ≤ c) :
    ((2 * l).choose (2 * h) : ℝ) / l.choose h ≤ c ^ h := by
  have e : c ^ h = ∏ _q ∈ range h, c := by rw [prod_const, card_range]
  rw [coefficient_ratio hh, e]
  apply prod_le_prod
  · intro q hq
    have ql : (q : ℝ) + 1 ≤ l := by exact_mod_cast (mem_range.mp hq).trans_le hh
    exact div_nonneg (by linarith) (by positivity)
  · intro q hq
    have ql : (q : ℝ) + 1 ≤ l := by exact_mod_cast (mem_range.mp hq).trans_le hh
    have qp : 0 ≤ (q : ℝ) := by positivity
    have cp : 0 ≤ c := by linarith
    apply (div_le_iff (by positivity : (0 : ℝ) < 2 * q + 1)).2
    linarith [mul_nonneg cp qp]

/-- Delete odd terms without changing the upper endpoint of the even sum. -/
private theorem sum_even (f : ℕ → ℝ) (hodd : ∀ q, f (2 * q + 1) = 0) (l : ℕ) :
    ∑ j ∈ range (2 * l + 1), f j = ∑ h ∈ range (l + 1), f (2 * h) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ f (2 * l + 1), ih, hodd,
      add_zero, sum_range_succ _ (l + 1), Nat.mul_succ]

/-- Averaging the two signs leaves exactly the even coefficients. -/
theorem even_expansion (x a : ℝ) (l : ℕ) :
    ((x + a) ^ (2 * l) + (x - a) ^ (2 * l)) / 2 =
      ∑ h ∈ range (l + 1), (a ^ 2) ^ h * (x ^ 2) ^ (l - h) *
        ((2 * l).choose (2 * h) : ℝ) := by
  rw [add_comm x a, sub_eq_add_neg, add_comm x (-a), add_pow, add_pow,
    ← sum_add_distrib, sum_div]
  refine (sum_even _ ?_ l).trans ?_
  · intro q
    dsimp only
    rw [pow_succ a, pow_succ (-a), pow_mul a, pow_mul (-a), neg_sq]
    ring
  · apply sum_congr rfl
    intro h _
    dsimp only
    rw [← Nat.mul_sub_left_distrib, pow_mul a, pow_mul (-a), neg_sq, pow_mul x]
    ring

/-- The same constant can be used at any lower order, including order zero. -/
theorem even_moment (x a : ℝ) {l : ℕ} {c : ℝ} (hc : 2 * (l : ℝ) - 1 ≤ c) :
    ((x + a) ^ (2 * l) + (x - a) ^ (2 * l)) / 2 ≤ (x ^ 2 + c * a ^ 2) ^ l := by
  rw [even_expansion, add_comm (x ^ 2), add_pow]
  apply sum_le_sum
  intro h hh
  have hl := Nat.le_of_lt_succ (mem_range.mp hh)
  have p : 0 < (l.choose h : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have coeff := (div_le_iff p).mp (coefficient_ratio_le hl hc)
  calc
    _ ≤ (a ^ 2) ^ h * (x ^ 2) ^ (l - h) * (c ^ h * l.choose h) :=
      mul_le_mul_of_nonneg_left coeff (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- A common nonnegative offset can be carried through the comparison. -/
theorem shifted_moment (x a : ℝ) {k : ℕ} {b c : ℝ}
    (hb : 0 ≤ b) (hc : 2 * (k : ℝ) - 1 ≤ c) :
    (((x + a) ^ 2 + b) ^ k + ((x - a) ^ 2 + b) ^ k) / 2 ≤
      (x ^ 2 + c * a ^ 2 + b) ^ k := by
  rw [add_pow ((x + a) ^ 2), add_pow ((x - a) ^ 2), ← sum_add_distrib, sum_div,
    add_pow (x ^ 2 + c * a ^ 2)]
  apply sum_le_sum
  intro l hl
  have lk : (l : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hl)
  have bound := even_moment x a (l := l) (c := c) (by linarith)
  rw [← pow_mul, ← pow_mul (x - a)]
  calc
    _ = (((x + a) ^ (2 * l) + (x - a) ^ (2 * l)) / 2) *
        (b ^ (k - l) * k.choose l) := by ring
    _ ≤ _ := by
      rw [mul_assoc ((x ^ 2 + c * a ^ 2) ^ l)]
      exact mul_le_mul_of_nonneg_right bound (by positivity)

private theorem positive_coefficient {k : ℕ} {c : ℝ} (hk : 1 ≤ k)
    (hc : 2 * (k : ℝ) - 1 ≤ c) : 0 < c := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- The one-step inequality also holds for every larger coefficient. -/
theorem one_step_of_le (x a : ℝ) {r c : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hr : 0 ≤ r) (hc : 2 * (k : ℝ) - 1 ≤ c) :
    (((x + a) ^ 2 + c * r) ^ k + ((x - a) ^ 2 + c * r) ^ k) / 2 ≤
      (x ^ 2 + c * (r + a ^ 2)) ^ k := by
  have hb := mul_nonneg (positive_coefficient hk hc).le hr
  rw [mul_add, ← add_assoc, add_right_comm]
  exact shifted_moment x a hb hc

/-- The scalar comparison of §2. Only the residual variance needs a sign condition. -/
theorem one_step (x a r : ℝ) (k : ℕ) (hk : 1 ≤ k) (hr : 0 ≤ r) :
    let c : ℝ := 2 * (k : ℝ) - 1
    (((x + a) ^ 2 + c * r) ^ k + ((x - a) ^ 2 + c * r) ^ k) / 2 ≤
      (x ^ 2 + c * (r + a ^ 2)) ^ k :=
  one_step_of_le x a hk hr le_rfl

section Sharpness

/-- Keeping just h = 0 and h = 1 gives a lower bound with the candidate
constant. Taking a = 1 suffices to test every smaller coefficient. -/
private theorem first_two_terms (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (x ^ 2) ^ k + (k : ℝ) * (2 * k - 1) * (x ^ 2) ^ (k - 1) ≤
      ((x + 1) ^ (2 * k) + (x - 1) ^ (2 * k)) / 2 := by
  have e := even_choose_step (l := k) (h := 0) hk
  simp only [Nat.cast_zero, mul_zero, zero_add, add_zero, mul_one, sub_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul] at e
  rw [even_expansion, sum_range_succ']
  have h := single_le_sum
    (f := fun i : ℕ => ((1 : ℝ) ^ 2) ^ (i + 1) * (x ^ 2) ^ (k - (i + 1)) *
      ((2 * k).choose (2 * (i + 1)) : ℝ))
    (fun i _ => by positivity) (show 0 ∈ range k from mem_range.mpr hk)
  rw [add_comm]
  apply add_le_add
  · rw [mul_comm ((k : ℝ) * (2 * k - 1))]
    simpa [e] using h
  · simp

/-- A tangent bound after clearing denominators. This works even for a
negative proposed coefficient, as long as the proposed base is nonnegative. -/
private theorem tangent (X c : ℝ) (hX : 0 ≤ X) (hb : 0 ≤ X + c) (k : ℕ) :
    (X - k * c) * (X + c) ^ k ≤ X ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ' (X + c), ← mul_assoc]
    calc
      _ ≤ X * (X - k * c) * (X + c) ^ k := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb k)
        linarith only [mul_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity) (sq_nonneg c)]
      _ = X * ((X - k * c) * (X + c) ^ k) := mul_assoc _ _ _
      _ ≤ X * X ^ (k + 1) := mul_le_mul_of_nonneg_left ih hX
      _ = _ := (pow_succ' _ _).symm

/-- If c is too small, a single unit increment with no residual variance fails.
A large enough prefix makes the quadratic coefficient decisive. -/
theorem smaller_fails {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : c < 2 * (k : ℝ) - 1) :
    ∃ x : ℝ, (x ^ 2 + c) ^ k < ((x + 1) ^ (2 * k) + (x - 1) ^ (2 * k)) / 2 := by
  let d := 2 * (k : ℝ) - 1
  have hd : 0 < d - c := sub_pos.mpr hc
  have kp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  let t := (k : ℝ) * d * c / (d - c)
  let M := max (max 0 (-c)) (max ((k : ℝ) * c) t)
  let x := M + 1
  let X := x ^ 2
  have big : M < X := by
    dsimp only [X, x]
    linarith only [sq_nonneg (M + 1 / 2)]
  have bounds := max_lt_iff.mp big
  have hX := (max_lt_iff.mp bounds.1).1
  have hb : 0 ≤ X + c := by linarith only [(max_lt_iff.mp bounds.1).2]
  have hp := sub_pos.mpr (max_lt_iff.mp bounds.2).1
  have ht : (k : ℝ) * d * c < X * (d - c) :=
    (div_lt_iff hd).mp (max_lt_iff.mp bounds.2).2
  refine ⟨x, lt_of_lt_of_le ?_ (first_two_terms x hk)⟩
  apply lt_of_mul_lt_mul_left _ hp.le
  have ex : X ^ k = X ^ (k - 1) * X := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  calc
    _ ≤ X ^ (k + 1) := tangent X c hX.le hb k
    _ < (X - k * c) * (X ^ k + (k : ℝ) * d * X ^ (k - 1)) := by
      rw [pow_succ, ex]
      linarith only [mul_lt_mul_of_pos_left ht (mul_pos kp (pow_pos hX (k - 1)))]

/-- Exact characterization of the uniform one-step constants over the reals. -/
theorem one_step_iff {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    (∀ x a r : ℝ, 0 ≤ r →
      (((x + a) ^ 2 + c * r) ^ k + ((x - a) ^ 2 + c * r) ^ k) / 2 ≤
        (x ^ 2 + c * (r + a ^ 2)) ^ k) ↔ 2 * (k : ℝ) - 1 ≤ c := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨x, hf⟩ := smaller_fails hk hlt
    apply hf.not_le
    simpa only [mul_zero, add_zero, zero_add, one_pow, mul_one, pow_mul] using
      h x 1 0 le_rfl
  · exact fun hc x a r hr => one_step_of_le x a hk hr hc

/-- Negative residuals can break the bound at every positive even k.
Set x = 0 and r = -a² so the parent score vanishes. -/
theorem negative_residual_fails {k : ℕ} (hk : 2 ≤ k) (he : Even k) {a : ℝ} (ha : a ≠ 0) :
    let c := 2 * (k : ℝ) - 1
    let r := -(a ^ 2)
    ((0 : ℝ) ^ 2 + c * (r + a ^ 2)) ^ k <
      (((0 + a) ^ 2 + c * r) ^ k + ((0 - a) ^ 2 + c * r) ^ k) / 2 := by
  have kp : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : a ^ 2 + (2 * (k : ℝ) - 1) * -(a ^ 2) < 0 := by
    linarith only [mul_pos (show 0 < 2 * (k : ℝ) - 2 by linarith) (sq_pos_of_ne_zero ha)]
  dsimp only
  rw [show -(a ^ 2) + a ^ 2 = 0 by ring, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by omega : k ≠ 0), zero_add, zero_sub, neg_sq, add_self_div_two]
  have h := pow_pos (neg_pos.mpr hn) k
  rwa [he.neg_pow] at h

/-- Already k = 1 and r = 0 force the two weights to be equal if the bound
must hold for every signed input. -/
theorem fair_weight_forced (p : ℝ)
    (h : ∀ x a : ℝ, p * (x + a) ^ 2 + (1 - p) * (x - a) ^ 2 ≤ x ^ 2 + a ^ 2) :
    p = 1 / 2 := by
  linarith only [h 1 1, h 1 (-1)]

end Sharpness

section Scores

variable {ι : Type*}

/-- The score on a fixed finite set of active coordinates. In §2, c = 2k - 1. -/
noncomputable def score (s : Finset ι) (k : ℕ) (c : ℝ) (v x r : ι → ℝ) : ℝ :=
  ∑ j ∈ s, ((x j ^ 2 + c * r j) / (c * v j)) ^ k

variable {s : Finset ι} {k : ℕ} {c : ℝ} {v r : ι → ℝ}

/-- The initial residual variance equals the total variance on each coordinate. -/
theorem score_initial (hk : 1 ≤ k) (hc : 2 * (k : ℝ) - 1 ≤ c)
    (hv : ∀ j ∈ s, 0 < v j) :
    score s k c v (fun _ => 0) v = (s.card : ℝ) := by
  unfold score
  calc
    _ = ∑ _j ∈ s, (1 : ℝ) := by
      apply sum_congr rfl
      intro j hj
      have hp := mul_pos (positive_coefficient hk hc) (hv j hj)
      simp [div_self hp.ne']
    _ = _ := by simp

/-- The same two signs are shared across coordinates. No independence between
coordinates enters this deterministic inequality. -/
theorem score_step (x a : ι → ℝ) (hk : 1 ≤ k) (hc : 2 * (k : ℝ) - 1 ≤ c)
    (hv : ∀ j ∈ s, 0 < v j) (hr : ∀ j ∈ s, 0 ≤ r j) :
    (score s k c v (fun j => x j + a j) r + score s k c v (fun j => x j - a j) r) / 2 ≤
      score s k c v x (fun j => r j + a j ^ 2) := by
  unfold score
  rw [← sum_add_distrib, sum_div]
  apply sum_le_sum
  intro j hj
  have hd := pow_nonneg (mul_pos (positive_coefficient hk hc) (hv j hj)).le k
  have h := one_step_of_le (x j) (a j) hk (hr j hj) hc
  rw [div_pow, div_pow, div_pow, ← add_div, div_right_comm]
  exact div_le_div_of_nonneg_right h hd

/-- At zero prefix both extensions have the same score, so +1 may be fixed. -/
theorem score_first (a : ι → ℝ) (hk : 1 ≤ k) (hc : 2 * (k : ℝ) - 1 ≤ c)
    (hv : ∀ j ∈ s, 0 < v j) (hr : ∀ j ∈ s, 0 ≤ r j) :
    score s k c v a r ≤ score s k c v (fun _ => 0) (fun j => r j + a j ^ 2) := by
  have h := score_step (fun _ => 0) a hk hc hv hr
  have he : score s k c v (fun j => -a j) r = score s k c v a r := by
    simp [score]
  simpa only [zero_add, zero_sub, he, add_self_div_two] using h

end Scores

end Zen.HalfCost

#print axioms Zen.HalfCost.coefficient_ratio
#print axioms Zen.HalfCost.coefficient_ratio_le
#print axioms Zen.HalfCost.even_expansion
#print axioms Zen.HalfCost.even_moment
#print axioms Zen.HalfCost.shifted_moment
#print axioms Zen.HalfCost.one_step_of_le
#print axioms Zen.HalfCost.one_step
#print axioms Zen.HalfCost.smaller_fails
#print axioms Zen.HalfCost.one_step_iff
#print axioms Zen.HalfCost.negative_residual_fails
#print axioms Zen.HalfCost.fair_weight_forced
#print axioms Zen.HalfCost.score_initial
#print axioms Zen.HalfCost.score_step
#print axioms Zen.HalfCost.score_first
