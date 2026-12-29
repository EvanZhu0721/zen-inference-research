import ReflectedSwitch
import RepeatEquality
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

/-!
# Diminishing gains and renewal coefficients for a repeated switch

The order argument uses the maximum over the actual switch likelihoods.
The identities for formal power series use only the scalar recurrence.
The distinction matters even when the tests are increasing and bounded.
-/

open Finset
noncomputable section
namespace Switch.Repeat.Renewal

section Marginals

open Reflected
variable {Z : Type} [Fintype Z] {p q : Z → ℝ}

/-- A test decreasing in the envelope and homogeneous under a common
nonnegative scaling has decreasing sums along the reflected walk. -/
theorem walk_decreasing (hp : Prob p) (hq : Prob q) (n : ℕ)
    (g : ℝ → ℝ → ℝ)
    (anti : ∀ x x' y, x ≤ x' → g x' y ≤ g x y)
    (scale : ∀ c x y, 0 ≤ c → g (c*x) (c*y) = c * g x y) :
    walk p q (n+1) g ≤ walk p q n g := by
  induction n generalizing g with
  | zero =>
    rw [walk_succ q hp.nn, walk_zero, walk_zero]
    calc
      step p q g 1 1 ≤ ∑ z, q z * g 1 1 := by
        refine sum_le_sum fun z _ => ?_
        rw [← scale _ _ _ (hq.nn z)]
        exact anti _ _ _ (le_max_right _ _)
      _ = g 1 1 := by rw [← sum_mul, hq.total, one_mul]
  | succ n ih =>
    rw [walk_succ q hp.nn (n+1), walk_succ q hp.nn n g]
    apply ih (step p q g)
    · intro x x' y h
      exact sum_le_sum fun z _ =>
        anti _ _ _ (max_le_max_right _ (mul_le_mul_of_nonneg_left h (hp.nn z)))
    · intro c x y hc
      unfold step
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [mul_left_comm (p z) c, mul_left_comm (q z) c, ← mul_max_of_nonneg _ _ hc,
        scale _ _ _ hc]

/-- Prepending a letter leaves one new candidate, the all-q word. -/
def gain (p q : Z → ℝ) (x y : ℝ) : ℝ := ∑ z, max 0 (q z * y - p z * x)

theorem marginal (hp : Prob p) (q : Z → ℝ) (n : ℕ) :
    R p q (n+1) - R p q n = walk p q n (gain p q) := by
  change walk p q (n+1) (fun x _ => x) - walk p q n (fun x _ => x) = _
  rw [walk_succ q hp.nn]
  have h (x y : ℝ) : step p q (fun a _ => a) x y - x = gain p q x y := by
    have mass : ∑ z, p z * x = x := by rw [← sum_mul, hp.total, one_mul]
    unfold step gain
    conv_lhs => rhs; rw [← mass]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [← max_sub_sub_right, sub_self]
  unfold walk
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => h _ _

theorem marginal_nonneg (hp : Prob p) (q : Z → ℝ) (n : ℕ) :
    0 ≤ R p q (n+1) - R p q n := by
  rw [marginal hp]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_left _ _

/-- Discrete concavity, including the first comparison with the empty word. -/
theorem concave (hp : Prob p) (hq : Prob q) (n : ℕ) :
    R p q (n+2) + R p q n ≤ 2 * R p q (n+1) := by
  have h : R p q (n+2) - R p q (n+1) ≤ R p q (n+1) - R p q n := by
    rw [marginal hp q (n+1), marginal hp q n]
    apply walk_decreasing hp hq
    · intro x x' y h
      exact sum_le_sum fun z _ =>
        max_le_max_left _ (sub_le_sub_left (mul_le_mul_of_nonneg_left h (hp.nn z)) _)
    · intro c x y hc
      unfold gain
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [mul_max_of_nonneg _ _ hc, mul_zero, mul_sub, mul_left_comm (p z) c,
        mul_left_comm (q z) c]
  linarith only [h]

end Marginals

/-- Coefficients of the loss in marginal gain, with initial gain one. -/
def f (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then 2 - r 1 else 2 * r (n-1) - r (n-2) - r n

@[simp] theorem f_zero (r : ℕ → ℝ) : f r 0 = 0 := rfl

@[simp] theorem f_one (r : ℕ → ℝ) : f r 1 = 2 - r 1 := rfl

@[simp] theorem f_succ_succ (r : ℕ → ℝ) (n : ℕ) :
    f r (n+2) = 2 * r (n+1) - r n - r (n+2) := by
  simp [f]

variable {u r : ℕ → ℝ}

section FormalSeries

open scoped PowerSeries
open PowerSeries (X coeff derivative)

private theorem coeff_product (a b : ℕ → ℝ) (n : ℕ) :
    coeff ℝ n (PowerSeries.mk a * PowerSeries.mk b) =
      ∑ j ∈ range (n+1), a j * b (n-j) := by
  rw [PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j) n

/-- The differential equation corresponding to equation (18). -/
theorem rec_iff_series :
    Rec u r ↔ r 0 = 1 ∧ derivative ℝ (PowerSeries.mk r) =
      PowerSeries.mk (fun n => 1 + u (n+1)) * PowerSeries.mk r := by
  have h (n : ℕ) : coeff ℝ n (derivative ℝ (PowerSeries.mk r)) =
      ((n : ℝ)+1) * r (n+1) := by
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, mul_comm]
  refine and_congr_right fun _ => ⟨fun hr => PowerSeries.ext fun n => ?_, fun he n => ?_⟩
  · rw [h, coeff_product]
    exact hr n
  · rw [← h, he, coeff_product]

private theorem diff_zero (A : ℝ⟦X⟧) :
    coeff ℝ 0 ((1-X) * A) = coeff ℝ 0 A := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one,
    PowerSeries.constantCoeff_X, sub_zero, one_mul]

private theorem diff_succ (A : ℝ⟦X⟧) (n : ℕ) :
    coeff ℝ (n+1) ((1-X) * A) = coeff ℝ (n+1) A - coeff ℝ n A := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]

/-- The initial conditions of the second difference matter at degrees 0 and 1. -/
theorem f_series (h0 : r 0 = 1) :
    PowerSeries.mk (f r) = 1 - (1-X)^2 * PowerSeries.mk r := by
  rw [pow_two, mul_assoc]
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one]
  match n with
  | 0 =>
    rw [diff_zero, diff_zero, PowerSeries.coeff_mk, h0, f_zero, if_pos rfl, sub_self]
  | 1 =>
    rw [diff_succ, diff_succ, diff_zero, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      h0, f_one, if_neg one_ne_zero]
    ring
  | n+2 =>
    rw [diff_succ, diff_succ, diff_succ, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, f_succ_succ, if_neg (Nat.succ_ne_zero _)]
    ring

-- The two coefficient sequences add to the constant sequence 2.
private theorem complement (u : ℕ → ℝ) :
    (1-X) * (PowerSeries.mk (fun n => 1 + u (n+1)) +
      PowerSeries.mk (fun n => 1 - u (n+1))) = 2 := by
  apply PowerSeries.ext
  intro n
  rw [← one_add_one_eq_two, map_add, PowerSeries.coeff_one]
  cases n with
  | zero =>
    rw [diff_zero, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_pos rfl]
    ring
  | succ n =>
    rw [diff_succ, if_neg (Nat.succ_ne_zero _)]
    simp only [map_add, PowerSeries.coeff_mk]
    ring

/-- Formal differentiation only. No analytic convergence or division by a series. -/
theorem f_derivative (hr : Rec u r) :
    derivative ℝ (PowerSeries.mk (f r)) =
      (1 - PowerSeries.mk (f r)) * PowerSeries.mk (fun n => 1 - u (n+1)) := by
  rw [f_series hr.1]
  calc
    _ = (1-X) * PowerSeries.mk r *
        (2 - (1-X) * PowerSeries.mk (fun n => 1 + u (n+1))) := by
      rw [pow_two, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz,
        Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_X,
        (rec_iff_series.mp hr).2]
      simp only [smul_eq_mul]
      ring
    _ = _ := by rw [← complement u]; ring

/-- Coefficient of degree k-1. The convolution has no endpoints. -/
theorem renewal (hr : Rec u r) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * f r k =
      (1 - u k) - ∑ j ∈ Ico 1 k, f r j * (1 - u (k-j)) := by
  obtain _ | n := k
  · omega
  have h := congrArg (coeff ℝ n) (f_derivative hr)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, sub_mul, one_mul, map_sub,
    PowerSeries.coeff_mk, coeff_product, mul_comm, ← sum_range_add_sum_Ico _ hk] at h
  rw [sum_range_one, f_zero, zero_mul, zero_add] at h
  rw [Nat.cast_succ, h]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' := (mem_Ico.mp hj).2
  rw [show n-j+1 = n.succ-j by omega]

end FormalSeries

theorem first (hr : Rec u r) : f r 1 = 1 - u 1 := by
  simpa only [Nat.cast_one, one_mul, Ico_self, sum_empty, sub_zero] using
    (renewal hr (le_refl 1))

/-- Sum through degree n+1. The zero coefficient vanishes. -/
theorem sum_f (h0 : r 0 = 1) (n : ℕ) :
    ∑ k ∈ range (n+2), f r k = 1 - (r (n+1) - r n) := by
  induction n with
  | zero =>
    rw [sum_range_succ, sum_range_one, f_zero, f_one, h0]
    ring
  | succ n ih =>
    rw [sum_range_succ, ih, f_succ_succ]
    ring

/-- Finite inversion needs only the constant coefficient. -/
theorem reconstruct (h0 : r 0 = 1) (n : ℕ) :
    r n = (n : ℝ) + 1 - ∑ k ∈ range (n+1), ((n : ℝ)+1-k) * f r k := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have split (k : ℕ) :
        ((n : ℝ)+1+1-k) * f r k = ((n : ℝ)+1-k) * f r k + f r k := by ring
    rw [Nat.cast_succ]
    simp only [split, sum_add_distrib]
    rw [sum_f h0 n, sum_range_succ, Nat.cast_succ, sub_self, zero_mul, add_zero]
    linarith only [ih]

/-- For the upper bound, signs are needed only at strictly smaller indices. -/
theorem renewal_le (hr : Rec u r) {k : ℕ} (hk : 1 ≤ k)
    (hf : ∀ j ∈ Ico 1 k, 0 ≤ f r j) (hu : ∀ i ∈ Ico 1 k, 0 ≤ 1 - u i) :
    (k : ℝ) * f r k ≤ 1 - u k := by
  rw [renewal hr hk]
  refine sub_le_self _ (sum_nonneg fun j hj => mul_nonneg (hf j hj) (hu (k-j) ?_))
  obtain ⟨hl, ht⟩ := mem_Ico.mp hj
  exact mem_Ico.mpr ⟨by omega, by omega⟩

section Repeated

variable {Z : Type} [Fintype Z] {p q : Z → ℝ}

theorem overlap_nonneg (hp : Prob p) (hq : Prob q) (k : ℕ) :
    0 ≤ 1 - v p q k := by
  rw [v, ← Equality.overlap (Equality.prob_iid hp k)]
  exact sum_nonneg fun w _ =>
    le_min ((Equality.prob_iid hp k).nn w) ((Equality.prob_iid hq k).nn w)

/-- At one report the loss is the overlap. Later it is the drop in gain. -/
theorem f_nonneg (hp : Prob p) (hq : Prob q) (k : ℕ) :
    0 ≤ f (R p q) k := by
  match k with
  | 0 => rw [f_zero]
  | 1 =>
    rw [first (Reflected.repeated_rec hp hq)]
    exact overlap_nonneg hp hq 1
  | n+2 =>
    rw [f_succ_succ]
    linarith only [concave hp hq n]

theorem repeated_renewal (hp : Prob p) (hq : Prob q) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * f (R p q) k =
      (1 - v p q k) - ∑ j ∈ Ico 1 k, f (R p q) j * (1 - v p q (k-j)) :=
  renewal (Reflected.repeated_rec hp hq) hk

/-- The bound also holds at k = 0, separately from the positive-index recurrence. -/
theorem bounds (hp : Prob p) (hq : Prob q) (k : ℕ) :
    0 ≤ (k : ℝ) * f (R p q) k ∧ (k : ℝ) * f (R p q) k ≤ 1 - v p q k := by
  refine ⟨mul_nonneg (Nat.cast_nonneg k) (f_nonneg hp hq k), ?_⟩
  cases k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact overlap_nonneg hp hq 0
  | succ n =>
    exact renewal_le (Reflected.repeated_rec hp hq) (Nat.succ_pos n)
      (fun j _ => f_nonneg hp hq j) (fun i _ => overlap_nonneg hp hq i)

/-- Every finite prefix has mass at most one. -/
theorem sum_f_le_one (hp : Prob p) (hq : Prob q) (n : ℕ) :
    ∑ k ∈ range (n+1), f (R p q) k ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_f (Reflected.repeated_rec hp hq).1]
    exact sub_le_self _ (marginal_nonneg hp q n)

theorem repeated_reconstruct (hp : Prob p) (hq : Prob q) (n : ℕ) :
    R p q n = (n : ℝ) + 1 -
      ∑ k ∈ range (n+1), ((n : ℝ)+1-k) * f (R p q) k :=
  reconstruct (Reflected.repeated_rec hp hq).1 n

end Repeated

section Boundary

/-- The first constraint after the single-report test. -/
theorem second (hr : Rec u r) : 2 * f r 2 = (1-u 2) - (1-u 1)^2 := by
  have h := renewal hr (k := 2) (by decide)
  rw [sum_Ico_succ_top (le_refl 1), Ico_self, sum_empty, zero_add, first hr] at h
  rw [pow_two]
  simpa only [Nat.cast_ofNat, show 2-1 = (1 : ℕ) by rfl] using h

/-- At degree three the first two overlap tests interact. -/
theorem third (hr : Rec u r) :
    6 * f r 3 = 2 * (1-u 3) - 3 * (1-u 1) * (1-u 2) + (1-u 1)^3 := by
  have h := renewal hr (k := 3) (by decide)
  rw [sum_Ico_succ_top (by decide : 1 ≤ (2 : ℕ)), sum_Ico_succ_top (le_refl 1),
    Ico_self, sum_empty, zero_add, first hr, Nat.cast_ofNat,
    show 3-1 = (2 : ℕ) by rfl, show 3-2 = (1 : ℕ) by rfl] at h
  calc
    6 * f r 3 = 2 * (3 * f r 3) := by ring
    _ = 2 * (1-u 3) - 2 * (1-u 1) * (1-u 2) - (2 * f r 2) * (1-u 1) := by
      rw [h]
      ring
    _ = _ := by rw [second hr]; ring

/-- A necessary inequality for the first three iid overlaps. -/
theorem overlap_three {Z : Type} [Fintype Z] {p q : Z → ℝ} (hp : Prob p) (hq : Prob q) :
    3 * (1-v p q 1) * (1-v p q 2) ≤ 2 * (1-v p q 3) + (1-v p q 1)^3 := by
  linarith only [third (Reflected.repeated_rec hp hq), f_nonneg hp hq 3]

-- Build a full sequence, so that the counterexample satisfies every row of Rec.
private def solution (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (∑ i : Fin (n+1), (1 + u (i.val+1)) * solution u (n-i.val)) / ((n : ℝ)+1)
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.sub_le _ _)

theorem exists_rec (u : ℕ → ℝ) : ∃ r, Rec u r := by
  refine ⟨solution u, by rw [solution], fun n => ?_⟩
  rw [solution, mul_div_cancel₀ _ (by positivity : (n : ℝ)+1 ≠ 0)]
  exact Fin.sum_univ_eq_sum_range (fun i => (1 + u (i+1)) * solution u (n-i)) (n+1)

/-- Even nondecreasing tests below the erasure bound with supermultiplicative
overlaps can yield a negative third loss. The overlaps are t^⌈k/2⌉. -/
theorem rec_counterexample {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ u r : ℕ → ℝ, Rec u r ∧ (∀ k, 1-u k = t^((k+1)/2)) ∧
      u 0 = 0 ∧ u 1 = 1-t ∧ Monotone u ∧
      (∀ k, 0 ≤ u k ∧ u k ≤ 1 - t^k) ∧
      (∀ m n, (1-u m) * (1-u n) ≤ 1-u (m+n)) ∧
      6 * f r 3 = -(t^2 * (1-t)) ∧ 2 * r 2 < r 3 + r 1 := by
  let u := fun k : ℕ => 1 - t^((k+1)/2)
  obtain ⟨r, hr⟩ := exists_rec u
  have h3 := third hr
  have hval : 6 * f r 3 = -(t^2 * (1-t)) := by
    change 6 * f r 3 = 2 * (1-(1-t^2)) - 3 * (1-(1-t^1)) * (1-(1-t^1)) +
      (1-(1-t^1))^3 at h3
    rw [h3]
    ring
  refine ⟨u, r, hr, fun k => sub_sub_cancel _ _, by simp [u], by simp [u], ?_, ?_, ?_,
    hval, ?_⟩
  · intro m n h
    exact sub_le_sub_left (pow_le_pow_of_le_one ht.le ht'.le
      (show (m+1)/2 ≤ (n+1)/2 by omega)) 1
  · intro k
    exact ⟨sub_nonneg.mpr (pow_le_one _ ht.le ht'.le),
      sub_le_sub_left (pow_le_pow_of_le_one ht.le ht'.le
        (show (k+1)/2 ≤ k by omega)) 1⟩
  · intro m n
    simp only [u, sub_sub_cancel, ← pow_add]
    exact pow_le_pow_of_le_one ht.le ht'.le (by omega)
  · have hpos := mul_pos (pow_pos ht 2) (sub_pos.mpr ht')
    rw [f_succ_succ r 1] at hval
    linarith only [hval, hpos]

end Boundary

#print axioms walk_decreasing
#print axioms marginal
#print axioms marginal_nonneg
#print axioms concave
#print axioms f_zero
#print axioms f_one
#print axioms f_succ_succ
#print axioms rec_iff_series
#print axioms f_series
#print axioms f_derivative
#print axioms renewal
#print axioms first
#print axioms sum_f
#print axioms reconstruct
#print axioms renewal_le
#print axioms overlap_nonneg
#print axioms f_nonneg
#print axioms repeated_renewal
#print axioms bounds
#print axioms sum_f_le_one
#print axioms repeated_reconstruct
#print axioms second
#print axioms third
#print axioms overlap_three
#print axioms exists_rec
#print axioms rec_counterexample

end Switch.Repeat.Renewal
