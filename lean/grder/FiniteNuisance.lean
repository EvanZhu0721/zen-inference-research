import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite nuisance parameters and coefficient bounds

A word is a function from the finite set of calls to the finite alphabet.
The kernel can depend on every letter. It is fixed as we vary the parameter.
The expansion below works even for signed weights and nonidentical calls.
-/

noncomputable section

namespace Zen.FiniteNuisance

open Finset Polynomial

section Product

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Sum a statistic against a product of (possibly signed) weights. -/
def expect (p : ι → α → ℝ) (f : (ι → α) → ℝ) : ℝ :=
  ∑ w : ι → α, f w * ∏ i, p i (w i)

/-- The parameter is the indeterminate of this polynomial. -/
def response (p d : ι → α → ℝ) (f : (ι → α) → ℝ) : ℝ[X] :=
  ∑ w : ι → α, C (f w) * ∏ i, (C (d i (w i)) * X + C (p i (w i)))

theorem eval_response (p d : ι → α → ℝ) (f : (ι → α) → ℝ) (t : ℝ) :
    (response p d f).eval t = expect (fun i a => d i a * t + p i a) f := by
  simp only [response, expect, eval_finset_sum, eval_mul, eval_prod, eval_add, eval_C, eval_X]

/-- Changing the expansion point changes only the base weights. -/
theorem taylor_response (p d : ι → α → ℝ) (f : (ι → α) → ℝ) (q : ℝ) :
    taylor q (response p d f) = response (fun i a => d i a * q + p i a) d f := by
  simp only [taylor_apply, response, Polynomial.sum_comp, C_mul_comp, Polynomial.prod_comp,
    add_comp, X_comp, C_comp, mul_add, add_assoc, map_add, map_mul]

/-- A chosen subset of coordinates uses the slopes instead of the base weights. -/
def mixed (p d : ι → α → ℝ) (s : Finset ι) (i : ι) (a : α) : ℝ :=
  if i ∈ s then d i a else p i a

private theorem prod_split (s : Finset ι) (u v : ι → ℝ) :
    (∏ i, if i ∈ s then u i else v i) = (∏ i ∈ s, u i) * ∏ i ∈ sᶜ, v i := by
  rw [← prod_mul_prod_compl s (fun i => if i ∈ s then u i else v i)]
  congr 1
  · exact prod_congr rfl fun i hi => if_pos hi
  · exact prod_congr rfl fun i hi => if_neg (mem_compl.mp hi)

private theorem prod_selected (s : Finset ι) (D : ℝ) :
    (∏ i, if i ∈ s then D else (1 : ℝ)) = D ^ s.card := by
  rw [prod_split s (fun _ => D) (fun _ => 1), prod_const, prod_const_one, mul_one]

private theorem coeff_affine_prod (p d : ι → ℝ) (k : ℕ) :
    (∏ i, (C (d i) * X + C (p i) : ℝ[X])).coeff k =
      ∑ s ∈ (univ : Finset ι).powersetCard k, ∏ i, if i ∈ s then d i else p i := by
  rw [Fintype.prod_add (fun i => C (d i) * X) (fun i => C (p i)), finset_sum_coeff,
    powersetCard_eq_filter, powerset_univ, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib, prod_const, ← map_prod, ← map_prod, mul_right_comm, ← map_mul,
    coeff_C_mul_X_pow, prod_split s d p]
  exact if_congr eq_comm rfl rfl

/-- Each term selects exactly k slopes. No probabilistic assumptions enter here. -/
theorem coeff_response (p d : ι → α → ℝ) (f : (ι → α) → ℝ) (k : ℕ) :
    (response p d f).coeff k =
      ∑ s ∈ (univ : Finset ι).powersetCard k, expect (mixed p d s) f := by
  simp only [response, finset_sum_coeff, coeff_C_mul, coeff_affine_prod, mul_sum,
    expect, mixed]
  rw [sum_comm]

theorem natDegree_response_le (p d : ι → α → ℝ) (f : (ι → α) → ℝ) :
    (response p d f).natDegree ≤ Fintype.card ι := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_response, powersetCard_eq_empty.mpr (by simpa using hk), sum_empty]

/-- A product statistic factors over the calls, including for signed weights. -/
theorem expect_prod (p g : ι → α → ℝ) :
    expect p (fun w => ∏ i, g i (w i)) = ∏ i, ∑ a, g i a * p i a := by
  rw [Fintype.prod_sum (fun i a => g i a * p i a)]
  simp only [expect, prod_mul_distrib]

/-- Total absolute mass tensorizes. -/
theorem abs_expect_le (p : ι → α → ℝ) (f : (ι → α) → ℝ) {R : ℝ}
    (hf : ∀ w, |f w| ≤ R) :
    |expect p f| ≤ R * ∏ i, ∑ a, |p i a| := by
  rw [Fintype.prod_sum (fun i a => |p i a|), mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  rw [abs_mul, abs_prod]
  exact mul_le_mul_of_nonneg_right (hf w) (prod_nonneg fun _ _ => abs_nonneg _)

/-- If each base law has unit absolute mass and each slope has absolute mass
at most D, each selected subset contributes at most R times D to the power k. -/
theorem abs_coeff_response_le (p d : ι → α → ℝ) (f : (ι → α) → ℝ) {D R : ℝ}
    (hp : ∀ i, ∑ a, |p i a| = 1) (hd : ∀ i, ∑ a, |d i a| ≤ D)
    (hR : 0 ≤ R) (hf : ∀ w, |f w| ≤ R) (k : ℕ) :
    |(response p d f).coeff k| ≤ (Fintype.card ι).choose k * (R * D ^ k) := by
  rw [coeff_response]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ (univ : Finset ι).powersetCard k, R * D ^ k := by
      refine sum_le_sum fun s hs => (abs_expect_le _ f hf).trans ?_
      apply mul_le_mul_of_nonneg_left _ hR
      calc
        _ ≤ ∏ i, if i ∈ s then D else (1 : ℝ) := by
          refine prod_le_prod (fun i _ => sum_nonneg fun _ _ => abs_nonneg _) ?_
          intro i _
          by_cases hi : i ∈ s
          · simpa only [mixed, if_pos hi] using hd i
          · simp only [mixed, if_neg hi, hp, le_refl]
        _ = D ^ k := by rw [prod_selected, (mem_powersetCard.mp hs).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ]

/-- Under mass preservation, constant payoffs give constant polynomials. -/
theorem response_const (p d : ι → α → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (hd : ∀ i, ∑ a, d i a = 0) (c : ℝ) :
    response p d (fun _ => c) = C c := by
  unfold response
  rw [← mul_sum, ← Fintype.prod_sum (fun i a => C (d i a) * X + C (p i a))]
  simp only [sum_add_distrib, ← sum_mul, ← map_sum, hp, hd, map_one, map_zero, zero_mul,
    zero_add, prod_const_one, mul_one]

/-- Centering a payoff affects only order zero. -/
theorem coeff_center (p d : ι → α → ℝ) (f : (ι → α) → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1) (hd : ∀ i, ∑ a, d i a = 0)
    (c : ℝ) {k : ℕ} (hk : 0 < k) :
    (response p d (fun w => f w - c)).coeff k = (response p d f).coeff k := by
  have h : response p d (fun w => f w - c) = response p d f - response p d (fun _ => c) := by
    simp only [response, map_sub, sub_mul, sum_sub_distrib]
  rw [h, response_const p d hp hd, coeff_sub, coeff_C, if_neg hk.ne', sub_zero]

end Product

/-- For a polynomial on the real line, the Taylor coefficient is the
ordinary iterated derivative divided by the factorial, even at an endpoint. -/
theorem derivative_div_factorial (P : ℝ[X]) (q : ℝ) (k : ℕ) :
    iteratedDeriv k (fun y => P.eval y) q / k.factorial = (taylor q P).coeff k := by
  have h : iteratedDeriv k (fun y => P.eval y) =
      fun y => ((derivative^[k]) P).eval y := by
    induction k with
    | zero => rw [iteratedDeriv_zero]; rfl
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext y
      exact Polynomial.deriv _
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  rw [h, ← factorial_smul_hasseDeriv, LinearMap.smul_apply]
  simp only [nsmul_eq_mul, eval_natCast_mul, mul_div_cancel_left₀ _ hk, taylor_coeff]

/-- The three possible observations, ordered as -1, 0, +1. -/
inductive Score
  | neg | zero | pos
  deriving DecidableEq

instance : Fintype Score where
  elems := {Score.neg, Score.zero, Score.pos}
  complete a := by cases a <;> simp

private theorem sum_score (g : Score → ℝ) :
    ∑ a, g a = g .neg + (g .zero + g .pos) := by
  change ∑ a ∈ ({Score.neg, Score.zero, Score.pos} : Finset Score), g a = _
  simp

/-- Single-call probabilities whenever |x| ≤ q ≤ 1, extended affinely elsewhere. -/
def mass (x q : ℝ) : Score → ℝ
  | .neg => (q - x) / 2
  | .zero => 1 - q
  | .pos => (q + x) / 2

def slope : Score → ℝ
  | .neg => 1 / 2
  | .zero => -1
  | .pos => 1 / 2

theorem mass_affine (x q : ℝ) : (fun a => slope a * q + mass x 0 a) = mass x q := by
  funext a
  cases a <;> simp only [mass, slope] <;> ring

theorem mass_sum (x q : ℝ) : ∑ a, mass x q a = 1 := by
  rw [sum_score]
  simp only [mass]
  ring

theorem mass_nonneg {x q : ℝ} (hx : |x| ≤ q) (hq : q ≤ 1) (a : Score) :
    0 ≤ mass x q a := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  cases a <;> simp only [mass] <;> linarith

theorem mass_abs_sum {x q : ℝ} (hx : |x| ≤ q) (hq : q ≤ 1) :
    ∑ a, |mass x q a| = 1 := by
  simp only [abs_of_nonneg (mass_nonneg hx hq _), mass_sum]

theorem slope_sum : ∑ a, slope a = 0 := by
  rw [sum_score]
  simp only [slope]
  ring

theorem slope_abs_sum : ∑ a, |slope a| = 2 := by
  rw [sum_score]
  simp only [slope, abs_neg, abs_one, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
  ring

section Scores

variable {m : ℕ}

/-- The positive-sign probability for a fixed output kernel on m observations. -/
def probability (x : ℝ) (K : (Fin m → Score) → ℝ) (q : ℝ) : ℝ :=
  expect (fun _ => mass x q) K

def probPoly (x : ℝ) (K : (Fin m → Score) → ℝ) : ℝ[X] :=
  response (fun _ => mass x 0) (fun _ => slope) K

theorem eval_probPoly (x : ℝ) (K : (Fin m → Score) → ℝ) (q : ℝ) :
    (probPoly x K).eval q = probability x K q := by
  rw [probPoly, eval_response, mass_affine, probability]

theorem taylor_probPoly (x : ℝ) (K : (Fin m → Score) → ℝ) (q : ℝ) :
    taylor q (probPoly x K) = response (fun _ => mass x q) (fun _ => slope) K := by
  rw [probPoly, taylor_response, mass_affine]

theorem natDegree_probPoly_le (x : ℝ) (K : (Fin m → Score) → ℝ) :
    (probPoly x K).natDegree ≤ m := by
  simpa only [probPoly, Fintype.card_fin] using
    natDegree_response_le (fun _ => mass x 0) (fun _ => slope) K

/-- The shifted polynomial really computes the probability at q + t. -/
theorem eval_shift (x q t : ℝ) (K : (Fin m → Score) → ℝ) :
    (taylor q (probPoly x K)).eval t = probability x K (q + t) := by
  rw [taylor_apply, eval_comp, eval_add, eval_X, eval_C, add_comm t q, eval_probPoly]

variable {x q : ℝ} {K : (Fin m → Score) → ℝ}

/-- Coefficient form of (2), including k = 0 and k > m. -/
theorem coeff_bound (hx : |x| ≤ q) (hq : q ≤ 1) (hK : ∀ w, K w ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) :
    |(taylor q (probPoly x K)).coeff k| ≤ (m.choose k : ℝ) * 2 ^ k := by
  have h : ∀ w, |K w| ≤ 1 := fun w => by
    rw [abs_of_nonneg (hK w).1]
    exact (hK w).2
  rw [taylor_probPoly]
  simpa only [Fintype.card_fin, one_mul] using
    abs_coeff_response_le (fun _ => mass x q) (fun _ => slope) K
      (fun _ => mass_abs_sum hx hq) (fun _ => slope_abs_sum.le) zero_le_one h k

/-- Positive orders gain a factor of two because the kernel has range in [0,1]. -/
theorem coeff_bound_pos (hx : |x| ≤ q) (hq : q ≤ 1) (hK : ∀ w, K w ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (hk : 0 < k) :
    |(taylor q (probPoly x K)).coeff k| ≤ (m.choose k : ℝ) * 2 ^ k / 2 := by
  have h : ∀ w, |K w - 1 / 2| ≤ 1 / 2 := by
    intro w
    obtain ⟨hl, hu⟩ := hK w
    apply abs_le.mpr
    constructor <;> linarith
  rw [taylor_probPoly, ← coeff_center _ _ K (fun _ => mass_sum x q) (fun _ => slope_sum)
    (1 / 2) hk]
  refine (abs_coeff_response_le _ _ _ (fun _ => mass_abs_sum hx hq)
    (fun _ => slope_abs_sum.le) (by norm_num) h k).trans_eq ?_
  rw [Fintype.card_fin]
  ring

/-- The finite sum is in the probability interval whenever its inputs are valid. -/
theorem probability_mem (hx : |x| ≤ q) (hq : q ≤ 1) (hK : ∀ w, K w ∈ Set.Icc (0 : ℝ) 1) :
    probability x K q ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact sum_nonneg fun w _ => mul_nonneg (hK w).1
      (prod_nonneg fun _ _ => mass_nonneg hx hq _)
  · have h := coeff_bound hx hq hK 0
    rw [taylor_coeff_zero, eval_probPoly, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      one_mul] at h
    exact (le_abs_self _).trans h

theorem abs_derivative_eq_coeff (x q : ℝ) (K : (Fin m → Score) → ℝ) (k : ℕ) :
    |iteratedDeriv k (probability x K) q| / k.factorial =
      |(taylor q (probPoly x K)).coeff k| := by
  have he : probability x K = fun y => (probPoly x K).eval y :=
    funext fun y => (eval_probPoly x K y).symm
  have hfac : 0 ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
  rw [he, ← abs_of_nonneg hfac, ← abs_div, derivative_div_factorial]

/-- The full real derivative statement of (2). -/
theorem eq_two (hx : |x| ≤ q) (hq : q ≤ 1) (hK : ∀ w, K w ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) :
    |iteratedDeriv k (probability x K) q| / k.factorial ≤ (m.choose k : ℝ) * 2 ^ k :=
  (abs_derivative_eq_coeff x q K k).trans_le (coeff_bound hx hq hK k)

theorem eq_two_pos (hx : |x| ≤ q) (hq : q ≤ 1) (hK : ∀ w, K w ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (hk : 0 < k) :
    |iteratedDeriv k (probability x K) q| / k.factorial ≤ (m.choose k : ℝ) * 2 ^ k / 2 :=
  (abs_derivative_eq_coeff x q K k).trans_le (coeff_bound_pos hx hq hK hk)

end Scores

section Sharpness

variable {m : ℕ}

/-- Assign a minus sign exactly to a zero observation. -/
def phase : Score → ℝ
  | .neg => 1
  | .zero => -1
  | .pos => 1

/-- Return the positive sign exactly when the number of zeros is even. -/
def parity (w : Fin m → Score) : ℝ :=
  (1 + ∏ i, phase (w i)) / 2

theorem parity_eq (w : Fin m → Score) :
    parity w = if Even (univ.filter fun i => w i = .zero).card then 1 else 0 := by
  have ha (a : Score) : phase a = if a = .zero then -1 else 1 := by
    cases a <;> simp [phase]
  simp only [parity, ha]
  rw [← prod_filter (fun i => w i = .zero) (fun _ => (-1 : ℝ)), prod_const]
  split
  · next h => rw [h.neg_one_pow]; norm_num
  · next h => rw [(Nat.odd_iff_not_even.mpr h).neg_one_pow]; norm_num

theorem parity_mem (w : Fin m → Score) : parity w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [parity_eq]
  split <;> simp [Set.mem_Icc]

private theorem phase_coeff (x : ℝ) (m k : ℕ) :
    (response (fun _ : Fin m => mass x 1) (fun _ => slope)
      (fun w => ∏ i, phase (w i))).coeff k = (m.choose k : ℝ) * 2 ^ k := by
  have hp : ∑ a, phase a * mass x 1 a = 1 := by
    rw [sum_score]
    simp only [phase, mass]
    ring
  have hd : ∑ a, phase a * slope a = 2 := by
    rw [sum_score]
    simp only [phase, slope]
    ring
  rw [coeff_response]
  calc
    _ = ∑ _s ∈ (univ : Finset (Fin m)).powersetCard k, (2 : ℝ) ^ k := by
      refine sum_congr rfl fun s hs => ?_
      rw [expect_prod _ (fun _ => phase)]
      calc
        _ = ∏ i, if i ∈ s then (2 : ℝ) else 1 := by
          refine prod_congr rfl fun i _ => ?_
          by_cases hi : i ∈ s
          · simpa only [mixed, if_pos hi] using hd
          · simpa only [mixed, if_neg hi] using hp
        _ = 2 ^ k := by rw [prod_selected, (mem_powersetCard.mp hs).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]

/-- One kernel attains the improved bound at q = 1 for every positive order.
The coefficient identity itself holds for all real x. -/
theorem parity_sharp (x : ℝ) (m : ℕ) {k : ℕ} (hk : 0 < k) :
    (taylor 1 (probPoly x (@parity m))).coeff k = (m.choose k : ℝ) * 2 ^ k / 2 := by
  have h : (fun w : Fin m → Score => parity w - 1 / 2) =
      fun w => (1 / 2 : ℝ) * ∏ i, phase (w i) := by
    funext w
    unfold parity
    ring
  rw [taylor_probPoly, ← coeff_center _ _ _ (fun _ => mass_sum x 1) (fun _ => slope_sum)
    (1 / 2) hk, h]
  have scale (p d : Fin m → Score → ℝ) (f : (Fin m → Score) → ℝ) :
      response p d (fun w => (1 / 2 : ℝ) * f w) = C (1 / 2) * response p d f := by
    simp only [response, map_mul, mul_sum, mul_assoc]
  rw [scale, coeff_C_mul, phase_coeff]
  ring

/-- Exact worst case over valid centers and all fixed output kernels.
There is no calibration constraint on the kernel in this extremal problem. -/
theorem sharp_eq_two (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) :
    IsGreatest
      {b : ℝ | ∃ (q : ℝ) (K : (Fin m → Score) → ℝ),
        |x| ≤ q ∧ q ≤ 1 ∧ (∀ w, K w ∈ Set.Icc (0 : ℝ) 1) ∧
        b = |iteratedDeriv k (probability x K) q| / k.factorial}
      (if k = 0 then 1 else (m.choose k : ℝ) * 2 ^ k / 2) := by
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl]
    constructor
    · refine ⟨1, fun _ => 1, hx, le_rfl, fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [abs_derivative_eq_coeff, taylor_probPoly, response_const _ _
        (fun _ => mass_sum x 1) (fun _ => slope_sum), coeff_C_zero, abs_one]
    · rintro b ⟨q, K, hxq, hq, hK, rfl⟩
      simpa only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul] using
        eq_two hxq hq hK 0
  rw [if_neg hk]
  have hpos := Nat.pos_of_ne_zero hk
  constructor
  · refine ⟨1, parity, hx, le_rfl, parity_mem, ?_⟩
    rw [abs_derivative_eq_coeff, parity_sharp x m hpos, abs_of_nonneg]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (by norm_num)
  · rintro b ⟨q, K, hxq, hq, hK, rfl⟩
    exact eq_two_pos hxq hq hK hpos

end Sharpness

#print axioms coeff_response
#print axioms abs_coeff_response_le
#print axioms eval_shift
#print axioms natDegree_probPoly_le
#print axioms probability_mem
#print axioms coeff_bound
#print axioms coeff_bound_pos
#print axioms eq_two
#print axioms eq_two_pos
#print axioms parity_eq
#print axioms parity_sharp
#print axioms sharp_eq_two

end Zen.FiniteNuisance
