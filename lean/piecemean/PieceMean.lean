import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite expectations for §3 of monograph/derivations/log-pieces.md.
All laws are explicit weighted sums. The parameter v in CoshBound is a
variance proxy. The application uses v = r².
-/

open Finset Real
open scoped BigOperators

noncomputable section
namespace PieceMean

/-- A finite probability law. We allow zero weights. -/
structure Law (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ y, 0 ≤ weight y
  total : ∑ y, weight y = 1

variable {Ω ι : Type*} [Fintype Ω]

/-- Weighted Cauchy–Schwarz with no normalization, also for a subset of addresses. -/
theorem weighted_cs (S : Finset ι) (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ S, w i * (f i * g i)) ^ 2 ≤
      (∑ i ∈ S, w i * (f i) ^ 2) * ∑ i ∈ S, w i * (g i) ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun i => √(w i) * f i) (fun i => √(w i) * g i)
  have cross (i : ι) : √(w i) * f i * (√(w i) * g i) = w i * (f i * g i) := by
    rw [mul_mul_mul_comm, ← sq, sq_sqrt (hw i)]
  simpa only [cross, mul_pow, sq_sqrt (hw _)] using h

namespace Law

variable (Q : Law Ω)

def mean (f : Ω → ℝ) : ℝ := ∑ y, Q.weight y * f y

def CoshBound (X : Ω → ℝ) (v : ℝ) : Prop :=
  ∀ s : ℝ, Q.mean (fun y => cosh (s * X y)) ≤ exp (s ^ 2 * v / 2)

theorem mono {f g : Ω → ℝ} (h : ∀ y, f y ≤ g y) : Q.mean f ≤ Q.mean g :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (Q.nonneg y)

theorem mean_const (c : ℝ) : Q.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, Q.total, one_mul]

theorem mean_add (f g : Ω → ℝ) :
    Q.mean (fun y => f y + g y) = Q.mean f + Q.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (f g : Ω → ℝ) :
    Q.mean (fun y => f y - g y) = Q.mean f - Q.mean g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_scale (c : ℝ) (f : Ω → ℝ) :
    Q.mean (fun y => c * f y) = c * Q.mean f := by
  simp only [mean, mul_sum, mul_left_comm c]

theorem mean_nonneg {f : Ω → ℝ} (h : ∀ y, 0 ≤ f y) : 0 ≤ Q.mean f := by
  simpa only [mean_const] using Q.mono (f := fun _ => 0) h

/-- No sign or independence conditions on the two random variables. -/
theorem mean_product_abs {f g : Ω → ℝ} {a b v : ℝ} (hv : 0 ≤ v)
    (hf : Q.mean (fun y => (f y) ^ 2) ≤ a ^ 2 * v)
    (hg : Q.mean (fun y => (g y) ^ 2) ≤ b ^ 2 * v) :
    |Q.mean (fun y => f y * g y)| ≤ |a| * |b| * v := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ Q.mean (fun y => (f y) ^ 2) * Q.mean (fun y => (g y) ^ 2) :=
      weighted_cs univ Q.weight f g Q.nonneg
    _ ≤ a ^ 2 * v * (b ^ 2 * v) :=
      mul_le_mul hf hg (Q.mean_nonneg fun y => sq_nonneg (g y)) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring

end Law

/-- The first two terms of the even power series suffice. -/
theorem quadratic_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  rw [cosh_eq_tsum]
  have h := sum_le_tsum (range 2) (fun n _ => by rw [pow_mul]; positivity)
    (hasSum_cosh x).summable
  norm_num [sum_range_succ, Nat.factorial] at h
  exact h

/-- Extract the slope at zero without interchanging a limit and a sum.
If m > v, choose t > 0 with t m v < m - v and compare with exp(-t v). -/
theorem slope_le {m v : ℝ} (hm : 0 ≤ m)
    (h : ∀ t : ℝ, 0 < t → 1 + t * m ≤ exp (t * v)) : m ≤ v := by
  by_contra! hmv
  obtain ⟨t, ht, hsmall⟩ := exists_pos_mul_lt (sub_pos.mpr hmv) (m * v)
  have hprod : (1 + t * m) * (-(t * v) + 1) ≤ 1 := by
    calc
      _ ≤ (1 + t * m) * exp (-(t * v)) :=
        mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)
      _ ≤ exp (t * v) * exp (-(t * v)) :=
        mul_le_mul_of_nonneg_right (h t ht) (exp_pos _).le
      _ = 1 := by rw [← exp_add, add_neg_self, exp_zero]
  linarith only [hprod, mul_lt_mul_of_pos_left hsmall ht]

namespace Law
variable (Q : Law Ω)

/-- The full cosh estimate implies the sharp raw second moment, even at v = 0. -/
theorem second_moment {X : Ω → ℝ} {v : ℝ} (h : Q.CoshBound X v) :
    Q.mean (fun y => (X y) ^ 2) ≤ v := by
  apply slope_le (Q.mean_nonneg fun y => sq_nonneg (X y))
  intro t ht
  have hs : √(2 * t) ^ 2 = 2 * t := sq_sqrt (by positivity)
  calc
    _ = Q.mean (fun y => 1 + t * (X y) ^ 2) := by
      rw [mean_add, mean_const, mean_scale]
    _ ≤ Q.mean (fun y => cosh (√(2 * t) * X y)) := by
      apply Q.mono
      intro y
      refine le_trans (le_of_eq ?_) (quadratic_le_cosh _)
      rw [mul_pow, hs]
      ring
    _ ≤ exp (√(2 * t) ^ 2 * v / 2) := h _
    _ = _ := by rw [hs]; congr 1; ring

/-- Only the moment at 1 is used. The shift can be any real constant. -/
theorem exp_shift {R : Ω → ℝ} {v : ℝ} (C : ℝ)
    (h₁ : Q.mean (fun y => cosh (1 * R y)) ≤ exp (1 ^ 2 * v / 2)) :
    Q.mean (fun y => exp (R y + C)) ≤ 2 * exp (C + v / 2) := by
  calc
    _ ≤ Q.mean (fun y => (2 * exp C) * cosh (1 * R y)) := by
      apply Q.mono
      intro y
      rw [one_mul, cosh_eq, exp_add]
      linarith only [mul_nonneg (exp_nonneg C) (exp_nonneg (-R y))]
    _ = (2 * exp C) * Q.mean (fun y => cosh (1 * R y)) := Q.mean_scale _ _
    _ ≤ (2 * exp C) * exp (1 ^ 2 * v / 2) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by rw [exp_add, one_pow, one_mul, mul_assoc]

/-- The subtraction of 1 is essential to keep the bound quadratic at the origin.
Only the moment at 2 is used. There is no small-radius restriction here. -/
theorem gap_square {R : Ω → ℝ} {C v : ℝ} (hc : 0 ≤ C)
    (h₂ : Q.mean (fun y => cosh (2 * R y)) ≤ exp (2 ^ 2 * v / 2)) :
    Q.mean (fun y => (exp (R y + C) - exp (-(R y + C))) ^ 2) ≤
      2 * (exp (2 * (C + v)) - 1) := by
  have shift (x : ℝ) : cosh (2 * (x + C)) ≤ exp (2 * C) * cosh (2 * x) := by
    have h : exp (-(2 * x) + -(2 * C)) ≤ exp (-(2 * x) + 2 * C) :=
      exp_le_exp.mpr (by linarith)
    rw [exp_add, exp_add] at h
    rw [mul_add, cosh_eq, cosh_eq, neg_add, exp_add, exp_add]
    linarith only [h]
  have twice :
      Q.mean (fun y => cosh (2 * (R y + C))) ≤ exp (2 * (C + v)) := by
    calc
      _ ≤ Q.mean (fun y => exp (2 * C) * cosh (2 * R y)) :=
        Q.mono fun y => shift (R y)
      _ = exp (2 * C) * Q.mean (fun y => cosh (2 * R y)) := Q.mean_scale _ _
      _ ≤ exp (2 * C) * exp (2 ^ 2 * v / 2) :=
        mul_le_mul_of_nonneg_left h₂ (exp_nonneg _)
      _ = _ := by rw [← exp_add]; congr 1; ring
  have identity (x : ℝ) :
      (exp x - exp (-x)) ^ 2 = 2 * (cosh (2 * x) - 1) := by
    rw [cosh_two_mul, cosh_sq, sinh_eq]
    ring
  simp_rw [identity]
  rw [mean_scale, mean_sub, mean_const]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right twice 1) (by norm_num)

end Law

/-- The secant between 0 and a controls exp(a v) - 1 on the whole unit interval. -/
theorem exp_secant (a : ℝ) {v : ℝ} (hv : 0 ≤ v) (hv₁ : v ≤ 1) :
    exp (a * v) - 1 ≤ (exp a - 1) * v := by
  have h : exp (v * a + (1 - v) * 0) ≤ v * exp a + (1 - v) * exp 0 :=
    convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ 0) hv (sub_nonneg.mpr hv₁) (by ring)
  rw [mul_zero, add_zero, exp_zero, mul_comm v a] at h
  linarith only [h]

private theorem exp_one_bound : exp 1 ≤ 68 / 25 :=
  exp_one_lt_d9.le.trans (by norm_num)

private theorem exp_three_halves : 2 * exp (3 / 2) ≤ 9 := by
  have h : (exp (3 / 2)) ^ 2 ≤ (68 / 25) ^ 3 := by
    calc
      _ = (exp 1) ^ 3 := by
        rw [sq, ← exp_add, exp_one_pow]
        norm_num
      _ ≤ _ := pow_le_pow_left (exp_nonneg _) exp_one_bound _
  nlinarith only [h]

private theorem gap_constant : 2 * (exp 4 - 1) ≤ (21 / 2 : ℝ) ^ 2 := by
  have h := pow_le_pow_left (exp_nonneg _) exp_one_bound 4
  rw [exp_one_pow] at h
  norm_num at h
  linarith only [h]

namespace Law
variable (Q : Law Ω)

/-- Uniform exponential estimate using the cosh bound at s = 1. -/
theorem exp_shift_nine {R : Ω → ℝ} {C v : ℝ} (hc : C ≤ v) (hv : v ≤ 1)
    (h₁ : Q.mean (fun y => cosh (1 * R y)) ≤ exp (1 ^ 2 * v / 2)) :
    Q.mean (fun y => exp (R y + C)) ≤ 9 :=
  (Q.exp_shift C h₁).trans <| le_trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show C + v / 2 ≤ 3 / 2 by linarith))
      (by norm_num)) exp_three_halves

/-- Uniform squared difference estimate using the cosh bound at s = 2. -/
theorem gap_square_uniform {R : Ω → ℝ} {C v : ℝ} (hc : 0 ≤ C) (hcv : C ≤ v)
    (hv : v ≤ 1) (h₂ : Q.mean (fun y => cosh (2 * R y)) ≤ exp (2 ^ 2 * v / 2)) :
    Q.mean (fun y => (exp (R y + C) - exp (-(R y + C))) ^ 2) ≤
      (21 / 2) ^ 2 * v := by
  have hv₀ := hc.trans hcv
  have hx := exp_le_exp.mpr (show 2 * (C + v) ≤ 4 * v by linarith)
  calc
    _ ≤ 2 * (exp (2 * (C + v)) - 1) := Q.gap_square hc h₂
    _ ≤ 2 * ((exp 4 - 1) * v) := by linarith only [hx, exp_secant 4 hv₀ hv]
    _ = 2 * (exp 4 - 1) * v := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right gap_constant hv₀

/-- A single cosh estimate at 2 suffices for the mixed exponential term.
The absolute value on μ cannot be dropped for a signed parameter. -/
theorem mixed_gap {R A : Ω → ℝ} {C v μ : ℝ} (hc : 0 ≤ C) (hcv : C ≤ v)
    (hv : v ≤ 1) (h₂ : Q.mean (fun y => cosh (2 * R y)) ≤ exp (2 ^ 2 * v / 2))
    (ha : Q.mean (fun y => (A y) ^ 2) ≤ μ ^ 2 * v) :
    |Q.mean (fun y => (exp (R y + C) - exp (-(R y + C))) * A y)| ≤
      21 / 2 * |μ| * v := by
  have h := Q.mean_product_abs (hc.trans hcv) (Q.gap_square_uniform hc hcv hv h₂) ha
  rwa [abs_of_pos (by norm_num : (0 : ℝ) < 21 / 2)] at h

/-- This estimate needs a second moment and no exponential information. -/
theorem mixed_linear {R A : Ω → ℝ} {C v μ : ℝ} (hc : 0 ≤ C) (hcv : C ≤ v)
    (hv : v ≤ 1) (hr : Q.mean (fun y => (R y) ^ 2) ≤ v)
    (ha : Q.mean (fun y => (A y) ^ 2) ≤ μ ^ 2 * v) :
    |Q.mean (fun y => A y * (R y + C))| ≤ 2 * |μ| * v := by
  have hc₂ : C ^ 2 ≤ v := by nlinarith [hcv.trans hv]
  have shift : Q.mean (fun y => (R y + C) ^ 2) ≤ 2 ^ 2 * v := by
    calc
      _ ≤ Q.mean (fun y => 2 * (R y) ^ 2 + 2 * C ^ 2) :=
        Q.mono fun y => by linarith only [sq_nonneg (R y - C)]
      _ = 2 * Q.mean (fun y => (R y) ^ 2) + 2 * C ^ 2 := by
        rw [mean_add, mean_scale, mean_const]
      _ ≤ _ := by linarith only [hr, hc₂]
  have h := Q.mean_product_abs (hc.trans hcv) ha shift
  rwa [abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm |μ|] at h

/-- All scalar estimates needed at the substitution in §3. Here A denotes R_A,
and μ denotes the mass of the address group. No division by r or μ occurs. -/
theorem piece_moments {R A : Ω → ℝ} {C r μ : ℝ} (hμ : 0 ≤ μ)
    (hr : ∀ y, 0 ≤ R y) (hc : 0 ≤ C) (hcr : C ≤ r ^ 2) (hu : r ^ 2 ≤ 1)
    (hcosh : Q.CoshBound R (r ^ 2))
    (ha : Q.mean (fun y => (A y) ^ 2) ≤ μ ^ 2 * r ^ 2) :
    Q.mean (fun y => (exp (R y + C) - exp (-(R y + C))) * A y) ≤
        21 / 2 * μ * r ^ 2 ∧
    Q.mean (fun y => exp (R y + C)) ≤ 9 ∧
    Q.mean (fun y => A y * (R y + C)) ≤ 2 * μ * r ^ 2 ∧
    Q.mean (fun y => exp (-(R y + C))) ≤ 1 ∧
    Q.mean (fun y => sinh (R y + C) ^ 2) ≤ (21 / 4) ^ 2 * r ^ 2 := by
  have gap := Q.mixed_gap hc hcr hu (hcosh 2) ha
  have lin := Q.mixed_linear hc hcr hu (Q.second_moment hcosh) ha
  rw [abs_of_nonneg hμ] at gap lin
  refine ⟨(le_abs_self _).trans gap, Q.exp_shift_nine hcr hu (hcosh 1),
    (le_abs_self _).trans lin, ?_, ?_⟩
  · calc
      _ ≤ Q.mean (fun _ => 1) :=
        Q.mono fun y => exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg (hr y) hc))
      _ = 1 := Q.mean_const _
  · have h := Q.gap_square_uniform hc hcr hu (hcosh 2)
    have id (x : ℝ) : sinh x ^ 2 = 1 / 4 * (exp x - exp (-x)) ^ 2 := by
      rw [sinh_eq]; ring
    simp_rw [id]
    rw [mean_scale]
    linarith only [h]

/-- The two error budgets in (2), including the separate possible loss L_A - M_A
on the lower side. These are estimates on expectations, with no sampler assumed. -/
theorem piece_errors {R A U H J : Ω → ℝ} {C r μ : ℝ} (hμ : 0 ≤ μ)
    (hr : ∀ y, 0 ≤ R y) (hc : 0 ≤ C) (hcr : C ≤ r ^ 2) (hu : r ^ 2 ≤ 1)
    (hcosh : Q.CoshBound R (r ^ 2))
    (ha : Q.mean (fun y => (A y) ^ 2) ≤ μ ^ 2 * r ^ 2)
    (hU : ∀ y, U y = 2 * A y) (hH : ∀ y, H y ≤ 4 * μ * r ^ 2)
    (hJ : ∀ y, J y ≤ H y) :
    Q.mean (fun y => (exp (R y + C) - exp (-(R y + C))) * U y +
        exp (R y + C) * H y) ≤ 57 * μ * r ^ 2 ∧
    2 * Q.mean (fun y => A y * (R y + C)) +
        Q.mean (fun y => exp (-(R y + C)) * J y) ≤ 8 * μ * r ^ 2 := by
  obtain ⟨gap, pos, lin, neg, _⟩ := Q.piece_moments hμ hr hc hcr hu hcosh ha
  have scale : 0 ≤ 4 * μ * r ^ 2 := by positivity
  have upper : Q.mean (fun y => exp (R y + C) * H y) ≤ 4 * μ * r ^ 2 * 9 := by
    calc
      _ ≤ Q.mean (fun y => (4 * μ * r ^ 2) * exp (R y + C)) := by
        apply Q.mono
        intro y
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hH y) (exp_nonneg _)
      _ ≤ _ := by rw [mean_scale]; exact mul_le_mul_of_nonneg_left pos scale
  have lower : Q.mean (fun y => exp (-(R y + C)) * J y) ≤ 4 * μ * r ^ 2 * 1 := by
    calc
      _ ≤ Q.mean (fun y => (4 * μ * r ^ 2) * exp (-(R y + C))) := by
        apply Q.mono
        intro y
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((hJ y).trans (hH y)) (exp_nonneg _)
      _ ≤ _ := by rw [mean_scale]; exact mul_le_mul_of_nonneg_left neg scale
  constructor
  · have width (y : Ω) : (exp (R y + C) - exp (-(R y + C))) * U y =
        2 * ((exp (R y + C) - exp (-(R y + C))) * A y) := by rw [hU, mul_left_comm]
    simp_rw [width]
    rw [mean_add, mean_scale]
    linarith only [gap, upper]
  · linarith only [lin, lower]

end Law

/-- A literal one-point obstruction to allowing negative μ in a signed conclusion.
Take r = 1, C = 0, μ = -1 and both random variables identically zero. -/
theorem negative_mass_counterexample (K : ℝ) (hk : 0 < K) :
    ∃ (Q : Law Unit) (R A : Unit → ℝ) (C r μ : ℝ),
      (∀ y, 0 ≤ R y) ∧ (∀ y, 0 ≤ A y) ∧ 0 ≤ C ∧ C ≤ r ^ 2 ∧ r ^ 2 ≤ 1 ∧
      Q.CoshBound R (r ^ 2) ∧ Q.mean (fun y => (A y) ^ 2) ≤ μ ^ 2 * r ^ 2 ∧
      K * μ * r ^ 2 < Q.mean (fun y => (exp (R y + C) - exp (-(R y + C))) * A y) ∧
      K * μ * r ^ 2 < Q.mean (fun y => A y * (R y + C)) := by
  let Q : Law Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  refine ⟨Q, fun _ => 0, fun _ => 0, 0, 1, -1, fun _ => le_rfl, fun _ => le_rfl,
    le_rfl, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro s
    simp only [mul_zero, cosh_zero, Law.mean_const, one_pow, mul_one]
    exact Real.one_le_exp_iff.mpr (by positivity)
  · norm_num [Law.mean_const]
  · simpa [Law.mean_const] using hk
  · simpa [Law.mean_const] using hk

/-! ### From individual scores to address groups -/

/-- Jensen for cosh, from Jensen for exp applied to both signs. -/
theorem cosh_jensen (S : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (ht : ∑ i ∈ S, w i = 1) (x : ι → ℝ) :
    cosh (∑ i ∈ S, w i * x i) ≤ ∑ i ∈ S, w i * cosh (x i) := by
  have je (f : ι → ℝ) :
      exp (∑ i ∈ S, w i * f i) ≤ ∑ i ∈ S, w i * exp (f i) :=
    convexOn_exp.map_sum_le hw ht (fun i _ => Set.mem_univ (f i))
  have hneg := je (fun i => -x i)
  simp only [mul_neg, sum_neg_distrib] at hneg
  simp only [cosh_eq, ← mul_div_assoc, ← Finset.sum_div, mul_add, sum_add_distrib]
  exact div_le_div_of_nonneg_right (add_le_add (je x) hneg) (by norm_num)

namespace Law

variable [Fintype ι] (Q : Law Ω) (P : Law ι)

/-- Mass of the group S under the address law P. -/
def mass (S : Finset ι) : ℝ := ∑ i ∈ S, P.weight i

/-- Weighted sum of absolute scores. Use X i y = d * g_i(y) in §3. -/
def block (X : ι → Ω → ℝ) (S : Finset ι) (y : Ω) : ℝ :=
  ∑ i ∈ S, P.weight i * |X i y|

theorem mass_nonneg (S : Finset ι) : 0 ≤ P.mass S :=
  sum_nonneg fun i _ => P.nonneg i

theorem block_nonneg (X : ι → Ω → ℝ) (S : Finset ι) (y : Ω) :
    0 ≤ P.block X S y :=
  sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (abs_nonneg _)

theorem mean_sum (S : Finset ι) (f : ι → Ω → ℝ) :
    Q.mean (fun y => ∑ i ∈ S, f i y) = ∑ i ∈ S, Q.mean (f i) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

/-- Each group inherits a cosh estimate with variance proxy mass(S)² v.
All scores live on the same path space and can be arbitrarily dependent. -/
theorem cosh_block {X : ι → Ω → ℝ} {v : ℝ} (S : Finset ι)
    (hx : ∀ i ∈ S, Q.CoshBound (X i) v) :
    Q.CoshBound (P.block X S) ((P.mass S) ^ 2 * v) := by
  intro s
  rcases (P.mass_nonneg S).eq_or_lt with hzero | hpos
  · have hw := (sum_eq_zero_iff_of_nonneg (fun i _ => P.nonneg i)).mp hzero.symm
    have hb (y : Ω) : P.block X S y = 0 :=
      sum_eq_zero fun i hi => by rw [hw i hi, zero_mul]
    simp only [hb, ← hzero, mul_zero, cosh_zero, mean_const, zero_pow (by decide : 2 ≠ 0),
      zero_mul, zero_div, exp_zero, le_refl]
  let m := P.mass S
  change 0 < m at hpos
  let w := fun i => P.weight i / m
  have hw (i : ι) (_ : i ∈ S) : 0 ≤ w i := div_nonneg (P.nonneg i) hpos.le
  have ht : ∑ i ∈ S, w i = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact div_self hpos.ne'
  have point (y : Ω) :
      cosh (s * P.block X S y) ≤ ∑ i ∈ S, w i * cosh ((s * m) * X i y) := by
    have scale : ∑ i ∈ S, w i * ((s * m) * |X i y|) = s * P.block X S y := by
      rw [block, mul_sum]
      apply sum_congr rfl
      intro i _
      calc
        _ = (P.weight i / m * m) * (s * |X i y|) := by dsimp only [w]; ring
        _ = _ := by rw [div_mul_cancel₀ _ hpos.ne']; ring
    have even (z : ℝ) : cosh ((s * m) * |z|) = cosh ((s * m) * z) := by
      rw [← cosh_abs, abs_mul, abs_abs, ← abs_mul, cosh_abs]
    have hj := cosh_jensen S hw ht (fun i => (s * m) * |X i y|)
    simpa only [scale, even] using hj
  let B := exp ((s * m) ^ 2 * v / 2)
  calc
    _ ≤ Q.mean (fun y => ∑ i ∈ S, w i * cosh ((s * m) * X i y)) := Q.mono point
    _ = ∑ i ∈ S, w i * Q.mean (fun y => cosh ((s * m) * X i y)) := by
      rw [Q.mean_sum S (fun i y => w i * cosh ((s * m) * X i y))]
      simp only [mean_scale]
    _ ≤ ∑ i ∈ S, w i * B :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi (s * m)) (hw i hi)
    _ = B := by rw [← sum_mul, ht, one_mul]
    _ = _ := by dsimp only [B, m]; rw [mul_pow, mul_assoc]

/-- The two moment inputs to piece_moments, simultaneously for any group. -/
theorem address_moments {X : ι → Ω → ℝ} {v : ℝ} (hx : ∀ i, Q.CoshBound (X i) v) :
    Q.CoshBound (P.block X univ) v ∧
    ∀ S : Finset ι, Q.mean (fun y => (P.block X S y) ^ 2) ≤ (P.mass S) ^ 2 * v := by
  constructor
  · have hm : P.mass univ = 1 := P.total
    simpa only [hm, one_pow, one_mul] using Q.cosh_block P univ (fun i _ => hx i)
  · exact fun S => Q.second_moment (Q.cosh_block P S (fun i _ => hx i))

end Law

/-! ### Bounded increments on a finite path space -/

/-- The cumulative score before step k, with steps numbered from zero. -/
def score (X : ℕ → Ω → ℝ) (k : ℕ) (y : Ω) : ℝ :=
  ∑ t ∈ range k, X t y

namespace Law
variable (Q : Law Ω) {β : Type*} [DecidableEq β]

/-- A finite version of conditioning. The last factor has weighted sum zero
on every fiber, and the first factor is constant there. No division by the
probability of a prefix is needed. -/
theorem centered_product {p : Ω → β} {f x : Ω → ℝ}
    (hp : ∀ y z, p y = p z → f y = f z)
    (hc : ∀ b, ∑ y ∈ univ.filter (fun y => p y = b), Q.weight y * x y = 0) :
    Q.mean (fun y => f y * x y) = 0 := by
  have maps : ∀ y ∈ (univ : Finset Ω), p y ∈ univ.image p :=
    fun y hy => mem_image.mpr ⟨y, hy, rfl⟩
  rw [mean, ← sum_fiberwise_of_maps_to maps]
  apply sum_eq_zero
  intro b hb
  obtain ⟨z, _, hz⟩ := mem_image.mp hb
  calc
    _ = f z * ∑ y ∈ univ.filter (fun y => p y = b), Q.weight y * x y := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y hy
      rw [hp y z ((mem_filter.mp hy).2.trans hz.symm), mul_left_comm]
    _ = 0 := by rw [hc, mul_zero]

/-- A single conditional exponential step. Only the tilted first moment
has to vanish for this particular value of s. -/
theorem exp_step (S x : Ω → ℝ) (s : ℝ) (hx : ∀ y, |x y| ≤ 1)
    (hc : Q.mean (fun y => exp (s * S y) * x y) = 0) :
    Q.mean (fun y => exp (s * (S y + x y))) ≤
      exp (s ^ 2 / 2) * Q.mean (fun y => exp (s * S y)) := by
  calc
    _ ≤ Q.mean (fun y => exp (s ^ 2 / 2) * exp (s * S y) +
        sinh s * (exp (s * S y) * x y)) := by
      apply Q.mono
      intro y
      rw [mul_add, exp_add, mul_comm s (x y)]
      calc
        _ ≤ exp (s * S y) * (exp (s ^ 2 / 2) + x y * sinh s) :=
          mul_le_mul_of_nonneg_left ((exp_mul_le_cosh_add_mul_sinh (hx y) s).trans
            (add_le_add_right (cosh_le_exp_half_sq s) _)) (exp_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [mean_add, mean_scale, mean_scale, hc, mul_zero, add_zero]

/-- Path-space hypotheses at time t. Equal prefix labels fix the score so far.
The second condition is the unconditional weighted sum on each prefix fiber. -/
def Centered (p : ℕ → Ω → β) (X : ℕ → Ω → ℝ) (t : ℕ) : Prop :=
  (∀ y z, p t y = p t z → score X t y = score X t z) ∧
  (∀ b, ∑ y ∈ univ.filter (fun y => p t y = b), Q.weight y * X t y = 0)

/-- Exponential moment for a bounded, prefix-centered cumulative score. -/
theorem exp_score {n : ℕ} {p : ℕ → Ω → β} {X : ℕ → Ω → ℝ}
    (hx : ∀ t < n, ∀ y, |X t y| ≤ 1) (hc : ∀ t < n, Q.Centered p X t) (s : ℝ) :
    Q.mean (fun y => exp (s * score X n y)) ≤ exp (s ^ 2 * n / 2) := by
  induction n with
  | zero => simp [score, mean_const]
  | succ k ih =>
    have hk := hc k (Nat.lt_succ_self _)
    have ht : Q.mean (fun y => exp (s * score X k y) * X k y) = 0 :=
      Q.centered_product (p := p k) (fun y z h => by rw [hk.1 y z h]) hk.2
    have prev := ih (fun t h => hx t (Nat.lt_succ_of_lt h))
      (fun t h => hc t (Nat.lt_succ_of_lt h))
    have nextScore (y : Ω) : score X (k + 1) y = score X k y + X k y :=
      sum_range_succ (fun t => X t y) k
    simp_rw [nextScore]
    calc
      _ ≤ exp (s ^ 2 / 2) * Q.mean (fun y => exp (s * score X k y)) :=
        Q.exp_step (score X k) (X k) s (hx k (Nat.lt_succ_self _)) ht
      _ ≤ exp (s ^ 2 / 2) * exp (s ^ 2 * k / 2) :=
        mul_le_mul_of_nonneg_left prev (exp_nonneg _)
      _ = _ := by rw [← exp_add, Nat.cast_succ]; congr 1; ring

/-- The two signs of the exponential estimate give the scaled cosh estimate. -/
theorem cosh_score {n : ℕ} {p : ℕ → Ω → β} {X : ℕ → Ω → ℝ} (d : ℝ)
    (hx : ∀ t < n, ∀ y, |X t y| ≤ 1) (hc : ∀ t < n, Q.Centered p X t) :
    Q.CoshBound (fun y => d * score X n y) (d ^ 2 * n) := by
  intro s
  have pos := Q.exp_score hx hc (s * d)
  have neg := Q.exp_score hx hc (-(s * d))
  rw [neg_sq] at neg
  have blend (z : ℝ) : cosh (s * (d * z)) =
      1 / 2 * (exp (s * d * z) + exp (-(s * d) * z)) := by
    rw [cosh_eq, ← mul_assoc, neg_mul]; ring
  simp_rw [blend]
  rw [mean_scale, mean_add, ← mul_assoc (s ^ 2), ← mul_pow]
  linarith only [pos, neg]

/-- The remaining first- and second-moment assertions for a single unscaled score. -/
theorem score_stats {n : ℕ} {p : ℕ → Ω → β} {X : ℕ → Ω → ℝ}
    (hx : ∀ t < n, ∀ y, |X t y| ≤ 1) (hc : ∀ t < n, Q.Centered p X t) :
    Q.mean (score X n) = 0 ∧ Q.mean (fun y => (score X n y) ^ 2) ≤ n := by
  constructor
  · rw [show score X n = fun y => ∑ t ∈ range n, X t y from rfl, Q.mean_sum _ X]
    apply sum_eq_zero
    intro t ht
    have h := Q.centered_product (p := p t) (f := fun _ => 1) (fun _ _ _ => rfl)
      (hc t (mem_range.mp ht)).2
    simpa only [one_mul] using h
  · simpa only [one_mul, one_pow] using Q.second_moment (Q.cosh_score 1 hx hc)

/-- Multiply the unscaled score g_i by d before applying address weights. -/
def scaledScores (d : ℝ) (n : ℕ) (X : ι → ℕ → Ω → ℝ) (i : ι) (y : Ω) : ℝ :=
  d * score (X i) n y

/-- From the prefix conditions to the two moment inputs on all address groups.
For d ≥ 0 the absolute values in block give exactly d times the absolute scores. -/
theorem score_moments [Fintype ι] (P : Law ι) {n : ℕ} {p : ℕ → Ω → β}
    {X : ι → ℕ → Ω → ℝ} (d : ℝ)
    (hx : ∀ i t, t < n → ∀ y, |X i t y| ≤ 1)
    (hc : ∀ i t, t < n → Q.Centered p (X i) t) :
    Q.CoshBound (P.block (scaledScores d n X) univ) ((d * √(n : ℝ)) ^ 2) ∧
    ∀ S : Finset ι, Q.mean (fun y => (P.block (scaledScores d n X) S y) ^ 2) ≤
      (P.mass S) ^ 2 * (d * √(n : ℝ)) ^ 2 := by
  rw [mul_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
  exact Q.address_moments P (fun i => Q.cosh_score d (hx i) (hc i))

/-- Direct substitution from bounded path scores. The conclusion uses the
literal d * sum of absolute scores of §3. Only the deterministic shift and
the two correction widths are supplied from the residual analysis. -/
theorem score_errors [Fintype ι] (P : Law ι) (S : Finset ι) {n : ℕ} {p : ℕ → Ω → β}
    {X : ι → ℕ → Ω → ℝ} {d C : ℝ} {H J : Ω → ℝ}
    (hx : ∀ i t, t < n → ∀ y, |X i t y| ≤ 1)
    (hc : ∀ i t, t < n → Q.Centered p (X i) t)
    (hd : 0 ≤ d) (hc₀ : 0 ≤ C) (hcr : C ≤ (d * √(n : ℝ)) ^ 2)
    (hu : (d * √(n : ℝ)) ^ 2 ≤ 1)
    (hH : ∀ y, H y ≤ 4 * P.mass S * (d * √(n : ℝ)) ^ 2)
    (hJ : ∀ y, J y ≤ H y) :
    let r := d * √(n : ℝ)
    let R := fun (T : Finset ι) (y : Ω) => d * ∑ i ∈ T, P.weight i * |score (X i) n y|
    Q.mean (fun y => (exp (R univ y + C) - exp (-(R univ y + C))) * (2 * R S y) +
        exp (R univ y + C) * H y) ≤ 57 * P.mass S * r ^ 2 ∧
    2 * Q.mean (fun y => R S y * (R univ y + C)) +
        Q.mean (fun y => exp (-(R univ y + C)) * J y) ≤ 8 * P.mass S * r ^ 2 := by
  obtain ⟨hall, hgroup⟩ := Q.score_moments P d hx hc
  have hb (T : Finset ι) (y : Ω) : P.block (scaledScores d n X) T y =
      d * ∑ i ∈ T, P.weight i * |score (X i) n y| := by
    rw [block, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [scaledScores, abs_mul, abs_of_nonneg hd, mul_left_comm]
  have result := Q.piece_errors (U := fun y => 2 * P.block (scaledScores d n X) S y)
    (P.mass_nonneg S) (P.block_nonneg _ univ) hc₀ hcr hu hall (hgroup S)
    (fun _ => rfl) hH hJ
  simpa only [hb] using result

end Law

end PieceMean

#print axioms PieceMean.Law.second_moment
#print axioms PieceMean.Law.exp_shift
#print axioms PieceMean.Law.gap_square
#print axioms PieceMean.Law.exp_shift_nine
#print axioms PieceMean.Law.gap_square_uniform
#print axioms PieceMean.Law.mixed_gap
#print axioms PieceMean.Law.mixed_linear
#print axioms PieceMean.Law.piece_moments
#print axioms PieceMean.Law.piece_errors
#print axioms PieceMean.negative_mass_counterexample
#print axioms PieceMean.cosh_jensen
#print axioms PieceMean.Law.cosh_block
#print axioms PieceMean.Law.address_moments
#print axioms PieceMean.Law.exp_score
#print axioms PieceMean.Law.cosh_score
#print axioms PieceMean.Law.score_stats
#print axioms PieceMean.Law.score_moments
#print axioms PieceMean.Law.score_errors
