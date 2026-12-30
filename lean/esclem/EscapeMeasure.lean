import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a one-sided price to an absolute event bound

The first section of `monograph/derivations/escape.md` on an arbitrary finite
space. A signed measure is its real-valued mass function. The sign of an
atom and its Boolean label are separate throughout.

Use `Block.event_bound` with the normalized constraint (2) on one event.
Use `Block.escape_measure` with the original smoothed price on a family.
The common construction works for every shift b ≤ 1/9 before specialization
to the exact radical `beta`.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace EscapeMeasure

variable {Ω : Type*} [Fintype Ω]

/-- The integral of a real function against a finite mass function. -/
def mean (p f : Ω → ℝ) : ℝ := ∑ x, p x * f x

def variance (p f : Ω → ℝ) : ℝ :=
  mean p (fun x => (f x - mean p f) ^ 2)

structure IsLaw (p : Ω → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  mass : ∑ x, p x = 1

namespace IsLaw

variable {p : Ω → ℝ}

theorem mean_affine (hp : IsLaw p) (f : Ω → ℝ) (a b : ℝ) :
    mean p (fun x => a * f x + b) = a * mean p f + b := by
  calc
    _ = ∑ x, (a * (p x * f x) + b * p x) := by
      unfold mean
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.mass, mul_one, mean]

theorem variance_eq (hp : IsLaw p) (f : Ω → ℝ) :
    variance p f = mean p (fun x => f x ^ 2) - mean p f ^ 2 := by
  calc
    _ = ∑ x, (p x * f x ^ 2 - (2 * mean p f) * (p x * f x) +
               mean p f ^ 2 * p x) := by
      unfold variance mean
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hp.mass]
      unfold mean
      ring

/-- Cauchy–Schwarz for a probability law, from the variance of the modulus. -/
theorem mean_abs_sq_le (hp : IsLaw p) (f : Ω → ℝ) :
    mean p (fun x => |f x|) ^ 2 ≤ mean p (fun x => f x ^ 2) := by
  have h : 0 ≤ variance p (fun x => |f x|) :=
    sum_nonneg fun x _ => mul_nonneg (hp.nonneg x) (sq_nonneg _)
  rw [hp.variance_eq] at h
  simp only [sq_abs] at h
  exact sub_nonneg.mp h

end IsLaw

/-- The numerical parameter in (2). -/
def beta : ℝ := 5 - 2 * Real.sqrt 6

theorem beta_range : 0 < beta ∧ beta < 1 / 9 := by
  have hi : Real.sqrt 6 < 5 / 2 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have lo : 22 / 9 < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold beta
  constructor <;> linarith

/-- The fresh-root input data, before any cylinder inequality is imposed. -/
structure Block (Ω : Type*) [Fintype Ω] where
  label : Ω → Bool
  μ₁ : Ω → ℝ
  μ₀ : Ω → ℝ
  Z : Ω → ℝ
  law₁ : IsLaw μ₁
  law₀ : IsLaw μ₀
  support₁ : ∀ x, label x = false → μ₁ x = 0
  support₀ : ∀ x, label x = true → μ₀ x = 0
  normalized : mean μ₁ Z = 1
  var_le : variance μ₁ Z ≤ 2

namespace Block

variable (B : Block Ω) (b : ℝ)

def side (s : Bool) : Finset Ω := univ.filter (fun x => B.label x = s)

def D (x : Ω) : ℝ := (B.Z x - b) / (1 - b)

def lam (x : Ω) : ℝ := B.μ₁ x * B.D b x - B.μ₀ x

theorem D_mean (hb : b < 1) : mean B.μ₁ (B.D b) = 1 := by
  have hn := ne_of_gt (sub_pos.mpr hb)
  calc
    _ = mean B.μ₁ (fun x => (1 - b)⁻¹ * B.Z x + (-b) / (1 - b)) := by
      congr 1
      funext x
      unfold D
      rw [sub_div, neg_div, div_eq_mul_inv, mul_comm, sub_eq_add_neg]
    _ = 1 := by
      rw [B.law₁.mean_affine, B.normalized]
      field_simp
      ring

theorem D_second (hb : b < 1) :
    mean B.μ₁ (fun x => B.D b x ^ 2) = 1 + variance B.μ₁ B.Z / (1 - b) ^ 2 := by
  have hn := ne_of_gt (sub_pos.mpr hb)
  have hv : variance B.μ₁ (B.D b) = variance B.μ₁ B.Z / (1 - b) ^ 2 := by
    unfold variance
    rw [B.D_mean b hb, B.normalized]
    unfold mean
    rw [sum_div]
    apply sum_congr rfl
    intro x _
    change B.μ₁ x * (B.D b x - 1) ^ 2 = B.μ₁ x * (B.Z x - 1) ^ 2 / (1 - b) ^ 2
    rw [D, div_sub_one hn, show B.Z x - b - (1 - b) = B.Z x - 1 by ring,
        div_pow, mul_div_assoc]
  rw [B.law₁.variance_eq, B.D_mean b hb] at hv
  linarith

theorem D_second_le (hb : b ≤ 1 / 9) :
    mean B.μ₁ (fun x => B.D b x ^ 2) ≤ 113 / 32 := by
  have hb' : b < 1 := by linarith
  rw [B.D_second b hb']
  have h : (8 / 9 : ℝ) ^ 2 ≤ (1 - b) ^ 2 :=
    pow_le_pow_left (by norm_num) (by linarith) 2
  have hp : 0 < (1 - b) ^ 2 := pow_pos (sub_pos.mpr hb') 2
  have hvar : variance B.μ₁ B.Z / (1 - b) ^ 2 ≤ 81 / 32 := by
    apply (div_le_iff hp).2
    linarith only [B.var_le, h]
  linarith only [hvar]

theorem D_abs_le (hb : b ≤ 1 / 9) :
    mean B.μ₁ (fun x => |B.D b x|) < 19 / 10 := by
  have h := (B.law₁.mean_abs_sq_le (B.D b)).trans (B.D_second_le b hb)
  by_contra! hn
  have hs := pow_le_pow_left (by norm_num : (0 : ℝ) ≤ 19 / 10) hn 2
  linarith only [hs, h]

/-- The two nonnegative Jordan parts, computed atom by atom. -/
def plus (x : Ω) : ℝ := max (B.lam b x) 0

def minus (x : Ω) : ℝ := max (-B.lam b x) 0

def M : ℝ := ∑ x, B.plus b x

theorem plus_nonneg (x : Ω) : 0 ≤ B.plus b x := le_max_right _ _

theorem minus_nonneg (x : Ω) : 0 ≤ B.minus b x := le_max_right _ _

theorem jordan (x : Ω) :
    B.plus b x - B.minus b x = B.lam b x ∧ B.plus b x * B.minus b x = 0 := by
  unfold plus minus
  rcases le_total 0 (B.lam b x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero, mul_zero]
    exact ⟨rfl, rfl⟩
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg, zero_mul]
    exact ⟨rfl, rfl⟩

theorem lam_mass (hb : b < 1) : ∑ x, B.lam b x = 0 := by
  unfold lam
  rw [sum_sub_distrib, B.law₀.mass, ← mean, B.D_mean b hb, sub_self]

theorem jordan_mass (hb : b < 1) :
    ∑ x, B.plus b x = B.M b ∧ ∑ x, B.minus b x = B.M b := by
  refine ⟨rfl, ?_⟩
  have h : ∑ x, (B.plus b x - B.minus b x) = 0 := by
    simp_rw [fun x => (B.jordan b x).1]
    exact B.lam_mass b hb
  rw [sum_sub_distrib] at h
  exact (sub_eq_zero.mp h).symm

/-- Disjoint supports let us take the positive part before multiplying by μ₁.
This does not assert that every true atom of λ is nonnegative. -/
theorem plus_eq (x : Ω) : B.plus b x = B.μ₁ x * max (B.D b x) 0 := by
  unfold plus lam
  cases h : B.label x with
  | false =>
    rw [B.support₁ x h, zero_mul, zero_sub, zero_mul,
        max_eq_right (neg_nonpos.mpr (B.law₀.nonneg x))]
  | true =>
    rw [B.support₀ x h, sub_zero]
    rcases le_total 0 (B.D b x) with hd | hd
    · rw [max_eq_left hd, max_eq_left (mul_nonneg (B.law₁.nonneg x) hd)]
    · rw [max_eq_right hd, mul_zero,
          max_eq_right (mul_nonpos_of_nonneg_of_nonpos (B.law₁.nonneg x) hd)]

theorem M_eq_mean : B.M b = mean B.μ₁ (fun x => max (B.D b x) 0) :=
  sum_congr rfl fun x _ => B.plus_eq b x

theorem M_eq (hb : b < 1) :
    B.M b = (1 + mean B.μ₁ (fun x => |B.D b x|)) / 2 := by
  have h : 2 * B.M b = mean B.μ₁ (B.D b) + mean B.μ₁ (fun x => |B.D b x|) := by
    rw [B.M_eq_mean]
    unfold mean
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases le_total 0 (B.D b x) with hd | hd
    · simp only [max_eq_left hd, abs_of_nonneg hd]
      ring
    · simp only [max_eq_right hd, abs_of_nonpos hd]
      ring
  rw [B.D_mean b hb] at h
  linarith only [h]

theorem M_bounds (hb : b ≤ 1 / 9) : 1 ≤ B.M b ∧ B.M b ≤ 29 / 20 := by
  have hb' : b < 1 := by linarith
  constructor
  · rw [B.M_eq_mean, ← B.D_mean b hb']
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (B.law₁.nonneg x)
  · rw [B.M_eq b hb']
    linarith only [B.D_abs_le b hb]

/-- The remaining mass after reserving two thirds of the negative part. -/
def a : ℝ := 1 - 2 / 3 * B.M b

def nu (x : Ω) : ℝ := 2 / 3 * B.minus b x + B.a b * B.μ₁ x

def sigma (x : Ω) : ℝ := B.nu b x + 4 / 3 * B.lam b x

theorem a_lower (hb : b ≤ 1 / 9) : 1 / 30 ≤ B.a b := by
  unfold a
  linarith only [(B.M_bounds b hb).2]

theorem nu_dominates (x : Ω) : B.a b * B.μ₁ x ≤ B.nu b x := by
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (B.minus_nonneg b x))

theorem nu_law (hb : b ≤ 1 / 9) : IsLaw (B.nu b) := by
  constructor
  · intro x
    have ha : 0 ≤ B.a b := le_trans (by norm_num) (B.a_lower b hb)
    exact (mul_nonneg ha (B.law₁.nonneg x)).trans (B.nu_dominates b x)
  · have hm := (B.jordan_mass b (by linarith)).2
    unfold nu
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hm, B.law₁.mass, a]
    ring

theorem sigma_mass (hb : b ≤ 1 / 9) : ∑ x, B.sigma b x = 1 := by
  unfold sigma
  rw [sum_add_distrib, ← mul_sum, (B.nu_law b hb).mass, B.lam_mass b (by linarith),
      mul_zero, add_zero]

theorem sigma_jordan (x : Ω) :
    B.sigma b x = 4 / 3 * B.plus b x - 2 / 3 * B.minus b x + B.a b * B.μ₁ x := by
  unfold sigma nu
  rw [← (B.jordan b x).1]
  ring

theorem sigma_add_nu (x : Ω) :
    B.sigma b x + B.nu b x = 4 / 3 * B.plus b x + 2 * B.a b * B.μ₁ x := by
  rw [B.sigma_jordan b x, nu]
  ring

theorem sigma_add_nu_nonneg (hb : b ≤ 1 / 9) (x : Ω) :
    0 ≤ B.sigma b x + B.nu b x := by
  have ha : 0 ≤ B.a b := le_trans (by norm_num) (B.a_lower b hb)
  rw [B.sigma_add_nu]
  exact add_nonneg (mul_nonneg (by norm_num) (B.plus_nonneg b x))
    (mul_nonneg (mul_nonneg (by norm_num) ha) (B.law₁.nonneg x))

theorem sigma_l1 (hb : b ≤ 1 / 9) :
    ∑ x, |B.sigma b x| ≤ 1 + 4 / 3 * B.M b ∧
    1 + 4 / 3 * B.M b ≤ 44 / 15 ∧ (44 : ℝ) / 15 < 3 := by
  refine ⟨?_, ?_, by norm_num⟩
  · calc
      _ ≤ ∑ x, (B.nu b x + 4 / 3 * B.plus b x) := by
        apply sum_le_sum
        intro x _
        apply abs_le.mpr
        constructor
        · linarith only [B.sigma_add_nu_nonneg b hb x, B.plus_nonneg b x]
        · unfold sigma
          exact add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) _
      _ = _ := by rw [sum_add_distrib, ← mul_sum, (B.nu_law b hb).mass, M]
  · linarith only [(B.M_bounds b hb).2]

/-- Partition an integral by the two labels, including atoms of zero weight. -/
theorem sum_sides (p : Ω → ℝ) :
    ∑ x ∈ B.side true, p x + ∑ x ∈ B.side false, p x = ∑ x, p x := by
  unfold side
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases h : B.label x <;> simp [h]

theorem zero_side_atoms (x : Ω) (hx : B.label x = false) :
    B.lam b x = -B.μ₀ x ∧ B.nu b x = 2 / 3 * B.μ₀ x ∧
      B.sigma b x = -(2 / 3) * B.μ₀ x := by
  have hl : B.lam b x = -B.μ₀ x := by
    rw [lam, B.support₁ x hx, zero_mul, zero_sub]
  have hn : B.nu b x = 2 / 3 * B.μ₀ x := by
    rw [nu, minus, hl, neg_neg, max_eq_left (B.law₀.nonneg x), B.support₁ x hx,
        mul_zero, add_zero]
  refine ⟨hl, hn, ?_⟩
  rw [sigma, hn, hl]
  ring

theorem zero_side_mass : ∑ x ∈ B.side false, B.μ₀ x = 1 := by
  have h : ∑ x ∈ B.side true, B.μ₀ x = 0 :=
    sum_eq_zero fun x hx => B.support₀ x (mem_filter.mp hx).2
  have hs := B.sum_sides B.μ₀
  rw [h, zero_add, B.law₀.mass] at hs
  exact hs

theorem lam_labels (hb : b < 1) :
    ∑ x ∈ B.side false, B.lam b x = -1 ∧ ∑ x ∈ B.side true, B.lam b x = 1 := by
  have hf : ∑ x ∈ B.side false, B.lam b x = -1 := by
    calc
      _ = ∑ x ∈ B.side false, -B.μ₀ x :=
        sum_congr rfl fun x hx => (B.zero_side_atoms b x (mem_filter.mp hx).2).1
      _ = _ := by rw [sum_neg_distrib, B.zero_side_mass]
  exact ⟨hf, by linarith only [hf, B.sum_sides (B.lam b), B.lam_mass b hb]⟩

theorem nu_labels (hb : b ≤ 1 / 9) :
    ∑ x ∈ B.side false, B.nu b x = 2 / 3 ∧ ∑ x ∈ B.side true, B.nu b x = 1 / 3 := by
  have hf : ∑ x ∈ B.side false, B.nu b x = 2 / 3 := by
    calc
      _ = ∑ x ∈ B.side false, 2 / 3 * B.μ₀ x :=
        sum_congr rfl fun x hx => (B.zero_side_atoms b x (mem_filter.mp hx).2).2.1
      _ = _ := by rw [← mul_sum, B.zero_side_mass, mul_one]
  exact ⟨hf, by linarith only [hf, B.sum_sides (B.nu b), (B.nu_law b hb).mass]⟩

theorem sigma_labels (hb : b ≤ 1 / 9) :
    ∑ x ∈ B.side false, B.sigma b x = -(2 / 3) ∧
    ∑ x ∈ B.side true, B.sigma b x = 5 / 3 := by
  have hf : ∑ x ∈ B.side false, B.sigma b x = -(2 / 3) := by
    calc
      _ = ∑ x ∈ B.side false, -(2 / 3) * B.μ₀ x :=
        sum_congr rfl fun x hx => (B.zero_side_atoms b x (mem_filter.mp hx).2).2.2
      _ = _ := by rw [← mul_sum, B.zero_side_mass, mul_one]
  exact ⟨hf, by linarith only [hf, B.sum_sides (B.sigma b), B.sigma_mass b hb]⟩

/-- Price in the unnormalized form from the smoothed proof. -/
def price (A q : ℝ) (T : Finset Ω) : Prop :=
  A * ((∑ x ∈ T, B.μ₁ x * (B.Z x - b)) - (1 - b) * ∑ x ∈ T, B.μ₀ x) ≤
    q * ∑ x ∈ T, B.μ₁ x

variable {A q : ℝ}

/-- Exact translation to (2). Neither side divides by the event mass. -/
theorem price_iff (hb : b < 1) (hA : 0 < A) (T : Finset Ω) :
    B.price b A q T ↔
    ∑ x ∈ T, B.lam b x ≤ q / ((1 - b) * A) * ∑ x ∈ T, B.μ₁ x := by
  have h : 0 < 1 - b := sub_pos.mpr hb
  have heq : (∑ x ∈ T, B.lam b x) * ((1 - b) * A) =
      A * ((∑ x ∈ T, B.μ₁ x * (B.Z x - b)) - (1 - b) * ∑ x ∈ T, B.μ₀ x) := by
    rw [sum_mul, mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro x _
    unfold lam D
    field_simp
    ring
  rw [price, div_mul_eq_mul_div, le_div_iff (mul_pos h hA), heq]

/-- Cost of replacing the reference law by ν using only the reserve 1/30. -/
theorem price_factor (hb : b ≤ 1 / 9) (hA : 0 < A) (hq : 0 ≤ q) :
    4 / 3 * (q / ((1 - b) * A)) ≤ 45 * q / A * (1 / 30) := by
  have h : 0 < 1 - b := by linarith
  rw [← mul_div_assoc, div_le_iff (mul_pos h hA)]
  calc
    _ ≤ 45 * q * (1 / 30) * (1 - b) := by
      linarith only [mul_nonneg hq (sub_nonneg.mpr hb)]
    _ = _ := by
      field_simp
      ring

theorem event_reserve (hb : b ≤ 1 / 9) (T : Finset Ω) :
    1 / 30 * (∑ x ∈ T, B.μ₁ x) ≤ ∑ x ∈ T, B.nu b x := by
  rw [mul_sum]
  exact sum_le_sum fun x _ =>
    (mul_le_mul_of_nonneg_right (B.a_lower b hb) (B.law₁.nonneg x)).trans (B.nu_dominates b x)

/-- Equation (3) for any one event satisfying (2), even at zero ν-mass. -/
theorem event_bound (hb : b ≤ 1 / 9) (hA : 0 < A) (hq : 0 ≤ q) (T : Finset Ω)
    (hp : ∑ x ∈ T, B.lam b x ≤ q / ((1 - b) * A) * ∑ x ∈ T, B.μ₁ x) :
    |∑ x ∈ T, B.sigma b x| ≤ (1 + 45 * q / A) * ∑ x ∈ T, B.nu b x := by
  have hc : 0 ≤ 45 * q / A := div_nonneg (mul_nonneg (by norm_num) hq) hA.le
  rw [add_mul, one_mul]
  apply abs_le.mpr
  constructor
  · have hl : 0 ≤ ∑ x ∈ T, (B.sigma b x + B.nu b x) :=
      sum_nonneg fun x _ => B.sigma_add_nu_nonneg b hb x
    rw [sum_add_distrib] at hl
    have hn : 0 ≤ ∑ x ∈ T, B.nu b x := sum_nonneg fun x _ => (B.nu_law b hb).nonneg x
    linarith only [hl, mul_nonneg hc hn]
  · unfold sigma
    rw [sum_add_distrib, ← mul_sum]
    apply add_le_add_left
    have hm : 0 ≤ ∑ x ∈ T, B.μ₁ x := sum_nonneg fun x _ => B.law₁.nonneg x
    calc
      _ ≤ 4 / 3 * (q / ((1 - b) * A) * ∑ x ∈ T, B.μ₁ x) :=
        mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ 45 * q / A * (1 / 30 * ∑ x ∈ T, B.μ₁ x) := by
        rw [← mul_assoc, ← mul_assoc (45 * q / A)]
        exact mul_le_mul_of_nonneg_right (price_factor b hb hA hq) hm
      _ ≤ _ := mul_le_mul_of_nonneg_left (B.event_reserve b hb T) hc

/-- A negative-label singleton defeats every proposed finite lower multiplier
of μ₁. On precisely this atom the replacement bound σ ≥ -ν is tight. -/
theorem no_lower_multiplier :
    ∃ x, B.label x = false ∧ (∀ c : ℝ, B.lam b x < c * B.μ₁ x) ∧
      0 < B.nu b x ∧ B.sigma b x = -B.nu b x := by
  obtain ⟨x, hx⟩ : ∃ x, 0 < B.μ₀ x := by
    by_contra! h
    have hs : ∑ x, B.μ₀ x ≤ 0 := sum_nonpos fun x _ => h x
    linarith only [hs, B.law₀.mass]
  have hf : B.label x = false := by
    cases h : B.label x with
    | false => rfl
    | true => exact False.elim ((ne_of_gt hx) (B.support₀ x h))
  obtain ⟨hl, hn, hs⟩ := B.zero_side_atoms b x hf
  refine ⟨x, hf, ?_, ?_, ?_⟩
  · intro c
    rw [hl, B.support₁ x hf, mul_zero]
    exact neg_neg_of_pos hx
  · rw [hn]
    exact mul_pos (by norm_num) hx
  · rw [hs, hn, neg_mul]

/-- The block construction for any family of cylinders. Width zero is allowed.
All events share the same ν and σ. -/
theorem escape_measure {ι : Type*} (T : ι → Finset Ω) (width : ι → ℕ)
    (hA : 0 < A) (hp : ∀ i, B.price beta A (width i) (T i)) :
    (∑ x, B.lam beta x) = 0 ∧
    (∑ x, B.plus beta x) = B.M beta ∧ (∑ x, B.minus beta x) = B.M beta ∧
    B.M beta ≤ 29 / 20 ∧ 1 / 30 ≤ B.a beta ∧
    IsLaw (B.nu beta) ∧ (∑ x, B.sigma beta x) = 1 ∧
    (∀ x, 0 ≤ B.sigma beta x + B.nu beta x) ∧
    (∑ x ∈ B.side false, B.sigma beta x) = -(2 / 3) ∧
    (∑ x ∈ B.side true, B.sigma beta x) = 5 / 3 ∧
    (∑ x, |B.sigma beta x|) ≤ 44 / 15 ∧
    ∀ i, |∑ x ∈ T i, B.sigma beta x| ≤
      (1 + 45 * (width i : ℝ) / A) * ∑ x ∈ T i, B.nu beta x := by
  have hb := beta_range.2.le
  have hb' : beta < 1 := by linarith
  obtain ⟨hplus, hminus⟩ := B.jordan_mass beta hb'
  obtain ⟨hf, ht⟩ := B.sigma_labels beta hb
  obtain ⟨h₁, h₂, _⟩ := B.sigma_l1 beta hb
  refine ⟨B.lam_mass beta hb', hplus, hminus, (B.M_bounds beta hb).2, B.a_lower beta hb,
    B.nu_law beta hb, B.sigma_mass beta hb, B.sigma_add_nu_nonneg beta hb,
    hf, ht, h₁.trans h₂, ?_⟩
  intro i
  exact B.event_bound beta hb hA (Nat.cast_nonneg (width i)) (T i)
    ((B.price_iff beta hb' hA (T i)).mp (hp i))

end Block

/-! ## A priced block with a negative true atom

On two bits the first coordinate is the label. Conditional on either label
the second bit is fair. This tests the abstract hypotheses independently of
the recursive majority construction.
-/

namespace Example

def weight (s : Bool) (x : Bool × Bool) : ℝ :=
  if x.1 = s then 1 / 2 else 0

theorem law (s : Bool) : IsLaw (weight s) := by
  constructor
  · intro x
    unfold weight
    split <;> norm_num
  · cases s <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, weight]

def density (x : Bool × Bool) : ℝ :=
  (if x.2 then (12 : ℝ) / 5 else -(2 / 5)) * (1 - beta) + beta

theorem normalized : mean (weight true) density = 1 := by
  norm_num [mean, Fintype.sum_prod_type, Fintype.sum_bool, weight, density]
  ring

theorem var_le : variance (weight true) density ≤ 2 := by
  have h : (1 - beta) ^ 2 ≤ (1 : ℝ) ^ 2 :=
    pow_le_pow_left (by linarith only [beta_range.2]) (sub_le_self _ beta_range.1.le) 2
  rw [variance, normalized]
  norm_num [mean, Fintype.sum_prod_type, Fintype.sum_bool, weight, density]
  linarith only [h]

def block : Block (Bool × Bool) where
  label := Prod.fst
  μ₁ := weight true
  μ₀ := weight false
  Z := density
  law₁ := law true
  law₀ := law false
  support₁ := by intro x hx; simp [weight, hx]
  support₀ := by intro x hx; simp [weight, hx]
  normalized := normalized
  var_le := var_le

theorem D_eq (x : Bool × Bool) :
    block.D beta x = if x.2 then (12 : ℝ) / 5 else -(2 / 5) := by
  have hn : (1 - beta) ≠ 0 := by linarith only [beta_range.2]
  apply (div_eq_iff hn).mpr
  change density x - beta = _
  rw [density, add_sub_cancel_right]

/-- This includes all cylinders. Every positive width works on every subset. -/
theorem priced (q : ℕ) (T : Finset (Bool × Bool)) (hz : q = 0 → T = univ) :
    block.price beta (3 / 7) q T := by
  have hb : beta < 1 := by linarith only [beta_range.2]
  apply (block.price_iff beta hb (by norm_num : (0 : ℝ) < 3 / 7) T).mpr
  by_cases h : q = 0
  · rw [hz h, h, block.lam_mass beta hb, Nat.cast_zero, zero_div, zero_mul]
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
  have hl : 1 / 10 ≤ beta := by
    have hs : Real.sqrt 6 < 49 / 20 :=
      (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
    unfold beta
    linarith only [hs]
  have hc : (12 : ℝ) / 5 ≤ q / ((1 - beta) * (3 / 7)) := by
    apply (le_div_iff (mul_pos (sub_pos.mpr hb) (by norm_num))).2
    linarith only [hl, hq]
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [Block.lam, D_eq]
  apply (sub_le_self _ (block.law₀.nonneg x)).trans
  rw [mul_comm (block.μ₁ x)]
  apply mul_le_mul_of_nonneg_right _ (block.law₁.nonneg x)
  split
  · exact hc
  · exact le_trans (by norm_num) hc

theorem negative_true_atom :
    block.label (true, false) = true ∧ block.sigma beta (true, false) = -(1 / 30) := by
  have h₁ : block.μ₁ = weight true := rfl
  have h₀ : block.μ₀ = weight false := rfl
  refine ⟨rfl, ?_⟩
  norm_num [Block.sigma, Block.nu, Block.a, Block.M, Block.plus, Block.minus, Block.lam,
    Fintype.sum_prod_type, Fintype.sum_bool, D_eq, h₁, h₀, weight, max_def]

end Example
end EscapeMeasure

#print axioms EscapeMeasure.beta_range
#print axioms EscapeMeasure.Block.D_second
#print axioms EscapeMeasure.Block.D_abs_le
#print axioms EscapeMeasure.Block.jordan
#print axioms EscapeMeasure.Block.M_eq
#print axioms EscapeMeasure.Block.lam_labels
#print axioms EscapeMeasure.Block.nu_labels
#print axioms EscapeMeasure.Block.sigma_jordan
#print axioms EscapeMeasure.Block.sigma_l1
#print axioms EscapeMeasure.Block.price_iff
#print axioms EscapeMeasure.Block.event_bound
#print axioms EscapeMeasure.Block.no_lower_multiplier
#print axioms EscapeMeasure.Block.escape_measure
#print axioms EscapeMeasure.Example.priced
#print axioms EscapeMeasure.Example.negative_true_atom
