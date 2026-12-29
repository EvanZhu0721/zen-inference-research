import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Real Finset
open scoped BigOperators

/-!
# The entropy obstruction for parity laws

The coordinate set is finite and nonempty. Evidence is finite and real.
The discrete mixture index need not be finite. All logarithms are natural.
-/

noncomputable section
namespace EntropyParity

/-- A tangent used both for AM–GM and for the truncated expectation. -/
theorem log_tangent {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    log x + log a ≤ a * x - 1 := by
  rw [add_comm, ← log_mul ha.ne' hx.ne']
  exact log_le_sub_one_of_pos (mul_pos ha hx)

/-- Weighted AM–GM in exponential form, allowing zero weights. -/
theorem weighted_amgm {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hx : ∀ i, 0 < x i) :
    exp (∑ i, p i * log (x i)) ≤ ∑ i, p i * x i := by
  let m := ∑ i, p i * log (x i)
  have ht : ∑ i, p i * (log (x i) + -m) ≤ ∑ i, p i * (exp (-m) * x i - 1) := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
    simpa only [log_exp] using log_tangent (hx i) (exp_pos (-m))
  have h : 1 ≤ exp (-m) * ∑ i, p i * x i := by
    simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, hs, one_mul, mul_left_comm (p _) (exp (-m)), ← mul_sum] at ht
    change m + -m ≤ _ at ht
    linarith
  rw [exp_neg, ← div_eq_inv_mul, le_div_iff (exp_pos m), one_mul] at h
  exact h

/-- Avoid taking a logarithm of zero when a coordinate is unread. -/
theorem exp_rational_bound {z : ℝ} (hz : 0 ≤ z) :
    (1 - z) / (1 + z) ≤ exp (-2 * z) := by
  let f (x : ℝ) := exp (-2 * x) * (1 + x) - (1 - x)
  have df (x : ℝ) : HasDerivAt f (1 - exp (-2 * x) * (2 * x + 1)) x := by
    have h := hasDerivAt_id' x
    convert (((h.const_mul (-2)).exp.mul (h.const_add 1)).sub (h.const_sub 1)) using 1
    ring
  have mono : Monotone f := by
    apply monotone_of_deriv_nonneg (fun x => (df x).differentiableAt)
    intro x
    rw [(df x).deriv, sub_nonneg, neg_mul, exp_neg, ← div_eq_inv_mul,
      div_le_iff (exp_pos _), one_mul]
    exact add_one_le_exp _
  rw [div_le_iff (by linarith : 0 < 1 + z)]
  have h := mono hz
  simpa [f, sub_nonneg] using h

theorem tanh_half (t : ℝ) :
    tanh (t / 2) = (1 - exp (-t)) / (1 + exp (-t)) := by
  have h : exp (-(t / 2)) = exp (t / 2) * exp (-t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, h,
    ← mul_one_sub, ← mul_one_add, div_div_div_cancel_right _ (by norm_num : (2 : ℝ) ≠ 0),
    mul_div_mul_left _ _ (exp_pos _).ne']

theorem tanh_half_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tanh (t / 2) := by
  rw [tanh_half]
  exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
    (by positivity)

theorem tanh_half_le (t : ℝ) : tanh (t / 2) ≤ exp (-2 * exp (-t)) := by
  rw [tanh_half]
  exact exp_rational_bound (exp_pos _).le

universe u
variable {ι : Type u} [Fintype ι]

/-- Absolute parity moment of the product channel. -/
def Q (t : ι → ℝ) : ℝ := ∏ i, tanh (t i / 2)

theorem tanh_half_le_one (t : ℝ) : tanh (t / 2) ≤ 1 :=
  (tanh_half_le t).trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (exp_pos _).le))

theorem Q_nonneg {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) : 0 ≤ Q t :=
  prod_nonneg fun i _ => tanh_half_nonneg (ht i)

theorem Q_le_exp_sum {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    Q t ≤ exp (-2 * ∑ i, exp (-t i)) := by
  rw [mul_sum, exp_sum]
  exact prod_le_prod (fun i _ => tanh_half_nonneg (ht i)) fun i _ => tanh_half_le _

/-- Positive, potentially heterogeneous weights. -/
structure Weights (ι : Type*) where
  w : ι → ℝ
  pos : ∀ i, 0 < w i

namespace Weights
variable (a : Weights ι)

def W : ℝ := ∑ i, a.w i
def p (i : ι) : ℝ := a.w i / a.W
def H : ℝ := ∑ i, a.p i * log (1 / a.p i)
def T (t : ι → ℝ) : ℝ := ∑ i, a.w i * t i
def cost (t : ι → ℝ) : ℝ := ∑ i, a.w i * t i * tanh (t i / 2)

theorem T_nonneg {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) : 0 ≤ a.T t :=
  sum_nonneg fun i _ => mul_nonneg (a.pos i).le (ht i)

variable [Nonempty ι]

theorem W_pos : 0 < a.W := sum_pos (fun i _ => a.pos i) univ_nonempty

theorem p_pos (i : ι) : 0 < a.p i := div_pos (a.pos i) a.W_pos

theorem p_sum : ∑ i, a.p i = 1 := by
  simp only [p, ← sum_div]
  exact div_self a.W_pos.ne'

theorem H_nonneg : 0 ≤ a.H := by
  apply sum_nonneg
  intro i _
  have hi := a.p_pos i
  have h : a.p i ≤ 1 := by
    rw [← a.p_sum]
    exact single_le_sum (f := a.p) (fun j _ => (a.p_pos j).le) (mem_univ i)
  exact mul_nonneg hi.le (log_nonneg ((le_div_iff hi).mpr (by simpa using h)))

/-- AM–GM with inputs exp(-t_i)/p_i. This step needs no sign condition on t. -/
theorem entropy_amgm (t : ι → ℝ) :
    exp (a.H - a.T t / a.W) ≤ ∑ i, exp (-t i) := by
  have h := weighted_amgm a.p (fun i => exp (-t i) / a.p i)
    (fun i => (a.p_pos i).le) a.p_sum (fun i => div_pos (exp_pos _) (a.p_pos i))
  have hlog (i : ι) : a.p i * log (exp (-t i) / a.p i) =
      a.p i * log (1 / a.p i) - a.w i * t i / a.W := by
    rw [log_div (exp_pos _).ne' (a.p_pos i).ne', log_div one_ne_zero (a.p_pos i).ne',
      log_one, log_exp, p]
    ring
  have hmul (i : ι) : a.p i * (exp (-t i) / a.p i) = exp (-t i) :=
    mul_div_cancel₀ _ (a.p_pos i).ne'
  simpa only [hlog, hmul, sum_sub_distrib, ← sum_div, H, T] using h

theorem Q_le_entropy {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    Q t ≤ exp (-2 * exp (a.H - a.T t / a.W)) :=
  (Q_le_exp_sum ht).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (a.entropy_amgm t) (by norm_num)))

theorem Q_lt_one {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) : Q t < 1 :=
  (a.Q_le_entropy ht).trans_lt (exp_lt_one_iff.mpr (by
    exact mul_neg_of_neg_of_pos (by norm_num) (exp_pos _)))

/-- Local inversion only on the high-parity event. -/
theorem high_evidence {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (hg : 1/2 ≤ Q t) :
    a.H - log (1 - Q t) ≤ a.T t / a.W := by
  have hq : 0 < Q t := by linarith
  have h₁ := (log_le_iff_le_exp hq).mpr (a.Q_le_entropy ht)
  have h₂ : -log (Q t) ≤ 2 * (1 - Q t) := by
    rw [← log_inv]
    apply (log_le_sub_one_of_pos (inv_pos.mpr hq)).trans
    rw [sub_le_iff_le_add, ← one_div, div_le_iff hq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr (a.Q_lt_one ht).le)]
  have h₃ := (le_log_iff_exp_le (sub_pos.mpr (a.Q_lt_one ht))).mpr
    (show exp (a.H - a.T t / a.W) ≤ 1 - Q t by linarith)
  linarith
end Weights

#print axioms weighted_amgm
#print axioms Weights.Q_le_entropy
#print axioms Weights.high_evidence

section Truncation
variable {Ω : Type*} {μ q r y : Ω → ℝ} {ε c Y h : ℝ}

/-- Weight retained on the large moment event. -/
def retained (μ q : Ω → ℝ) (j : Ω) : ℝ := if 1/2 ≤ q j then μ j else 0

/-- A signed statistic r suffices. Its deficit controls the discarded mass. -/
theorem retained_mass (hμ : ∀ j, 0 ≤ μ j) (h1 : HasSum μ 1)
    (hr : ∀ j, r j ≤ q j) (hq : ∀ j, q j ≤ 1)
    (he : HasSum (fun j => μ j * (1 - r j)) ε) :
    ∃ c, HasSum (retained μ q) c ∧ 1 - 2 * ε ≤ c ∧ c ≤ 1 := by
  have h0 (j) : 0 ≤ retained μ q j := by unfold retained; split <;> simp [hμ]
  have hu (j) : retained μ q j ≤ μ j := by unfold retained; split <;> simp [hμ]
  have hc := (Summable.of_nonneg_of_le h0 hu h1.summable).hasSum
  refine ⟨_, hc, hasSum_le ?_ (h1.sub (he.mul_left 2)) hc, hasSum_le hu hc h1⟩
  intro j
  have h := hr j
  have h' := hq j
  simp only [retained]
  split
  · nlinarith [mul_nonneg (hμ j) (show 0 ≤ 1 - r j by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left (show r j ≤ 1/2 by linarith) (hμ j)]

/-- Conditional Jensen via a supporting line at ε/c. We can charge the
whole deficit to the retained event, even if r is negative elsewhere. -/
theorem truncated_jensen (hμ : ∀ j, 0 ≤ μ j)
    (hr : ∀ j, r j ≤ q j) (hq : ∀ j, q j < 1)
    (he : HasSum (fun j => μ j * (1 - r j)) ε) (he0 : 0 < ε)
    (hc : HasSum (retained μ q) c) (hc0 : 0 < c)
    (hy : HasSum (fun j => μ j * y j) Y) (hy0 : ∀ j, 0 ≤ y j)
    (hhigh : ∀ j, 1/2 ≤ q j → h - log (1 - q j) ≤ y j) :
    c * (h + log (c / ε)) ≤ Y := by
  let a := c / ε
  have ha : 0 < a := div_pos hc0 he0
  have heq : c * (h + log (c / ε)) = c * (h + log a + 1) - a * ε := by
    rw [show a * ε = c from div_mul_cancel₀ c he0.ne']
    change c * (h + log a) = _
    ring
  rw [heq]
  apply hasSum_le _ ((hc.mul_right (h + log a + 1)).sub (he.mul_left a)) hy
  intro j
  simp only [retained]
  split
  · next hg =>
    have hl := log_tangent (sub_pos.mpr (hq j)) ha
    have hb : h + log a + 1 - a * (1 - r j) ≤ y j := by
      linarith [hhigh j hg, mul_le_mul_of_nonneg_left (hr j) ha.le]
    linarith only [mul_le_mul_of_nonneg_left hb (hμ j)]
  · have hd : 0 ≤ 1 - r j := sub_nonneg.mpr ((hr j).trans (hq j).le)
    rw [zero_mul]
    exact (sub_nonpos.mpr (mul_nonneg ha.le (mul_nonneg (hμ j) hd))).trans
      (mul_nonneg (hμ j) (hy0 j))

end Truncation

theorem mul_exp_neg_le (s : ℝ) : s * exp (-s) ≤ 1 / exp 1 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff (exp_pos s) (exp_pos 1), one_mul,
    ← le_div_iff (exp_pos 1), ← exp_sub]
  linarith [add_one_le_exp (s - 1)]

theorem neg_mul_log_le {x : ℝ} (hx : 0 < x) : -(x * log x) ≤ 1 / exp 1 := by
  simpa only [neg_neg, exp_log hx, neg_mul, mul_comm (log x)] using mul_exp_neg_le (-log x)

/-- Uniform loss from the high-moment truncation. -/
theorem truncation_loss {h ε c : ℝ} (hh : 0 ≤ h) (he : 0 < ε)
    (he' : ε ≤ 1) (heh : ε * h ≤ 1) (hc : 1 - 2 * ε ≤ c) (hc' : 0 < c) :
    h + log (1 / ε) - (2 + 3 / exp 1) ≤ c * (h + log (c / ε)) := by
  have hlog : 0 ≤ log (1 / ε) := log_nonneg ((le_div_iff he).mpr (by simpa using he'))
  have h₁ : ε * log (1 / ε) ≤ 1 / exp 1 := by
    rw [one_div, log_inv, mul_neg]
    exact neg_mul_log_le he
  have h₂ := mul_le_mul_of_nonneg_right hc (add_nonneg hh hlog)
  rw [log_div one_ne_zero he.ne', log_one] at h₁ h₂ ⊢
  rw [log_div hc'.ne' he.ne']
  have h₃ := neg_mul_log_le hc'
  simp only [div_eq_mul_inv] at h₁ h₃ ⊢
  linarith only [h₁, h₂, heh, h₃]

namespace Weights
variable (a : Weights ι)

theorem tanh_deficit (t : ℝ) : 1 - tanh (t / 2) ≤ 2 * exp (-t) := by
  rw [tanh_half, sub_le_comm, le_div_iff (by positivity : 0 < 1 + exp (-t))]
  nlinarith [sq_nonneg (exp (-t))]

theorem cost_compare {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    a.T t ≤ a.cost t + a.W * (2 / exp 1) := by
  unfold T cost W
  rw [sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hk := tanh_deficit (t i)
  have h : t i * (1 - tanh (t i / 2)) ≤ 2 / exp 1 := by
    have hm := mul_exp_neg_le (t i)
    simp only [div_eq_mul_inv _ (exp 1)] at hm ⊢
    linarith only [mul_le_mul_of_nonneg_left hk (ht i), hm]
  linarith only [mul_le_mul_of_nonneg_left h (a.pos i).le]

variable [Nonempty ι] {Ω : Type*} {μ r : Ω → ℝ} {t : Ω → ι → ℝ} {ε m : ℝ}

/-- The two estimates of §4 before optimizing ε. -/
theorem high_probability (hμ : ∀ j, 0 ≤ μ j) (h1 : HasSum μ 1)
    (ht : ∀ j i, 0 ≤ t j i) (hr : ∀ j, r j ≤ Q (t j))
    (he : HasSum (fun j => μ j * (1 - r j)) ε) (he0 : 0 < ε) (he' : ε < 1/2)
    (hm : HasSum (fun j => μ j * a.T (t j)) m) :
    ∃ c, HasSum (retained μ (fun j => Q (t j))) c ∧
      1 - 2 * ε ≤ c ∧ c ≤ 1 ∧ c * (a.H + log (c / ε)) ≤ m / a.W := by
  obtain ⟨c, hc, hl, hu⟩ := retained_mass hμ h1 hr (fun j => (a.Q_lt_one (ht j)).le) he
  have hy : HasSum (fun j => μ j * (a.T (t j) / a.W)) (m / a.W) := by
    simpa only [div_eq_mul_inv, mul_assoc] using hm.mul_right a.W⁻¹
  exact ⟨c, hc, hl, hu, truncated_jensen hμ hr (fun j => a.Q_lt_one (ht j)) he he0 hc
    (by linarith) hy (fun j => div_nonneg (a.T_nonneg (ht j)) a.W_pos.le)
    (fun j => a.high_evidence (ht j))⟩

def epsilon : ℝ := 1 / (a.H + 4)

theorem epsilon_spec :
    0 < a.epsilon ∧ a.epsilon < 1/2 ∧ a.epsilon * a.H ≤ 1 := by
  have hh := a.H_nonneg
  have hp : 0 < a.H + 4 := by linarith
  unfold epsilon
  refine ⟨by positivity, (div_lt_iff hp).mpr (by linarith), ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff hp]
  linarith

/-- A lower bound on the actual nonlinear cost. Finite mean cost implies
finite mean linear evidence, so no additional moment assumption is needed. -/
theorem cost_lower (hμ : ∀ j, 0 ≤ μ j) (h1 : HasSum μ 1)
    (ht : ∀ j i, 0 ≤ t j i) (hr : ∀ j, r j ≤ Q (t j))
    (he : HasSum (fun j => μ j * (1 - r j)) a.epsilon)
    (hm : HasSum (fun j => μ j * a.cost (t j)) m) :
    a.W * (a.H + log (1 / a.epsilon) - (2 + 5 / exp 1)) ≤ m := by
  have hb (j) : μ j * a.T (t j) ≤ μ j * a.cost (t j) + μ j * (a.W * (2 / exp 1)) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (a.cost_compare (ht j)) (hμ j)
  have hu := hm.add (h1.mul_right (a.W * (2 / exp 1)))
  have hs := (Summable.of_nonneg_of_le
    (fun j => mul_nonneg (hμ j) (a.T_nonneg (ht j))) hb hu.summable).hasSum
  have htCost := hasSum_le hb hs hu
  obtain ⟨hp, hhalf, hh⟩ := a.epsilon_spec
  obtain ⟨c, _, hl, _, hj⟩ := a.high_probability hμ h1 ht hr he hp hhalf hs
  have hs' := (truncation_loss a.H_nonneg hp (by linarith) hh hl (by linarith)).trans hj
  have h := (le_div_iff a.W_pos).mp hs'
  simp only [div_eq_mul_inv _ (exp 1)] at h htCost ⊢
  linarith only [h, htCost]

end Weights

#print axioms truncated_jensen
#print axioms Weights.high_probability
#print axioms Weights.cost_lower


section Cube

/-- true encodes +1, false encodes -1. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

def parity (x : ι → Bool) : ℝ := ∏ i, sign (x i)

theorem parity_cases (x : ι → Bool) : parity x = 1 ∨ parity x = -1 := by
  have h : parity x * parity x = 1 := by
    rw [parity, ← prod_mul_distrib]
    exact prod_eq_one (fun i _ => by cases x i <;> norm_num [sign])
  have h' : (parity x - 1) * (parity x + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h' with h₁ | h₁
  · left; linarith
  · right; linarith

def bitKernel (s x : Bool) (t : ℝ) : ℝ :=
  (if x = s then 1 else exp (-t)) / (1 + exp (-t))

def kernel (s : ι → Bool) (t : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, bitKernel (s i) (x i) (t i)

theorem kernel_symmetric (s x : ι → Bool) (t : ι → ℝ) :
    kernel s t x = kernel x t s := by
  apply prod_congr rfl
  intro i _
  simp only [bitKernel, eq_comm]

theorem kernel_pos (s : ι → Bool) (t : ι → ℝ) (x : ι → Bool) : 0 < kernel s t x := by
  apply prod_pos
  intro i _
  unfold bitKernel
  split <;> positivity

theorem bit_total (s : Bool) (t : ℝ) : ∑ x, bitKernel s x t = 1 := by
  have h : 1 + exp (-t) ≠ 0 := by positivity
  rw [Fintype.sum_bool, bitKernel, bitKernel, ← add_div, div_eq_iff h, one_mul]
  cases s <;> simp [add_comm]

theorem bit_mean (s : Bool) (t : ℝ) :
    ∑ x, sign x * bitKernel s x t = sign s * tanh (t / 2) := by
  cases s <;> simp [Fintype.sum_bool, bitKernel, sign, tanh_half] <;> ring

variable [DecidableEq ι]

theorem kernel_total (s : ι → Bool) (t : ι → ℝ) : ∑ x, kernel s t x = 1 := by
  unfold kernel
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i x => bitKernel (s i) x (t i))]
  exact prod_eq_one (fun i _ => bit_total _ _)

/-- The parity mean of an actual component, including its centre sign. -/
theorem kernel_mean (s : ι → Bool) (t : ι → ℝ) :
    ∑ x, parity x * kernel s t x = parity s * Q t := by
  simp only [parity, kernel, Q, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun i x => sign x * bitKernel (s i) x (t i))]
  exact prod_congr rfl (fun i _ => bit_mean _ _)

def law (b : ℝ) (x : ι → Bool) : ℝ :=
  (1 + b * parity x) / (2 : ℝ) ^ Fintype.card ι

theorem law_pos {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (x : ι → Bool) :
    0 < law b x := by
  apply div_pos _ (by positivity)
  rcases parity_cases x with h | h <;> rw [h] <;> linarith

variable [Nonempty ι]

theorem parity_sum : (∑ x : ι → Bool, parity x) = 0 := by
  unfold parity
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun _ x => sign x)]
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact prod_eq_zero (mem_univ i) (by simp [Fintype.sum_bool, sign])

theorem law_total (b : ℝ) : (∑ x : ι → Bool, law b x) = 1 := by
  unfold law
  rw [← sum_div, sum_add_distrib, ← mul_sum, parity_sum]
  simp [Fintype.card_fun, div_self (show (2 : ℝ) ^ Fintype.card ι ≠ 0 by positivity)]

theorem law_mean (b : ℝ) : (∑ x : ι → Bool, parity x * law b x) = b := by
  have h (x : ι → Bool) : parity x * law b x = (parity x + b) / 2 ^ Fintype.card ι := by
    unfold law
    rcases parity_cases x with h | h <;> rw [h] <;> ring
  simp only [h, ← sum_div, sum_add_distrib, parity_sum, zero_add]
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_bool]
  push_cast
  rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]

/-- Exact matching of every output probability. No moment constraint is included. -/
def Matches {Ω : Type*} (μ : Ω → ℝ) (s : Ω → ι → Bool) (t : Ω → ι → ℝ)
    (ρ : (ι → Bool) → ℝ) : Prop :=
  ∀ x, HasSum (fun j => μ j * kernel (s j) (t j) x) (ρ x)

variable {Ω : Type*} {μ : Ω → ℝ} {s : Ω → ι → Bool} {t : Ω → ι → ℝ}
  {ρ : (ι → Bool) → ℝ} {b : ℝ}

theorem Matches.test (hm : Matches μ s t ρ) (f : (ι → Bool) → ℝ) :
    HasSum (fun j => μ j * ∑ x, f x * kernel (s j) (t j) x) (∑ x, f x * ρ x) := by
  have h := hasSum_sum (s := univ) (f := fun x j => f x * (μ j * kernel (s j) (t j) x))
    (a := fun x => f x * ρ x) (fun x _ => (hm x).mul_left (f x))
  simpa only [mul_sum, mul_left_comm (μ _) (f _)] using h

theorem Matches.mass (hm : Matches μ s t (law b)) : HasSum μ 1 := by
  simpa only [one_mul, kernel_total, mul_one, law_total] using hm.test (fun _ => 1)

theorem Matches.deficit (hm : Matches μ s t (law b)) :
    HasSum (fun j => μ j * (1 - parity (s j) * Q (t j))) (1 - b) := by
  have h := hm.test parity
  simp only [kernel_mean, law_mean] at h
  simpa only [mul_sub, mul_one] using hm.mass.sub h

theorem signed_le_Q (s : ι → Bool) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    parity s * Q t ≤ Q t := by
  rcases parity_cases s with h | h <;> rw [h] <;> linarith [Q_nonneg ht]

/-- The absolute moment is summable under an exact mixture and dominates
the target bias. The entropy proof can use the signed deficit directly. -/
theorem Matches.mean_Q_ge (hm : Matches μ s t (law b)) (hμ : ∀ j, 0 ≤ μ j)
    (ht : ∀ j i, 0 ≤ t j i) :
    ∃ q, HasSum (fun j => μ j * Q (t j)) q ∧ b ≤ q := by
  have h := hm.test parity
  simp only [kernel_mean, law_mean] at h
  have hu (j) : μ j * Q (t j) ≤ μ j := by
    apply mul_le_of_le_one_right (hμ j)
    exact prod_le_one (fun i _ => tanh_half_nonneg (ht j i)) (fun i _ => tanh_half_le_one _)
  have hs := (Summable.of_nonneg_of_le
    (fun j => mul_nonneg (hμ j) (Q_nonneg (ht j))) hu hm.mass.summable).hasSum
  exact ⟨_, hs, hasSum_le (fun j =>
    mul_le_mul_of_nonneg_left (signed_le_Q (s j) (ht j)) (hμ j)) h hs⟩

end Cube

#print axioms kernel_mean
#print axioms Matches.mean_Q_ge
#print axioms Matches.deficit


section Price

variable [DecidableEq ι]

def flip (x : ι → Bool) (i : ι) (k : ι) : Bool := if i = k then !(x k) else x k

theorem flip_ne (x : ι → Bool) (i : ι) : flip x i ≠ x := by
  intro h
  have hh := congrFun h i
  cases hx : x i <;> simp [flip, hx] at hh

theorem parity_flip (x : ι → Bool) (i : ι) : parity (flip x i) = -parity x := by
  have h (k : ι) : sign (flip x i k) = (if i = k then -1 else 1) * sign (x k) := by
    by_cases he : i = k
    · cases hx : x k <;> simp [flip, he, sign, hx]
    · simp [flip, he]
  simp only [parity, h, prod_mul_distrib, Fintype.prod_ite_eq, neg_one_mul]

def exposure (x z : ι → Bool) (t : ι → ℝ) : ℝ :=
  ∑ i, if x i ≠ z i then t i else 0

/-- The coordinate product equals the exponential kernel of vanishing §1. -/
theorem kernel_eq (s x : ι → Bool) (t : ι → ℝ) :
    kernel s t x = exp (-exposure x s t) / ∏ i, (1 + exp (-t i)) := by
  unfold kernel bitKernel exposure
  rw [prod_div_distrib, ← sum_neg_distrib, exp_sum]
  congr 1
  apply prod_congr rfl
  intro i _
  by_cases h : x i = s i <;> simp [h]

theorem exposure_flip (x : ι → Bool) (i : ι) (t : ι → ℝ) :
    exposure x (flip x i) t = t i := by
  have h (k : ι) : x k ≠ flip x i k ↔ i = k := by
    by_cases he : i = k <;> cases hx : x k <;> simp [flip, he, hx]
  simp only [exposure, h, Fintype.sum_ite_eq]

theorem exposure_const {x z : ι → Bool} (hne : z ≠ x) {u : ℝ} (hu : 0 ≤ u) :
    u ≤ exposure x z (fun _ => u) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := Function.ne_iff.mp (Ne.symm hne)
  have hb := single_le_sum (f := fun k => if x k ≠ z k then u else 0)
    (fun k _ => by dsimp only; split <;> simp [hu]) (mem_univ i)
  simpa only [if_pos hi, exposure] using hb

def odds (b : ℝ) : ℝ := (1 + b) / (1 - b)
def level (b : ℝ) (x : ι → Bool) : ℝ := if parity x = 1 then log (odds b) else 0

theorem odds_ge_one {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) : 1 ≤ odds b :=
  (le_div_iff (sub_pos.mpr hb')).mpr (by linarith)

theorem level_nonneg {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (x : ι → Bool) :
    0 ≤ level b x := by
  unfold level
  split
  · exact log_nonneg (odds_ge_one hb hb')
  · exact le_rfl

theorem law_ratio (b : ℝ) (x z : ι → Bool) :
    law b x / law b z = (1 + b * parity x) / (1 + b * parity z) :=
  div_div_div_cancel_right _ (by positivity)

theorem ratio_le_level {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (x z : ι → Bool) :
    law b x / law b z ≤ exp (level b x) := by
  by_cases hp : parity x = 1 ∧ parity z = -1
  · rw [law_ratio, level, if_pos hp.1, exp_log (zero_lt_one.trans_le (odds_ge_one hb hb')),
      hp.1, hp.2, mul_one, mul_neg_one, ← sub_eq_add_neg]
    exact le_rfl
  apply le_trans _ (one_le_exp (level_nonneg hb hb' x))
  rw [div_le_one (law_pos hb hb' z)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases parity_cases x with hx | hx <;> rcases parity_cases z with hz | hz
  · rw [hx, hz]
  · exact False.elim (hp ⟨hx, hz⟩)
  · rw [hx, hz]; linarith
  · rw [hx, hz]

namespace Weights
variable (a : Weights ι)

/-- The exact feasible region (1), with the two comparisons and γ = 4W. -/
def feasible (ρ v : (ι → Bool) → ℝ) (x : ι → Bool) (t : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ t i) ∧ ∀ z, z ≠ x →
    log (max 1 (max (ρ x / ρ z) ((v x - v z) / (4 * a.W)))) ≤ exposure x z t

/-- Each coordinate equals the attained minimum of the real covering program. -/
def Fixed (ρ v : (ι → Bool) → ℝ) : Prop :=
  ∀ x, IsLeast {m | ∃ t, a.feasible ρ v x t ∧ a.T t = m} (v x)

def price (b : ℝ) (x : ι → Bool) : ℝ := a.W * level b x

theorem T_const (u : ℝ) : a.T (fun _ => u) = a.W * u := by
  rw [W, sum_mul]
  rfl

variable [Nonempty ι] {b : ℝ} {v : (ι → Bool) → ℝ}

/-- Single flips force the lower bound, independently of the candidate v. -/
theorem price_le_feasible (hb : 0 ≤ b) (hb' : b < 1) (x : ι → Bool) {t : ι → ℝ}
    (hf : a.feasible (law b) v x t) : a.price b x ≤ a.T t := by
  rw [price, ← a.T_const]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (a.pos i).le
  unfold level
  split
  · next hx =>
    have h := hf.2 _ (flip_ne x i)
    rw [exposure_flip, law_ratio, parity_flip, hx, mul_one, mul_neg_one, ← sub_eq_add_neg] at h
    have ho : 0 < odds b := zero_lt_one.trans_le (odds_ge_one hb hb')
    exact (log_le_log ho ((le_max_left _ _).trans (le_max_right _ _))).trans h
  · exact hf.1 i

/-- A constant allocation controls both the probability and price terms. -/
theorem feasible_const (hb : 0 ≤ b) (hb' : b < 1) (hv : ∀ z, 0 ≤ v z)
    (x : ι → Bool) {u : ℝ} (hu : level b x ≤ u) (hvx : v x / (4 * a.W) ≤ u) :
    a.feasible (law b) v x (fun _ => u) := by
  have hu0 := (level_nonneg hb hb' x).trans hu
  refine ⟨fun _ => hu0, fun z hne => le_trans ?_ (exposure_const hne hu0)⟩
  apply (log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))).mpr
  refine max_le (one_le_exp hu0) (max_le ((ratio_le_level hb hb' x z).trans
    (exp_le_exp.mpr hu)) ?_)
  have h₁ : (v x - v z) / (4 * a.W) ≤ v x / (4 * a.W) :=
    div_le_div_of_nonneg_right (sub_le_self _ (hv z)) (mul_nonneg (by norm_num) a.W_pos.le)
  exact (h₁.trans hvx).trans (by linarith [add_one_le_exp u])

theorem price_fixed (hb : 0 ≤ b) (hb' : b < 1) : a.Fixed (law b) (a.price b) := by
  intro x
  have hW := a.W_pos
  have hv (z) : 0 ≤ a.price b z := mul_nonneg hW.le (level_nonneg hb hb' z)
  have hx : a.price b x / (4 * a.W) ≤ level b x := by
    rw [price, div_le_iff (by positivity : 0 < 4 * a.W)]
    nlinarith [mul_nonneg hW.le (level_nonneg hb hb' x)]
  refine ⟨⟨_, a.feasible_const hb hb' hv x le_rfl hx, a.T_const _⟩, ?_⟩
  rintro m ⟨t, ht, rfl⟩
  exact a.price_le_feasible hb hb' x ht

/-- Uniqueness for this law without assuming a general contraction theorem. -/
theorem fixed_eq_price (hb : 0 ≤ b) (hb' : b < 1) (hf : a.Fixed (law b) v) :
    v = a.price b := by
  have hv (z) : 0 ≤ v z := by
    obtain ⟨t, ht, he⟩ := (hf z).1
    exact he ▸ a.T_nonneg ht.1
  funext x
  apply le_antisymm
  · let u := max (level b x) (v x / (4 * a.W))
    have hfeas := a.feasible_const hb hb' hv x (le_max_left _ _) (le_max_right _ _)
    have h : v x ≤ a.W * u := (hf x).2 ⟨_, hfeas, a.T_const _⟩
    have hW := a.W_pos
    by_cases hle : v x / (4 * a.W) ≤ level b x
    · simpa only [u, max_eq_left hle, price] using h
    · rw [show u = v x / (4 * a.W) from max_eq_right (le_of_not_ge hle),
        ← mul_div_assoc, le_div_iff (by positivity : 0 < 4 * a.W)] at h
      have hn : v x ≤ 0 := by
        by_contra! hp
        nlinarith [mul_pos hW hp]
      exact hn.trans (mul_nonneg hW.le (level_nonneg hb hb' x))
  · obtain ⟨t, ht, he⟩ := (hf x).1
    exact he ▸ a.price_le_feasible hb hb' x ht

end Weights
end Price

#print axioms kernel_eq
#print axioms Weights.price_fixed
#print axioms Weights.fixed_eq_price


namespace Weights
variable (a : Weights ι) [DecidableEq ι] [Nonempty ι]

theorem price_mean (b : ℝ) :
    ∑ x, law b x * a.price b x = (1 + b) / 2 * (a.W * log (odds b)) := by
  have h (x : ι → Bool) : law b x * a.price b x =
      (law b x + parity x * law b x) * (a.W * log (odds b) / 2) := by
    rcases parity_cases x with hx | hx <;> simp [price, level, hx]
    ring
  simp only [h, ← sum_mul, sum_add_distrib, law_total, law_mean]
  ring

def bias : ℝ := 1 - a.epsilon

theorem bias_spec : 0 ≤ a.bias ∧ a.bias < 1 := by
  obtain ⟨he, he', _⟩ := a.epsilon_spec
  unfold bias
  constructor <;> linarith

theorem log_odds_bound :
    log (odds a.bias) ≤ log (1 / a.epsilon) + log 2 := by
  have he := a.epsilon_spec.1
  obtain ⟨hb, hb'⟩ := a.bias_spec
  rw [← log_mul (by positivity : 1 / a.epsilon ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  apply log_le_log (zero_lt_one.trans_le (odds_ge_one hb hb'))
  rw [odds, bias, sub_sub_cancel, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) he.le

theorem fixed_mean_le {v : (ι → Bool) → ℝ} (hf : a.Fixed (law a.bias) v) :
    ∑ x, law a.bias x * v x ≤ a.W * (log (1 / a.epsilon) + log 2) := by
  obtain ⟨hb, hb'⟩ := a.bias_spec
  rw [a.fixed_eq_price hb hb' hf, a.price_mean]
  have h := mul_nonneg a.W_pos.le (log_nonneg (odds_ge_one hb hb'))
  exact (mul_le_of_le_one_left h (by linarith)).trans
    (mul_le_mul_of_nonneg_left a.log_odds_bound a.W_pos.le)

/-- The gap bound for any exact discrete mixture of finite mean cost,
even if the component evidence is allowed off the lattice. -/
theorem mixture_gap {Ω : Type*} {μ : Ω → ℝ} {s : Ω → ι → Bool} {t : Ω → ι → ℝ}
    {m : ℝ} {v : (ι → Bool) → ℝ}
    (hf : a.Fixed (law a.bias) v) (hμ : ∀ j, 0 ≤ μ j) (ht : ∀ j i, 0 ≤ t j i)
    (hmix : Matches μ s t (law a.bias))
    (hm : HasSum (fun j => μ j * a.cost (t j)) m) :
    a.W * a.H - (2 + 5 / exp 1 + log 2) * a.W ≤ m - ∑ x, law a.bias x * v x := by
  have hd := hmix.deficit
  rw [bias, sub_sub_cancel] at hd
  have hc := a.cost_lower hμ hmix.mass ht (fun j => signed_le_Q (s j) (ht j)) hd hm
  linarith only [hc, a.fixed_mean_le hf]

end Weights

#print axioms Weights.mixture_gap


section Lattice

/-- Evidence from a threshold count at each coordinate. -/
def lattice (ℓ : ι → ℝ) (k : ι → ℕ) (i : ι) : ℝ := ℓ i * k i

theorem lattice_nonneg {ℓ : ι → ℝ} (hℓ : ∀ i, 0 < ℓ i) (k : ι → ℕ) (i : ι) :
    0 ≤ lattice ℓ k i := mul_nonneg (hℓ i).le (Nat.cast_nonneg _)

theorem Q_deficit {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    1 - Q t ≤ ∑ i, (1 - tanh (t i / 2)) := by
  classical
  unfold Q
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have hh : (∏ k ∈ s, tanh (t k / 2)) ≤ 1 :=
      prod_le_one (fun k _ => tanh_half_nonneg (ht k)) (fun k _ => tanh_half_le_one _)
    linarith only [ih,
      mul_nonneg (sub_nonneg.mpr (tanh_half_le_one (t i))) (sub_nonneg.mpr hh)]

/-- Any positive step permits arbitrarily small deficit at a finite count. -/
theorem small_deficit {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) :
    ∃ k : ℕ, 1 - tanh (ℓ * k / 2) < δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (log (2 / δ) / ℓ)
  refine ⟨k, (Weights.tanh_deficit _).trans_lt ?_⟩
  rw [exp_neg, ← div_eq_mul_inv, div_lt_iff (exp_pos _), mul_comm δ, ← div_lt_iff hδ,
    ← log_lt_iff_lt_exp (by positivity : 0 < 2 / δ), mul_comm ℓ]
  exact (div_lt_iff hℓ).mp hk

variable [DecidableEq ι] [Nonempty ι]

theorem exists_lattice_Q {b : ℝ} (hb : b < 1) {ℓ : ι → ℝ} (hℓ : ∀ i, 0 < ℓ i) :
    ∃ k, b < Q (lattice ℓ k) := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let δ := (1 - b) / (Fintype.card ι : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hb) hn
  have hk := fun i => small_deficit hδ (hℓ i)
  let k (i) := Classical.choose (hk i)
  have hs : ∑ i, (1 - tanh (lattice ℓ k i / 2)) < ∑ _i : ι, δ :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => Classical.choose_spec (hk i))
  rw [sum_const, card_univ, nsmul_eq_mul, show (Fintype.card ι : ℝ) * δ = 1 - b
    from mul_div_cancel₀ _ hn.ne'] at hs
  exact ⟨k, by linarith only [hs, Q_deficit (lattice_nonneg hℓ k)]⟩

/-- The product channel acts diagonally on the parity statistic. -/
theorem law_through_kernel (b : ℝ) (t : ι → ℝ) (x : ι → Bool) :
    ∑ s, law b s * kernel s t x = law (b * Q t) x := by
  have h (s : ι → Bool) : law b s * kernel s t x =
      (kernel x t s + b * (parity s * kernel x t s)) / 2 ^ Fintype.card ι := by
    rw [kernel_symmetric s x, law]
    ring
  simp only [h, ← sum_div, sum_add_distrib, ← mul_sum, kernel_total, kernel_mean]
  rw [law]
  ring

namespace Weights
variable (a : Weights ι)

/-- All finite mean costs of exact discrete mixtures on the specified lattice.
Only finite and countably supported families can have summable positive mass. -/
def costs (ℓ : ι → ℝ) (ρ : (ι → Bool) → ℝ) : Set ℝ :=
  {m | ∃ (Ω : Type u) (μ : Ω → ℝ) (s : Ω → ι → Bool) (k : Ω → ι → ℕ),
    (∀ j, 0 ≤ μ j) ∧ Matches μ s (fun j => lattice ℓ (k j)) ρ ∧
      HasSum (fun j => μ j * a.cost (lattice ℓ (k j))) m}

theorem costs_nonempty {ℓ : ι → ℝ} (hℓ : ∀ i, 0 < ℓ i) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b < 1) : (a.costs ℓ (law b)).Nonempty := by
  obtain ⟨k, hk⟩ := exists_lattice_Q hb' hℓ
  let t := lattice ℓ k
  have hq : 0 < Q t := hb.trans_lt hk
  let r := b / Q t
  have hr : 0 ≤ r := div_nonneg hb hq.le
  have hr' : r < 1 := (div_lt_one hq).mpr hk
  have hm : Matches (law r) id (fun _ : ι → Bool => t) (law b) := by
    intro x
    have hs := hasSum_fintype (fun s => law r s * kernel s t x)
    rw [law_through_kernel, show r * Q t = b from div_mul_cancel₀ _ hq.ne'] at hs
    exact hs
  exact ⟨_, ι → Bool, law r, id, fun _ => k, fun j => (law_pos hr hr' j).le, hm,
    hasSum_fintype (fun j => law r j * a.cost t)⟩

/-- Equation (3) for the infimum over lattice mixtures. The witness is an
explicit strictly positive probability law, and the fixed point is attained. -/
theorem entropy_gap {ℓ : ι → ℝ} (hℓ : ∀ i, 0 < ℓ i) :
    ∃ ρ : (ι → Bool) → ℝ, (∀ x, 0 < ρ x) ∧ ∑ x, ρ x = 1 ∧
      (a.costs ℓ ρ).Nonempty ∧ (∃! v, a.Fixed ρ v) ∧
      ∀ v, a.Fixed ρ v →
        a.W * a.H - (2 + 5 / exp 1 + log 2) * a.W ≤
          sInf (a.costs ℓ ρ) - ∑ x, ρ x * v x := by
  obtain ⟨hb, hb'⟩ := a.bias_spec
  have hn := a.costs_nonempty hℓ hb hb'
  refine ⟨law a.bias, law_pos hb hb', law_total _, hn,
    ⟨a.price a.bias, a.price_fixed hb hb', fun _ => a.fixed_eq_price hb hb'⟩, ?_⟩
  intro v hf
  rw [le_sub_iff_add_le]
  apply le_csInf hn
  rintro m ⟨Ω, μ, s, k, hμ, hm, hc⟩
  exact le_sub_iff_add_le.mp
    (a.mixture_gap hf hμ (fun j => lattice_nonneg hℓ (k j)) hm hc)

end Weights
end Lattice
#print axioms Weights.costs_nonempty
#print axioms Weights.entropy_gap


section RequestFloor

theorem Q_le_factor {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (i : ι) :
    Q t ≤ tanh (t i / 2) := by
  classical
  rw [Q, ← prod_erase_mul _ _ (mem_univ i)]
  apply mul_le_of_le_one_left (tanh_half_nonneg (ht i))
  exact prod_le_one (fun j _ => tanh_half_nonneg (ht j)) (fun j _ => tanh_half_le_one _)

namespace Weights
variable (a : Weights ι) {ℓ : ι → ℝ}

/-- For w_i = 1/(λ_i ℓ_i), the hypothesis w_i ℓ_i ≥ 1 costs one
request per active coordinate before multiplication by its tanh factor. -/
theorem cost_ge_card_mul_Q (hℓ : ∀ i, 0 < ℓ i) (hw : ∀ i, 1 ≤ a.w i * ℓ i)
    (k : ι → ℕ) :
    Fintype.card ι * Q (lattice ℓ k) ≤ a.cost (lattice ℓ k) := by
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro i _
  apply le_trans (Q_le_factor (lattice_nonneg hℓ k) i)
  by_cases hk : k i = 0
  · simp [lattice, hk]
  apply le_mul_of_one_le_left (tanh_half_nonneg (lattice_nonneg hℓ k i))
  rw [lattice, ← mul_assoc]
  have hn : (1 : ℝ) ≤ k i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  exact (hw i).trans (le_mul_of_one_le_right (zero_le_one.trans (hw i)) hn)

variable [DecidableEq ι] [Nonempty ι]

/-- Separate lattice obstruction for every nonnegative parity bias below one. -/
theorem request_floor (hℓ : ∀ i, 0 < ℓ i) (hw : ∀ i, 1 ≤ a.w i * ℓ i)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) :
    Fintype.card ι * b ≤ sInf (a.costs ℓ (law b)) := by
  apply le_csInf (a.costs_nonempty hℓ hb hb')
  rintro m ⟨Ω, μ, s, k, hμ, hm, hc⟩
  have h := hm.test parity
  simp only [law_mean, kernel_mean] at h
  apply hasSum_le _ (h.mul_left (Fintype.card ι : ℝ)) hc
  intro j
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hμ j)
  exact (mul_le_mul_of_nonneg_left (signed_le_Q (s j) (lattice_nonneg hℓ (k j)))
    (Nat.cast_nonneg _)).trans (a.cost_ge_card_mul_Q hℓ hw (k j))

end Weights
end RequestFloor

#print axioms Weights.request_floor


namespace Weights

/-- For identical channels the normalized weights are uniform. -/
theorem entropy_of_constant [Nonempty ι] (a : Weights ι) {w : ℝ} (hw : ∀ i, a.w i = w) :
    a.H = log (Fintype.card ι) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hw0 : 0 < w := (hw j) ▸ a.pos j
  have hW : a.W = Fintype.card ι * w := by
    simp [W, hw, nsmul_eq_mul]
  have hr (i) : 1 / a.p i = Fintype.card ι := by
    rw [p, hW, hw, one_div, inv_div, mul_div_cancel_right₀ _ hw0.ne']
  simp only [H, hr, ← sum_mul, a.p_sum, one_mul]

/-- A smaller coefficient fails in arbitrarily large dimensions, even at
fixed positive weight and step. K is any proposed additive loss per W. -/
theorem coefficient_sharp {α w ℓ : ℝ} (hα : α < 1) (hw : 0 < w) (hℓ : 0 < ℓ)
    (K : ℝ) (N : ℕ) :
    ∃ n : ℕ, N < n ∧
      ∃ (a : Weights (Fin n)) (ρ v : (Fin n → Bool) → ℝ),
        (∀ i, a.w i = w) ∧ (∀ x, 0 < ρ x) ∧ ∑ x, ρ x = 1 ∧
        (a.costs (fun _ => ℓ) ρ).Nonempty ∧ a.Fixed ρ v ∧
        α * a.W * a.H + K * a.W <
          sInf (a.costs (fun _ => ℓ) ρ) - ∑ x, ρ x * v x := by
  let L := 2 + 5 / exp 1 + log 2
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) (exp ((K + L) / (1 - α))))
  obtain ⟨hnN, hnexp⟩ := max_lt_iff.mp hn
  have hn' : N < n := by exact_mod_cast hnN
  have hn0 : 0 < n := (Nat.zero_le N).trans_lt hn'
  letI : NeZero n := ⟨hn0.ne'⟩
  let a : Weights (Fin n) := ⟨fun _ => w, fun _ => hw⟩
  have hH : a.H = log n := by
    simpa only [Fintype.card_fin] using a.entropy_of_constant (w := w) (fun _ => rfl)
  have hh : K + L < a.H * (1 - α) := by
    rw [hH, ← div_lt_iff (sub_pos.mpr hα), lt_log_iff_exp_lt (Nat.cast_pos.mpr hn0)]
    exact hnexp
  obtain ⟨ρ, hp, hs, hm, ⟨v, hf, _⟩, hg⟩ := a.entropy_gap (ℓ := fun _ => ℓ) (fun _ => hℓ)
  refine ⟨n, hn', a, ρ, v, fun _ => rfl, hp, hs, hm, hf, lt_of_lt_of_le ?_ (hg v hf)⟩
  have h := mul_lt_mul_of_pos_left hh a.W_pos
  dsimp only [L] at h
  linarith only [h]

end Weights

#print axioms Weights.coefficient_sharp

end EntropyParity
