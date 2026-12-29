import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-!
# The last row filter

Condition on one path, one row and fixed private values. The tail index `n`
always denotes degree `k = n + 2`. All sums below are unordered real sums.
In particular the signed expansion has a convergence proof.
-/

noncomputable section
namespace RealRow

/-- A single term of the exponential series. -/
def term (x : ℝ) (n : ℕ) : ℝ := x ^ n / (n.factorial : ℝ)

/-- The raw degree weight (k - 1) x^k / k!, indexed from degree two. -/
def weight (x : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) * term x (n + 2)

/-- Total raw mass, defined by summation. -/
def delta (d : ℝ) : ℝ := ∑' n, weight d n

theorem term_sum (x : ℝ) : HasSum (term x) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ x

theorem term_step (x : ℝ) (n : ℕ) :
    x * term x n = ((n : ℝ) + 1) * term x (n + 1) := by
  unfold term
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

theorem weight_difference (x : ℝ) (n : ℕ) :
    weight x n = x * term x (n + 1) - term x (n + 2) := by
  rw [weight, term_step, Nat.cast_add, Nat.cast_one]
  ring

/-- Subtract the degree-two tail from x times the degree-one tail. -/
theorem weight_sum (x : ℝ) : HasSum (weight x) (1 + (x - 1) * Real.exp x) := by
  have h₁ := (hasSum_nat_add_iff' 1).mpr (term_sum x)
  have h₂ := (hasSum_nat_add_iff' 2).mpr (term_sum x)
  have hs := (h₁.mul_left x).sub h₂
  simp only [← weight_difference] at hs
  convert hs using 1
  simp [Finset.sum_range_succ, term]
  ring

theorem delta_eq (d : ℝ) : delta d = 1 + (d - 1) * Real.exp d :=
  (weight_sum d).tsum_eq

theorem delta_sum (d : ℝ) : HasSum (weight d) (delta d) :=
  (weight_sum d).summable.hasSum

/-- Multiplication by the number of slots cancels both factorial factors. -/
theorem slots_weight (d : ℝ) (n : ℕ) :
    ((n : ℝ) + 2) * weight d n = d ^ 2 * term d n := by
  have hs := term_step d (n + 1)
  rw [Nat.cast_add, Nat.cast_one] at hs
  rw [weight, pow_two, mul_assoc, term_step]
  linear_combination -((n : ℝ) + 1) * hs

theorem slots_sum (d : ℝ) :
    HasSum (fun n : ℕ => ((n : ℝ) + 2) * weight d n) (d ^ 2 * Real.exp d) := by
  simp only [slots_weight]
  exact (term_sum d).mul_left _

/-- The coefficient includes its sign, without natural subtraction. -/
theorem signed_weight (b : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ (n + 1) * weight b n = -weight (-b) n := by
  unfold weight term
  rw [neg_pow b, pow_succ (-1 : ℝ) (n + 1)]
  ring

theorem correction_sum (b : ℝ) :
    HasSum (fun n => (-1 : ℝ) ^ (n + 1) * weight b n)
      ((1 + b) * Real.exp (-b) - 1) := by
  simp only [signed_weight]
  convert (weight_sum (-b)).neg using 1
  ring

theorem correction_eq (b : ℝ) :
    (1 + b) * Real.exp (-b) = 1 + ∑' n, (-1 : ℝ) ^ (n + 1) * weight b n := by
  rw [(correction_sum b).tsum_eq]
  ring

theorem weight_nonneg {d : ℝ} (hd : 0 ≤ d) (n : ℕ) : 0 ≤ weight d n := by
  unfold weight term
  positivity

/-- The first term gives a lower bound. Every degree costs at least two slots. -/
theorem delta_bounds {d : ℝ} (hd : 0 ≤ d) :
    d ^ 2 / 2 ≤ delta d ∧ delta d ≤ d ^ 2 * Real.exp d / 2 := by
  constructor
  · have h := sum_le_hasSum {0} (fun n _ => weight_nonneg hd n) (delta_sum d)
    norm_num [weight, term, Nat.factorial] at h
    exact h
  · apply (le_div_iff (by norm_num : (0 : ℝ) < 2)).mpr
    rw [mul_comm]
    apply hasSum_le _ ((delta_sum d).mul_left 2) (slots_sum d)
    intro n
    exact mul_le_mul_of_nonneg_right (by simp) (weight_nonneg hd n)

theorem delta_pos {d : ℝ} (hd : 0 < d) : 0 < delta d :=
  lt_of_lt_of_le (by positivity) (delta_bounds hd.le).1

theorem exp_lt_two {d : ℝ} (hd : 0 < d) (hu : d ≤ 1 / 2) : Real.exp d < 2 := by
  have h : d < 1 := by linarith
  apply (Real.exp_bound_div_one_sub_of_interval' hd h).trans_le
  rw [div_le_iff (by linarith : 0 < 1 - d)]
  linarith

theorem delta_budget {d : ℝ} (hd : 0 < d) (hu : d ≤ 1 / 2) :
    0 < delta d ∧ delta d < d ^ 2 ∧ d ^ 2 ≤ (1 : ℝ) / 4 := by
  refine ⟨delta_pos hd, (delta_bounds hd.le).2.trans_lt ?_, ?_⟩
  · have h := mul_lt_mul_of_pos_left (exp_lt_two hd hu) (sq_pos_of_pos hd)
    linarith
  · nlinarith

/-- The free-pass numerator is nonnegative exactly up to d = 1. -/
theorem delta_le_one_iff (d : ℝ) : delta d ≤ 1 ↔ d ≤ 1 := by
  rw [delta_eq, add_le_iff_nonpos_right]
  constructor
  · intro h
    exact le_of_not_gt fun h' => (not_lt.mpr h) (mul_pos (sub_pos.mpr h') (Real.exp_pos d))
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Real.exp_pos d).le

/-! ## Branch probabilities

The initial decision, the conditional degree draw and the final coin are
separate. The joint degree mass is derived from the first two decisions.
-/

def immediate (d : ℝ) : ℝ := (1 - delta d) / (1 + delta d)

def degree (d : ℝ) (n : ℕ) : ℝ := weight d n / delta d

def branch (d : ℝ) (n : ℕ) : ℝ := (1 - immediate d) * degree d n

/-- `z` is the product of the k replies multiplied by their private values. -/
def coin (n : ℕ) (z : ℝ) : ℝ := (1 + (-1 : ℝ) ^ (n + 1) * z) / 2

/-- Index 0 is free. Index n+1 selects the tail of degree n+2. -/
def prepend (a : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => f n

theorem prepend_sum {f : ℕ → ℝ} {s : ℝ} (a : ℝ) (h : HasSum f s) :
    HasSum (prepend a f) (a + s) := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa [prepend] using h

theorem immediate_mem {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    immediate d ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := delta_pos hd
  have hb := (delta_le_one_iff d).mpr hu
  unfold immediate
  exact ⟨div_nonneg (sub_nonneg.mpr hb) (by positivity),
    (div_le_iff (by positivity)).mpr (by linarith)⟩

theorem degree_law {d : ℝ} (hd : 0 < d) :
    (∀ n, 0 ≤ degree d n) ∧ HasSum (degree d) 1 := by
  refine ⟨fun n => div_nonneg (weight_nonneg hd.le n) (delta_pos hd).le, ?_⟩
  simpa only [div_self (delta_pos hd).ne'] using (delta_sum d).div_const (delta d)

theorem branch_nonneg {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) (n : ℕ) :
    0 ≤ branch d n :=
  mul_nonneg (sub_nonneg.mpr (immediate_mem hd hu).2) ((degree_law hd).1 n)

theorem branch_eq {d : ℝ} (hd : 0 < d) (n : ℕ) :
    branch d n = 2 / (1 + delta d) * weight d n := by
  have hp := delta_pos hd
  unfold branch degree immediate
  field_simp
  ring

theorem branch_law {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    (∀ j, 0 ≤ prepend (immediate d) (branch d) j) ∧
    HasSum (prepend (immediate d) (branch d)) 1 := by
  constructor
  · rintro (_ | n)
    · exact (immediate_mem hd hu).1
    · exact branch_nonneg hd hu n
  · have h := prepend_sum (immediate d) ((degree_law hd).2.mul_left (1 - immediate d))
    simpa only [mul_one, add_sub_cancel] using h

theorem coin_mem (n : ℕ) {z : ℝ} (hz : |z| ≤ 1) : coin n z ∈ Set.Icc (0 : ℝ) 1 := by
  have h : |(-1 : ℝ) ^ (n + 1) * z| ≤ 1 := by
    simpa [abs_mul, abs_pow] using hz
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  unfold coin
  constructor <;> linarith

theorem weight_scale (d u : ℝ) (n : ℕ) :
    weight (d * u) n = weight d n * u ^ (n + 2) := by
  unfold weight term
  rw [mul_pow]
  ring

/-- The two terms in the numerator are the unsigned envelope and the signed
correction. This identity is local to each degree. -/
theorem branch_coin {d : ℝ} (hd : 0 < d) (u : ℝ) (n : ℕ) :
    branch d n * coin n (u ^ (n + 2)) =
      (weight d n + (-1 : ℝ) ^ (n + 1) * weight (d * u) n) / (1 + delta d) := by
  rw [branch_eq hd, coin, weight_scale]
  ring

/-- Pass mass indexed by the free atom and the successive degrees. -/
def pass (d : ℝ) (p : ℕ → ℝ) : ℕ → ℝ :=
  prepend (immediate d) (fun n => branch d n * p n)

/-- Nonnegative expansion before normalization. At k = n + 2 the
numerator is (k-1) times (d^k + (-1)^(k-1) b^k), divided by k!. -/
def envelope (d b : ℝ) : ℕ → ℝ :=
  prepend (1 - delta d) (fun n => weight d n + (-1 : ℝ) ^ (n + 1) * weight b n)

theorem envelope_sum (d b : ℝ) :
    HasSum (envelope d b) ((1 + b) * Real.exp (-b)) := by
  convert prepend_sum (1 - delta d) ((delta_sum d).add (correction_sum b)) using 1
  ring

theorem envelope_nonneg {d b : ℝ} (hb : |b| ≤ d) (hu : d ≤ 1) (j : ℕ) :
    0 ≤ envelope d b j := by
  cases j with
  | zero => exact sub_nonneg.mpr ((delta_le_one_iff d).mpr hu)
  | succ n =>
    have h : |(-1 : ℝ) ^ (n + 1) * weight b n| ≤ weight d n := by
      unfold weight term
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
        abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity), abs_div, abs_pow,
        abs_of_nonneg (show 0 ≤ ((n + 2).factorial : ℝ) by positivity)]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left (abs_nonneg b) hb _) (by positivity))
        (by positivity)
    simpa only [envelope, prepend, add_comm] using neg_le_iff_add_nonneg.mp (abs_le.mp h).1

theorem pass_eq {d : ℝ} (hd : 0 < d) (u : ℝ) (j : ℕ) :
    pass d (fun n => coin n (u ^ (n + 2))) j = envelope d (d * u) j / (1 + delta d) := by
  cases j with
  | zero => rfl
  | succ n => exact branch_coin hd u n

/-- Algebraic identity. The probabilistic interpretation will require bounded
inputs. Here u is the mean of a single factor and b = d * u. -/
theorem pass_sum {d : ℝ} (hd : 0 < d) (u : ℝ) :
    HasSum (pass d (fun n => coin n (u ^ (n + 2))))
      ((1 + d * u) * Real.exp (-(d * u)) / (1 + delta d)) := by
  rw [funext (pass_eq hd u)]
  exact (envelope_sum d (d * u)).div_const _

/-! ## Independent bounded real observations -/

section Observations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Z : ℕ → Ω → ℝ}

/-- Product of the observations in the first k slots, as a random variable. -/
def product (Z : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  ∏ j ∈ Finset.range k, Z j

theorem product_measurable (hm : ∀ j, Measurable (Z j)) (k : ℕ) :
    Measurable (product Z k) :=
  (Finset.range k).measurable_prod' (fun j _ => hm j)

theorem product_bound (hz : ∀ j ω, |Z j ω| ≤ 1) (k : ℕ) (ω : Ω) :
    |product Z k ω| ≤ 1 := by
  rw [product, Finset.prod_apply, Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hz j ω)

theorem bounded_integrable {f : Ω → ℝ} (hm : Measurable f) (hb : ∀ ω, |f ω| ≤ 1) :
    Integrable f P := by
  refine (integrable_const (μ := P) (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  exact Filter.eventually_of_forall fun ω => by simpa only [Real.norm_eq_abs] using hb ω

/-- Independence is used at each step to split the prefix from the next slot.
The marginal laws need only agree on the first moment. -/
theorem product_mean (hm : ∀ j, Measurable (Z j))
    (hi : iIndepFun (fun _ => inferInstance) Z P)
    {u : ℝ} (he : ∀ j, ∫ ω, Z j ω ∂P = u) (k : ℕ) :
    ∫ ω, product Z k ω ∂P = u ^ k := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    have h := (hi.indepFun_prod_range_succ hm k).integral_mul
      (product_measurable hm k).aestronglyMeasurable (hm k).aestronglyMeasurable
    unfold product at *
    rw [Finset.prod_range_succ, h, ih, he, pow_succ]

def meanCoin (P : Measure Ω) (Z : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, coin n (product Z (n + 2) ω) ∂P

theorem meanCoin_eq (hm : ∀ j, Measurable (Z j))
    (hz : ∀ j ω, |Z j ω| ≤ 1) (hi : iIndepFun (fun _ => inferInstance) Z P)
    {u : ℝ} (he : ∀ j, ∫ ω, Z j ω ∂P = u) (n : ℕ) :
    meanCoin P Z n = coin n (u ^ (n + 2)) := by
  have hprod : Integrable (product Z (n + 2)) P :=
    bounded_integrable (product_measurable hm _) (product_bound hz _)
  unfold meanCoin coin
  rw [integral_div, integral_add (integrable_const _) (hprod.const_mul _),
    integral_mul_left, product_mean hm hi he]
  simp

theorem meanCoin_mem (hm : ∀ j, Measurable (Z j)) (hz : ∀ j ω, |Z j ω| ≤ 1) (n : ℕ) :
    meanCoin P Z n ∈ Set.Icc (0 : ℝ) 1 := by
  have h := fun ω => coin_mem n (product_bound hz (n + 2) ω)
  have hp : Integrable (product Z (n + 2)) P :=
    bounded_integrable (product_measurable hm _) (product_bound hz _)
  have hcoin : Integrable (fun ω => coin n (product Z (n + 2) ω)) P :=
    ((integrable_const (1 : ℝ)).add (hp.const_mul _)).div_const _
  refine ⟨integral_nonneg (fun ω => (h ω).1), ?_⟩
  have hle := integral_mono hcoin (integrable_const (μ := P) (1 : ℝ)) (fun ω => (h ω).2)
  simpa [meanCoin] using hle

/-- Pointwise domination by the law of the initial choice. Both outcomes
have nonnegative, summable mass, including the free-pass atom. -/
theorem row_law {d : ℝ} (hd : 0 < d) (hu : d ≤ 1)
    (hm : ∀ j, Measurable (Z j)) (hz : ∀ j ω, |Z j ω| ≤ 1)
    (hi : iIndepFun (fun _ => inferInstance) Z P)
    {u : ℝ} (he : ∀ j, ∫ ω, Z j ω ∂P = u) :
    let m := prepend (immediate d) (branch d)
    let a := pass d (meanCoin P Z)
    let p := (1 + d * u) * Real.exp (-(d * u)) / (1 + delta d)
    (∀ j, 0 ≤ a j ∧ a j ≤ m j) ∧ HasSum a p ∧ HasSum (fun j => m j - a j) (1 - p) := by
  have hsum := pass_sum hd u
  rw [← funext (meanCoin_eq hm hz hi he)] at hsum
  refine ⟨?_, hsum, (branch_law hd hu).2.sub hsum⟩
  rintro (_ | n)
  · exact ⟨(immediate_mem hd hu).1, le_rfl⟩
  · have h := meanCoin_mem (P := P) hm hz n
    exact ⟨mul_nonneg (branch_nonneg hd hu n) h.1,
      mul_le_of_le_one_right (branch_nonneg hd hu n) h.2⟩

end Observations

/-! ## From labels and conditional reply means to the row law -/

section Labels

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The joint first-moment equation on a label fibre is meaningful even
at labels with zero mass. It allows dependence of W on its own label. -/
theorem labelled_mean {L : Ω → ι} {W : Ω → ℝ} {μ x : ι → ℝ}
    (θ : ι → ℝ) (hL : Measurable L) (hW : Measurable W) (hb : ∀ ω, |W ω| ≤ 1)
    (he : ∀ i, ∫ ω in {ω | L ω = i}, W ω ∂P = μ i * x i) :
    ∫ ω, θ (L ω) * W ω ∂P = ∑ i, μ i * θ i * x i := by
  classical
  have hs (i : ι) : MeasurableSet {ω | L ω = i} := hL (measurableSet_singleton i)
  have hw : Integrable W P := bounded_integrable hW hb
  have hsplit (ω : Ω) :
      θ (L ω) * W ω =
        ∑ i, ({ω | L ω = i} : Set Ω).indicator (fun v => θ i * W v) ω := by
    simp [Set.indicator]
  rw [funext hsplit, integral_finset_sum _ (fun i _ => (hw.const_mul (θ i)).indicator (hs i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (hs i), integral_mul_left, he i]
  ring

variable {L : ℕ → Ω → ι} {W : ℕ → Ω → ℝ} {θ : ι → ℝ}

def factor (θ : ι → ℝ) (L : ℕ → Ω → ι) (W : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  θ (L j ω) * W j ω

theorem factor_bound (ht : ∀ i, |θ i| ≤ 1) (hb : ∀ j ω, |W j ω| ≤ 1) (j : ℕ) (ω : Ω) :
    |factor θ L W j ω| ≤ 1 := by
  rw [factor, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hb j ω)).trans (ht _)

/-- Fixed private values may recur. Independence belongs to the sampled
pairs, so the map to the scalar factor preserves it. -/
theorem factor_independent (θ : ι → ℝ)
    (hi : iIndepFun (fun _ => inferInstance) (fun j ω => (L j ω, W j ω)) P) :
    iIndepFun (fun _ => inferInstance) (factor θ L W) P := by
  let g : ι × ℝ → ℝ := fun v => θ v.1 * v.2
  have hg : Measurable g := ((measurable_of_countable θ).comp measurable_fst).mul measurable_snd
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
  intro S sets hs
  exact hi S (sets := fun j => g ⁻¹' sets j) fun j hj => hg (hs j hj)

/-- One row of the real-reply algorithm, before any restart multiplier.
Here μ i * x i is the unnormalized first moment at label i. -/
theorem labelled_row_law {d : ℝ} (hd : 0 < d) (hu : d ≤ 1)
    {μ x : ι → ℝ} (ht : ∀ i, |θ i| ≤ 1)
    (hL : ∀ j, Measurable (L j)) (hW : ∀ j, Measurable (W j))
    (hb : ∀ j ω, |W j ω| ≤ 1)
    (hi : iIndepFun (fun _ => inferInstance) (fun j ω => (L j ω, W j ω)) P)
    (he : ∀ j i, ∫ ω in {ω | L j ω = i}, W j ω ∂P = μ i * x i) :
    let b := d * ∑ i, μ i * θ i * x i
    let a := pass d (meanCoin P (factor θ L W))
    (∀ j, 0 ≤ a j) ∧ HasSum a ((1 + b) * Real.exp (-b) / (1 + delta d)) := by
  have hm (j : ℕ) : Measurable (factor θ L W j) :=
    ((measurable_of_countable θ).comp (hL j)).mul (hW j)
  have h := row_law hd hu hm (factor_bound ht hb) (factor_independent θ hi)
    (fun j => labelled_mean θ (hL j) (hW j) (hb j) (he j))
  exact ⟨fun j => (h.1 j).1, h.2.1⟩

end Labels

/-! ## Expected charges on a fixed row -/

/-- Full cost in slots when the row is reached, including the free branch
at zero cost. No factor for previous vetoes or later restarts is included. -/
def fee (d : ℝ) : ℝ := 2 * d ^ 2 * Real.exp d / (1 + delta d)

theorem row_charge {d : ℝ} (hd : 0 < d) :
    HasSum (fun n : ℕ => branch d n * ((n : ℝ) + 2)) (fee d) := by
  have h := (slots_sum d).mul_left (2 / (1 + delta d))
  convert h using 1
  · ext n
    rw [branch_eq hd]
    ring
  · unfold fee
    ring

theorem fee_budget {d : ℝ} (hd : 0 < d) (hu : d ≤ 1 / 2) :
    0 < fee d ∧ fee d < 4 * d ^ 2 ∧ 4 * d ^ 2 ≤ 1 := by
  obtain ⟨hp, _, hs⟩ := delta_budget hd hu
  unfold fee
  refine ⟨by positivity, ?_, by linarith⟩
  apply (div_lt_iff (by positivity)).mpr
  have h := mul_lt_mul_of_pos_left (exp_lt_two hd hu) (sq_pos_of_pos hd)
  have h' := mul_pos (sq_pos_of_pos hd) hp
  linarith

/-- Any nonnegative expected bill at each degree bounded by full charging
inherits the same bound after mixing. The bill may depend on the observations. -/
theorem capped_charge {d : ℝ} (hd : 0 < d) (hu : d ≤ 1)
    {c : ℕ → ℝ} {q : ℝ} (hc : ∀ n : ℕ, 0 ≤ c n ∧ c n ≤ ((n : ℝ) + 2) * q) :
    Summable (fun n => branch d n * c n) ∧
      (∑' n, branch d n * c n) ≤ fee d * q := by
  have hfull := (row_charge hd).mul_right q
  have hlo n := mul_nonneg (branch_nonneg hd hu n) (hc n).1
  have hhi (n : ℕ) : branch d n * c n ≤ branch d n * ((n : ℝ) + 2) * q := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc n).2 (branch_nonneg hd hu n)
  have hs := Summable.of_nonneg_of_le hlo hhi hfull.summable
  exact ⟨hs, hasSum_le hhi hs.hasSum hfull⟩

section LabelCharges

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℕ → Ω → ι} {μ : ι → ℝ}

/-- Every occurrence is charged, including repeated labels. -/
def bill (L : ℕ → Ω → ι) (c : ι → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, c (L j ω)

/-- For costs only the marginals of the label draws matter. -/
theorem bill_mean (hL : ∀ j, Measurable (L j))
    (hμ : ∀ j i, (P {ω | L j ω = i}).toReal = μ i)
    {c : ι → ℝ} (hc : ∀ i, |c i| ≤ 1) (k : ℕ) :
    ∫ ω, bill L c k ω ∂P = k * ∑ i, μ i * c i := by
  have hint (j : ℕ) : Integrable (fun ω => c (L j ω)) P :=
    bounded_integrable ((measurable_of_countable c).comp (hL j)) (fun _ => hc _)
  have hmean (j : ℕ) : ∫ ω, c (L j ω) ∂P = ∑ i, μ i * c i := by
    have he (i : ι) : ∫ _ in {ω | L j ω = i}, (1 : ℝ) ∂P = μ i * 1 := by
      rw [setIntegral_const, smul_eq_mul, hμ]
    simpa only [mul_one] using
      (labelled_mean (x := fun _ => 1) c (hL j) measurable_const (fun _ => by simp) he)
  unfold bill
  rw [integral_finset_sum _ (fun j _ => hint j)]
  simp [hmean]

/-- Expected slots at labels in A, summed over the actual degree probabilities. -/
theorem subset_charge {d : ℝ} (hd : 0 < d) (hL : ∀ j, Measurable (L j))
    (hμ : ∀ j i, (P {ω | L j ω = i}).toReal = μ i) (A : Finset ι) :
    HasSum (fun n => branch d n *
      ∫ ω, bill L ((A : Set ι).indicator (fun _ => 1)) (n + 2) ω ∂P)
      (fee d * ∑ i ∈ A, μ i) := by
  classical
  let c := (A : Set ι).indicator (fun _ => (1 : ℝ))
  have hc (i : ι) : |c i| ≤ 1 := by
    by_cases hi : i ∈ A <;> simp [c, hi]
  have hA : (∑ i, μ i * c i) = ∑ i ∈ A, μ i := by
    simp [c, Set.indicator, ← Finset.sum_filter]
  convert (row_charge hd).mul_right (∑ i ∈ A, μ i) using 1
  ext n
  rw [bill_mean hL hμ hc, hA, Nat.cast_add, Nat.cast_ofNat, mul_assoc]

end LabelCharges

/-- Full charging over N rows gives G in the path calculation. -/
theorem all_rows (d : ℝ) (N : ℕ) :
    (∑ _ ∈ Finset.range N, fee d) = 2 * N * d ^ 2 * Real.exp d / (1 + delta d) := by
  simp [fee]
  ring

/-! ## Multiplying the final row filters

The product is the conditional kernel for fresh row choices. This calculation
does not assert that a particular upstream proposal delivers the tilt.
-/

theorem cancel_tilt {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℝ} (hd : 0 < d) (hu : d ≤ 1)
    {Z : ι → ℕ → Ω → ℝ} {u : ι → ℝ}
    (hm : ∀ t j, Measurable (Z t j)) (hz : ∀ t j ω, |Z t j ω| ≤ 1)
    (hi : ∀ t, iIndepFun (fun _ => inferInstance) (Z t) P)
    (he : ∀ t j, ∫ ω, Z t j ω ∂P = u t) :
    Real.exp (∑ t, d * u t) * (∏ t, ∑' j, pass d (meanCoin P (Z t)) j) =
      (∏ t, (1 + d * u t)) / (1 + delta d) ^ Fintype.card ι := by
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ t, ((1 + d * u t) / (1 + delta d)) := by
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [(row_law hd hu (hm t) (hz t) (hi t) (he t)).2.1.tsum_eq,
        Real.exp_neg]
      rw [← mul_div_assoc, mul_left_comm, mul_inv_cancel (Real.exp_ne_zero _), mul_one]
    _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

/-! ## A failure of reply reuse

One label, private value 1, and an unbiased fair sign of mean 0. Copy the
first sign into every slot of the chosen degree. The degree law is unchanged.
The wrong implementation has a strictly smaller *total* pass probability.
-/

def fair (f : ℝ → ℝ) : ℝ := (f 1 + f (-1)) / 2

theorem fair_mean : fair id = 0 := by norm_num [fair]

def replay (n : ℕ) : ℝ :=
  fair (fun s => coin n (∏ _ ∈ Finset.range (n + 2), s))

theorem replay_le (n : ℕ) : replay n ≤ coin n ((0 : ℝ) ^ (n + 2)) := by
  have hs : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hu : (-1 : ℝ) ^ (n + 1) ≤ 1 := by
    apply le_trans (le_abs_self _)
    simp [abs_pow]
  simp only [replay, fair, coin, Finset.prod_const, Finset.card_range,
    one_pow, zero_pow (by omega : n + 2 ≠ 0), pow_succ (-1 : ℝ) (n + 1)]
  nlinarith

theorem replay_loss {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    let p := fair (fun s => (1 + d * s) * Real.exp (-(d * s)) / (1 + delta d))
    HasSum (pass d replay) p ∧
      p + d ^ 2 / (2 * (1 + delta d)) ≤ 1 / (1 + delta d) ∧
      p < 1 / (1 + delta d) := by
  let p := fair (fun s => (1 + d * s) * Real.exp (-(d * s)) / (1 + delta d))
  have hbad : HasSum (pass d replay) p := by
    convert ((pass_sum hd 1).add (pass_sum hd (-1))).div_const 2 using 1
    funext j
    cases j <;> simp [pass, prepend, replay, fair]
    ring
  have hgood : HasSum (pass d (fun n => coin n (0 ^ (n + 2)))) (1 / (1 + delta d)) := by
    simpa using pass_sum hd 0
  have hle (j : ℕ) :
      pass d replay j ≤ pass d (fun n => coin n (0 ^ (n + 2))) j := by
    cases j with
    | zero => exact le_rfl
    | succ n => exact mul_le_mul_of_nonneg_left (replay_le n) (branch_nonneg hd hu n)
  have hgap := sum_le_hasSum {1} (fun j _ => sub_nonneg.mpr (hle j)) (hgood.sub hbad)
  have hδ := delta_pos hd
  have h₂ : pass d (fun n => coin n (0 ^ (n + 2))) 1 - pass d replay 1 =
      d ^ 2 / (2 * (1 + delta d)) := by
    rw [← div_div]
    norm_num [pass, prepend, replay, fair, coin, branch_eq hd, weight, term, Nat.factorial]
    ring
  rw [Finset.sum_singleton, h₂] at hgap
  have hpos : 0 < d ^ 2 / (2 * (1 + delta d)) := by positivity
  exact ⟨hbad, by linarith, by linarith⟩

/-! ## Kernel dependency audit -/
#print axioms delta_eq
#print axioms slots_sum
#print axioms correction_eq
#print axioms delta_bounds
#print axioms delta_budget
#print axioms delta_le_one_iff
#print axioms degree_law
#print axioms branch_law
#print axioms coin_mem
#print axioms envelope_sum
#print axioms envelope_nonneg
#print axioms pass_eq
#print axioms pass_sum
#print axioms product_mean
#print axioms row_law
#print axioms labelled_row_law
#print axioms row_charge
#print axioms fee_budget
#print axioms capped_charge
#print axioms subset_charge
#print axioms all_rows
#print axioms cancel_tilt
#print axioms replay_loss
end RealRow
