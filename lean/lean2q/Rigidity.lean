import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Prod.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Real Filter
open scoped BigOperators
noncomputable section
namespace OnePoint

/-!
The threshold is open at zero to match the half-open intervals of intervalIntegral.
No continuity of a response on a fixed tape is used.
-/

def step (x : ℝ) : ℝ := if 0 < x then 1 else 0

lemma step_measurable : Measurable step :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma step_translate (q : ℝ → ℝ) (h : ℝ) :
    (∫ x : ℝ, q x * (step (x + h) - step x)) = ∫ x in (-h)..0, q x := by
  rcases le_total (-h) 0 with hle | hle
  · rw [intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [step, Set.indicator, mem_Ioc]
    by_cases hx : 0 < x
    · have hy : 0 < x + h := by linarith
      simp [hx, hy, not_le.mpr hx]
    · have hx' := le_of_not_gt hx
      simp [hx, hx', show 0 < x + h ↔ -h < x by constructor <;> intro <;> linarith]
  · rw [intervalIntegral.integral_of_ge hle, ← integral_indicator measurableSet_Ioc,
        ← integral_neg]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [step, Set.indicator, mem_Ioc]
    by_cases hx : 0 < x
    · simp [hx, show 0 < x + h ↔ ¬ x ≤ -h by constructor <;> intro <;> linarith]
      split_ifs <;> simp_all
      linarith
    · have hy : ¬ 0 < x + h := by linarith
      simp [hx, hy]

/-- Pathwise change of signed area. Neither individual step is integrable. -/
lemma area_shift {f g : ℝ → ℝ} (h : ℝ)
    (rel : ∀ x, g x - f (x + h) = step (x + h) - step x)
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x) - (∫ x, f x) = h := by
  rw [← integral_add_right_eq_self f h, ← integral_sub hg (hf.comp_add_right h)]
  simp_rw [rel]
  simpa using step_translate (fun _ => 1) h

/-- Pathwise change of first moment, including the signed triangular area. -/
lemma first_shift {f g : ℝ → ℝ} (h : ℝ)
    (rel : ∀ x, g x - f (x + h) = step (x + h) - step x)
    (hf : Integrable f) (hf' : Integrable (fun x => x * f x))
    (hg' : Integrable (fun x => x * g x)) :
    (∫ x, x * g x) - (∫ x, x * f x) = -h * (∫ x, f x) - h ^ 2 / 2 := by
  let F := fun x => x * f x - h * f x
  have hF : Integrable F := hf'.sub (hf.const_mul h)
  have eq : (∫ x, x * g x) - (∫ x, F x) = (0 ^ 2 - (-h) ^ 2) / 2 := by
    rw [← integral_add_right_eq_self F h, ← integral_sub hg' (hF.comp_add_right h),
        ← integral_id, ← step_translate]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp [F]
    rw [← rel]
    ring
  dsimp [F] at eq
  rw [integral_sub hf' (hf.const_mul h), integral_mul_left] at eq
  linarith

/-- A one-sided integrability certificate extends to the reflected function. -/
lemma reflect_integrable {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun x => f |x|) := by
  have hp := (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have hn := (integrable_indicator_iff measurableSet_Ici).mpr
    (integrableOn_Ici_iff_integrableOn_Ioi.mpr hf)
  apply (hp.add hn.comp_neg).congr
  refine ae_of_all _ fun x => ?_
  rcases lt_or_ge 0 x with hx | hx
  · simp [Set.indicator, hx, abs_of_pos hx, not_le.mpr hx]
  · simp [Set.indicator, hx, abs_of_nonpos hx, not_lt.mpr hx]

lemma exponential_areas {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => exp (-c * |x|)) ∧
    Integrable (fun x : ℝ => |x| * exp (-c * |x|)) := by
  constructor
  · apply reflect_integrable (f := fun x => exp (-c * x))
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 0) (p := 1) (by norm_num) le_rfl hc
  · apply reflect_integrable (f := fun x => x * exp (-c * x))
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 1) (p := 1) (by norm_num) le_rfl hc

/-- A real-valued test of the output kernel. Both fields may use the same tape. -/
structure Rule (Ω : Type*) [MeasurableSpace Ω] where
  δ : Ω → ℝ
  G : Ω → ℝ → ℝ
  shift_meas : Measurable δ
  response_meas : Measurable (Function.uncurry G)
  unit : ∀ ω u, G ω u ∈ Icc (0 : ℝ) 1

/-- Explicit pointwise tail bound, independent of the sampling rule. -/
def Tails (p : ℝ → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ x, |p x - step x| ≤ C * exp (-c * |x|)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p : ℝ → ℝ} {b s r : ℝ}

/-- Both limits follow from the pointwise estimate. The moment proof itself
will not need to interchange a limit with a program's response. -/
theorem Tails.limits (h : Tails p) :
    Tendsto p atBot (nhds 0) ∧ Tendsto p atTop (nhds 1) := by
  obtain ⟨C, c, hc, hb⟩ := h
  have tend : ∀ l : Filter ℝ, Tendsto (fun x => |x|) l atTop →
      Tendsto (fun x => C * exp (-c * |x|)) l (nhds 0) := by
    intro l hl
    simpa only [mul_zero] using
      (tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul C
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hu : Tendsto (fun x : ℝ => |x|) atBot atTop := by
      apply tendsto_atTop.2
      intro a
      filter_upwards [eventually_le_atBot (-a)] with x hx
      linarith [neg_le_abs x]
    refine squeeze_zero' (eventually_of_forall fun _ => norm_nonneg _) ?_ (tend _ hu)
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    simpa [step, not_lt.mpr hx.le, Real.norm_eq_abs] using hb x
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hu : Tendsto (fun x : ℝ => |x|) atTop atTop := by
      apply tendsto_atTop.2
      intro a
      filter_upwards [eventually_ge_atTop a] with x hx
      exact hx.trans (le_abs_self _)
    refine squeeze_zero' (eventually_of_forall fun _ => norm_nonneg _) ?_ (tend _ hu)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simpa [step, hx, Real.norm_eq_abs] using hb x

namespace Rule

variable (R : Rule Ω)

def Exact (μ : Measure Ω) (p : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ x : ℝ, (∫ ω, R.G ω (x + s * R.δ ω) ∂μ) = p x

def err (s : ℝ) (ω : Ω) (x : ℝ) : ℝ :=
  R.G ω (x + s * R.δ ω) - step x

lemma err_meas (s : ℝ) : Measurable (Function.uncurry (R.err s)) :=
  (R.response_meas.comp (measurable_fst.prod_mk
    (measurable_snd.add (measurable_const.mul (R.shift_meas.comp measurable_fst))))).sub
    (step_measurable.comp measurable_snd)

lemma err_section (s x : ℝ) :
    Integrable (fun ω => R.err s ω x) μ := by
  have hm : Measurable (fun ω => R.err s ω x) :=
    (R.err_meas s).comp (measurable_id.prod_mk measurable_const)
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' hm.aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨lo, hi⟩ := R.unit ω (x + s * R.δ ω)
  unfold err step
  split_ifs <;> constructor <;> linarith

variable {R}

/-- At each intercept the error has a deterministic sign, even for fractional tests. -/
lemma means (hs : R.Exact μ p s) (x : ℝ) :
    (∫ ω, R.err s ω x ∂μ) = p x - step x ∧
    (∫ ω, |R.err s ω x| ∂μ) = |p x - step x| := by
  have hi : Integrable (fun ω => R.G ω (x + s * R.δ ω)) μ := by
    apply ((R.err_section (μ := μ) s x).add (integrable_const (step x))).congr
    exact ae_of_all _ fun ω => sub_add_cancel _ _
  have eq : (∫ ω, R.err s ω x ∂μ) = p x - step x := by
    unfold err
    rw [integral_sub hi (integrable_const _), hs x]
    simp
  refine ⟨eq, ?_⟩
  rw [← eq]
  by_cases hx : 0 < x
  · have hn : ∀ ω, R.err s ω x ≤ 0 := fun ω => by
      simpa [err, step, hx] using (R.unit ω (x + s * R.δ ω)).2
    rw [abs_of_nonpos (integral_nonpos hn), ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun ω => abs_of_nonpos (hn ω))
  · have hn : ∀ ω, 0 ≤ R.err s ω x := fun ω => by
      simpa [err, step, hx] using (R.unit ω (x + s * R.δ ω)).1
    rw [abs_of_nonneg (integral_nonneg hn)]
    exact integral_congr_ae (ae_of_all _ fun ω => abs_of_nonneg (hn ω))

/-- Tonelli certificate for both tests. The absolute moment is computed by
integrating in the tape variable first. -/
lemma joint (hs : R.Exact μ p s) (hp : Tails p) (q : ℝ → ℝ) (hq : Measurable q)
    (decay : ∀ c : ℝ, 0 < c → Integrable (fun x => |q x| * exp (-c * |x|))) :
    Integrable (Function.uncurry fun ω x => q x * R.err s ω x) (μ.prod volume) := by
  obtain ⟨C, c, hc, bound⟩ := hp
  have hm : Measurable (Function.uncurry fun ω x => q x * R.err s ω x) :=
    (hq.comp measurable_snd).mul (R.err_meas s)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun x => (R.err_section s x).const_mul (q x), ?_⟩
  apply ((decay c hc).const_mul C).mono'
    hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
  rw [integral_mul_left, (means hs x).2, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  calc
    _ ≤ |q x| * (C * exp (-c * |x|)) :=
      mul_le_mul_of_nonneg_left (bound x) (abs_nonneg _)
    _ = _ := by ring

lemma joint_area (hs : R.Exact μ p s) (hp : Tails p) :
    Integrable (Function.uncurry (R.err s)) (μ.prod volume) := by
  simpa only [one_mul] using joint hs hp (fun _ => 1) measurable_const
    (fun c hc => by simpa using (exponential_areas hc).1)

lemma joint_first (hs : R.Exact μ p s) (hp : Tails p) :
    Integrable (Function.uncurry fun ω x => x * R.err s ω x) (μ.prod volume) :=
  joint hs hp id measurable_id (fun _ hc => (exponential_areas hc).2)

def area (R : Rule Ω) (s : ℝ) (ω : Ω) := ∫ x, R.err s ω x
def first (R : Rule Ω) (s : ℝ) (ω : Ω) := ∫ x, x * R.err s ω x

/-- Fubini makes both averages independent of the slope. -/
lemma averages (hs : R.Exact μ p s) (hp : Tails p) :
    (∫ ω, R.area s ω ∂μ) = (∫ x, p x - step x) ∧
    (∫ ω, R.first s ω ∂μ) = (∫ x, x * (p x - step x)) := by
  unfold area first
  constructor
  · rw [integral_integral_swap (joint_area hs hp)]
    exact integral_congr_ae (ae_of_all _ fun x => (means hs x).1)
  · rw [integral_integral_swap (joint_first hs hp)]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    rw [integral_mul_left, (means hs x).1]

/-- The same response is used at all slopes. No intersections of null sets
indexed by intercepts occur. -/
lemma differences (hb : R.Exact μ p b) (hs : R.Exact μ p s) (hp : Tails p) :
    ∀ᵐ ω ∂μ,
      R.area s ω - R.area b ω = (s - b) * R.δ ω ∧
      R.first s ω - R.first b ω =
        -((s - b) * R.δ ω) * R.area b ω - ((s - b) * R.δ ω) ^ 2 / 2 := by
  filter_upwards [(joint_area hb hp).prod_right_ae, (joint_area hs hp).prod_right_ae,
    (joint_first hb hp).prod_right_ae, (joint_first hs hp).prod_right_ae] with ω ha ha' hf hf'
  have rel : ∀ x, R.err s ω x - R.err b ω (x + (s - b) * R.δ ω) =
      step (x + (s - b) * R.δ ω) - step x := by
    intro x
    unfold err
    rw [show x + (s - b) * R.δ ω + b * R.δ ω = x + s * R.δ ω by ring]
    ring
  exact ⟨area_shift _ rel ha ha', first_shift _ rel ha hf hf'⟩

/-- Even a dummy point cannot hide a response that is constant in the reply.
A unit translation would add one to its own finite signed area. -/
theorem uses_reply (hb : R.Exact μ p b) (hp : Tails p) :
    ∀ᵐ ω ∂μ, ¬ ∀ x y, R.G ω x = R.G ω y := by
  filter_upwards [(joint_area hb hp).prod_right_ae] with ω hi
  intro h
  have rel : ∀ x, R.err b ω x - R.err b ω (x + 1) = step (x + 1) - step x := by
    intro x
    unfold err
    rw [h (x + b * R.δ ω) (x + 1 + b * R.δ ω)]
    ring
  have eq := area_shift 1 rel hi hi
  rw [sub_self] at eq
  exact zero_ne_one eq

theorem area_identity (hb : R.Exact μ p b) (hs : R.Exact μ p s) (hp : Tails p) :
    (s - b) * (∫ ω, R.δ ω ∂μ) = 0 := by
  have hi : Integrable (R.area s) μ := (joint_area hs hp).integral_prod_left
  have hj : Integrable (R.area b) μ := (joint_area hb hp).integral_prod_left
  rw [← integral_mul_left, ← integral_congr_ae
    ((differences hb hs hp).mono fun _ h => h.1 : (fun ω => R.area s ω - R.area b ω)
      =ᵐ[μ] fun ω => (s - b) * R.δ ω), integral_sub hi hj, (averages hs hp).1,
    (averages hb hp).1, sub_self]

theorem unbiased (hb : R.Exact μ p b) (hs : R.Exact μ p s) (hp : Tails p) (ne : s ≠ b) :
    Integrable R.δ μ ∧ (∫ ω, R.δ ω ∂μ) = 0 := by
  have hi : Integrable (R.area s) μ := (joint_area hs hp).integral_prod_left
  have hj : Integrable (R.area b) μ := (joint_area hb hp).integral_prod_left
  refine ⟨?_, (mul_eq_zero.mp (area_identity hb hs hp)).resolve_left (sub_ne_zero.mpr ne)⟩
  apply ((hi.sub hj).const_mul (s - b)⁻¹).congr
  filter_upwards [differences hb hs hp] with ω h
  exact (congrArg ((s - b)⁻¹ * ·) h.1).trans (inv_mul_cancel_left₀ (sub_ne_zero.mpr ne) _)

/-- In the bounded experiment the two terms in the second identity are
separately integrable. The mixed term must retain the tape dependence. -/
theorem first_identity (hb : R.Exact μ p b) (hs : R.Exact μ p s) (hp : Tails p)
    (bd : ∃ M, ∀ ω, |R.δ ω| ≤ M) :
    -(s - b) * (∫ ω, R.δ ω * R.area b ω ∂μ) -
      ((s - b) ^ 2 / 2) * (∫ ω, R.δ ω ^ 2 ∂μ) = 0 := by
  have hm := R.shift_meas.aestronglyMeasurable (μ := μ)
  have hbd : ∃ M, ∀ ω, ‖R.δ ω‖ ≤ M := by simpa only [Real.norm_eq_abs] using bd
  have hd : Integrable R.δ μ := by
    obtain ⟨M, hM⟩ := hbd
    exact (integrable_const M).mono' hm (ae_of_all _ hM)
  have hd2 : Integrable (fun ω => R.δ ω ^ 2) μ := by
    simpa only [sq] using hd.bdd_mul hm hbd
  have hi : Integrable (R.first s) μ := (joint_first hs hp).integral_prod_left
  have hj : Integrable (R.first b) μ := (joint_first hb hp).integral_prod_left
  have ha : Integrable (R.area b) μ := (joint_area hb hp).integral_prod_left
  have he : (fun ω => -(s - b) * (R.δ ω * R.area b ω) - (s - b) ^ 2 / 2 * R.δ ω ^ 2)
      =ᵐ[μ] fun ω => R.first s ω - R.first b ω := by
    filter_upwards [differences hb hs hp] with ω h
    rw [h.2]
    ring
  rw [← integral_mul_left, ← integral_mul_left,
    ← integral_sub ((ha.bdd_mul hm hbd).const_mul _) (hd2.const_mul _),
    integral_congr_ae he, integral_sub hi hj, (averages hs hp).2, (averages hb hp).2, sub_self]

/-- Eliminate the mixed term *before* averaging. This also works for unbounded
displacements, since the residual first moments supply all the integrability. -/
theorem rigid (hb : R.Exact μ p b) (hs : R.Exact μ p s) (hr : R.Exact μ p r)
    (hp : Tails p) (hsb : s ≠ b) (hrb : r ≠ b) (hrs : r ≠ s) :
    ∀ᵐ ω ∂μ, R.δ ω = 0 := by
  let K := (r - b) * (s - b) * (r - s) / 2
  have hK : K ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hrb) (sub_ne_zero.mpr hsb))
      (sub_ne_zero.mpr hrs)) two_ne_zero
  let L := fun ω => (r - b) * (R.first s ω - R.first b ω) -
    (s - b) * (R.first r ω - R.first b ω)
  have hi : Integrable (R.first s) μ := (joint_first hs hp).integral_prod_left
  have hj : Integrable (R.first r) μ := (joint_first hr hp).integral_prod_left
  have hk : Integrable (R.first b) μ := (joint_first hb hp).integral_prod_left
  have hL : Integrable L μ :=
    ((hi.sub hk).const_mul _).sub ((hj.sub hk).const_mul _)
  have hmean : (∫ ω, L ω ∂μ) = 0 := by
    dsimp only [L]
    have h₁ : Integrable (fun ω => R.first s ω - R.first b ω) μ := hi.sub hk
    have h₂ : Integrable (fun ω => R.first r ω - R.first b ω) μ := hj.sub hk
    rw [integral_sub (h₁.const_mul _) (h₂.const_mul _),
        integral_mul_left, integral_mul_left]
    simp only [Pi.sub_apply, integral_sub hi hk, integral_sub hj hk,
      (averages hs hp).2, (averages hr hp).2, (averages hb hp).2]
    ring
  have he : (fun ω => K⁻¹ * L ω) =ᵐ[μ] fun ω => R.δ ω ^ 2 := by
    filter_upwards [differences hb hs hp, differences hb hr hp] with ω h₁ h₂
    have hpoly : L ω = K * R.δ ω ^ 2 := by
      dsimp only [L, K]
      rw [h₁.2, h₂.2]
      ring
    rw [hpoly, inv_mul_cancel_left₀ hK]
  have hint := (hL.const_mul K⁻¹).congr he
  have hzero : (∫ ω, R.δ ω ^ 2 ∂μ) = 0 := by
    rw [← integral_congr_ae he, integral_mul_left, hmean, mul_zero]
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (R.δ ω)) hint).mp hzero
  filter_upwards [hae] with ω h
  exact sq_eq_zero_iff.mp h

end Rule

section Softmax

variable {ι : Type*} [Fintype ι]

def softmax (z : ι → ℝ) (i : ι) : ℝ := exp (z i) / ∑ j, exp (z j)

lemma softmax_measurable : Measurable (softmax (ι := ι)) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply i).exp.div
    (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).exp)

lemma softmax_common (z : ι → ℝ) (c : ℝ) :
    softmax (fun i => z i + c) = softmax z := by
  funext i
  simp only [softmax, exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (exp_pos c).ne'

lemma denom_le (z : ι → ℝ) (j : ι) : exp (z j) ≤ ∑ i, exp (z i) :=
  Finset.single_le_sum (fun i _ => (exp_pos (z i)).le) (Finset.mem_univ j)

lemma softmax_pos (z : ι → ℝ) (i : ι) : 0 < softmax z i :=
  div_pos (exp_pos _) ((exp_pos _).trans_le (denom_le z i))

lemma softmax_sum (z : ι → ℝ) (j : ι) : ∑ i, softmax z i = 1 := by
  unfold softmax
  rw [← Finset.sum_div, div_self ((exp_pos _).trans_le (denom_le z j)).ne']

lemma group_bound (z : ι → ℝ) (S : Finset ι) (j : ι) {y : ℝ}
    (hy : ∀ i ∈ S, z i - z j ≤ y) :
    ∑ i ∈ S, softmax z i ≤ (Fintype.card ι : ℝ) * exp y := by
  calc
    _ ≤ ∑ _i ∈ S, exp y := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        softmax z i ≤ exp (z i - z j) := by
          rw [exp_sub]
          exact div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) (denom_le z j)
        _ ≤ exp y := exp_le_exp.mpr (hy i hi)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (exp_pos _).le

/-- Pick all maximizing labels, including ties. The highest *excluded*
label supplies one strictly positive rate for both ends. -/
theorem softmax_tails (d : ι → ℝ) (hd : ∃ j k, d j < d k) :
    ∃ S : Finset ι, Tails (fun x => ∑ i ∈ S, softmax (fun j => x * d j) i) := by
  classical
  obtain ⟨j, k, hjk⟩ := hd
  obtain ⟨m, _, hm⟩ := Finset.univ.exists_max_image d ⟨k, Finset.mem_univ k⟩
  let S := Finset.univ.filter fun i => d i = d m
  have mem : ∀ i, i ∈ S ↔ d i = d m := by simp [S]
  have hj : j ∈ Sᶜ := Finset.mem_compl.mpr fun h =>
    (hjk.trans_le (hm k (Finset.mem_univ _))).ne ((mem j).mp h)
  obtain ⟨n, hn, hnmax⟩ := Sᶜ.exists_max_image d ⟨j, hj⟩
  have gap : d n < d m := lt_of_le_of_ne (hm _ (Finset.mem_univ _))
    (fun he => Finset.mem_compl.mp hn ((mem n).mpr he))
  refine ⟨S, Fintype.card ι, d m - d n, sub_pos.mpr gap, ?_⟩
  intro x
  let z := fun i => x * d i
  have nonneg : ∀ U : Finset ι, 0 ≤ ∑ i ∈ U, softmax z i :=
    fun U => Finset.sum_nonneg fun i _ => (softmax_pos _ _).le
  change |(∑ i ∈ S, softmax z i) - step x| ≤ _
  rcases lt_or_ge 0 x with hx | hx
  · have total := (S.sum_add_sum_compl (softmax z)).trans (softmax_sum z m)
    rw [step, if_pos hx, abs_of_pos hx,
      show (∑ i ∈ S, softmax z i) - 1 = -(∑ i ∈ Sᶜ, softmax z i) by linarith,
      abs_neg, abs_of_nonneg (nonneg _)]
    apply group_bound z Sᶜ m
    intro i hi
    dsimp [z]
    nlinarith [mul_le_mul_of_nonneg_left (hnmax i hi) hx.le]
  · rw [step, if_neg (not_lt.mpr hx), abs_of_nonpos hx, sub_zero, abs_of_nonneg (nonneg S)]
    apply group_bound z S n
    intro i hi
    dsimp [z]
    rw [(mem i).mp hi]
    exact le_of_eq (by ring)

end Softmax

section Kernel

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E]

/-- On a fixed table the tape already includes every private coin. The continuation
can also be a subprobability kernel, with missing mass for nontermination. -/
structure Experiment (Ω E ι : Type*) [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι] where
  X : Ω → E
  post : Ω → (ι → ℝ) → ι → ℝ
  query_meas : Measurable X
  post_meas : ∀ i, Measurable (fun v : Ω × (ι → ℝ) => post v.1 v.2 i)
  nonneg : ∀ ω y i, 0 ≤ post ω y i
  total : ∀ ω y, ∑ i, post ω y i ≤ 1

/-- The offset can depend on position, but it shifts every logit equally. -/
def family (m : E → ι → ℝ) (φ : E → ℝ) (d : ι → ℝ) (s : ℝ) (c : E → ℝ)
    (x : E) (i : ι) := m x i + s * φ x * d i + c x

namespace Experiment

variable (P : Experiment Ω E ι)

/-- Exactness only for individual output labels, averaged over the private tape.
The intercept is unrestricted. -/
def Correct (μ : Measure Ω) (t : E) (B : E → ι → ℝ) : Prop :=
  ∀ (a : ι → ℝ) (i : ι),
    (∫ ω, P.post ω (softmax (fun j => a j + B (P.X ω) j)) i ∂μ) =
      softmax (fun j => a j + B t j) i

def Responsive (ω : Ω) := ¬ ∀ y z, P.post ω y = P.post ω z

lemma event_bounds (ω : Ω) (y : ι → ℝ) (S : Finset ι) :
    ∑ i ∈ S, P.post ω y i ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg fun i _ => P.nonneg ω y i,
    (Finset.sum_le_univ_sum_of_nonneg (P.nonneg ω y)).trans (P.total ω y)⟩

def simulate (t : E) (m : E → ι → ℝ) (d : ι → ℝ) (ω : Ω) (u : ℝ) :=
  softmax (fun j => m (P.X ω) j - m t j + u * d j)

lemma simulate_meas (t : E) {m : E → ι → ℝ} (hm : Measurable m) (d : ι → ℝ) :
    Measurable (Function.uncurry (P.simulate t m d)) := by
  apply softmax_measurable.comp
  apply measurable_pi_lambda
  intro j
  exact (((measurable_pi_apply j).comp (hm.comp
    (P.query_meas.comp measurable_fst))).sub measurable_const).add
    (measurable_snd.mul measurable_const)

/-- The response sees the entire vector, not just the mass of the tested event. -/
def project (t : E) {m : E → ι → ℝ} (hm : Measurable m)
    {φ : E → ℝ} (hφ : Measurable φ) (d : ι → ℝ) (S : Finset ι) : Rule Ω where
  δ ω := φ (P.X ω) - φ t
  G ω u := ∑ i ∈ S, P.post ω (P.simulate t m d ω u) i
  shift_meas := (hφ.comp P.query_meas).sub measurable_const
  response_meas := Finset.measurable_sum S fun i _ =>
    (P.post_meas i).comp (measurable_fst.prod_mk (P.simulate_meas t hm d))
  unit ω u := P.event_bounds ω (P.simulate t m d ω u) S

variable {P} {t : E} {m : E → ι → ℝ} {φ c : E → ℝ} {d : ι → ℝ}

/-- Produce the scalar test from ordinary label correctness, by choosing the
intercept separately for every slope. -/
theorem project_exact (hm : Measurable m) (hφ : Measurable φ) (S : Finset ι)
    (hc : P.Correct μ t (family m φ d s c)) :
    (P.project t hm hφ d S).Exact μ (fun x => ∑ i ∈ S, softmax (fun j => x * d j) i) s := by
  intro x
  let a := fun i => x * d i - m t i - s * φ t * d i
  let U := fun ω => x + s * (φ (P.X ω) - φ t)
  have hu : Measurable U :=
    measurable_const.add (measurable_const.mul ((hφ.comp P.query_meas).sub measurable_const))
  have pred : ∀ ω, softmax (fun i => a i + family m φ d s c (P.X ω) i) =
      P.simulate t m d ω (U ω) := by
    intro ω
    unfold simulate
    rw [← softmax_common (fun j => m (P.X ω) j - m t j + U ω * d j) (c (P.X ω))] -- remove the common logit offset
    apply congrArg softmax
    funext i
    dsimp only [family, a, U]
    ring
  have truth : softmax (fun i => a i + family m φ d s c t i) =
      softmax (fun i => x * d i) := by
    rw [← softmax_common (fun i => x * d i) (c t)]
    apply congrArg softmax
    funext i
    dsimp only [family, a]
    ring
  let f := fun i ω => P.post ω (P.simulate t m d ω (U ω)) i
  classical
  have hi : ∀ i ∈ S, Integrable (f i) μ := by
    intro i _
    have hf : Measurable (f i) := (P.post_meas i).comp
      (measurable_id.prod_mk ((P.simulate_meas t hm d).comp (measurable_id.prod_mk hu)))
    apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (P.nonneg _ _ _)]
    simpa using (P.event_bounds ω (P.simulate t m d ω (U ω)) {i}).2
  change (∫ ω, ∑ i ∈ S, f i ω ∂μ) = _
  rw [integral_finset_sum S hi]
  apply Finset.sum_congr rfl
  intro i _
  have he := hc a i
  simp_rw [pred, truth] at he
  exact he

/-- For just two candidates the argument recovers a mean, without a
boundedness assumption on the projected query. -/
theorem pair_unbiased (hm : Measurable m) (hφ : Measurable φ) (hd : ∃ j k, d j < d k)
    {c₀ c₁ : E → ℝ} (hb : P.Correct μ t (family m φ d b c₀))
    (hs : P.Correct μ t (family m φ d s c₁)) (hsb : s ≠ b) :
    Integrable (fun ω => φ (P.X ω)) μ ∧ (∫ ω, φ (P.X ω) ∂μ) = φ t := by
  obtain ⟨S, hp⟩ := softmax_tails d hd
  obtain ⟨hi, he⟩ := Rule.unbiased
    (project_exact hm hφ S hb) (project_exact hm hφ S hs) hp hsb
  change Integrable (fun ω => φ (P.X ω) - φ t) μ at hi
  change (∫ ω, φ (P.X ω) - φ t ∂μ) = 0 at he
  have hq : Integrable (fun ω => φ (P.X ω)) μ := by
    apply (hi.add (integrable_const (φ t))).congr
    exact ae_of_all _ fun ω => sub_add_cancel _ _
  rw [integral_sub hq (integrable_const _)] at he
  exact ⟨hq, by simpa using sub_eq_zero.mp he⟩

/-- This includes three non-equally spaced collinear slopes modulo constants. -/
theorem collinear (hm : Measurable m) (hφ : Measurable φ) (hd : ∃ j k, d j < d k)
    {c₀ c₁ c₂ : E → ℝ}
    (hb : P.Correct μ t (family m φ d b c₀))
    (hs : P.Correct μ t (family m φ d s c₁))
    (hr : P.Correct μ t (family m φ d r c₂))
    (hsb : s ≠ b) (hrb : r ≠ b) (hrs : r ≠ s) :
    ∀ᵐ ω ∂μ, φ (P.X ω) = φ t ∧ P.Responsive ω := by
  obtain ⟨S, hp⟩ := softmax_tails d hd
  have h₀ := project_exact hm hφ S hb
  have h₁ := project_exact hm hφ S hs
  have h₂ := project_exact hm hφ S hr
  filter_upwards [Rule.rigid h₀ h₁ h₂ hp hsb hrb hrs, Rule.uses_reply h₀ hp] with ω hx hy
  refine ⟨sub_eq_zero.mp hx, fun h => hy ?_⟩
  intro u v
  exact congrArg (fun f : ι → ℝ => ∑ i ∈ S, f i)
    (h (P.simulate t m d ω u) (P.simulate t m d ω v))

end Experiment

end Kernel

section RandomizedOutput

variable {ι E Λ : Type*} [Fintype ι] [MeasurableSpace E] [MeasurableSpace Λ]

/-- A concrete simulation, with an optional second random tape. A missing
label denotes nontermination. A singleton second tape covers the case in
which the first tape already contains all the randomness. -/
structure Simulation (Ω Λ ι : Type*) [MeasurableSpace Ω] [MeasurableSpace Λ]
    [Fintype ι] where
  out : (Ω × (ι → ℝ)) × Λ → Option ι
  events : ∀ i, MeasurableSet {v | out v = some i}

namespace Simulation

variable (F : Simulation Ω Λ ι) (ν : Measure Λ) [IsProbabilityMeasure ν]

def win (i : ι) : (Ω × (ι → ℝ)) × Λ → ℝ :=
  {v | F.out v = some i}.indicator 1

lemma win_meas (i : ι) : Measurable (F.win i) :=
  measurable_const.indicator (F.events i)

lemma win_section (v : Ω × (ι → ℝ)) (i : ι) :
    Integrable (fun z => F.win i (v, z)) ν := by
  have hm : Measurable (fun z => F.win i (v, z)) :=
    (F.win_meas i).comp (measurable_const.prod_mk measurable_id)
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  simp only [Function.comp_apply, id_eq, win, Set.indicator, Pi.one_apply]
  split <;> simp

lemma win_total (v : Ω × (ι → ℝ)) :
    (∑ i, ∫ z, F.win i (v, z) ∂ν) ≤ 1 := by
  classical
  have hi : ∀ i ∈ Finset.univ, Integrable (fun z => F.win i (v, z)) ν :=
    fun i _ => F.win_section ν v i
  rw [← integral_finset_sum _ hi]
  have point : ∀ z, (∑ i, F.win i (v, z)) ≤ 1 := by
    intro z
    cases h : F.out (v, z) with
    | none => simp [win, Set.indicator, h]
    | some i => simp [win, Set.indicator, h]
  have h := integral_mono (integrable_finset_sum _ hi) (integrable_const (1 : ℝ)) point
  simpa using h

def average {X : Ω → E} (hx : Measurable X) : Experiment Ω E ι where
  X := X
  post ω y i := ∫ z, F.win i ((ω, y), z) ∂ν
  query_meas := hx
  post_meas i := ((F.win_meas i).stronglyMeasurable.integral_prod_right'
    (ν := ν)).measurable
  nonneg ω y i := by
    apply integral_nonneg
    intro z
    simp only [win, Set.indicator, Pi.one_apply]
    split <;> norm_num
  total ω y := F.win_total ν (ω, y)

/-- The expectation used in Correct is exactly the actual label probability
under the joint tape distribution, for any measurable vector of replies. -/
theorem law {X : Ω → E} (hx : Measurable X) {y : Ω → ι → ℝ} (hy : Measurable y)
    (i : ι) :
    (∫ ω, (F.average ν hx).post ω (y ω) i ∂μ) =
      ((μ.prod ν) {v | F.out ((v.1, y v.1), v.2) = some i}).toReal := by
  let g := fun v : Ω × Λ => ((v.1, y v.1), v.2)
  have hg : Measurable g :=
    (measurable_fst.prod_mk (hy.comp measurable_fst)).prod_mk measurable_snd
  let S := g ⁻¹' {v | F.out v = some i}
  have hs : MeasurableSet S := hg (F.events i)
  have hi : Integrable (S.indicator (1 : Ω × Λ → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hs
  exact (integral_prod _ hi).symm.trans (integral_indicator_one hs)

/-- Convert ordinary output probabilities to the exactness hypothesis. -/
theorem correct {X : Ω → E} (hx : Measurable X) {t : E} {B : E → ι → ℝ}
    (hB : Measurable B)
    (hc : ∀ (a : ι → ℝ) (i : ι),
      ((μ.prod ν) {v | F.out ((v.1, softmax (fun j => a j + B (X v.1) j)), v.2) =
        some i}).toReal = softmax (fun j => a j + B t j) i) :
    (F.average ν hx).Correct μ t B := by
  intro a i
  have hy : Measurable (fun ω => softmax (fun j => a j + B (X ω) j)) :=
    softmax_measurable.comp (measurable_pi_lambda _ fun j =>
      measurable_const.add ((measurable_pi_apply j).comp (hB.comp hx)))
  exact (F.law ν hx hy i).trans (hc a i)

end Simulation

end RandomizedOutput

section FreeHead

variable {ι E : Type*} [Fintype ι] [Nontrivial ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

/-- All ordered log-odds increments are bounded above. Reversing i,j also
bounds them below. -/
def Admissible (K : Set E) (D : ℝ) (C : ι → E →ₗ[ℝ] ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ i j, C i x - C i y - (C j x - C j y) ≤ D

def Experiment.Free (P : Experiment Ω E ι) (μ : Measure Ω) (t : E)
    (K : Set E) (D : ℝ) : Prop :=
  ∀ C : ι → E →ₗ[ℝ] ℝ, Admissible K D C →
    P.Correct μ t (fun x i => C i x)

variable {K : Set E} {D : ℝ} {P : Experiment Ω E ι} {t : E}

/-- Shrink the trial slopes instead of normalizing a possibly constant coordinate. -/
theorem Experiment.coordinate (h : P.Free μ t K D) (hK : IsCompact K)
    (hD : 0 < D) (φ : E →ₗ[ℝ] ℝ) :
    ∀ᵐ ω ∂μ, φ (P.X ω) = φ t ∧ P.Responsive ω := by
  classical
  obtain ⟨j, k, hjk⟩ := exists_pair_ne ι
  let d := fun i : ι => if i = k then (1 : ℝ) else 0
  have hd : ∃ i l, d i < d l := ⟨j, k, by simp [d, hjk]⟩
  have hφ := φ.continuous_of_finiteDimensional
  obtain ⟨M, hm⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  let B := |M| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let u := D / (4 * B)
  have hu : 0 < u := div_pos hD (by positivity)
  have hscale : u * (4 * B) = D := div_mul_cancel₀ _ (by positivity)
  let m := fun (_ : E) (_ : ι) => (0 : ℝ)
  let c := fun (_ : E) => (0 : ℝ)
  have test : ∀ s : ℝ, |s| ≤ u → P.Correct μ t (family m φ d s c) := by
    intro s hs
    let C := fun i => (s * d i) • φ
    have fit : Admissible K D C := by
      have one : ∀ i x, x ∈ K → |C i x| ≤ u * B := by
        intro i x hx
        have hb : |φ x| ≤ B := by
          have hmx := hm x hx
          rw [Real.norm_eq_abs] at hmx
          dsimp [B]
          linarith [le_abs_self M]
        change |s * d i * φ x| ≤ u * B
        by_cases hi : i = k
        · simp only [d, if_pos hi, mul_one, abs_mul]
          exact mul_le_mul hs hb (abs_nonneg _) hu.le
        · simp [d, hi, (mul_pos hu hB).le]
      intro x hx y hy i l
      linarith [(abs_le.mp (one i x hx)).2, (abs_le.mp (one i y hy)).1,
        (abs_le.mp (one l x hx)).1, (abs_le.mp (one l y hy)).2]
    have eq : family m φ d s c = fun x i => C i x := by
      funext x i
      change 0 + s * φ x * d i + 0 = s * d i * φ x
      ring
    rw [eq]
    exact h C fit
  exact Experiment.collinear (m := m) measurable_const hφ.measurable hd
    (test 0 (by simpa using hu.le)) (test u (by simp [abs_of_pos hu]))
    (test (-u) (by simp [abs_of_pos hu])) hu.ne' (by linarith) (by linarith)

/-- Every coordinate test concerns the same pre-reply point. -/
theorem Experiment.free_rigid (h : P.Free μ t K D) (hK : IsCompact K) (hD : 0 < D) :
    ∀ᵐ ω ∂μ, P.X ω = t ∧ P.Responsive ω := by
  let e := FiniteDimensional.finBasis ℝ E
  have he : ∀ᵐ ω ∂μ, ∀ i, e.repr (P.X ω) i = e.repr t i := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [Experiment.coordinate h hK hD (e.coord i)] with ω hi
    exact hi.1
  filter_upwards [he, Experiment.coordinate h hK hD 0] with ω hω h₀
  exact ⟨e.ext_elem hω, h₀.2⟩

end FreeHead

section AdaptiveReads

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [Fintype ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Fix the weights and vary the values freely. The continuation and reading
policy may depend on this whole weight vector. -/
def mean (w : I → ℝ) (v : I → E) : E :=
  ∑ i, (w i / ∑ j, w j) • v i

/-- A transcript ends at the first evaluation. The most recent read is first.
Repeated addresses are legal and count only once. -/
inductive Trace (next : List (I × ℝ × E) → I ⊕ E) (w : I → ℝ) (v : I → E) :
    List (I × ℝ × E) → Finset I → E → Prop
  | query {h x} (stop : next h = Sum.inr x) : Trace next w v h ∅ x
  | read {h i S x} (go : next h = Sum.inl i)
      (more : Trace next w v ((i, w i, v i) :: h) S x) :
      Trace next w v h (insert i S) x

/-- Two runs on the same tape still choose the same point if the tables agree
on the first run's reads. -/
theorem Trace.agree {next : List (I × ℝ × E) → I ⊕ E} {w : I → ℝ} {v v' : I → E}
    {h : List (I × ℝ × E)} {S S' : Finset I} {x x' : E}
    (run : Trace next w v h S x) (other : Trace next w v' h S' x')
    (same : ∀ i ∈ S, v i = v' i) : x = x' := by
  induction run generalizing S' with
  | query stop =>
    cases other with
    | query stop' => exact Sum.inr.inj (stop.symm.trans stop')
    | read go _ => exact absurd (go.symm.trans stop) (by simp)
  | @read h i S x go _more ih =>
    cases other with
    | query stop => exact absurd (go.symm.trans stop) (by simp)
    | read go' more' =>
      have hi := Sum.inl.inj (go.symm.trans go')
      cases hi
      have hi' := same i (Finset.mem_insert_self _ _)
      rw [← hi'] at more'
      exact ih more' fun j hj => same j (Finset.mem_insert_of_mem hj)

theorem mean_change {w : I → ℝ} (hw : ∀ j, 0 < w j) (v : I → E) (i : I) (z : E)
    (hz : v i ≠ z) : mean w v ≠ mean w (Function.update v i z) := by
  have hw' : 0 < ∑ j, w j :=
    Finset.sum_pos (fun j _ => hw j) ⟨i, Finset.mem_univ _⟩
  let a := fun j => w j / ∑ l, w l
  let u := Function.update v i z
  have hout : ∑ j ∈ Finset.univ.erase i, a j • v j =
      ∑ j ∈ Finset.univ.erase i, a j • u j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [show u j = v j from Function.update_noteq (Finset.mem_erase.mp hj).1 _ _]
  change (∑ j, a j • v j) ≠ ∑ j, a j • u j
  rw [← Finset.sum_erase_add _ (fun j => a j • v j) (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => a j • u j) (Finset.mem_univ i), hout]
  intro he
  have h : v i = u i := (smul_right_inj (div_pos (hw i) hw').ne').mp (add_left_cancel he)
  exact hz (h.trans (Function.update_same _ _ _))

variable {K : Set E} {w : I → ℝ}

/-- Every value assignment has its own arbitrary post-reply simulation. On
tapes with no query (including a divergent prefix) the reply is ignored.
The pre-reply policy is shared by all tables. -/
structure Algorithm (Ω I E ι : Type*) [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    [MeasurableSpace E] [Fintype ι] (μ : Measure Ω) (w : I → ℝ) (K : Set E) where
  run : (I → E) → Experiment Ω E ι
  next : Ω → List (I × ℝ × E) → I ⊕ E
  reads : (I → E) → Ω → Finset I
  execution : ∀ v, (∀ i, v i ∈ K) → ∀ᵐ ω ∂μ,
    Trace (next ω) w v [] (reads v ω) ((run v).X ω) ∨
      ∀ y z, (run v).post ω y = (run v).post ω z

namespace Algorithm

variable (A : Algorithm Ω I E ι μ w K)

def FullScan : Prop := ∀ v, (∀ i, v i ∈ K) → ∀ᵐ ω ∂μ,
  Trace (A.next ω) w v [] (A.reads v ω) ((A.run v).X ω) ∧
    (A.run v).X ω = mean w v ∧ A.reads v ω = Finset.univ

theorem expected (h : A.FullScan) (v : I → E) (hv : ∀ i, v i ∈ K) :
    (∫ ω, ((A.reads v ω).card : ℝ) ∂μ) = Fintype.card I := by
  have e : (fun ω => ((A.reads v ω).card : ℝ)) =ᵐ[μ] fun _ => (Fintype.card I : ℝ) := by
    filter_upwards [h v hv] with ω hω
    simp [hω.2.2]
  rw [integral_congr_ae e]
  simp

theorem full_of_point (hw : ∀ j, 0 < w j) (hK : K.Nontrivial)
    (rigidity : ∀ v, (∀ i, v i ∈ K) → ∀ᵐ ω ∂μ,
      (A.run v).X ω = mean w v ∧ (A.run v).Responsive ω) :
    A.FullScan := by
  have tr : ∀ v, (∀ i, v i ∈ K) → ∀ᵐ ω ∂μ,
      Trace (A.next ω) w v [] (A.reads v ω) ((A.run v).X ω) ∧
      (A.run v).X ω = mean w v := by
    intro v hv
    filter_upwards [A.execution v hv, rigidity v hv] with ω hr hp
    exact ⟨hr.resolve_right hp.2, hp.1⟩
  intro v hv
  have hits : ∀ᵐ ω ∂μ, ∀ i, i ∈ A.reads v ω := by
    apply ae_all_iff.mpr
    intro i
    obtain ⟨z, hz, hne⟩ := hK.exists_ne (v i)
    let u := Function.update v i z
    have hu : ∀ j, u j ∈ K := by
      intro j
      by_cases hj : j = i
      · simpa [u, hj] using hz
      · simpa [u, hj] using hv j
    filter_upwards [tr v hv, tr u hu] with ω h₁ h₂
    by_contra miss
    have same : ∀ j ∈ A.reads v ω, v j = u j := by
      intro j hj
      have hji : j ≠ i := fun e => miss (e ▸ hj)
      exact (Function.update_noteq hji _ _).symm
    have he := h₁.1.agree h₂.1 same
    exact mean_change hw v i z hne.symm (h₁.2.symm.trans (he.trans h₂.2))
  filter_upwards [tr v hv, hits] with ω h₁ h₂
  exact ⟨h₁.1, h₁.2, Finset.eq_univ_iff_forall.mpr h₂⟩

end Algorithm

end AdaptiveReads

section Conclusions

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [Fintype ι]
variable {w : I → ℝ}

/-- Theorem 1, the positive-diameter one-evaluation lower bound. -/
theorem free_full [Nontrivial ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E} {D : ℝ}
    (A : Algorithm Ω I E ι μ w K) (hw : ∀ j, 0 < w j) (hK : K.Nontrivial)
    (hk : IsCompact K) (hD : 0 < D)
    (hc : ∀ v, (∀ i, v i ∈ K) → (A.run v).Free μ (mean w v) K D) :
    A.FullScan := by
  apply A.full_of_point hw hK
  exact fun v hv => Experiment.free_rigid (hc v hv) hk hD

/-- Correctness for the specified vector of scalar slopes and every intercept. -/
def Candidate {K : Set ℝ} (A : Algorithm Ω I ℝ ι μ w K) (B : ι → ℝ) : Prop :=
  ∀ v, (∀ i, v i ∈ K) → (A.run v).Correct μ (mean w v) (fun x i => x * B i)

def line (m d : ι → ℝ) (s a : ℝ) : ι → ℝ := fun i => m i + s * d i + a

/-- Interval with three known candidates on a line in the quotient by constants.
Each representative may have its own additive shift. -/
theorem collinear_full {K : Set ℝ} (A : Algorithm Ω I ℝ ι μ w K)
    (hw : ∀ j, 0 < w j) (hK : K.Nontrivial)
    {m d : ι → ℝ} (hd : ∃ j k, d j < d k) {a₀ a₁ a₂ : ℝ}
    (hb : Candidate A (line m d b a₀))
    (hs : Candidate A (line m d s a₁))
    (hr : Candidate A (line m d r a₂))
    (hsb : s ≠ b) (hrb : r ≠ b) (hrs : r ≠ s) :
    A.FullScan := by
  apply A.full_of_point hw hK
  intro v hv
  let M := fun x : ℝ => fun i => x * m i
  have hm : Measurable M := measurable_pi_lambda _ fun _ => measurable_id.mul measurable_const
  have cvt : ∀ u a, Candidate A (line m d u a) →
      (A.run v).Correct μ (mean w v) (family M id d u (fun x => x * a)) := by
    intro u a hu
    have eq : family M id d u (fun x => x * a) = fun x i => x * line m d u a i := by
      funext x i
      dsimp [family, M, line]
      ring
    rw [eq]
    exact hu v hv
  exact Experiment.collinear hm measurable_id hd
    (cvt _ _ hb) (cvt _ _ hs) (cvt _ _ hr) hsb hrb hrs

end Conclusions

/-! A boundary test. On a fixed table of mean 1/2, ask at 1/2, 1 or 0
uniformly. The center response cancels the bias of the other two. -/
namespace Pair

def sigmoid (x : ℝ) : ℝ := exp x / (exp x + 1)

lemma binary_head (x : ℝ) :
    softmax (fun i : Bool => if i then x else 0) true = sigmoid x := by
  simp [softmax, Fintype.sum_bool, sigmoid, add_comm]

lemma complement (x : ℝ) : sigmoid (-x) = 1 - sigmoid x := by
  unfold sigmoid
  rw [exp_neg]
  field_simp
  ring

lemma sigmoid_unit (x : ℝ) : sigmoid x ∈ Icc (0 : ℝ) 1 := by
  have h : ∀ y, 0 ≤ sigmoid y := fun y => by unfold sigmoid; positivity
  exact ⟨h x, by linarith [complement x, h (-x)]⟩

lemma sigmoid_tails : Tails sigmoid := by
  have le : ∀ x, sigmoid x ≤ exp x := fun x => by
    apply div_le_self (exp_pos x).le
    linarith [exp_pos x]
  refine ⟨1, 1, one_pos, fun x => ?_⟩
  rcases lt_or_ge 0 x with hx | hx
  · rw [step, if_pos hx, abs_of_pos hx, abs_of_nonpos (sub_nonpos.mpr (sigmoid_unit x).2),
      neg_sub, ← complement, one_mul, neg_one_mul]
    exact le _
  · rw [step, if_neg (not_lt.mpr hx), sub_zero, abs_of_nonneg (sigmoid_unit x).1,
      abs_of_nonpos hx, one_mul, neg_one_mul, neg_neg]
    exact le _

def center (x : ℝ) := 3 * sigmoid x - sigmoid (x + log 2) - sigmoid (x - log 2)

lemma center_nonneg (x : ℝ) : 0 ≤ center x := by
  have h := exp_pos x
  have lo : sigmoid (x - log 2) ≤ sigmoid x := by
    unfold sigmoid
    rw [exp_sub, exp_log (by norm_num : (0 : ℝ) < 2),
      div_le_div_iff (by positivity) (by positivity)]
    linarith
  have hi : sigmoid (x + log 2) ≤ 2 * sigmoid x := by
    unfold sigmoid
    rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 2), ← mul_div_assoc,
      div_le_div_iff (by positivity) (by positivity)]
    nlinarith [sq_nonneg (exp x)]
  unfold center
  linarith

lemma center_unit (x : ℝ) : center x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨center_nonneg x, ?_⟩
  have h := center_nonneg (-x)
  unfold center at *
  rw [show -x + log 2 = -(x - log 2) by ring,
      show -x - log 2 = -(x + log 2) by ring, complement, complement, complement] at h
  linarith

def exampleRule : Rule (Fin 3) where
  δ i := if i = 0 then 0 else if i = 1 then 1/2 else -1/2
  G i u := if i = 0 then center u else sigmoid u
  shift_meas := measurable_of_countable _
  response_meas := by
    have hs : Measurable sigmoid :=
      measurable_id.exp.div (measurable_id.exp.add measurable_const)
    have hc : Measurable center :=
      ((measurable_const.mul hs).sub (hs.comp (measurable_id.add measurable_const))).sub
        (hs.comp (measurable_id.sub measurable_const))
    exact Measurable.ite (measurable_fst (measurableSet_singleton (0 : Fin 3)))
      (hc.comp measurable_snd) (hs.comp measurable_snd)
  unit i u := by
    dsimp only
    split
    · exact center_unit _
    · exact sigmoid_unit _

def uniform : Measure (Fin 3) := (3 : ENNReal)⁻¹ • Measure.count

instance uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  have h := Measure.count_apply_finset (Finset.univ : Finset (Fin 3))
  norm_num at h
  rw [uniform, Measure.smul_apply, h, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simpa only [Nat.cast_ofNat] using ENNReal.natCast_ne_top 3)

lemma average (f : Fin 3 → ℝ) :
    (∫ i, f i ∂uniform) = (f 0 + f 1 + f 2) / 3 := by
  have hi : Integrable f uniform := by
    apply (integrable_const (∑ i, ‖f i‖)).mono' (measurable_of_countable f).aestronglyMeasurable
    exact ae_of_all _ fun i =>
      Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ i)
  rw [integral_fintype f hi, Fin.sum_univ_three]
  simp [uniform, Measure.smul_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

lemma mean_square : (∫ i, exampleRule.δ i ^ 2 ∂uniform) = 1 / 6 := by
  rw [average]
  norm_num [exampleRule, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

/-- The third slope is essential, even for the binary logistic target. -/
theorem two_not_rigid :
    Tails sigmoid ∧ 0 < 2 * log 2 ∧
    exampleRule.Exact uniform sigmoid (2 * log 2) ∧
    exampleRule.Exact uniform sigmoid (-(2 * log 2)) ∧
    ¬ (∀ᵐ i ∂uniform, exampleRule.δ i = 0) := by
  have h₂ : (2 : Fin 3) ≠ 0 := by decide
  have h₁ : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨sigmoid_tails, mul_pos (by norm_num) (log_pos (by norm_num)), ?_, ?_, ?_⟩
  · intro x
    rw [average]
    norm_num [exampleRule, h₂, h₁, center, show 2 * log 2 * (1 / 2) = log 2 by ring,
      show 2 * log 2 * (-1 / 2) = -log 2 by ring, sub_eq_add_neg]
    ring
  · intro x
    rw [average]
    norm_num [exampleRule, h₂, h₁, center, show -(2 * log 2) * (1 / 2) = -log 2 by ring,
      show -(2 * log 2) * (-1 / 2) = log 2 by ring, sub_eq_add_neg]
  · intro h
    have he : (∫ i, exampleRule.δ i ^ 2 ∂uniform) = 0 := by
      have heq : (fun i => exampleRule.δ i ^ 2) =ᵐ[uniform] fun _ => (0 : ℝ) := by
        filter_upwards [h] with i hi
        simp [hi]
      rw [integral_congr_ae heq]
      simp
    rw [mean_square] at he
    norm_num at he

end Pair

#print axioms Tails.limits
#print axioms Simulation.law
#print axioms Simulation.correct
#print axioms Experiment.pair_unbiased
#print axioms Rule.joint_area
#print axioms Rule.joint_first
#print axioms Rule.uses_reply
#print axioms Rule.unbiased
#print axioms Rule.first_identity
#print axioms Rule.rigid
#print axioms softmax_tails
#print axioms Experiment.project_exact
#print axioms Experiment.collinear
#print axioms Experiment.free_rigid
#print axioms Trace.agree
#print axioms Algorithm.expected
#print axioms free_full
#print axioms collinear_full

#print axioms Rule.averages
#print axioms Rule.area_identity
#print axioms Pair.binary_head
#print axioms Pair.uniform_prob
#print axioms Pair.mean_square
#print axioms Pair.two_not_rigid

end OnePoint
