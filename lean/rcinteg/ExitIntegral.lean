import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# One uniform draw for the exit thresholds

All integrals are with respect to Lebesgue measure restricted to the open
unit interval. The same scalar argument is used in every coordinate.
-/

open Set Real MeasureTheory
open scoped BigOperators

noncomputable section
namespace ExitIntegral

/-- The log odds of an exit factor. Only its values in (0,1) are used. -/
def logRatio (u : ℝ) : ℝ := log ((1 + u) / (1 - u))

theorem logRatio_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < logRatio u := by
  apply log_pos
  rw [lt_div_iff (sub_pos.mpr hu.2)]
  linarith [hu.1]

private def primitive (x : ℝ) : ℝ :=
  (1 + x) * log (1 + x) + (1 - x) * log (1 - x)

private theorem continuous_primitive : Continuous primitive :=
  (continuous_mul_log.comp (continuous_const.add continuous_id')).add
    (continuous_mul_log.comp (continuous_const.sub continuous_id'))

private theorem primitive_deriv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt primitive (logRatio x) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := sub_pos.mpr hx.2
  have ha := (hasDerivAt_mul_log hp.ne').comp x ((hasDerivAt_id' x).const_add 1)
  have hb := (hasDerivAt_mul_log hm.ne').comp x ((hasDerivAt_id' x).const_sub 1)
  unfold logRatio
  rw [log_div hp.ne' hm.ne']
  convert ha.add hb using 1
  ring

/-- Nonnegativity of the derivative and continuity up to both endpoints
give integrability even at the logarithmic singularity. -/
theorem logRatio_intervalIntegrable : IntervalIntegrable logRatio volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg continuous_primitive.continuousOn
  · simpa using primitive_deriv
  · simpa using (fun x hx => (logRatio_pos (u := x) hx).le)

theorem logRatio_integrable : IntegrableOn logRatio (Ioo (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp logRatio_intervalIntegrable

theorem integral_logRatio : (∫ u in Ioo (0 : ℝ) 1, logRatio u) = 2 * log 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      continuous_primitive.continuousOn primitive_deriv logRatio_intervalIntegrable]
  norm_num [primitive]

/- The function below is tanh (-t / 2). Using t = log u avoids
a change of variables in the integral. -/
private def scale (t : ℝ) : ℝ := (1 - exp t) / (1 + exp t)

private theorem scale_deriv (t : ℝ) :
    HasDerivAt scale (-2 * exp t / (1 + exp t)^2) t := by
  have h := ((hasDerivAt_exp t).const_sub 1).div ((hasDerivAt_exp t).const_add 1)
    (show 1 + exp t ≠ 0 from (by positivity : 0 < 1 + exp t).ne')
  convert h using 1
  ring

private theorem concave_scale : ConcaveOn ℝ (Iic 0) scale := by
  have hd : Differentiable ℝ scale := fun t => (scale_deriv t).differentiableAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Iic 0) hd.continuous.continuousOn
    hd.differentiableOn ?_
  rw [interior_Iic]
  intro x _ y hy hxy
  have h1 : exp y ≤ 1 := exp_le_one_iff.mpr (le_of_lt hy)
  have h2 : exp x ≤ exp y := exp_le_exp.mpr hxy
  have h3 : exp x * exp y ≤ 1 :=
    mul_le_one (h2.trans h1) (exp_pos y).le h1
  rw [(scale_deriv y).deriv, (scale_deriv x).deriv, div_le_div_iff (by positivity)
    (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)]

/-- The concavity estimate in the original unit interval. -/
theorem scale_rpow {u p : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioc (0 : ℝ) 1) :
    p * ((1 - u) / (1 + u)) ≤ (1 - u ^ p) / (1 + u ^ p) := by
  have h := concave_scale.2 (show log u ∈ Iic 0 from (log_neg hu.1 hu.2).le)
    (show (0 : ℝ) ∈ Iic 0 from mem_Iic.mpr le_rfl) hp.1.le (sub_nonneg.mpr hp.2)
    (show p + (1 - p) = 1 by ring)
  simpa [scale, smul_eq_mul, exp_log hu.1, rpow_def_of_pos hu.1 p, mul_comm p (log u)] using h

theorem pow_mem {u p : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hp : 0 < p) :
    u ^ p ∈ Ioo (0 : ℝ) 1 :=
  ⟨rpow_pos_of_pos hu.1 p, rpow_lt_one hu.1.le hu.2 hp⟩

theorem logRatio_rpow_le {u p : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioc (0 : ℝ) 1) :
    logRatio (u ^ p) ≤ logRatio u + log (1 / p) := by
  have hv := pow_mem hu hp.1
  have ha : 0 < 1 + u := by linarith [hu.1]
  have hb : 0 < 1 + u ^ p := by linarith [hv.1]
  have h := scale_rpow hu hp
  rw [← mul_div_assoc, div_le_div_iff ha hb] at h
  have hd := sub_pos.mpr hu.2
  have he := sub_pos.mpr hv.2
  unfold logRatio
  rw [← log_mul (div_pos ha hd).ne' (one_div_pos.mpr hp.1).ne']
  apply log_le_log (div_pos hb he)
  rw [div_mul_div_comm, div_le_div_iff he (mul_pos hd hp.1)]
  linarith only [h]

/-- Integer height for exponent p and log-likelihood increment l. -/
def height (l p u : ℝ) : ℕ := ⌈logRatio (u ^ p) / l⌉₊

theorem height_pos {l p u : ℝ} (hl : 0 < l) (hp : 0 < p) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < height l p u :=
  Nat.ceil_pos.mpr (div_pos (logRatio_pos (pow_mem hu hp)) hl)

private theorem logRatio_rpow_measurable (p : ℝ) :
    Measurable (fun u : ℝ => logRatio (u ^ p)) := by
  have hv : Measurable (fun u : ℝ => u ^ p) := measurable_id.pow_const p
  exact ((measurable_const.add hv).div (measurable_const.sub hv)).log

theorem height_measurable (l p : ℝ) : Measurable (fun u => (height l p u : ℝ)) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    ((logRatio_rpow_measurable p).div_const l).nat_ceil

theorem height_le {l p u : ℝ} (hl : 0 < l) (hp : p ∈ Ioc (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    (height l p u : ℝ) ≤ (logRatio u + log (1 / p)) / l + 1 := by
  have h := Nat.ceil_lt_add_one (div_pos (logRatio_pos (pow_mem hu hp.1)) hl).le
  exact h.le.trans (add_le_add_right (div_le_div_of_nonneg_right (logRatio_rpow_le hu hp) hl.le) 1)

theorem unit_mass : volume (Ioo (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioo]

private theorem unit_const (c : ℝ) : IntegrableOn (fun _ => c) (Ioo (0 : ℝ) 1) :=
  integrableOn_const.mpr (.inr (by rw [unit_mass]; exact ENNReal.one_lt_top))

private theorem integral_unit_const (c : ℝ) : (∫ _ in Ioo (0 : ℝ) 1, c) = c := by
  simp [setIntegral_const, unit_mass]

private theorem dominated_integral {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : IntegrableOn g (Ioo (0 : ℝ) 1))
    (h0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f u) (h : ∀ u ∈ Ioo (0 : ℝ) 1, f u ≤ g u) :
    IntegrableOn f (Ioo (0 : ℝ) 1) ∧
      (∫ u in Ioo (0 : ℝ) 1, f u) ≤ ∫ u in Ioo (0 : ℝ) 1, g u := by
  have hi : IntegrableOn f (Ioo (0 : ℝ) 1) := by
    apply Integrable.mono' hg hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (h0 u hu)]
    exact h u hu
  exact ⟨hi, setIntegral_mono_on hi hg measurableSet_Ioo h⟩

theorem integral_logRatio_rpow {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (fun u => logRatio (u ^ p)) (Ioo (0 : ℝ) 1) ∧
    (∫ u in Ioo (0 : ℝ) 1, logRatio (u ^ p)) ≤ 2 * log 2 + log (1 / p) := by
  have hc := unit_const (log (1 / p))
  have hg : IntegrableOn (fun u => logRatio u + log (1 / p)) (Ioo (0 : ℝ) 1) :=
    logRatio_integrable.add hc
  obtain ⟨hi, h⟩ := dominated_integral (logRatio_rpow_measurable p) hg
    (fun _ hu => (logRatio_pos (pow_mem hu hp.1)).le) (fun _ hu => logRatio_rpow_le hu hp)
  rw [integral_add logRatio_integrable hc, integral_logRatio, integral_unit_const] at h
  exact ⟨hi, h⟩

/-- Both finiteness and the upper estimate are part of the statement.
This rules out a default integral value for a nonintegrable height. -/
theorem integral_height {l p : ℝ} (hl : 0 < l) (hp : p ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (fun u => (height l p u : ℝ)) (Ioo (0 : ℝ) 1) ∧
    (∫ u in Ioo (0 : ℝ) 1, (height l p u : ℝ)) ≤
      (2 * log 2 + log (1 / p)) / l + 1 := by
  obtain ⟨hi, hb⟩ := integral_logRatio_rpow hp
  have hg : IntegrableOn (fun u => logRatio (u ^ p) / l + 1) (Ioo (0 : ℝ) 1) :=
    (hi.div_const l).add (unit_const 1)
  obtain ⟨hint, h⟩ := dominated_integral (height_measurable l p) hg
    (fun _ _ => Nat.cast_nonneg _) (fun _ hu =>
      (Nat.ceil_lt_add_one (div_pos (logRatio_pos (pow_mem hu hp.1)) hl).le).le)
  rw [integral_add (hi.div_const l) (unit_const 1), integral_div, integral_unit_const] at h
  exact ⟨hint, h.trans (add_le_add_right (div_le_div_of_nonneg_right hb hl.le) 1)⟩

/-- Cost in requests, in units of inverse drift. -/
def charge (l p a u : ℝ) : ℝ := (height l p u : ℝ) / a

theorem integral_charge {l p a : ℝ} (hl : 0 < l) (hp : p ∈ Ioc (0 : ℝ) 1) (ha : 0 < a) :
    IntegrableOn (charge l p a) (Ioo (0 : ℝ) 1) ∧
    (∫ u in Ioo (0 : ℝ) 1, charge l p a u) ≤
      (1 / (a * l)) * (log (1 / p) + 2 * log 2) + 1 / a := by
  obtain ⟨hi, hb⟩ := integral_height hl hp
  refine ⟨hi.div_const a, ?_⟩
  unfold charge
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hb ha.le).trans_eq ?_
  ring

/-! ## Rounding and boundary probabilities -/

/-- One factor in the boundary probability q. -/
def factor (l : ℝ) (k : ℕ) : ℝ := (1 - exp (-l * k)) / (1 + exp (-l * k))

/-- A precise inverse relation, including the case of an exact integer. -/
theorem height_le_iff {l p u : ℝ} (hl : 0 < l) (hp : 0 < p)
    (hu : u ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    height l p u ≤ k ↔ u ^ p ≤ factor l k := by
  have hv := pow_mem hu hp
  have hd := sub_pos.mpr hv.2
  have ha : 0 < 1 + u ^ p := by linarith [hv.1]
  unfold height logRatio factor
  rw [Nat.ceil_le, div_le_iff hl, Real.log_le_iff_le_exp (div_pos ha hd),
    div_le_iff hd, le_div_iff (by positivity), neg_mul, exp_neg,
    mul_comm (k : ℝ) l]
  have E := exp_pos (l * k)
  field_simp
  rw [div_le_div_right E]
  constructor <;> intro h <;> linarith only [h]

theorem height_mono {l p : ℝ} (hl : 0 < l) (hp : 0 < p) :
    MonotoneOn (height l p) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  rw [height_le_iff hl hp hu]
  exact (rpow_le_rpow hu.1.le huv hp.le).trans ((height_le_iff hl hp hv _).mp le_rfl)

theorem factor_lt_one (l : ℝ) (k : ℕ) : factor l k < 1 := by
  unfold factor
  rw [div_lt_iff (by positivity)]
  linarith [exp_pos (-l * k)]

theorem height_eventually_gt {l p u : ℝ} (hl : 0 < l) (hp : p ∈ Ioc (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) {k : ℕ} (hk : factor l k < u) :
    k < height l p u := by
  rw [← not_le, height_le_iff hl hp.1 hu]
  have h := rpow_le_rpow_of_exponent_ge hu.1 hu.2.le hp.2
  rw [rpow_one] at h
  exact not_le.mpr (hk.trans_le h)

variable {ι : Type*} [Fintype ι]

/-- The product covers each common draw u. No independence of heights is used. -/
theorem boundary_covers {l p : ι → ℝ} (hl : ∀ i, 0 < l i) (hp : ∀ i, 0 < p i)
    (hs : ∑ i, p i = 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    u ≤ ∏ i, factor (l i) (height (l i) (p i) u) := by
  calc
    u = u ^ (∑ i, p i) := by rw [hs, rpow_one]
    _ = ∏ i, u ^ p i := Real.rpow_sum_of_pos hu.1 p _
    _ ≤ _ := Finset.prod_le_prod (fun i _ => (pow_mem hu (hp i)).1.le)
      (fun i _ => (height_le_iff (hl i) (hp i) hu _).mp le_rfl)

/-! ## Heterogeneous channels -/

/-- Drift a, log-likelihood increment logRatio a, weight 1 / (a * logRatio a). -/
def weight (a : ℝ) : ℝ := 1 / (a * logRatio a)

theorem weight_pos {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : 0 < weight a :=
  one_div_pos.mpr (mul_pos ha.1 (logRatio_pos ha))

theorem logRatio_penalty {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    (1 - a) * logRatio a ≤ 2 / exp 1 := by
  have hd := sub_pos.mpr ha.2
  have hn : 0 < 1 + a := by linarith [ha.1]
  let y := 2 / (1 - a)
  have hy : 0 < y := div_pos (by norm_num) hd
  have hlog : logRatio a ≤ log y :=
    log_le_log (div_pos hn hd)
      (div_le_div_of_nonneg_right (by linarith [ha.2] : 1 + a ≤ 2) hd.le)
  have ht := Real.add_one_le_exp (log y - 1)
  rw [Real.exp_sub, exp_log hy, sub_add_cancel] at ht
  calc
    (1 - a) * logRatio a ≤ (1 - a) * (y / exp 1) :=
      mul_le_mul_of_nonneg_left (hlog.trans ht) hd.le
    _ = 2 / exp 1 := by rw [← mul_div_assoc, mul_div_cancel₀ _ hd.ne']

theorem rounding_penalty {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    1 / a ≤ weight a * (2 / exp 1) + 1 := by
  have hl := logRatio_pos ha
  apply (mul_le_mul_left (mul_pos ha.1 hl)).mp
  unfold weight
  rw [mul_add, ← mul_assoc, mul_one_div_cancel (mul_pos ha.1 hl).ne', one_mul, mul_one,
    mul_comm a, mul_assoc, mul_one_div_cancel ha.1.ne', mul_one]
  linarith only [logRatio_penalty ha]

def total (a : ι → ℝ) : ℝ := ∑ i, weight (a i)

def share (a : ι → ℝ) (i : ι) : ℝ := weight (a i) / total a

def entropy (p : ι → ℝ) : ℝ := ∑ i, p i * log (1 / p i)

def cost (a p : ι → ℝ) (u : ℝ) : ℝ := ∑ i, charge (logRatio (a i)) (p i) (a i) u

theorem total_pos [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) :
    0 < total a :=
  Finset.sum_pos (fun i _ => weight_pos (ha i)) Finset.univ_nonempty

theorem share_mem {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (i : ι) :
    share a i ∈ Ioc (0 : ℝ) 1 := by
  haveI : Nonempty ι := ⟨i⟩
  have ht := total_pos ha
  refine ⟨div_pos (weight_pos (ha i)) ht, (div_le_one ht).mpr ?_⟩
  exact Finset.single_le_sum (f := fun j => weight (a j))
    (fun j _ => (weight_pos (ha j)).le) (Finset.mem_univ i)

theorem sum_share [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) :
    ∑ i, share a i = 1 := by
  unfold share
  rw [← Finset.sum_div]
  exact div_self (total_pos ha).ne'

theorem weighted_log_sum {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) :
    ∑ i, weight (a i) * log (1 / share a i) = total a * entropy (share a) := by
  rw [entropy, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  haveI : Nonempty ι := ⟨i⟩
  rw [← mul_assoc, share, mul_div_cancel₀ _ (total_pos ha).ne']

theorem sum_rounding_penalty {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) :
    ∑ i, 1 / a i ≤ total a * (2 / exp 1) + Fintype.card ι := by
  calc
    _ ≤ ∑ i, (weight (a i) * (2 / exp 1) + 1) :=
      Finset.sum_le_sum (fun i _ => rounding_penalty (ha i))
    _ = _ := by simp [Finset.sum_add_distrib, ← Finset.sum_mul, total]

/-- The same integrated bound works for arbitrary exponents in (0,1].
The normalization condition is only needed to cover the draw. -/
theorem integral_cost {a p : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ i, p i ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (cost a p) (Ioo (0 : ℝ) 1) ∧
    (∫ u in Ioo (0 : ℝ) 1, cost a p u) ≤
      (∑ i, weight (a i) * log (1 / p i)) + total a * (2 * log 2) + ∑ i, 1 / a i := by
  have hc := fun i => integral_charge (logRatio_pos (ha i)) (hp i) (ha i).1
  let f := fun i => charge (logRatio (a i)) (p i) (a i)
  have hi : ∀ i ∈ Finset.univ, IntegrableOn (f i) (Ioo (0 : ℝ) 1) :=
    fun i _ => (hc i).1
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  change (∫ u in Ioo (0 : ℝ) 1, ∑ i, f i u) ≤ _
  rw [integral_finset_sum _ hi]
  calc
    _ ≤ ∑ i, (weight (a i) * (log (1 / p i) + 2 * log 2) + 1 / a i) :=
      Finset.sum_le_sum (fun i _ => (hc i).2)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, total, Finset.sum_mul]

/-- Section 3, with the exact additive ceiling allowance. -/
theorem entropy_bound {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (cost a (share a)) (Ioo (0 : ℝ) 1) ∧
    (∫ u in Ioo (0 : ℝ) 1, cost a (share a) u) ≤
      total a * (entropy (share a) + 2 * log 2) + ∑ i, 1 / a i := by
  rw [mul_add, ← weighted_log_sum ha]
  exact integral_cost ha (share_mem ha)

/-- Section 3, with no inverse drifts outside the total weight. -/
theorem heterogeneous_bound {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) :
    (∫ u in Ioo (0 : ℝ) 1, cost a (share a) u) ≤
      total a * (entropy (share a) + 2 * log 2 + 2 / exp 1) + Fintype.card ι := by
  rw [mul_add (total a) _ (2 / exp 1), add_assoc]
  exact (entropy_bound ha).2.trans (add_le_add_left (sum_rounding_penalty ha) _)

/-- The choice w / W minimizes the logarithmic part of this bound.
This compares certificates only, not actual rounded costs. -/
theorem share_minimizes_bound [Nonempty ι] {a p : ι → ℝ}
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) :
    total a * entropy (share a) ≤ ∑ i, weight (a i) * log (1 / p i) := by
  have step (i : ι) :
      weight (a i) * log (1 / share a i) - weight (a i) * log (1 / p i) ≤
        total a * p i - weight (a i) := by
    have hw := weight_pos (ha i)
    have hq := (share_mem ha i).1
    have ht' := log_le_sub_one_of_pos (div_pos (hp i) hq)
    rw [← mul_sub, one_div, one_div, log_inv, log_inv, neg_sub_neg,
      ← log_div (hp i).ne' hq.ne']
    refine (mul_le_mul_of_nonneg_left ht' hw.le).trans_eq ?_
    rw [share, mul_sub, mul_one, div_div_eq_mul_div, mul_div_cancel₀ _ hw.ne', mul_comm]
  rw [← weighted_log_sum ha, ← sub_nonpos, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_one]
  exact sub_nonpos.mpr le_rfl

/-! ## Finite boundaries and the terminal override -/

/-- A quantile on a chain. The endpoints are included for convenience
when proving integrability. Uniform probabilities use only the interior. -/
def IsQuantile {α : Type*} [PartialOrder α] (S : Set α) (Q : α → ℝ) (J : ℝ → α) : Prop :=
  ∀ u ∈ Icc (0 : ℝ) 1, J u ∈ S ∧ ∀ b ∈ S, J u ≤ b ↔ u ≤ Q b

section Quantile

variable {α : Type*} [PartialOrder α] {S : Set α} {Q : α → ℝ} {J : ℝ → α}

theorem quantile_exists (hs : S.Finite) (hchain : ∀ b ∈ S, ∀ c ∈ S, b ≤ c ∨ c ≤ b)
    (hq : MonotoneOn Q S) {z : α} (hz : z ∈ S) (h1 : Q z = 1) :
    ∃ J, IsQuantile S Q J := by
  have ex (u : ℝ) : ∃ j ∈ S, u ∈ Icc (0 : ℝ) 1 → ∀ b ∈ S, j ≤ b ↔ u ≤ Q b := by
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · let T := {b ∈ S | u ≤ Q b}
      have ht : T.Finite := hs.subset (fun _ h => h.1)
      have hn : T.Nonempty := ⟨z, hz, h1.symm ▸ hu.2⟩
      obtain ⟨j, hj, hmin⟩ := ht.exists_minimal_wrt id T hn
      refine ⟨j, hj.1, fun _ b hb => ⟨fun h => hj.2.trans (hq hj.1 hb h), ?_⟩⟩
      intro h
      rcases hchain j hj.1 b hb with h' | h'
      · exact h'
      · exact le_of_eq (hmin b ⟨hb, h⟩ h')
    · exact ⟨z, hz, fun h => (hu h).elim⟩
  choose J hJ h using ex
  exact ⟨J, fun u hu => ⟨hJ u, h u hu⟩⟩

theorem IsQuantile.mono (hj : IsQuantile S Q J) : MonotoneOn J (Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  have h := (hj v hv).1
  exact ((hj u hu).2 _ h).mpr (huv.trans (((hj v hv).2 _ h).mp le_rfl))

theorem IsQuantile.event_measurable (hj : IsQuantile S Q J) {b : α} (hb : b ∈ S) :
    MeasurableSet {u ∈ Ioo (0 : ℝ) 1 | J u ≤ b} := by
  have h : {u ∈ Ioo (0 : ℝ) 1 | J u ≤ b} = Ioo 0 1 ∩ Iic (Q b) := by
    ext u
    exact and_congr_right (fun hu => (hj u (Ioo_subset_Icc_self hu)).2 b hb)
  rw [h]
  exact measurableSet_Ioo.inter measurableSet_Iic

theorem IsQuantile.cdf (hj : IsQuantile S Q J) {b : α} (hb : b ∈ S)
    (hq : Q b ∈ Icc (0 : ℝ) 1) :
    (volume {u ∈ Ioo (0 : ℝ) 1 | J u ≤ b}).toReal = Q b := by
  let E := {u ∈ Ioo (0 : ℝ) 1 | J u ≤ b}
  have lo : Ioo 0 (Q b) ⊆ E := by
    intro u hu
    have h : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_le hq.2⟩
    exact ⟨h, ((hj u (Ioo_subset_Icc_self h)).2 b hb).mpr hu.2.le⟩
  have hi : E ⊆ Ioc 0 (Q b) := by
    intro u hu
    exact ⟨hu.1.1, ((hj u (Ioo_subset_Icc_self hu.1)).2 b hb).mp hu.2⟩
  have he : volume E = ENNReal.ofReal (Q b) := by
    apply le_antisymm
    · simpa [Real.volume_Ioc] using measure_mono (μ := volume) hi
    · simpa [Real.volume_Ioo] using measure_mono (μ := volume) lo
  exact congrArg ENNReal.toReal he |>.trans (ENNReal.toReal_ofReal hq.1)

theorem IsQuantile.integrable (hj : IsQuantile S Q J) {g : α → ℝ} (hg : Monotone g) :
    IntegrableOn (fun u => g (J u)) (Ioo (0 : ℝ) 1) := by
  have h : MonotoneOn (fun u => g (J u)) (Icc (0 : ℝ) 1) :=
    fun _ hx _ hy hxy => hg (hj.mono hx hy hxy)
  exact (h.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self

end Quantile

theorem factor_nonneg {l : ℝ} (hl : 0 < l) (k : ℕ) : 0 ≤ factor l k := by
  apply div_nonneg _ (by positivity)
  exact sub_nonneg.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (Nat.cast_nonneg k)))

theorem factor_mono {l : ℝ} (hl : 0 < l) : Monotone (factor l) := by
  intro i j hij
  have h := exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hij) (neg_nonpos.mpr hl.le))
  unfold factor
  rw [div_le_div_iff (by positivity) (by positivity)]
  linarith only [h]

def levels (a : ι → ℝ) (u : ℝ) (i : ι) : ℕ :=
  height (logRatio (a i)) (share a i) u

def visited (a : ι → ℝ) (z : ℝ) : Set (ι → ℕ) := levels a '' Ioc 0 z

/-- Probability at a visited boundary. Force probability one at the last vector. -/
def boundaryCDF (a : ι → ℝ) (z : ℝ) (b : ι → ℕ) : ℝ :=
  if b = levels a z then 1 else ∏ i, factor (logRatio (a i)) (b i)

theorem levels_mono {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) :
    MonotoneOn (levels a) (Ioo (0 : ℝ) 1) :=
  fun _ hu _ hv huv i =>
    height_mono (logRatio_pos (ha i)) (share_mem ha i).1 hu hv huv

theorem levels_cover [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    u ≤ ∏ i, factor (logRatio (a i)) (levels a u i) :=
  boundary_covers (fun i => logRatio_pos (ha i)) (fun i => (share_mem ha i).1) (sum_share ha) hu

/-- One cutoff strictly clears all finitely many coordinate goals. -/
theorem cutoff_exists [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (k : ι → ℕ) : ∃ z ∈ Ioo (0 : ℝ) 1, ∀ i, k i < levels a z i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => factor (logRatio (a i)) (k i)) Finset.univ_nonempty
  obtain ⟨z, h0, h1⟩ := exists_between (factor_lt_one (logRatio (a j)) (k j))
  have hz : z ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (factor_nonneg (logRatio_pos (ha j)) _) h0, h1⟩
  exact ⟨z, hz, fun i => height_eventually_gt (logRatio_pos (ha i)) (share_mem ha i) hz
    (lt_of_le_of_lt (hj i (Finset.mem_univ _)) h0)⟩

private theorem visited_max {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    IsGreatest (visited a z) (levels a z) := by
  refine ⟨⟨z, ⟨hz.1, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact levels_mono ha ⟨hu.1, hu.2.trans_lt hz.2⟩ hz hu.2

theorem visited_finite {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : (visited a z).Finite :=
  (Set.Finite.pi' (fun i => Set.finite_le_nat (levels a z i))).subset
    (fun _ hb => (visited_max ha hz).2 hb)

private theorem visited_chain {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ∀ b ∈ visited a z, ∀ c ∈ visited a z, b ≤ c ∨ c ≤ b := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_lt hz.2⟩
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt hz.2⟩
  exact (le_total u v).imp (levels_mono ha hu' hv') (levels_mono ha hv' hu')

theorem boundaryCDF_mem {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (z : ℝ) (b : ι → ℕ) : boundaryCDF a z b ∈ Icc (0 : ℝ) 1 := by
  unfold boundaryCDF
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · have h0 : ∀ i ∈ Finset.univ, 0 ≤ factor (logRatio (a i)) (b i) :=
      fun i _ => factor_nonneg (logRatio_pos (ha i)) _
    exact ⟨Finset.prod_nonneg h0, Finset.prod_le_one h0 (fun i _ => (factor_lt_one _ _).le)⟩

theorem boundaryCDF_mono {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : MonotoneOn (boundaryCDF a z) (visited a z) := by
  intro b _ c hc hbc
  by_cases h : c = levels a z
  · exact (boundaryCDF_mem ha z b).2.trans_eq (by simp [boundaryCDF, h])
  have h' : b ≠ levels a z :=
    fun he => h (le_antisymm ((visited_max ha hz).2 hc) (he ▸ hbc))
  rw [boundaryCDF, if_neg h', boundaryCDF, if_neg h]
  exact Finset.prod_le_prod (fun i _ => factor_nonneg (logRatio_pos (ha i)) _)
    (fun i _ => factor_mono (logRatio_pos (ha i)) (hbc i))

theorem schedule_exists {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ∃ J, IsQuantile (visited a z) (boundaryCDF a z) J :=
  quantile_exists (visited_finite ha hz) (visited_chain ha hz) (boundaryCDF_mono ha hz)
    (visited_max ha hz).1 (by simp [boundaryCDF])

/-- If the draw is past the cutoff, the last vector suffices. Otherwise
its own reference vector is present and its CDF covers the draw. -/
theorem schedule_dominated [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) {J : ℝ → ι → ℕ}
    (hj : IsQuantile (visited a z) (boundaryCDF a z) J)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : J u ≤ levels a u := by
  have h := hj u (Ioo_subset_Icc_self hu)
  rcases le_total z u with hzu | huz
  · exact ((visited_max ha hz).2 h.1).trans (levels_mono ha hz hu hzu)
  apply (h.2 _ ⟨u, ⟨hu.1, huz⟩, rfl⟩).mpr
  unfold boundaryCDF
  split
  · exact hu.2.le
  · exact levels_cover ha hu

/-- Full height cost. The overrun in equation (8) is smaller. -/
def price (a : ι → ℝ) (b : ι → ℕ) : ℝ := ∑ i, (b i : ℝ) / a i

theorem price_mono {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) : Monotone (price a) :=
  fun _ _ h => Finset.sum_le_sum
    (fun i _ => div_le_div_of_nonneg_right (Nat.cast_le.mpr (h i)) (ha i).1.le)

/-- A finite law with the precise boundary probabilities and the analytic
cost bound. This constructs a quantile of the claimed conditional law,
independently of whether a particular walk algorithm implements it. -/
theorem finite_schedule [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (k : ι → ℕ) :
    ∃ z ∈ Ioo (0 : ℝ) 1, (∀ i, k i < levels a z i) ∧ (visited a z).Finite ∧
      ∃ J : ℝ → ι → ℕ, IsQuantile (visited a z) (boundaryCDF a z) J ∧
        (∀ b ∈ visited a z,
          (volume {u ∈ Ioo (0 : ℝ) 1 | J u ≤ b}).toReal = boundaryCDF a z b) ∧
        (∀ u ∈ Ioo (0 : ℝ) 1, J u ≤ levels a u) ∧
        IntegrableOn (fun u => price a (J u)) (Ioo (0 : ℝ) 1) ∧
        (∫ u in Ioo (0 : ℝ) 1, price a (J u)) ≤
          total a * (entropy (share a) + 2 * log 2) + ∑ i, 1 / a i := by
  obtain ⟨z, hz, hk⟩ := cutoff_exists ha k
  obtain ⟨J, hj⟩ := schedule_exists ha hz
  have hi := hj.integrable (price_mono ha)
  refine ⟨z, hz, hk, visited_finite ha hz, J, hj,
    fun b hb => hj.cdf hb (boundaryCDF_mem ha z b),
    fun _ hu => schedule_dominated ha hz hj hu, hi, ?_⟩
  obtain ⟨hint, hbound⟩ := entropy_bound ha
  exact (setIntegral_mono_on hi hint measurableSet_Ioo
    (fun _ hu => price_mono ha (schedule_dominated ha hz hj hu))).trans hbound

/-- Positive-part surcharge in (8) for a fixed column with goals k. -/
def overrun (a : ι → ℝ) (k b : ι → ℕ) : ℝ :=
  ∑ i, max ((b i : ℝ) - (k i : ℝ)) 0 / a i

/-- This holds at any cutoff, so it also applies when stopping at the
first boundary that covers every goal. -/
theorem integral_overrun [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) {J : ℝ → ι → ℕ}
    (hj : IsQuantile (visited a z) (boundaryCDF a z) J) (k : ι → ℕ) :
    IntegrableOn (fun u => overrun a k (J u)) (Ioo (0 : ℝ) 1) ∧
    (∫ u in Ioo (0 : ℝ) 1, overrun a k (J u)) ≤
      total a * (entropy (share a) + 2 * log 2) + ∑ i, 1 / a i ∧
    (∫ u in Ioo (0 : ℝ) 1, overrun a k (J u)) ≤
      total a * (entropy (share a) + 2 * log 2 + 2 / exp 1) + Fintype.card ι := by
  have hm : Monotone (overrun a k) := by
    intro b c h
    exact Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_right
      (max_le_max (sub_le_sub_right (Nat.cast_le.mpr (h i)) _) le_rfl) (ha i).1.le)
  have hi := hj.integrable hm
  have hprice (b : ι → ℕ) : overrun a k b ≤ price a b :=
    Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_right
      (max_le (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (ha i).1.le)
  have h := setIntegral_mono_on hi (entropy_bound ha).1 measurableSet_Ioo
    (fun u hu => (hprice (J u)).trans (price_mono ha (schedule_dominated ha hz hj hu)))
  exact ⟨hi, h.trans (entropy_bound ha).2, h.trans (heterogeneous_bound ha)⟩

/-! ## Common channel and the support-dependent allowance in (9) -/

/-- Reference exponent for a column with d active coordinates. -/
def supportExponent (d : ℕ) : ℝ := 1 / (max d 1 : ℕ)

theorem supportExponent_mem (d : ℕ) : supportExponent d ∈ Ioc (0 : ℝ) 1 := by
  have h : (1 : ℝ) ≤ (max d 1 : ℕ) := by exact_mod_cast le_max_right d 1
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le h),
    (div_le_one (zero_lt_one.trans_le h)).mpr h⟩

theorem support_covers {l u : ℝ} (hl : 0 < l) (hu : u ∈ Ioo (0 : ℝ) 1) (d : ℕ) :
    u ≤ factor l (height l (supportExponent d) u) ^ d := by
  by_cases hd : d = 0
  · simpa [hd] using hu.2.le
  have hp := (supportExponent_mem d).1
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  calc
    u = (u ^ supportExponent d) ^ d := by
      rw [← Real.rpow_mul_natCast hu.1.le, supportExponent,
        max_eq_left (Nat.one_le_iff_ne_zero.mpr hd), one_div_mul_cancel hd', rpow_one]
    _ ≤ _ := pow_le_pow_left (pow_mem hu hp).1.le
      ((height_le_iff hl hp hu _).mp le_rfl) _

/-- The same scalar height is charged at all n coordinates, including
coordinates that did not enter the boundary probability. -/
def commonCost (n : ℕ) (a : ℝ) (d : ℕ) (u : ℝ) : ℝ :=
  n * charge (logRatio a) (supportExponent d) a u

theorem common_bound (n d : ℕ) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (commonCost n a d) (Ioo (0 : ℝ) 1) ∧
    (∫ u in Ioo (0 : ℝ) 1, commonCost n a d u) ≤
      n * weight a * (log (max d 1 : ℕ) + 2 * log 2 + logRatio a) := by
  obtain ⟨hi, hb⟩ := integral_charge (logRatio_pos ha) (supportExponent_mem d) ha.1
  refine ⟨hi.const_mul _, ?_⟩
  unfold commonCost
  rw [integral_mul_left]
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)).trans_eq ?_
  rw [show 1 / supportExponent d = (max d 1 : ℕ) by simp [supportExponent]]
  have hw : weight a * logRatio a = 1 / a := by
    rw [weight, div_mul_eq_mul_div, mul_div_mul_right _ _ (logRatio_pos ha).ne']
  rw [mul_add _ _ (logRatio a), mul_assoc (n : ℝ) (weight a) (logRatio a), hw]
  unfold weight
  ring

/-- Weighted average over the columns of a row, the analytic term in (9). -/
theorem row_support_bound (n : ℕ) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (d : ι → ℕ) {m : ι → ℝ} (hm : ∀ c, 0 ≤ m c) (hs : ∑ c, m c = 1) :
    ∑ c, m c * (∫ u in Ioo (0 : ℝ) 1, commonCost n a (d c) u) ≤
      n * weight a * ((∑ c, m c * log (max (d c) 1 : ℕ)) + 2 * log 2 + logRatio a) := by
  calc
    _ ≤ ∑ c, m c * (n * weight a * (log (max (d c) 1 : ℕ) + 2 * log 2 + logRatio a)) :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (common_bound n (d c) ha).2 (hm c)
    _ = _ := by
      simp_rw [mul_left_comm (m _) ((n : ℝ) * weight a), ← Finset.mul_sum,
        mul_add (m _), Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]

/-- Log of the row mean of 1 + d also bounds the average log term.
Apply the log tangent inequality at the mean. -/
theorem row_log_mean (d : ι → ℕ) {m : ι → ℝ} (hm : ∀ c, 0 ≤ m c) (hs : ∑ c, m c = 1) :
    ∑ c, m c * log (max (d c) 1 : ℕ) ≤ log (∑ c, m c * (1 + (d c : ℝ))) := by
  let x (c : ι) : ℝ := 1 + (d c : ℝ)
  let M := ∑ c, m c * x c
  have hM : 0 < M := by
    refine zero_lt_one.trans_le (hs.symm.trans_le ?_)
    exact Finset.sum_le_sum (fun c _ => le_mul_of_one_le_right (hm c)
      (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have step (c : ι) : log (max (d c) 1 : ℕ) ≤ log M + (x c / M - 1) := by
    have hx : 0 < x c := by dsimp [x]; positivity
    have h1 : (1 : ℝ) ≤ (max (d c) 1 : ℕ) := by exact_mod_cast le_max_right (d c) 1
    have h2 : ((max (d c) 1 : ℕ) : ℝ) ≤ x c := by
      dsimp [x]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (le_add_of_nonneg_left zero_le_one)
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have ht := log_le_sub_one_of_pos (div_pos hx hM)
    rw [log_div hx.ne' hM.ne'] at ht
    exact (log_le_log (zero_lt_one.trans_le h1) h2).trans (by linarith only [ht])
  calc
    _ ≤ ∑ c, m c * (log M + (x c / M - 1)) :=
      Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (step c) (hm c))
    _ = log M := by
      simp_rw [mul_add, mul_sub, mul_one, ← mul_div_assoc, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, hs, one_mul]
      change log M + (M / M - 1) = log M
      rw [div_self hM.ne', sub_self, add_zero]

/-! ## Checks on the domain of the proof -/

/-- Every p > 1 violates the pointwise log comparison at an interior point. -/
theorem comparison_fails_above_one {p : ℝ} (hp : 1 < p) :
    ∃ u ∈ Ioo (0 : ℝ) 1, logRatio u + log (1 / p) < logRatio (u ^ p) := by
  have hp' : 0 < p := zero_lt_one.trans hp
  let u := (p - 1) / (p + 1)
  have hd : 0 < p + 1 := by positivity
  have hu : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hp) hd, (div_lt_one hd).mpr (by linarith)⟩
  have h : (1 + u) / (1 - u) = p := by
    rw [div_eq_iff (sub_pos.mpr hu.2).ne']
    dsimp only [u]
    field_simp
    ring
  refine ⟨u, hu, ?_⟩
  have heq : logRatio u + log (1 / p) = 0 := by
    rw [logRatio, h, one_div, log_inv, add_right_neg]
  rw [heq]
  exact logRatio_pos (pow_mem hu hp')

/-- Totalized division and log assign a spurious value at one.
The last CDF value must not be implemented by evaluating height there. -/
theorem height_at_one (l p : ℝ) : height l p 1 = 0 := by
  simp [height, logRatio]

/- Kernel dependency audit. -/
#print axioms integral_logRatio
#print axioms logRatio_integrable
#print axioms scale_rpow
#print axioms logRatio_rpow_le
#print axioms integral_logRatio_rpow
#print axioms integral_height
#print axioms integral_charge
#print axioms height_le_iff
#print axioms boundary_covers
#print axioms logRatio_penalty
#print axioms rounding_penalty
#print axioms integral_cost
#print axioms entropy_bound
#print axioms heterogeneous_bound
#print axioms share_minimizes_bound
#print axioms IsQuantile.event_measurable
#print axioms finite_schedule
#print axioms integral_overrun
#print axioms support_covers
#print axioms common_bound
#print axioms row_support_bound
#print axioms row_log_mean
#print axioms comparison_fails_above_one
#print axioms height_at_one

end ExitIntegral
end
