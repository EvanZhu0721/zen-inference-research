import Mathlib.Analysis.Convex.Strong
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Posterior drift and the cost of a terminal channel

Binary experiments have two actual probability rows. All expectations below are
finite sums. A zero denominator chooses posterior zero only as a convention.
-/

namespace OtDrift

open Finset

/-- Upper semicircle above a possible sign mean. -/
noncomputable def arc (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

noncomputable def phi (x : ℝ) : ℝ := 1 - arc x

theorem radicand_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ 1 - x ^ 2 := by
  nlinarith [hx.1, hx.2]

theorem arc_sq {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    arc x ^ 2 = 1 - x ^ 2 :=
  Real.sq_sqrt (radicand_nonneg hx)

theorem phi_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ phi x := by
  unfold phi
  nlinarith only [arc_sq hx, sq_nonneg x]

/-- Mixture mass and sign mean for a pair of row entries. -/
noncomputable def mass (a b : ℝ) : ℝ := (a + b) / 2
noncomputable def bias (a b : ℝ) : ℝ := (a - b) / (a + b)

section Entry

variable {a b m : ℝ}

theorem mass_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mass a b :=
  div_nonneg (add_nonneg ha hb) (by norm_num)

theorem bias_mem (ha : 0 ≤ a) (hb : 0 ≤ b) : bias a b ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases (add_nonneg ha hb).eq_or_lt with hz | hp
  · simp [bias, ← hz, Set.mem_Icc]
  exact ⟨(le_div_iff hp).2 (by linarith), (div_le_iff hp).2 (by linarith)⟩

theorem mass_bias (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mass a b * bias a b = (a - b) / 2 := by
  rcases (add_nonneg ha hb).eq_or_lt with hz | hp
  · unfold mass
    rw [← hz, zero_div, zero_mul]
    linarith
  unfold mass bias
  field_simp
  ring

/-- No division by a positive mass is needed for the square-root identity. -/
theorem mass_arc (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mass a b * arc (bias a b) = Real.sqrt (a * b) := by
  have hsq : (mass a b * arc (bias a b)) ^ 2 = a * b := by
    rw [mul_pow, arc_sq (bias_mem ha hb), mul_sub, ← mul_pow, mass_bias ha hb]
    unfold mass
    ring
  have hr : 0 ≤ arc (bias a b) := Real.sqrt_nonneg _
  rw [← hsq, Real.sqrt_sq (mul_nonneg (mass_nonneg ha hb) hr)]

/-- Actual row entries at a single purchase, conditional on the previous sign mean. -/
noncomputable def predictive (m a b : ℝ) : ℝ := mass ((1 + m) * a) ((1 - m) * b)
noncomputable def posterior (m a b : ℝ) : ℝ := bias ((1 + m) * a) ((1 - m) * b)

theorem predictive_formula (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℝ) :
    predictive m a b = mass a b * (1 + m * bias a b) := by
  rw [mul_add, mul_one, mul_left_comm (mass a b) m, mass_bias ha hb]
  unfold predictive mass
  ring

/-- At a null raw letter the weight is zero, but the row and fraction
conventions for the updated mean can differ. -/
theorem null_entry (m : ℝ) :
    predictive m 0 0 = 0 ∧ posterior m 0 0 = 0 ∧
      (m + bias 0 0) / (1 + m * bias 0 0) = m := by
  simp [predictive, posterior, mass, bias]

/-- The two posterior conventions agree for any possible raw letter, even
when the prior rules it out. They can disagree on a pair of zero entries. -/
theorem posterior_formula (h : a + b ≠ 0) (m : ℝ) :
    posterior m a b = (m + bias a b) / (1 + m * bias a b) := by
  rw [← mul_div_mul_left (m + bias a b) (1 + m * bias a b) h]
  unfold posterior bias
  congr 1 <;> field_simp <;> ring

theorem posterior_mem (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : m ∈ Set.Icc (-1 : ℝ) 1) :
    posterior m a b ∈ Set.Icc (-1 : ℝ) 1 :=
  bias_mem (mul_nonneg (by linarith [hm.1]) ha) (mul_nonneg (sub_nonneg.mpr hm.2) hb)

/-- The affinity contribution factors even at zero predictive mass. -/
theorem predictive_arc (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : m ∈ Set.Icc (-1 : ℝ) 1) :
    predictive m a b * arc (posterior m a b) = arc m * Real.sqrt (a * b) := by
  unfold predictive posterior
  rw [mass_arc (mul_nonneg (by linarith [hm.1]) ha) (mul_nonneg (sub_nonneg.mpr hm.2) hb),
      show (1 + m) * a * ((1 - m) * b) = (1 - m ^ 2) * (a * b) by ring,
      Real.sqrt_mul (radicand_nonneg hm)]
  rfl

/-- The literal formula in (3), including both ways that the weight can vanish. -/
theorem update_arc (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : m ∈ Set.Icc (-1 : ℝ) 1) :
    mass a b * (1 + m * bias a b) * arc ((m + bias a b) / (1 + m * bias a b)) =
      arc m * Real.sqrt (a * b) := by
  by_cases h : a + b = 0
  · have h₁ : a = 0 := by linarith
    have h₂ : b = 0 := by linarith
    subst a b
    simp [mass]
  rw [← predictive_formula ha hb, ← posterior_formula h, predictive_arc ha hb hm]

end Entry

variable {m : ℝ}
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A channel from the hidden sign to a finite set of observations. -/
structure Experiment (I : Type*) [Fintype I] where
  plus : I → ℝ
  minus : I → ℝ
  plus_nn : ∀ i, 0 ≤ plus i
  minus_nn : ∀ i, 0 ≤ minus i
  plus_sum : ∑ i, plus i = 1
  minus_sum : ∑ i, minus i = 1

namespace Experiment

variable (E : Experiment I)

noncomputable def p (i : I) : ℝ := mass (E.plus i) (E.minus i)
noncomputable def b (i : I) : ℝ := bias (E.plus i) (E.minus i)

/-- Squared Hellinger distance in the normalization of the manuscript. -/
noncomputable def H : ℝ := 1 - ∑ i, Real.sqrt (E.plus i * E.minus i)

theorem p_nn (i : I) : 0 ≤ E.p i := mass_nonneg (E.plus_nn i) (E.minus_nn i)

theorem b_mem (i : I) : E.b i ∈ Set.Icc (-1 : ℝ) 1 := bias_mem (E.plus_nn i) (E.minus_nn i)

theorem p_sum : ∑ i, E.p i = 1 := by
  unfold p mass
  rw [← sum_div, sum_add_distrib, E.plus_sum, E.minus_sum]
  norm_num

theorem H_eq : E.H = ∑ i, E.p i * phi (E.b i) := by
  unfold H phi
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, E.p_sum]
  congr 1
  exact sum_congr rfl fun i _ => (mass_arc (E.plus_nn i) (E.minus_nn i)).symm

theorem H_nonneg : 0 ≤ E.H := by
  rw [E.H_eq]
  exact sum_nonneg fun i _ => mul_nonneg (E.p_nn i) (phi_nonneg (E.b_mem i))

theorem H_le_one : E.H ≤ 1 :=
  sub_le_self _ (sum_nonneg fun _ _ => Real.sqrt_nonneg _)

theorem predictive_sum (m : ℝ) :
    ∑ i, predictive m (E.plus i) (E.minus i) = 1 := by
  unfold predictive mass
  rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, E.plus_sum, E.minus_sum]
  ring

/-- Equation (3) at a fixed history. The prior may already be certain. -/
theorem drift (hm : m ∈ Set.Icc (-1 : ℝ) 1) :
    (∑ i, predictive m (E.plus i) (E.minus i) * phi (posterior m (E.plus i) (E.minus i))) -
      phi m = arc m * E.H := by
  unfold phi H
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, E.predictive_sum, mul_sum]
  have heq := sum_congr (s₁ := univ) rfl
    (fun i _ => predictive_arc (E.plus_nn i) (E.minus_nn i) hm)
  rw [heq]
  ring

/-- The posterior may be reassigned freely on zero-probability observations. -/
theorem drift_version (hm : m ∈ Set.Icc (-1 : ℝ) 1) (v : I → ℝ)
    (hv : ∀ i, predictive m (E.plus i) (E.minus i) ≠ 0 →
      v i = posterior m (E.plus i) (E.minus i)) :
    (∑ i, predictive m (E.plus i) (E.minus i) * phi (v i)) - phi m = arc m * E.H := by
  rw [← E.drift hm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : predictive m (E.plus i) (E.minus i) = 0
  · simp [h]
  rw [hv i h]

/-- Equation (3) literally in terms of the fair-prior letter mass and bias. -/
theorem drift_formula (hm : m ∈ Set.Icc (-1 : ℝ) 1) :
    (∑ i, E.p i * (1 + m * E.b i) * phi ((m + E.b i) / (1 + m * E.b i))) -
      phi m = arc m * E.H := by
  have hp (i : I) : predictive m (E.plus i) (E.minus i) = E.p i * (1 + m * E.b i) :=
    predictive_formula (E.plus_nn i) (E.minus_nn i) m
  simp_rw [← hp]
  apply E.drift_version hm
  intro i hi
  have h : E.plus i + E.minus i ≠ 0 := by
    intro he
    apply hi
    rw [hp]
    simp [p, mass, he]
  exact (posterior_formula h m).symm

/-- The difference between a fresh purchase at fair prior and its actual gain. -/
theorem drift_loss (hm : m ∈ Set.Icc (-1 : ℝ) 1) :
    E.H - ((∑ i, predictive m (E.plus i) (E.minus i) *
      phi (posterior m (E.plus i) (E.minus i))) - phi m) = phi m * E.H := by
  rw [E.drift hm]
  unfold phi
  ring

end Experiment


section Jensen

variable (w x : I → ℝ) (z : ℝ)

/-- Lift a mean to the unit semicircle. The resulting squared chord accounts
for the entire scaled Jensen gap. No derivative at either endpoint is used. -/
theorem chord_identity (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) (hc : ∑ i, w i * x i = (∑ i, w i) * z) :
    2 * arc z * (∑ i, w i * (phi (x i) - phi z)) =
      ∑ i, w i * ((x i - z) ^ 2 + (arc (x i) - arc z) ^ 2) := by
  have hzero : ∑ i, w i * (x i - z) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hc, sub_self]
  rw [← sub_zero (2 * arc z * _), ← mul_zero (2 * z), ← hzero,
      mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : 2 * arc z * (phi (x i) - phi z) - 2 * z * (x i - z) =
      (x i - z) ^ 2 + (arc (x i) - arc z) ^ 2 := by
    unfold phi
    nlinarith only [arc_sq (hx i), arc_sq hz]
  rw [← h]
  ring

/-- Jensen with a variance correction, for arbitrary finite nonnegative masses.
The representative of an empty column is completely unrestricted. -/
theorem jensen_projection (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (hc : ∑ i, w i * x i = (∑ i, w i) * z) :
    (∑ i, w i * (x i - z) ^ 2) / 2 ≤ (∑ i, w i * phi (x i)) - (∑ i, w i) * phi z := by
  have hw' : ∀ i ∈ univ, 0 ≤ w i := fun i _ => hw i
  rcases (sum_nonneg hw').eq_or_lt with h0 | hpos
  · have h : ∀ i, w i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg hw').mp h0.symm i (mem_univ i)
    simp [h]
  have hz : z ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · apply le_of_mul_le_mul_left _ hpos
      rw [← hc, sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).1 (hw i)
    · apply le_of_mul_le_mul_left _ hpos
      rw [← hc, sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (hw i)
  let g := ∑ i, w i * (phi (x i) - phi z)
  have hg : g = (∑ i, w i * phi (x i)) - (∑ i, w i) * phi z := by
    dsimp only [g]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, sum_mul]
  have hbound : (∑ i, w i * (x i - z) ^ 2) ≤ 2 * arc z * g := by
    dsimp only [g]
    rw [chord_identity w x z hx hz hc]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) (hw i)
  -- A vanishing scale forces zero variance. This branch includes z = ±1.
  have hg0 : 0 ≤ g := by
    by_contra! hneg
    have hs : ∀ i ∈ univ, 0 ≤ w i * (x i - z) ^ 2 :=
      fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    have ha : 0 ≤ arc z := Real.sqrt_nonneg _
    have he := le_antisymm
      (hbound.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le)) (sum_nonneg hs)
    have hzero : g = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hs).mp he i hi) with h | h
      · rw [h, zero_mul]
      · have hi' : x i = z := by nlinarith
        rw [hi', sub_self, mul_zero]
    exact hneg.ne hzero
  rw [← hg]
  have h := mul_nonneg (phi_nonneg hz) hg0
  unfold phi at h
  nlinarith only [hbound, h]

end Jensen

/-- The two-point specialization gives the standard mathlib modulus 1. -/
theorem strong_convex : StrongConvexOn (Set.Icc (-1 : ℝ) 1) 1 phi := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  let w : Bool → ℝ := fun i => if i then a else b
  let u : Bool → ℝ := fun i => if i then x else y
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    cases i
    · exact hb
    · exact ha
  have hu : ∀ i, u i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    cases i
    · exact hy
    · exact hx
  have hc : ∑ i, w i * u i = (∑ i, w i) * (a * x + b * y) := by
    simp [Fintype.sum_bool, w, u, hab]
  have h := jensen_projection w u _ hw hu hc
  simp only [Fintype.sum_bool, w, u, Bool.false_eq_true, if_true, if_false, hab, one_mul] at h
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hv : a * (x - (a * x + b * y)) ^ 2 + b * (y - (a * x + b * y)) ^ 2 =
      a * b * (x - y) ^ 2 := by
    obtain rfl := eq_sub_of_add_eq hab
    ring
  rw [hv] at h
  linarith only [h]

theorem corrected_convex :
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun x => phi x - x ^ 2 / 2) := by
  simpa only [Real.norm_eq_abs, sq_abs, one_div, div_eq_inv_mul, mul_one] using
    (strongConvexOn_iff_convex.mp strong_convex)

/-- Sharpness without differentiation. For c > 1, take opposite abscissae
at height 1/c. The midpoint inequality fails on this chord. -/
theorem modulus_le_one {c : ℝ} (h : StrongConvexOn (Set.Icc (-1 : ℝ) 1) c phi) :
    c ≤ 1 := by
  by_contra! hc
  let y := c⁻¹
  have hc0 : 0 < c := by linarith
  have hy : 0 < y := inv_pos.mpr hc0
  have hcy : c * y = 1 := mul_inv_cancel hc0.ne'
  have hy1 : y < 1 := by nlinarith only [hc, hy, hcy]
  have hy' : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hy1.le⟩
  let x := arc y
  have hx2 : x ^ 2 = 1 - y ^ 2 := arc_sq hy'
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : x ≤ 1 := by nlinarith only [hx2, sq_nonneg y]
  have hx : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hx1⟩
  have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hw : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hm := h.2 hx hnx hw hw (by norm_num)
  have hr : arc x = y := by
    unfold arc
    rw [hx2, sub_sub_cancel, Real.sqrt_sq hy.le]
  have hr' : arc (-x) = y := by simpa only [arc, neg_sq] using hr
  have hφ : phi 0 = 0 := by simp [phi, arc]
  simp only [smul_eq_mul, show (1:ℝ)/2*x + 1/2*(-x) = 0 by ring, hφ,
    Real.norm_eq_abs, sq_abs] at hm
  unfold phi at hm
  rw [hr, hr'] at hm
  have hmid : c * x ^ 2 ≤ 2 * (1 - y) := by linarith only [hm]
  rw [hx2, show 1 - y ^ 2 = (1 + y) * (1 - y) by ring, ← mul_assoc] at hmid
  have hle := le_of_mul_le_mul_right hmid (sub_pos.mpr hy1)
  nlinarith only [hcy, hle, hc]

/-- A possibly randomized report depending on the terminal transcript.
The same kernel is used in both hidden states. -/
structure Channel (I J : Type*) [Fintype J] where
  prob : I → J → ℝ
  nn : ∀ i j, 0 ≤ prob i j
  total : ∀ i, ∑ j, prob i j = 1

namespace Channel

variable (K : Channel I J)

theorem marginal (f : I → ℝ) :
    ∑ j, ∑ i, f i * K.prob i j = ∑ i, f i := by
  rw [sum_comm]
  simp_rw [← mul_sum, K.total, mul_one]

end Channel

namespace Experiment

variable (E : Experiment I) (K : Channel I J)

/-- Output rows obtained by summing over terminal transcripts. -/
noncomputable def report : Experiment J where
  plus j := ∑ i, E.plus i * K.prob i j
  minus j := ∑ i, E.minus i * K.prob i j
  plus_nn j := sum_nonneg fun i _ => mul_nonneg (E.plus_nn i) (K.nn i j)
  minus_nn j := sum_nonneg fun i _ => mul_nonneg (E.minus_nn i) (K.nn i j)
  plus_sum := (K.marginal E.plus).trans E.plus_sum
  minus_sum := (K.marginal E.minus).trans E.minus_sum

theorem report_mass (j : J) :
    ∑ i, E.p i * K.prob i j = (E.report K).p j := by
  unfold p mass report
  dsimp only
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- The tower property here follows from the two row entries, including
any all-zero row pair. It is not a hypothesis on a table of posteriors. -/
theorem report_moment (j : J) :
    ∑ i, E.p i * K.prob i j * E.b i = (E.report K).p j * (E.report K).b j := by
  unfold p b
  rw [mass_bias ((E.report K).plus_nn j) ((E.report K).minus_nn j)]
  dsimp only [report]
  rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_right_comm, mass_bias (E.plus_nn i) (E.minus_nn i)]
  ring

/-- The terminal projection penalty. Null letters may use arbitrary real
representatives. A terminal transcript can include any retained private coins. -/
theorem projection_loss (z : J → ℝ)
    (hz : ∀ j, (E.report K).p j ≠ 0 → z j = (E.report K).b j) :
    (∑ i, ∑ j, E.p i * K.prob i j * (E.b i - z j) ^ 2) / 2 ≤
      (∑ i, E.p i * phi (E.b i)) - (E.report K).H := by
  have hcol (j : J) :
      (∑ i, E.p i * K.prob i j * (E.b i - z j) ^ 2) / 2 ≤
        (∑ i, E.p i * phi (E.b i) * K.prob i j) -
          (E.report K).p j * phi ((E.report K).b j) := by
    have hc : ∑ i, E.p i * K.prob i j * E.b i = (∑ i, E.p i * K.prob i j) * z j := by
      rw [E.report_moment, E.report_mass]
      by_cases h : (E.report K).p j = 0
      · simp [h]
      rw [hz j h]
    have h := jensen_projection (fun i => E.p i * K.prob i j) E.b (z j)
      (fun i => mul_nonneg (E.p_nn i) (K.nn i j)) E.b_mem hc
    rw [E.report_mass] at h
    simp_rw [mul_right_comm (E.p _) (K.prob _ j) (phi _)] at h
    by_cases h0 : (E.report K).p j = 0
    · simpa only [h0, zero_mul] using h
    simpa only [hz j h0] using h
  have h := sum_le_sum (s := univ) (fun j _ => hcol j)
  rw [← sum_div, sum_sub_distrib, K.marginal (fun i => E.p i * phi (E.b i))] at h
  rw [sum_comm, (E.report K).H_eq]
  exact h

variable (F : I → Experiment J)

/-- Conditional independence given the sign is encoded by multiplying rows.
The selected experiment may depend on the entire current transcript. -/
noncomputable def buy : Experiment (I × J) where
  plus ij := E.plus ij.1 * (F ij.1).plus ij.2
  minus ij := E.minus ij.1 * (F ij.1).minus ij.2
  plus_nn ij := mul_nonneg (E.plus_nn ij.1) ((F ij.1).plus_nn ij.2)
  minus_nn ij := mul_nonneg (E.minus_nn ij.1) ((F ij.1).minus_nn ij.2)
  plus_sum := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, plus_sum, mul_one, E.plus_sum]
  minus_sum := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, minus_sum, mul_one, E.minus_sum]

/-- Fresh value and drift loss are averaged under the actual history law. -/
noncomputable def fresh : ℝ := ∑ i, E.p i * (F i).H
noncomputable def loss : ℝ := ∑ i, E.p i * (phi (E.b i) * (F i).H)

theorem loss_nonneg : 0 ≤ E.loss F :=
  sum_nonneg fun i _ =>
    mul_nonneg (E.p_nn i) (mul_nonneg (phi_nonneg (E.b_mem i)) (F i).H_nonneg)

/-- One adaptive level of the tree. Factoring the affinity directly avoids
any need to define conditional distributions at unreachable nodes. -/
theorem buy_identity : (E.buy F).H = E.H + E.fresh F - E.loss F := by
  unfold H fresh loss
  rw [Fintype.sum_prod_type]
  have hentry (i : I) :
      ∑ j, Real.sqrt ((E.buy F).plus (i, j) * (E.buy F).minus (i, j)) =
        Real.sqrt (E.plus i * E.minus i) - (E.p i * (F i).H -
          E.p i * (phi (E.b i) * (F i).H)) := by
    have hfac : ∑ j, Real.sqrt ((E.buy F).plus (i, j) * (E.buy F).minus (i, j)) =
        Real.sqrt (E.plus i * E.minus i) * ∑ j, Real.sqrt ((F i).plus j * (F i).minus j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [buy]
      rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg (E.plus_nn i) (E.minus_nn i))]
    rw [hfac]
    have ha : E.p i * arc (E.b i) = Real.sqrt (E.plus i * E.minus i) :=
      mass_arc (E.plus_nn i) (E.minus_nn i)
    rw [← ha]
    unfold H phi
    ring
  simp_rw [hentry, sum_sub_distrib]
  ring

/-- Equal rows model sign-independent coins or padding after a path stops. -/
theorem H_equal_rows (h : E.plus = E.minus) : E.H = 0 := by
  unfold H
  rw [h]
  simp_rw [Real.sqrt_mul_self (E.minus_nn _), E.minus_sum, sub_self]

end Experiment

/-- Finite adaptive purchases, indexed by their two transcript laws and by
the expected sums of fresh values and drift losses. The initial sign is fair.
The indices are calculated by the constructors, with no pricing assumptions. -/
inductive Run : {A : Type} → [Fintype A] → Experiment A → ℝ → ℝ → Prop where
  | first {A : Type} [Fintype A] (E : Experiment A) : Run E E.H 0
  | step {A B : Type} [Fintype A] [Fintype B] {E : Experiment A} {s d : ℝ}
      (past : Run E s d) (F : A → Experiment B) :
      Run (E.buy F) (s + E.fresh F) (d + E.loss F)

namespace Run

variable {A : Type} [Fintype A] {E : Experiment A} {s d : ℝ}

/-- Telescoping the actual adaptive transcript, before reporting. -/
theorem balance (r : Run E s d) : E.H = s - d ∧ 0 ≤ d := by
  induction r with
  | first E => exact ⟨(sub_zero _).symm, le_rfl⟩
  | @step _ _ _ _ E s d _ F ih =>
    refine ⟨?_, add_nonneg ih.2 (E.loss_nonneg F)⟩
    rw [E.buy_identity, ih.1]
    ring

/-- Both penalties in a single inequality for a finite adaptive run. -/
theorem terminal_loss (r : Run E s d) (K : Channel A J) (z : J → ℝ)
    (hz : ∀ j, (E.report K).p j ≠ 0 → z j = (E.report K).b j) :
    d + (∑ i, ∑ j, E.p i * K.prob i j * (E.b i - z j) ^ 2) / 2 ≤
      s - (E.report K).H := by
  have hp := E.projection_loss K z hz
  rw [← E.H_eq, r.balance.1] at hp
  linarith only [hp]

end Run

end OtDrift

/- Kernel dependency audit for the main statements. -/
#print axioms OtDrift.mass_arc
#print axioms OtDrift.predictive_formula
#print axioms OtDrift.posterior_formula
#print axioms OtDrift.null_entry
#print axioms OtDrift.update_arc
#print axioms OtDrift.Experiment.H_eq
#print axioms OtDrift.Experiment.drift
#print axioms OtDrift.Experiment.drift_version
#print axioms OtDrift.Experiment.drift_formula
#print axioms OtDrift.Experiment.drift_loss
#print axioms OtDrift.chord_identity
#print axioms OtDrift.jensen_projection
#print axioms OtDrift.strong_convex
#print axioms OtDrift.corrected_convex
#print axioms OtDrift.modulus_le_one
#print axioms OtDrift.Experiment.report_moment
#print axioms OtDrift.Experiment.projection_loss
#print axioms OtDrift.Experiment.buy_identity
#print axioms OtDrift.Experiment.H_equal_rows
#print axioms OtDrift.Run.balance
#print axioms OtDrift.Run.terminal_loss
