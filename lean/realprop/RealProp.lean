import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Real.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The public proposal for real replies

All ratios are with respect to a reference path and its raw reply arrays.
A slot is an occurrence, even when two slots name the same address.
Only the first row coin is retried. The correction is applied once.
-/

noncomputable section

namespace RealProp

open Finset Real MeasureTheory

/-! ## The two row coins

The signed reply is denoted by z. The exponential is bounded by its
chord between -a and a, even for a negative tilt parameter.
-/

theorem exp_chord (a : ℝ) {z : ℝ} (hz : |z| ≤ 1) :
    exp (a * z) ≤ cosh a + z * sinh a := by
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  have h := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ (-a))
    (show 0 ≤ (1 + z) / 2 by linarith) (show 0 ≤ (1 - z) / 2 by linarith)
    (by ring)
  simp only [smul_eq_mul] at h
  rw [show (1 + z) / 2 * a + (1 - z) / 2 * -a = a * z by ring] at h
  rw [cosh_eq, sinh_eq]
  exact h.trans_eq (by ring)

theorem cosh_chord (a : ℝ) {w : ℝ} (hw : |w| ≤ 1) :
    cosh (a * w) ≤ 1 + |w| * (cosh a - 1) := by
  have chord (x : ℝ) : exp (x * |w|) ≤ 1 + |w| * (exp x - 1) := by
    have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ (0 : ℝ))
      (abs_nonneg w) (sub_nonneg.mpr hw) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
    rw [mul_comm] at h
    exact h.trans_eq (by ring)
  have hp := chord a
  have hm := chord (-a)
  rw [neg_mul] at hm
  have he : cosh (a * w) = cosh (a * |w|) := by
    rw [← cosh_abs (a * w), ← cosh_abs (a * |w|), abs_mul, abs_mul, abs_abs]
  rw [he, cosh_eq, cosh_eq]
  linarith

def tilt (a z : ℝ) : ℝ := 1 + z * tanh a

def firstCoin (a z : ℝ) : ℝ := tilt a z / (1 + tanh a)

def correction (a z : ℝ) : ℝ := exp (a * z) / (cosh a + z * sinh a)

theorem tanh_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ tanh a := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq]
  exact div_nonneg (div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num))
    (cosh_pos a).le

theorem tilt_eq (a z : ℝ) : tilt a z = (cosh a + z * sinh a) / cosh a := by
  rw [tilt, tanh_eq_sinh_div_cosh, add_div, div_self (cosh_pos a).ne', mul_div_assoc]

theorem chord_pos (a : ℝ) {z : ℝ} (hz : |z| ≤ 1) : 0 < cosh a + z * sinh a :=
  (exp_pos _).trans_le (exp_chord a hz)

theorem tilt_pos (a : ℝ) {z : ℝ} (hz : |z| ≤ 1) : 0 < tilt a z := by
  rw [tilt_eq]
  exact div_pos (chord_pos a hz) (cosh_pos a)

theorem firstCoin_bounds {a z : ℝ} (ha : 0 ≤ a) (hz : |z| ≤ 1) :
    0 < firstCoin a z ∧ firstCoin a z ≤ 1 := by
  have ht := tanh_nonneg ha
  have hd : 0 < 1 + tanh a := by linarith
  refine ⟨div_pos (tilt_pos a hz) hd, (div_le_one hd).mpr ?_⟩
  exact add_le_add_left (mul_le_of_le_one_left ht (abs_le.mp hz).2) _

theorem correction_bounds (a : ℝ) {z : ℝ} (hz : |z| ≤ 1) :
    0 < correction a z ∧ correction a z ≤ 1 :=
  ⟨div_pos (exp_pos _) (chord_pos a hz), (div_le_one (chord_pos a hz)).mpr (exp_chord a hz)⟩

theorem row_cancel (a : ℝ) {z : ℝ} (hz : |z| ≤ 1) :
    tilt a z * correction a z = exp (a * z) / cosh a := by
  rw [tilt_eq, correction]
  have hc := (cosh_pos a).ne'
  have hd := (chord_pos a hz).ne'
  field_simp
  ring

section Row

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {z : Ω → ℝ}

/-- The symbol and the signed reply are drawn together. Centering is
under the joint reference law at the current prefix. -/
theorem tilt_normalized (a : ℝ) (hi : Integrable z μ) (hz : ∫ ω, z ω ∂μ = 0) :
    ∫ ω, tilt a (z ω) ∂μ = 1 := by
  unfold tilt
  rw [integral_add (integrable_const _) (hi.mul_const _), integral_mul_right, hz]
  simp

theorem first_success (a : ℝ) (hi : Integrable z μ) (hz : ∫ ω, z ω ∂μ = 0) :
    ∫ ω, firstCoin a (z ω) ∂μ = 1 / (1 + tanh a) := by
  unfold firstCoin
  rw [integral_div, tilt_normalized a hi hz]

/-- Renewal with the first coin's common denominator. The numerator m
may already include an event restriction or the once-only correction. -/
theorem retry_mass {a : ℝ} (ha : 0 ≤ a) (hi : Integrable z μ)
    (hz : ∫ ω, z ω ∂μ = 0) (m : ℝ) :
    HasSum (fun k : ℕ => (1 - ∫ ω, firstCoin a (z ω) ∂μ) ^ k *
      (m / (1 + tanh a))) m := by
  have ht := tanh_nonneg ha
  have hd : 0 < 1 + tanh a := by linarith
  have h0 : 0 ≤ 1 - 1 / (1 + tanh a) :=
    sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))
  have h1 : 1 - 1 / (1 + tanh a) < 1 := sub_lt_self _ (one_div_pos.mpr hd)
  rw [first_success a hi hz]
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_right (m / (1 + tanh a))
  rw [sub_sub_cancel, one_div, inv_inv, mul_div_cancel₀ _ hd.ne'] at h
  simpa only [one_div] using h

/-- Summing over the number k of fresh local failures gives the tilted
law on every event A. Taking A = univ gives eventual success of mass one. -/
theorem rejection_series {a : ℝ} (ha : 0 ≤ a) (hi : Integrable z μ)
    (hz : ∫ ω, z ω ∂μ = 0) (A : Set Ω) :
    HasSum (fun k : ℕ => (1 - ∫ ω, firstCoin a (z ω) ∂μ) ^ k *
      (∫ ω in A, firstCoin a (z ω) ∂μ)) (∫ ω in A, tilt a (z ω) ∂μ) := by
  have h := retry_mass ha hi hz (∫ ω in A, tilt a (z ω) ∂μ)
  rw [← integral_div] at h
  exact h

/-- Actual row subdensity. Only the first test enters the failure power.
Integrability is derived from the bounded reply and measurability. -/
theorem corrected_law {a : ℝ} (ha : 0 ≤ a) (hm : Measurable z)
    (hb : ∀ ω, |z ω| ≤ 1) (hz : ∫ ω, z ω ∂μ = 0) (A : Set Ω) :
    Integrable (fun ω => exp (a * z ω) / cosh a) μ ∧
    HasSum (fun k : ℕ => (1 - ∫ ω, firstCoin a (z ω) ∂μ) ^ k *
      (∫ ω in A, firstCoin a (z ω) * correction a (z ω) ∂μ))
      (∫ ω in A, exp (a * z ω) / cosh a ∂μ) := by
  have hi : Integrable z μ :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Filter.eventually_of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  have ht : Integrable (fun ω => tilt a (z ω)) μ :=
    (integrable_const _).add (hi.mul_const _)
  constructor
  · have he : Measurable (fun ω => exp (a * z ω) / cosh a) :=
      (continuous_exp.measurable.comp (measurable_const.mul hm)).div_const _
    refine ht.mono' he.aestronglyMeasurable (Filter.eventually_of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (div_pos (exp_pos _) (cosh_pos a)).le, ← row_cancel a (hb ω)]
    exact mul_le_of_le_one_right (tilt_pos a (hb ω)).le (correction_bounds a (hb ω)).2
  · have he (ω : Ω) : firstCoin a (z ω) * correction a (z ω) =
        (exp (a * z ω) / cosh a) / (1 + tanh a) := by
      rw [firstCoin, div_mul_eq_mul_div, row_cancel a (hb ω)]
    simp_rw [he]
    rw [integral_div (1 + tanh a)]
    exact retry_mass ha hi hz _

end Row

/-! ## A factorial envelope in every degree -/

theorem factorial_pos (m : ℕ) : 0 < (m.factorial : ℝ) :=
  Nat.cast_pos.mpr (Nat.factorial_pos m)

/-- Compare the middle Taylor term with its two neighbours. After clearing
the factorials the key inequality is (m+2)u ≤ (m+1)(m+2) + u². -/
theorem middle_le_neighbors (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
      u ^ m / (m.factorial : ℝ) + u ^ (m + 2) / ((m + 2).factorial : ℝ) := by
  have h : ((m : ℝ) + 2) * u ≤ (m + 1 : ℝ) * (m + 2 : ℝ) + u ^ 2 := by
    nlinarith [sq_nonneg (2 * u - (m + 2 : ℝ)), sq_nonneg (m : ℝ)]
  have step (t : ℕ) : ((t + 1).factorial : ℝ) = t.factorial * ((t : ℝ) + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  apply le_of_mul_le_mul_right _ (factorial_pos (m + 2))
  rw [add_mul, div_mul_cancel₀ _ (factorial_pos (m + 2)).ne', step (m + 1),
    ← mul_assoc, div_mul_cancel₀ _ (factorial_pos (m + 1)).ne',
    ← mul_assoc, step m, ← mul_assoc, div_mul_cancel₀ _ (factorial_pos m).ne',
    pow_succ u (m + 1), pow_succ u m, Nat.cast_add, Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hu m)]

theorem pow_le_factorial_cosh (j : ℕ) (x : ℝ) :
    |x| ^ j ≤ (j.factorial : ℝ) * cosh x := by
  rw [mul_comm, ← div_le_iff (factorial_pos j), ← cosh_abs x]
  have hs := hasSum_cosh |x|
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' j
  · subst j
    exact le_hasSum hs k fun i _ => div_nonneg (pow_nonneg (abs_nonneg _) _)
      (factorial_pos _).le
  · subst j
    refine (middle_le_neighbors (2 * k) (abs_nonneg x)).trans ?_
    have h := sum_le_hasSum ({k, k + 1} : Finset ℕ)
      (fun i _ => div_nonneg (pow_nonneg (abs_nonneg _) _) (factorial_pos _).le) hs
    simpa only [sum_insert (show k ∉ ({k + 1} : Finset ℕ) by simp), sum_singleton,
      Nat.mul_add, Nat.mul_one] using h

/-- Equal weights applied to the j-th powers, including zero entries. -/
theorem product_le_mean_powers {j : ℕ} (hj : 0 < j) (x : Fin j → ℝ) :
    ∏ k, |x k| ≤ (∑ k, |x k| ^ j) / (j : ℝ) := by
  have hp : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have h := Real.geom_mean_le_arith_mean_weighted univ
    (fun _ : Fin j => (j : ℝ)⁻¹) (fun k => |x k| ^ j)
    (fun _ _ => (inv_pos.mpr hp).le)
    (by simp [hp.ne']) (fun _ _ => pow_nonneg (abs_nonneg _) _)
  simp only [Real.pow_rpow_inv_natCast (abs_nonneg _) hj.ne', ← mul_sum] at h
  rwa [div_eq_inv_mul]

theorem product_envelope {j : ℕ} (hj : 0 < j) (x : Fin j → ℝ) :
    ∏ k, |x k| ≤ (j.factorial : ℝ) * ((∑ k, cosh (x k)) / (j : ℝ)) := by
  refine (product_le_mean_powers hj x).trans ?_
  rw [← mul_div_assoc, mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun k _ => pow_le_factorial_cosh j (x k))
    (Nat.cast_nonneg _)

/-! ## A realized array

No probability or independence hypothesis is needed for these pointwise
statements. A single fair sign is shared across the entire distinguished slot.
-/

variable {n j : ℕ}

def C (n : ℕ) (a : ℝ) : ℝ := cosh a ^ n

def B (n j : ℕ) (a b : ℝ) : ℝ := C n a * j.factorial * b ^ j

def total (w : Fin n → ℝ) : ℝ := ∑ t, w t

def slot (a s : ℝ) (w : Fin n → ℝ) : ℝ :=
  ∏ t, tilt a (s * w t) * correction a (s * w t)

def proposal (a : ℝ) (w : Fin j → Fin n → ℝ) : ℝ :=
  (∑ k, (slot a 1 (w k) + slot a (-1) (w k)) / 2) / (j : ℝ)

def target (a b d : ℝ) (w : Fin j → Fin n → ℝ) : ℝ :=
  (∏ k, d * |total (w k)|) / B n j a b

def thin (a b d : ℝ) (w : Fin j → Fin n → ℝ) : ℝ :=
  target a b d w / proposal a w

theorem C_pos (n : ℕ) (a : ℝ) : 0 < C n a := pow_pos (cosh_pos a) n

theorem B_pos (n j : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) : 0 < B n j a b :=
  mul_pos (mul_pos (C_pos n a) (factorial_pos j)) (pow_pos hb j)

theorem slot_eq (a : ℝ) {s : ℝ} (hs : |s| = 1)
    {w : Fin n → ℝ} (hw : ∀ t, |w t| ≤ 1) :
    slot a s w = exp (a * (s * total w)) / C n a := by
  have hb (t : Fin n) : |s * w t| ≤ 1 := by rw [abs_mul, hs, one_mul]; exact hw t
  unfold slot
  simp_rw [fun t => row_cancel a (hb t)]
  rw [prod_div_distrib, ← exp_sum, prod_const, card_univ, Fintype.card_fin]
  simp only [C, total, mul_sum]

theorem fair_slot (a : ℝ) {w : Fin n → ℝ} (hw : ∀ t, |w t| ≤ 1) :
    (slot a 1 w + slot a (-1) w) / 2 = cosh (a * total w) / C n a := by
  rw [slot_eq a (abs_one : |(1 : ℝ)| = 1) hw, slot_eq a (by norm_num : |(-1 : ℝ)| = 1) hw,
    one_mul, neg_one_mul, mul_neg, cosh_eq, ← add_div, div_right_comm]

theorem proposal_eq (a : ℝ) {w : Fin j → Fin n → ℝ} (hw : ∀ k t, |w k t| ≤ 1) :
    proposal a w = ((∑ k, cosh (a * total (w k))) / (j : ℝ)) / C n a := by
  unfold proposal
  simp_rw [fun k => fair_slot a (hw k)]
  rw [← sum_div, div_right_comm]

theorem proposal_pos (hj : 0 < j) (a : ℝ) {w : Fin j → Fin n → ℝ}
    (hw : ∀ k t, |w k t| ≤ 1) : 0 < proposal a w := by
  rw [proposal_eq a hw]
  have hne : (univ : Finset (Fin j)).Nonempty := ⟨⟨0, hj⟩, mem_univ _⟩
  exact div_pos (div_pos (sum_pos (fun _ _ => cosh_pos _) hne) (Nat.cast_pos.mpr hj))
    (C_pos n a)

/-- The scale b is r / γ. In particular this cancellation needs b ≠ 0. -/
theorem target_eq {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hd : a * b = d)
    (w : Fin j → Fin n → ℝ) :
    target a b d w = ((∏ k, |a * total (w k)|) / (j.factorial : ℝ)) / C n a := by
  have he (k : Fin j) : d * |total (w k)| = |a * total (w k)| * b := by
    rw [abs_mul, abs_of_nonneg ha, ← hd]
    ring
  unfold target B
  simp_rw [he]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    mul_div_mul_right _ _ (pow_pos hb j).ne', mul_comm (C n a), div_div]

theorem target_le_proposal (hj : 0 < j) {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hd : a * b = d) {w : Fin j → Fin n → ℝ} (hw : ∀ k t, |w k t| ≤ 1) :
    target a b d w ≤ proposal a w := by
  rw [target_eq ha hb hd w, proposal_eq a hw]
  apply div_le_div_of_nonneg_right _ (C_pos n a).le
  rw [div_le_iff (factorial_pos j), mul_comm _ (j.factorial : ℝ)]
  exact product_envelope hj (fun k => a * total (w k))

/-- The ratio is a valid coin. Its successful mass has exactly the specified
density, even when a slot has a zero sum. -/
theorem public_thinning (hj : 0 < j) {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hd : a * b = d) {w : Fin j → Fin n → ℝ} (hw : ∀ k t, |w k t| ≤ 1) :
    thin a b d w ∈ Set.Icc (0 : ℝ) 1 ∧
      proposal a w * thin a b d w = target a b d w := by
  have hp := proposal_pos hj a hw
  have hn : 0 ≤ target a b d w := by
    rw [target_eq ha hb hd w]
    exact div_nonneg (div_nonneg (prod_nonneg (fun _ _ => abs_nonneg _))
      (factorial_pos j).le) (C_pos n a).le
  exact ⟨⟨div_nonneg hn hp.le, (div_le_one hp).mpr (target_le_proposal hj ha hb hd hw)⟩,
    mul_div_cancel₀ _ hp.ne'⟩

/-- The manuscript parametrization, with r = d √n and any positive γ. -/
theorem manuscript_thinning (hn : 0 < n) (hj : 0 < j) {d γ : ℝ} (hd : 0 < d)
    (hg : 0 < γ) {w : Fin j → Fin n → ℝ} (hw : ∀ k t, |w k t| ≤ 1) :
    let a := γ / √(n : ℝ)
    let r := d * √(n : ℝ)
    thin a (r / γ) d w ∈ Set.Icc (0 : ℝ) 1 ∧
      proposal a w * thin a (r / γ) d w =
        (∏ k, d * |total (w k)|) / (cosh a ^ n * j.factorial * (r / γ) ^ j) := by
  have h := sqrt_pos.mpr (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
  exact public_thinning hj (div_pos hg h).le (div_pos (mul_pos hd h) hg)
    (by field_simp; ring) hw

theorem C_bound (hn : 0 < n) (γ : ℝ) :
    C n (γ / √(n : ℝ)) ≤ exp (γ ^ 2 / 2) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    _ ≤ exp ((γ / √(n : ℝ)) ^ 2 / 2) ^ n :=
      pow_le_pow_left (cosh_pos _).le (cosh_le_exp_half_sq _) _
    _ = _ := by
      rw [← exp_nat_mul, div_pow, sq_sqrt hp.le]
      congr 1
      field_simp
      ring

/-! ## Total mass under the reference law

Only centering against continuous functions of earlier replies in the
same slot is needed. A reference law may also contain symbols and labels.
-/

section Mass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def Centered (μ : Measure Ω) (W : Ω → Fin n → ℝ) : Prop :=
  ∀ (t : Fin n) (f : (Fin n → ℝ) → ℝ), Continuous f →
    (∀ x y, (∀ i, i < t → x i = y i) → f x = f y) →
    ∫ ω, f (W ω) * W ω t ∂μ = 0

theorem cube_integrable {ι : Type*} [Fintype ι] {W : Ω → ι → ℝ}
    (hm : Measurable W) (hb : ∀ ω i, |W ω i| ≤ 1) {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) : Integrable (fun ω => f (W ω)) μ := by
  have hc : IsCompact (Set.Icc (-1 : ι → ℝ) 1) := isCompact_Icc
  obtain ⟨c, h⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_const c).mono' (hf.measurable.comp hm).aestronglyMeasurable ?_
  exact Filter.eventually_of_forall fun ω =>
    h _ ⟨fun i => (abs_le.mp (hb ω i)).1, fun i => (abs_le.mp (hb ω i)).2⟩

def prefixTilt (a s : ℝ) (m : ℕ) (v : Fin n → ℝ) : ℝ :=
  ∏ i ∈ univ.filter (fun i : Fin n => i.val < m), tilt a (s * v i)

theorem prefix_cont (a s : ℝ) (m : ℕ) :
    Continuous (prefixTilt (n := n) a s m) := by
  unfold prefixTilt tilt
  exact continuous_finset_prod _ fun i _ =>
    continuous_const.add ((continuous_const.mul (continuous_apply i)).mul continuous_const)

theorem prefix_step (a s : ℝ) (v : Fin n → ℝ) (t : Fin n) :
    prefixTilt a s (t.val + 1) v =
      prefixTilt a s t.val v + prefixTilt a s t.val v * v t * (s * tanh a) := by
  have he : univ.filter (fun i : Fin n => i.val < t.val + 1) =
      insert t (univ.filter (fun i : Fin n => i.val < t.val)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  unfold prefixTilt
  rw [he, prod_insert (by simp), tilt]
  ring

theorem prefix_normalized {W : Ω → Fin n → ℝ} (hm : Measurable W)
    (hb : ∀ ω t, |W ω t| ≤ 1) (hz : Centered μ W) (a s : ℝ) (m : ℕ) (h : m ≤ n) :
    ∫ ω, prefixTilt a s m (W ω) ∂μ = 1 := by
  induction m with
  | zero => simp [prefixTilt]
  | succ m ih =>
    let t : Fin n := ⟨m, h⟩
    have hc := prefix_cont (n := n) a s m
    have he := hz t (prefixTilt a s m) hc (by
      intro x y hy
      unfold prefixTilt
      exact prod_congr rfl fun i hi => by rw [hy i (mem_filter.mp hi).2])
    have hi := cube_integrable (μ := μ) hm hb (hc.mul (continuous_apply t))
    have step (ω : Ω) := prefix_step a s (W ω) t
    change (∫ ω, prefixTilt a s (t.val + 1) (W ω) ∂μ) = 1
    simp_rw [step]
    rw [integral_add (cube_integrable hm hb hc) (hi.mul_const _), integral_mul_right,
      he, zero_mul, add_zero]
    exact ih (Nat.le_of_succ_le h)

theorem slot_mass {W : Ω → Fin n → ℝ} (hm : Measurable W)
    (hb : ∀ ω t, |W ω t| ≤ 1) (hz : Centered μ W) (a : ℝ) {s : ℝ} (hs : |s| = 1) :
    Integrable (fun ω => slot a s (W ω)) μ ∧ (∫ ω, slot a s (W ω) ∂μ) ≤ 1 := by
  have hi : Integrable (fun ω => slot a s (W ω)) μ := by
    simp_rw [fun ω => slot_eq a hs (hb ω)]
    have hsum : Continuous (total (n := n)) := continuous_finset_sum _ fun t _ => continuous_apply t
    exact cube_integrable hm hb
      ((continuous_exp.comp (continuous_const.mul (continuous_const.mul hsum))).div_const _)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ω, prefixTilt a s n (W ω) ∂μ := by
      refine integral_mono hi (cube_integrable hm hb (prefix_cont a s n)) fun ω => ?_
      have he : univ.filter (fun i : Fin n => i.val < n) = univ :=
        filter_true_of_mem fun i _ => i.isLt
      have h (t : Fin n) : |s * W ω t| ≤ 1 := by rw [abs_mul, hs, one_mul]; exact hb ω t
      unfold prefixTilt slot
      rw [he]
      exact prod_le_prod
        (fun t _ => mul_nonneg (tilt_pos a (h t)).le (correction_bounds a (h t)).1.le)
        (fun t _ => mul_le_of_le_one_right (tilt_pos a (h t)).le (correction_bounds a (h t)).2)
    _ = 1 := prefix_normalized hm hb hz a s n le_rfl

theorem proposal_mass (hj : 0 < j) {W : Ω → Fin j → Fin n → ℝ}
    (hm : ∀ k, Measurable (fun ω => W ω k)) (hb : ∀ ω k t, |W ω k t| ≤ 1)
    (hz : ∀ k, Centered μ (fun ω => W ω k)) (a : ℝ) :
    Integrable (fun ω => proposal a (W ω)) μ ∧ (∫ ω, proposal a (W ω) ∂μ) ≤ 1 := by
  let f (k : Fin j) (ω : Ω) := (slot a 1 (W ω k) + slot a (-1) (W ω k)) / 2
  have hp (k : Fin j) := slot_mass (hm k) (fun ω t => hb ω k t) (hz k) a (s := 1) abs_one
  have hn (k : Fin j) := slot_mass (hm k) (fun ω t => hb ω k t) (hz k) a
    (s := -1) (by norm_num)
  have hi (k : Fin j) (_ : k ∈ univ) : Integrable (f k) μ :=
    ((hp k).1.add (hn k).1).div_const _
  refine ⟨(integrable_finset_sum univ hi).div_const _, ?_⟩
  unfold proposal
  rw [integral_div, integral_finset_sum univ hi, div_le_one (Nat.cast_pos.mpr hj)]
  calc
    _ ≤ ∑ _k : Fin j, (1 : ℝ) := by
      refine sum_le_sum fun k _ => ?_
      rw [integral_div, integral_add (hp k).1 (hn k).1]
      linarith [(hp k).2, (hn k).2]
    _ = (j : ℝ) := by simp

/-- This is a bound on the integrated mass. Neither the raw proposal
nor the target density is required to be pointwise at most one. -/
theorem public_subdensity (hj : 0 < j) {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hd : a * b = d) {W : Ω → Fin j → Fin n → ℝ}
    (hm : ∀ k, Measurable (fun ω => W ω k)) (hw : ∀ ω k t, |W ω k t| ≤ 1)
    (hz : ∀ k, Centered μ (fun ω => W ω k)) :
    Integrable (fun ω => target a b d (W ω)) μ ∧
      (∫ ω, target a b d (W ω) ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hi, hu⟩ := proposal_mass hj hm hw hz a
  have hle (ω : Ω) := target_le_proposal hj ha hb hd (hw ω)
  have h0 (ω : Ω) : 0 ≤ target a b d (W ω) := by
    rw [← (public_thinning hj ha hb hd (hw ω)).2]
    exact mul_nonneg (proposal_pos hj a (hw ω)).le (public_thinning hj ha hb hd (hw ω)).1.1
  have hmeas : Measurable (fun ω => target a b d (W ω)) := by
    have hsum : Continuous (total (n := n)) := continuous_finset_sum _ fun t _ => continuous_apply t
    exact (Finset.measurable_prod _ fun k _ =>
      measurable_const.mul (hsum.abs.measurable.comp (hm k))).div_const _
  have ht : Integrable (fun ω => target a b d (W ω)) μ :=
    hi.mono' hmeas.aestronglyMeasurable (Filter.eventually_of_forall fun ω => by
      rw [Real.norm_of_nonneg (h0 ω)]
      exact hle ω)
  exact ⟨ht, integral_nonneg h0, (integral_mono ht hi hle).trans hu⟩

end Mass

/-! ## Integrating independent raw arrays at fixed labels and path

Use a separate coordinate for every occurrence. The laws of different
coordinates need not be identical, and each seed may encode a whole array.
-/

section Independent

variable {E : Fin j → Type*} [∀ k, MeasurableSpace (E k)]
  (ν : ∀ k, Measure (E k)) [∀ k, IsProbabilityMeasure (ν k)]

/-- Product tests include indicators of measurable rectangles. This is
the unnormalized law after the two row coins and final thinning. -/
theorem weighted_arrays (hj : 0 < j) {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hd : a * b = d) {W : ∀ k, E k → Fin n → ℝ} (hm : ∀ k, Measurable (W k))
    (hw : ∀ k x t, |W k x t| ≤ 1) (f : ∀ k, E k → ℝ) (hf : ∀ k, Integrable (f k) (ν k)) :
    let w := fun (x : ∀ k, E k) k => W k (x k)
    let g := fun x => proposal a (w x) * thin a b d (w x) * ∏ k, f k (x k)
    Integrable g (Measure.pi ν) ∧
      (∫ x, g x ∂Measure.pi ν) =
        (∏ k, d * ∫ y, |total (W k y)| * f k y ∂ν k) / B n j a b := by
  letI : ∀ k, MeasureSpace (E k) := fun k => { volume := ν k }
  letI : ∀ k, SigmaFinite (volume : Measure (E k)) :=
    fun k => inferInstanceAs (SigmaFinite (ν k))
  let F := fun (k : Fin j) (x : E k) => d * (|total (W k x)| * f k x)
  have hsum : Continuous (total (n := n)) := continuous_finset_sum _ fun t _ => continuous_apply t
  have hi (k : Fin j) : Integrable (F k) (ν k) := by
    refine Integrable.const_mul (Integrable.bdd_mul (hf k)
      (hsum.abs.measurable.comp (hm k)).aestronglyMeasurable ?_) _
    refine ⟨(n : ℝ), fun x => ?_⟩
    change ‖|total (W k x)|‖ ≤ (n : ℝ)
    rw [Real.norm_eq_abs, abs_abs]
    calc
      _ ≤ ∑ t, |W k x t| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin n, (1 : ℝ) := sum_le_sum fun t _ => hw k x t
      _ = (n : ℝ) := by simp
  intro w g
  have he : g = fun x => (∏ k, F k (x k)) / B n j a b := by
    funext x
    change proposal a (w x) * thin a b d (w x) * _ = _
    rw [(public_thinning hj ha hb hd (w := w x) (fun k => hw k (x k))).2,
      target, div_mul_eq_mul_div, ← prod_mul_distrib]
    simp only [w, F, mul_assoc]
  rw [he, integral_div]
  refine ⟨(Integrable.fin_nat_prod (f := F) hi).div_const _, ?_⟩
  have hp := integral_fin_nat_prod_eq_prod F
  change (∫ x, ∏ k, F k (x k) ∂Measure.pi ν) = ∏ k, ∫ y, F k y ∂ν k at hp
  rw [hp]
  simp only [F, integral_mul_left]

theorem array_marginal (hj : 0 < j) {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hd : a * b = d) {W : ∀ k, E k → Fin n → ℝ} (hm : ∀ k, Measurable (W k))
    (hw : ∀ k x t, |W k x t| ≤ 1) :
    let w := fun (x : ∀ k, E k) k => W k (x k)
    (∫ x, proposal a (w x) * thin a b d (w x) ∂Measure.pi ν) =
      (∏ k, d * ∫ y, |total (W k y)| ∂ν k) / B n j a b := by
  simpa only [prod_const_one, mul_one] using
    (weighted_arrays ν hj ha hb hd hm hw (fun _ _ => 1) (fun _ => integrable_const _)).2

def signCoin (θ x : ℝ) : ℝ := (1 + θ * Real.sign x) / 2

theorem signCoin_bounds {θ : ℝ} (hθ : |θ| ≤ 1) (x : ℝ) :
    signCoin θ x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hθ
  unfold signCoin
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> constructor <;> linarith

theorem signCoin_weight (θ x : ℝ) :
    |x| * signCoin θ x = (|x| + θ * x) / 2 := by
  unfold signCoin
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]
    ring

/-- For the higher-degree branch, the private sign test converts each
absolute moment m to (m + θ g) / 2. No division by m is needed. -/
theorem signed_arrays (hj : 0 < j) {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hd : a * b = d) {W : ∀ k, E k → Fin n → ℝ} (hm : ∀ k, Measurable (W k))
    (hw : ∀ k x t, |W k x t| ≤ 1) {θ : Fin j → ℝ} (hθ : ∀ k, |θ k| ≤ 1) :
    let w := fun (x : ∀ k, E k) k => W k (x k)
    (∫ x, proposal a (w x) * thin a b d (w x) *
      ∏ k, signCoin (θ k) (total (w x k)) ∂Measure.pi ν) =
    (∏ k, d * (((∫ y, |total (W k y)| ∂ν k) +
      θ k * (∫ y, total (W k y) ∂ν k)) / 2)) / B n j a b := by
  let f := fun (k : Fin j) (x : E k) => signCoin (θ k) (total (W k x))
  have hc : Continuous (total (n := n)) := continuous_finset_sum _ fun t _ => continuous_apply t
  have hi (k : Fin j) : Integrable (f k) (ν k) := by
    have hv : Measurable (fun x => total (W k x)) := hc.measurable.comp (hm k)
    have hs : Measurable (fun x => Real.sign (total (W k x))) :=
      Measurable.ite (measurableSet_lt hv measurable_const) measurable_const
        (Measurable.ite (measurableSet_lt measurable_const hv) measurable_const measurable_const)
    have hf : Measurable (f k) :=
      (measurable_const.add (measurable_const.mul hs)).div_const _
    refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
      (Filter.eventually_of_forall fun x => ?_)
    have h : f k x ∈ Set.Icc (0 : ℝ) 1 := signCoin_bounds (hθ k) _
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  refine (weighted_arrays ν hj ha hb hd hm hw f hi).2.trans ?_
  congr 1
  refine prod_congr rfl fun k _ => ?_
  simp only [f, signCoin_weight]
  rw [integral_div, integral_add (cube_integrable (hm k) (hw k) hc.abs)
    ((cube_integrable (hm k) (hw k) hc).const_mul _), integral_mul_left]

end Independent

/-- The remaining finite label average and branch prefactor, for fixed
path moments. The algorithm uses this branch only for j ≥ 2. -/
theorem label_average {ι : Type*} [Fintype ι] (n j : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (d : ℝ) (p m θ g : ι → ℝ) :
    C n a * (2 * b) ^ j *
      (∑ I : Fin j → ι, (∏ k, p (I k)) *
        ((∏ k, d * ((m (I k) + θ (I k) * g (I k)) / 2)) / B n j a b)) =
      ((d * ∑ i, p i * m i) + (d * ∑ i, p i * θ i * g i)) ^ j / (j.factorial : ℝ) := by
  let F := fun i => p i * (d * ((m i + θ i * g i) / 2))
  have hsum : (∑ I : Fin j → ι, ∏ k, F (I k)) = (∑ i, F i) ^ j := by
    rw [← Fintype.prod_sum (fun (_ : Fin j) (i : ι) => F i), prod_const, card_univ,
      Fintype.card_fin]
  have hF : ∑ i, F i = ((d * ∑ i, p i * m i) + (d * ∑ i, p i * θ i * g i)) / 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun i _ => by dsimp [F]; ring
  simp_rw [← mul_div_assoc _ _ (B n j a b), ← prod_mul_distrib]
  rw [← sum_div, hsum, hF, div_pow, mul_pow, B]
  have hc := C_pos n a
  field_simp
  ring

/-! ## Two failed shortcuts -/

/-- Even an exactly centered one-row law can fail the product formula
if two occurrences use the same sample. The law is supported on {-1,u}. -/
theorem reuse_gap {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    let p : Bool → ℝ := fun i => if i then u / (1 + u) else 1 / (1 + u)
    let z : Bool → ℝ := fun i => if i then -1 else u
    (∀ i, 0 ≤ p i ∧ |z i| ≤ 1) ∧ (∑ i, p i) = 1 ∧ (∑ i, p i * z i) = 0 ∧
      (∑ i, p i * |z i|) ^ 2 < ∑ i, p i * (|z i| * |z i|) := by
  intro p z
  have hd : 0 < 1 + u := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact ⟨(one_div_pos.mpr hd).le, (abs_of_pos h0).trans_le h1.le⟩
    · exact ⟨(div_pos h0 hd).le, by norm_num [z]⟩
  · simp only [Fintype.sum_bool, p, Bool.false_eq_true, ↓reduceIte, ← add_div, add_comm u 1]
    exact div_self hd.ne'
  · simp only [Fintype.sum_bool, p, z, Bool.false_eq_true, ↓reduceIte, div_mul_eq_mul_div,
      one_mul, mul_neg_one]
    ring
  · simp only [Fintype.sum_bool, p, z, Bool.false_eq_true, ↓reduceIte, abs_neg, abs_one,
      abs_of_pos h0, mul_one, div_mul_eq_mul_div, one_mul, ← add_div, div_pow]
    rw [div_lt_div_iff (pow_pos hd 2) hd]
    linarith only [mul_pos (mul_pos h0 (sq_pos_of_pos (sub_pos.mpr h1))) hd]

/-- A possible sign array at n = 4, d = 1/8, r = 1/4, γ = 1.
It is the ratio to the proposal that must belong to [0,1]. -/
theorem target_exceeds_one :
    1 < target (1 / 2) (1 / 4) (1 / 8) (fun _ : Fin 1 => fun _ : Fin 4 => 1) := by
  have hc : C 4 (1 / 2) < 2 := by
    have h := C_bound (n := 4) (by decide) 1
    have hs : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Nat.cast_ofNat, hs, one_pow] at h
    exact h.trans_lt ((exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)).trans_eq (by norm_num))
  rw [target_eq (by norm_num) (by norm_num) (by norm_num), one_lt_div (C_pos _ _)]
  norm_num [total, Nat.factorial] at *
  exact hc

end RealProp

/- Kernel dependency audit. -/
#print axioms RealProp.exp_chord
#print axioms RealProp.cosh_chord
#print axioms RealProp.firstCoin_bounds
#print axioms RealProp.correction_bounds
#print axioms RealProp.tilt_normalized
#print axioms RealProp.rejection_series
#print axioms RealProp.corrected_law
#print axioms RealProp.pow_le_factorial_cosh
#print axioms RealProp.product_le_mean_powers
#print axioms RealProp.product_envelope
#print axioms RealProp.proposal_eq
#print axioms RealProp.target_le_proposal
#print axioms RealProp.public_thinning
#print axioms RealProp.manuscript_thinning
#print axioms RealProp.C_bound
#print axioms RealProp.prefix_normalized
#print axioms RealProp.public_subdensity
#print axioms RealProp.weighted_arrays
#print axioms RealProp.array_marginal
#print axioms RealProp.signed_arrays
#print axioms RealProp.label_average
#print axioms RealProp.reuse_gap
#print axioms RealProp.target_exceeds_one
