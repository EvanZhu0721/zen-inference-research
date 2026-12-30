import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-!
# The finite tilted gap

A polynomial dependence on the coordinate bound suffices. The argument uses
the exponential tangent twice at half the argument, then truncates the
second moment before taking a logarithm. All quantities are real.
-/

open Finset Real
open scoped BigOperators

noncomputable section
namespace TiltGap

/-- A scaled tangent remainder. No sign condition on the argument. -/
theorem exp_remainder {x B : ℝ} (hx : |x| ≤ B) :
    x ^ 2 ≤ (B + 2) ^ 2 * (exp x - 1 - x) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hx
  have ht := Real.add_one_le_exp (x / 2)
  have hhalf : |x| ≤ (B + 2) * |exp (x / 2) - 1| := by
    rcases le_total 0 x with hp | hn
    · rw [abs_of_nonneg hp, abs_of_nonneg (show 0 ≤ exp (x / 2) - 1 by linarith)]
      nlinarith [mul_nonneg hB hp]
    · have hneg := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(x / 2)))
        (exp_pos (x / 2)).le
      rw [← exp_add, neg_add_self, exp_zero] at hneg
      have he : exp (x / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      rw [abs_of_nonpos hn, abs_of_nonpos (sub_nonpos.mpr he)]
      rw [abs_of_nonpos hn] at hx
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr he)]
  have hs := pow_le_pow_left (abs_nonneg x) hhalf 2
  rw [sq_abs, mul_pow, sq_abs] at hs
  have he : exp (x / 2) * exp (x / 2) = exp x := by
    rw [← exp_add, add_halves]
  exact hs.trans (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _))

/-- A lower tangent bound on the only interval where we need it. -/
theorem half_le_log_add_one {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a / 2 ≤ log (1 + a) := by
  have h : 0 < 1 + a := by linarith
  have ht := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (inv_pos.mpr h)) h.le
  rw [Real.log_inv, sub_mul, inv_mul_cancel h.ne', one_mul] at ht
  nlinarith [mul_le_mul_of_nonneg_right ha' (Real.log_nonneg (show 1 ≤ 1 + a by linarith))]

variable {Y : Type*} [Fintype Y]

def energy (u : Y → ℝ) : ℝ := ∑ y, (u y) ^ 2

def moment (q u : Y → ℝ) : ℝ := ∑ y, q y * (u y) ^ 2

def mass (q u : Y → ℝ) : ℝ := ∑ y, q y * exp (-u y)

def gap (q u : Y → ℝ) : ℝ := log (mass q u)

def coeff (B δ : ℝ) : ℝ := δ / (2 * (B + 2) ^ 2)

variable {q u : Y → ℝ} {B δ : ℝ}

theorem energy_nonneg (v : Y → ℝ) : 0 ≤ energy v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem coord_le_energy (v : Y → ℝ) (y : Y) : v y ^ 2 ≤ energy v :=
  single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ y)

theorem energy_eq_zero_iff : energy u = 0 ↔ ∀ y, u y = 0 := by
  simp [energy, sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (u y))]

theorem coeff_pos (hB : 0 ≤ B) (hd : 0 < δ) : 0 < coeff B δ :=
  div_pos hd (mul_pos zero_lt_two (pow_pos (by linarith) _))

/-- The weighted form still holds when some letters have zero mass. -/
theorem gap_moment (hq : ∀ y, 0 ≤ q y) (hs : ∑ y, q y = 1)
    (hB : 0 ≤ B) (hu : ∀ y, |u y| ≤ B) (hm : ∑ y, q y * u y ≤ 0) :
    moment q u / (2 * (B + 2) ^ 2) ≤ gap q u := by
  let D := (B + 2) ^ 2
  have hD : 0 < D := pow_pos (by linarith) _
  have h0 : 0 ≤ moment q u := sum_nonneg fun y _ => mul_nonneg (hq y) (sq_nonneg _)
  have h1 : moment q u ≤ D := calc
    _ ≤ ∑ y, q y * D := by
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (hq y)
      rw [← sq_abs]
      exact pow_le_pow_left (abs_nonneg _) (by linarith [hu y]) 2
    _ = D := by rw [← sum_mul, hs, one_mul]
  have h2 : moment q u ≤ (mass q u - 1) * D := calc
    _ ≤ ∑ y, (q y * exp (-u y) - q y + q y * u y) * D := by
      apply sum_le_sum
      intro y _
      have he := exp_remainder (x := -u y) (B := B) (by rw [abs_neg]; exact hu y)
      rw [neg_sq] at he
      exact (mul_le_mul_of_nonneg_left he (hq y)).trans_eq (by dsimp [D]; ring)
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib, sum_sub_distrib, hs]
      exact mul_le_mul_of_nonneg_right (add_le_of_nonpos_right hm) hD.le
  have ha := div_nonneg h0 hD.le
  have ha' := (div_le_one hD).mpr h1
  have hZ : 1 + moment q u / D ≤ mass q u := by
    linarith only [(div_le_iff hD).mpr h2]
  calc
    _ = moment q u / D / 2 := div_mul_eq_div_div_swap _ _ _
    _ ≤ log (1 + moment q u / D) := half_le_log_add_one ha ha'
    _ ≤ _ := Real.log_le_log (by linarith only [ha]) hZ

/-- Explicit constant for the unweighted squared Euclidean norm. -/
theorem gap_lower_bound (hd : 0 < δ) (hq : ∀ y, δ ≤ q y) (hs : ∑ y, q y = 1)
    (hB : 0 ≤ B) (hu : ∀ y, |u y| ≤ B) (hm : ∑ y, q y * u y ≤ 0) :
    coeff B δ * energy u ≤ gap q u := by
  refine le_trans ?_ (gap_moment (fun y => hd.le.trans (hq y)) hs hB hu hm)
  rw [coeff, div_mul_eq_mul_div, energy, mul_sum]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hq y) (sq_nonneg _))
    (mul_nonneg zero_le_two (sq_nonneg _))

theorem inhabited_of_sum_one (hs : ∑ y, q y = 1) : Nonempty Y := by
  cases isEmpty_or_nonempty Y with
  | inl h => simp at hs
  | inr h => exact h

/-- The constant is chosen before the column. -/
theorem uniform_gap (hq : ∀ y, 0 < q y) (hs : ∑ y, q y = 1) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Y → ℝ, (∀ y, |v y| ≤ B) →
      (∑ y, q y * v y ≤ 0) → c * energy v ≤ gap q v := by
  haveI := inhabited_of_sum_one hs
  obtain ⟨i, _, hi⟩ := exists_min_image univ q univ_nonempty
  exact ⟨coeff B (q i), coeff_pos hB (hq i), fun _ =>
    gap_lower_bound (hq i) (fun y => hi y (mem_univ _)) hs hB⟩

/-- On a finite alphabet the equality test needs no supplied bound. -/
theorem gap_eq_zero_iff (hq : ∀ y, 0 < q y) (hs : ∑ y, q y = 1)
    (hm : ∑ y, q y * u y ≤ 0) :
    gap q u = 0 ↔ ∀ y, u y = 0 := by
  constructor
  · intro hz
    haveI := inhabited_of_sum_one hs
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun y => |u y|) univ_nonempty
    obtain ⟨c, hc, hl⟩ := uniform_gap hq hs (abs_nonneg (u i))
    have h := hl u (fun y => hi y (mem_univ _)) hm
    rw [hz] at h
    apply energy_eq_zero_iff.mp
    exact le_antisymm (nonpos_of_mul_nonpos_right h hc) (energy_nonneg _)
  · intro hz
    simp [gap, mass, hz, hs]

/-! ## A fixed positive channel

The proofs need positive entries but do not require the rows to sum to one.
The product representation below identifies the log-coordinate definitions
with the geometric affinity, including at zero row weights.
-/

variable {I : Type*} [Fintype I]

def Simplex (w : I → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def mix (a w : I → ℝ) (t : ℝ) (i : I) : ℝ := (1 - t) * a i + t * w i

def score (P : I → Y → ℝ) (w : I → ℝ) (y : Y) : ℝ :=
  ∑ i, w i * log (P i y)

def Z (P : I → Y → ℝ) (w : I → ℝ) : ℝ := ∑ y, exp (score P w y)

def b (P : I → Y → ℝ) (w : I → ℝ) : ℝ := -log (Z P w)

def Q (P : I → Y → ℝ) (a : I → ℝ) (y : Y) : ℝ := exp (b P a) * exp (score P a y)

def U (P : I → Y → ℝ) (a : I → ℝ) (h : ℝ) (i : I) (y : Y) : ℝ :=
  log (Q P a y / P i y) - h

def A (P : I → Y → ℝ) (a : I → ℝ) (h : ℝ) (w : I → ℝ) (y : Y) : ℝ :=
  ∑ i, w i * U P a h i y

def Maximizes (P : I → Y → ℝ) (a : I → ℝ) : Prop :=
  Simplex a ∧ ∀ w, Simplex w → b P w ≤ b P a

variable {P : I → Y → ℝ} {a w : I → ℝ} {h : ℝ}

theorem mix_mem (ha : Simplex a) (hw : Simplex w) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Simplex (mix a w t) := by
  constructor
  · exact fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (ha.1 i))
      (mul_nonneg ht (hw.1 i))
  · simp [mix, sum_add_distrib, ← mul_sum, ha.2, hw.2]

@[simp] theorem mix_zero (a w : I → ℝ) : mix a w 0 = a := by
  funext i
  simp [mix]

theorem score_mix (P : I → Y → ℝ) (a w : I → ℝ) (t : ℝ) (y : Y) :
    score P (mix a w t) y = (1 - t) * score P a y + t * score P w y := by
  simp only [score, mix, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]

theorem exp_score (hP : ∀ i y, 0 < P i y) (w : I → ℝ) (y : Y) :
    exp (score P w y) = ∏ i, (P i y) ^ (w i) := by
  rw [score, Real.exp_sum]
  apply prod_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (hP i y), mul_comm]

theorem b_geometric (hP : ∀ i y, 0 < P i y) (w : I → ℝ) :
    b P w = -log (∑ y, ∏ i, (P i y) ^ (w i)) := by
  simp only [b, Z, exp_score hP]

theorem Q_geometric (hP : ∀ i y, 0 < P i y) (a : I → ℝ) (y : Y) :
    Q P a y = exp (b P a) * ∏ i, (P i y) ^ (a i) := by rw [Q, exp_score hP]

theorem Q_pos (P : I → Y → ℝ) (a : I → ℝ) (y : Y) : 0 < Q P a y :=
  mul_pos (exp_pos _) (exp_pos _)

theorem A_formula (hP : ∀ i y, 0 < P i y) (a : I → ℝ) (h : ℝ)
    (hw : Simplex w) (y : Y) :
    A P a h w y = b P a - h + (score P a y - score P w y) := by
  have hu (i : I) : U P a h i y = (b P a + score P a y - h) - log (P i y) := by
    rw [U, log_div (Q_pos P a y).ne' (hP i y).ne', Q, ← exp_add, log_exp]
    ring
  simp only [A, hu, mul_sub, sum_sub_distrib, ← sum_mul, hw.2, one_mul]
  unfold score
  ring

theorem reweight (hP : ∀ i y, 0 < P i y) (a : I → ℝ) (h : ℝ)
    (hw : Simplex w) (y : Y) :
    Q P a y * exp (-A P a h w y) = exp h * exp (score P w y) := by
  rw [A_formula hP a h hw, Q, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  ring

open scoped Classical

def vertex (j : I) (i : I) : ℝ := if i = j then 1 else 0

theorem vertex_mem (j : I) : Simplex (vertex j) := by
  constructor
  · intro i
    dsimp [vertex]
    split <;> norm_num
  · simp [vertex]

section PositiveAlphabet
variable [Nonempty Y]

theorem Z_pos (P : I → Y → ℝ) (w : I → ℝ) : 0 < Z P w :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem Q_sum (P : I → Y → ℝ) (a : I → ℝ) : ∑ y, Q P a y = 1 := by
  unfold Q
  rw [← mul_sum, b, exp_neg, exp_log (Z_pos P a)]
  exact inv_mul_cancel (Z_pos P a).ne'

/-- The exact log moment identity holds even away from the maximizing tilt. -/
theorem gap_identity (hP : ∀ i y, 0 < P i y) (a : I → ℝ) (h : ℝ) (hw : Simplex w) :
    gap (Q P a) (A P a h w) = h - b P w := by
  simp only [gap, mass, reweight hP a h hw, ← mul_sum]
  change log (exp h * Z P w) = h - -log (Z P w)
  rw [log_mul (exp_pos _).ne' (Z_pos P w).ne', log_exp, sub_neg_eq_add]

/-- Differentiate through the finite sum on the whole real line at zero.
Only the comparison to feasible points will be one-sided. -/
theorem b_direction (P : I → Y → ℝ) (a w : I → ℝ) :
    HasDerivAt (fun t => b P (mix a w t))
      (∑ y, Q P a y * (score P a y - score P w y)) 0 := by
  have hterm (y : Y) : HasDerivAt (fun t => exp (score P (mix a w t) y))
      (exp (score P a y) * (score P w y - score P a y)) 0 := by
    have ht := hasDerivAt_id' (0 : ℝ)
    have hd := (((ht.const_sub 1).mul_const (score P a y)).add
      (ht.mul_const (score P w y))).exp
    simp only [score_mix]
    simpa only [sub_zero, one_mul, zero_mul, add_zero, neg_mul, neg_add_eq_sub] using hd
  have hz : HasDerivAt (fun t => Z P (mix a w t))
      (∑ y, exp (score P a y) * (score P w y - score P a y)) 0 :=
    HasDerivAt.sum (fun y _ => hterm y)
  have hd := (hz.log (Z_pos _ _).ne').neg
  rw [mix_zero, sum_div, ← sum_neg_distrib] at hd
  convert hd using 1
  apply sum_congr rfl
  intro y _
  rw [Q, b, exp_neg, exp_log (Z_pos P a), div_eq_mul_inv]
  ring

theorem direction_nonpos (ha : Maximizes P a) (hw : Simplex w) :
    ∑ y, Q P a y * (score P a y - score P w y) ≤ 0 := by
  apply le_of_tendsto (b_direction P a w).tendsto_slope_zero_right
  have he : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsWithin_Ioi ⟨le_rfl, zero_lt_one⟩
  apply he.mono
  intro t ht
  rw [zero_add, mix_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    (sub_nonpos.mpr (ha.2 _ (mix_mem ha.1 hw ht.1.le ht.2)))

theorem mean_le (hP : ∀ i y, 0 < P i y) (ha : Maximizes P a)
    (hw : Simplex w) (h : ℝ) :
    ∑ y, Q P a y * A P a h w y ≤ b P a - h := by
  simp only [A_formula hP a h hw, mul_add, sum_add_distrib, ← sum_mul, Q_sum, one_mul]
  exact add_le_of_nonpos_right (direction_nonpos ha hw)

theorem row_mean_le (hP : ∀ i y, 0 < P i y) (ha : Maximizes P a) (h : ℝ) (i : I) :
    ∑ y, Q P a y * U P a h i y ≤ b P a - h := by
  simpa [A, vertex] using mean_le hP ha (vertex_mem i) h

theorem A_bound (hw : Simplex w) (hU : ∀ i y, |U P a h i y| ≤ B) (y : Y) :
    |A P a h w y| ≤ B := calc
  _ ≤ ∑ i, |w i * U P a h i y| := abs_sum_le_sum_abs _ _
  _ ≤ ∑ i, w i * B := by
    apply sum_le_sum
    intro i _
    rw [abs_mul, abs_of_nonneg (hw.1 i)]
    exact mul_le_mul_of_nonneg_left (hU i y) (hw.1 i)
  _ = _ := by rw [← sum_mul, hw.2, one_mul]

/-- Equation (2), with directly usable parameters for any positive channel. -/
theorem channel_bound (hP : ∀ i y, 0 < P i y) (ha : Maximizes P a)
    (hh : b P a ≤ h) (hB : 0 ≤ B) (hU : ∀ i y, |U P a h i y| ≤ B)
    (hd : 0 < δ) (hq : ∀ y, δ ≤ Q P a y) (hw : Simplex w) :
    coeff B δ * energy (A P a h w) ≤ h - b P w := by
  rw [← gap_identity hP a h hw]
  exact gap_lower_bound hd hq (Q_sum P a) hB (A_bound hw hU)
    ((mean_le hP ha hw h).trans (sub_nonpos.mpr hh))

/-- This includes experiments strictly below the global optimum. -/
theorem optimal_iff_zero (hP : ∀ i y, 0 < P i y) (ha : Maximizes P a)
    (hh : b P a ≤ h) (hw : Simplex w) :
    b P w = h ↔ ∀ y, A P a h w y = 0 := by
  have hm := (mean_le hP ha hw h).trans (sub_nonpos.mpr hh)
  rw [← gap_eq_zero_iff (Q_pos P a) (Q_sum P a) hm, gap_identity hP a h hw,
    sub_eq_zero, eq_comm]

/-- Local optimizers may differ, but their tilted laws coincide. -/
theorem unique_tilt (hP : ∀ i y, 0 < P i y) (ha : Maximizes P a)
    (hw : Simplex w) (he : b P w = b P a) : Q P w = Q P a := by
  have hz := (optimal_iff_zero hP ha le_rfl hw).mp he
  funext y
  have hr := reweight hP a (b P a) hw y
  rw [hz y, neg_zero, exp_zero, mul_one] at hr
  exact (show Q P w y = exp (b P a) * exp (score P w y) by rw [Q, he]).trans hr.symm

theorem channel_uniform (hP : ∀ i y, 0 < P i y) (ha : Maximizes P a)
    (hh : b P a ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ w, Simplex w → c * energy (A P a h w) ≤ h - b P w := by
  haveI := inhabited_of_sum_one ha.1.2
  obtain ⟨p, _, hp⟩ := exists_max_image univ (fun p : I × Y => |U P a h p.1 p.2|)
    univ_nonempty
  obtain ⟨z, _, hz⟩ := exists_min_image univ (Q P a) univ_nonempty
  exact ⟨_, coeff_pos (abs_nonneg (U P a h p.1 p.2)) (Q_pos P a z), fun _ =>
    channel_bound hP ha hh (abs_nonneg _) (fun i y => hp (i, y) (mem_univ _))
      (Q_pos P a z) (fun y => hz y (mem_univ _))⟩

/-- One constant for a finite menu, allowing a different alphabet per experiment. -/
theorem menu_uniform {K : Type*} [Fintype K] [Nonempty K] {L : K → Type*}
    [∀ k, Fintype (L k)] [∀ k, Nonempty (L k)]
    {M : ∀ k, I → L k → ℝ} {a : K → I → ℝ}
    (hM : ∀ k i y, 0 < M k i y) (ha : ∀ k, Maximizes (M k) (a k))
    (hh : ∀ k, b (M k) (a k) ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ k w, Simplex w →
      c * energy (A (M k) (a k) h w) ≤ h - b (M k) w := by
  choose c hc hl using fun k => channel_uniform (hM k) (ha k) (hh k)
  obtain ⟨k, _, hk⟩ := exists_min_image univ c univ_nonempty
  refine ⟨c k, hc k, fun j w hw => ?_⟩
  exact (mul_le_mul_of_nonneg_right (hk j (mem_univ _)) (energy_nonneg _)).trans (hl j w hw)

/-! ## Attainment on the row simplex -/

theorem Simplex.le_one (hw : Simplex w) (i : I) : w i ≤ 1 :=
  (single_le_sum (fun j _ => hw.1 j) (mem_univ i)).trans_eq hw.2

theorem simplex_compact (I : Type*) [Fintype I] :
    IsCompact {w : I → ℝ | Simplex w} := by
  have hc : IsCompact (Set.univ.pi (fun _ : I => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  apply hc.of_isClosed_subset
  · have he : {w : I → ℝ | Simplex w} =
        (⋂ i : I, {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
      ext w
      simp [Simplex]
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)
  · intro w hw i _
    exact ⟨hw.1 i, Simplex.le_one hw i⟩

theorem exists_maximizer [Nonempty I] (P : I → Y → ℝ) :
    ∃ a, Maximizes P a := by
  have hs (y : Y) : Continuous (fun w => score P w y) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
  have hz : Continuous (Z P) := continuous_finset_sum _ fun y _ => (hs y).rexp
  have hb : Continuous (b P) := (hz.log (fun w => (Z_pos P w).ne')).neg
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a, ha, hmax⟩ := (simplex_compact I).exists_isMaxOn
    ⟨vertex i, vertex_mem i⟩ hb.continuousOn
  exact ⟨a, ha, fun _ hw => hmax hw⟩

/-- The local choices and the common upper bound used by `menu_uniform`
can be taken at actual optimizers, even with varying alphabet types. -/
theorem exists_menu_optimum [Nonempty I] {K : Type*} [Fintype K] [Nonempty K]
    {L : K → Type*} [∀ k, Fintype (L k)] [∀ k, Nonempty (L k)]
    (M : ∀ k, I → L k → ℝ) :
    ∃ (a : K → I → ℝ) (h : ℝ), (∀ k, Maximizes (M k) (a k)) ∧
      (∀ k w, Simplex w → b (M k) w ≤ h) ∧ (∃ k, b (M k) (a k) = h) := by
  choose a ha using fun k => exists_maximizer (M k)
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun l => b (M l) (a l)) univ_nonempty
  exact ⟨a, b (M k) (a k), ha,
    fun l w hw => ((ha l).2 w hw).trans (hk l (mem_univ _)), k, rfl⟩

/-- Every row used by a local maximizer saturates its first-order inequality. -/
theorem row_mean_on_support (hP : ∀ i y, 0 < P i y) (ha : Maximizes P a)
    (h : ℝ) (i : I) (hi : 0 < a i) :
    ∑ y, Q P a y * U P a h i y = b P a - h := by
  let d := fun j => b P a - h - ∑ y, Q P a y * U P a h j y
  have hn (j : I) : 0 ≤ a j * d j :=
    mul_nonneg (ha.1.1 j) (sub_nonneg.mpr (row_mean_le hP ha h j))
  have he : ∑ j, a j * d j = 0 := by
    simp only [d, mul_sub, sum_sub_distrib, ← sum_mul, ha.1.2, one_mul, mul_sum]
    rw [sum_comm]
    have hh (y : Y) : ∑ j, a j * (Q P a y * U P a h j y) =
        Q P a y * (b P a - h) := calc
      _ = Q P a y * A P a h a y := by
        simp only [A, mul_sum, mul_left_comm]
      _ = _ := by rw [A_formula hP a h ha.1, sub_self, add_zero]
    simp only [hh, ← sum_mul, Q_sum, one_mul, sub_self]
  have hi0 := (sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp he i (mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hi0).resolve_left hi.ne')).symm

end PositiveAlphabet

/-! ## The finite image test in equation (4)

Here `v j` is already the image of vertex `j`. Both endpoints in the
segment test range over the full convex hull, including its boundary.
-/

variable {J : Type*} [Fintype J] {v : J → Y → ℝ}

def blend (v : J → Y → ℝ) (p : J → ℝ) (y : Y) : ℝ := ∑ j, p j * v j y

def pair (z x : Y → ℝ) : ℝ := ∑ y, z y * x y

/-- If zero is strictly between two points of the hull, the latter endpoint
is zero (hence so is the former). This allows zero as an extreme point. -/
def NoSegment (v : J → Y → ℝ) : Prop :=
  ∀ p r, Simplex p → Simplex r → ∀ t : ℝ, 0 < t → t < 1 →
    mix (blend v p) (blend v r) t = 0 → blend v r = 0

def PositiveDirection (v : J → Y → ℝ) : Prop :=
  ∃ z : Y → ℝ, ∀ j, v j ≠ 0 → 0 < pair z (v j)

def DiagonalBound (v : J → Y → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p, Simplex p →
    ∑ j, p j ^ 2 * energy (v j) ≤ C * energy (blend v p)

/-- Equivalence with the literal strict, nonconstant segment test. -/
theorem noSegment_iff_no_crossing :
    NoSegment v ↔ ¬ ∃ p r t, Simplex p ∧ Simplex r ∧ (0 : ℝ) < t ∧ t < 1 ∧
      blend v p ≠ blend v r ∧ mix (blend v p) (blend v r) t = 0 := by
  constructor
  · rintro hv ⟨p, r, t, hp, hr, ht, ht', hne, hz⟩
    have h0 := hv p r hp hr t ht ht' hz
    apply hne
    rw [h0] at hz ⊢
    funext y
    have hy := congrFun hz y
    simp only [mix, Pi.zero_apply, mul_zero, add_zero] at hy
    exact (mul_eq_zero.mp hy).resolve_left (sub_pos.mpr ht').ne'
  · intro hv p r hp hr t ht ht' hz
    have he : blend v p = blend v r := by
      by_contra hne
      exact hv ⟨p, r, t, hp, hr, ht, ht', hne, hz⟩
    rw [he] at hz
    funext y
    have hy := congrFun hz y
    simp only [mix, Pi.zero_apply] at hy
    change blend v r y = 0
    linarith

theorem blend_vertex (v : J → Y → ℝ) (j : J) : blend v (vertex j) = v j := by
  funext y
  simp [blend, vertex]

theorem blend_mix (v : J → Y → ℝ) (p r : J → ℝ) (t : ℝ) :
    blend v (mix p r t) = mix (blend v p) (blend v r) t := by
  funext y
  simp only [blend, mix, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]

/-- Extract half the mass of a chosen vertex. This remains a strict mixture
even if that vertex had weight one. -/
theorem split_vertex {p : J → ℝ} (hp : Simplex p) {j : J} (hj : 0 < p j) :
    ∃ r t, Simplex r ∧ 0 < t ∧ t < 1 ∧ mix r (vertex j) t = p := by
  let t := p j / 2
  have ht : 0 < t := half_pos hj
  have ht1 : t < 1 := by dsimp [t]; linarith [hp.le_one j]
  have hd := sub_pos.mpr ht1
  let r := fun i => (p i - t * vertex j i) / (1 - t)
  refine ⟨r, t, ⟨?_, ?_⟩, ht, ht1, ?_⟩
  · intro i
    apply div_nonneg _ hd.le
    by_cases he : i = j
    · simp only [he, vertex, if_true, t, mul_one]
      linarith
    · simpa [vertex, he] using hp.1 i
  · dsimp [r]
    rw [← sum_div, sum_sub_distrib, ← mul_sum, hp.2, (vertex_mem j).2, mul_one, div_self hd.ne']
  · funext i
    dsimp [mix, r]
    rw [mul_div_cancel₀ _ hd.ne', sub_add_cancel]

theorem NoSegment.support (hv : NoSegment v) {p : J → ℝ} (hp : Simplex p)
    (hz : blend v p = 0) {j : J} (hj : 0 < p j) : v j = 0 := by
  obtain ⟨r, t, hr, ht, ht', hm⟩ := split_vertex hp hj
  have hseg : mix (blend v r) (blend v (vertex j)) t = 0 := by
    rw [← blend_mix, hm, hz]
  exact (blend_vertex v j).symm.trans (hv r _ hr (vertex_mem j) t ht ht' hseg)

/-- The simplex face supported on nonzero images. It can be empty. -/
def active (v : J → Y → ℝ) : Set (J → ℝ) :=
  {p | Simplex p ∧ ∀ j, v j = 0 → p j = 0}

theorem active_compact (v : J → Y → ℝ) : IsCompact (active v) := by
  have he : active v = {p : J → ℝ | Simplex p} ∩
      ⋂ j, ⋂ (_ : v j = 0), {p : J → ℝ | p j = 0} := by
    ext p
    simp [active]
  rw [he]
  exact (simplex_compact J).inter_right
    (isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply j) continuous_const)

theorem active_vertex {j : J} (hj : v j ≠ 0) : vertex j ∈ active v := by
  refine ⟨vertex_mem j, fun i hi => ?_⟩
  have hne : i ≠ j := fun he => hj (he ▸ hi)
  simp [vertex, hne]

theorem active_mix {p r : J → ℝ} (hp : p ∈ active v) (hr : r ∈ active v)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : mix p r t ∈ active v := by
  refine ⟨mix_mem hp.1 hr.1 ht ht', fun i hi => ?_⟩
  simp [mix, hp.2 i hi, hr.2 i hi]

theorem NoSegment.active_pos (hv : NoSegment v) {p : J → ℝ} (hp : p ∈ active v) :
    0 < energy (blend v p) := by
  refine lt_of_le_of_ne (energy_nonneg _) ?_
  intro he
  have hz : blend v p = 0 := funext (energy_eq_zero_iff.mp he.symm)
  have hp0 (j : J) : p j = 0 := by
    by_contra hj
    exact hj (hp.2 j (hv.support hp.1 hz (lt_of_le_of_ne (hp.1.1 j) (Ne.symm hj))))
  have hs := hp.1.2
  simp [hp0] at hs

theorem energy_direction (z x : Y → ℝ) :
    HasDerivAt (fun t => energy (mix z x t)) (2 * (pair z x - energy z)) 0 := by
  have hd (y : Y) : HasDerivAt (fun t => (mix z x t y) ^ 2)
      (2 * (z y * x y - (z y) ^ 2)) 0 := by
    have ht := hasDerivAt_id' (0 : ℝ)
    have ha := (((ht.const_sub 1).mul_const (z y)).add (ht.mul_const (x y))).pow 2
    convert ha using 1
    norm_num
    ring
  rw [pair, energy, ← sum_sub_distrib, mul_sum]
  exact HasDerivAt.sum (fun y _ => hd y)

theorem nearest_pair {z x : Y → ℝ}
    (hmin : ∀ t : ℝ, 0 < t → t ≤ 1 → energy z ≤ energy (mix z x t)) :
    energy z ≤ pair z x := by
  have hd : 0 ≤ 2 * (pair z x - energy z) := by
    apply ge_of_tendsto (energy_direction z x).tendsto_slope_zero_right
    have he : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioc (0 : ℝ) 1 :=
      Ioc_mem_nhdsWithin_Ioi ⟨le_rfl, zero_lt_one⟩
    apply he.mono
    intro t ht
    rw [zero_add, mix_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hmin t ht.1 ht.2))
  linarith

/-- Minimize squared norm over the nonzero images' hull. The nearest
point itself is a strict separating direction. -/
theorem NoSegment.direction (hv : NoSegment v) : PositiveDirection v := by
  by_cases h : (active v).Nonempty
  · have hc : Continuous (fun p => energy (blend v p)) := by
      apply continuous_finset_sum
      intro y _
      exact (continuous_finset_sum _ fun j _ =>
        (continuous_apply j).mul (continuous_const (y := v j y))).pow 2
    obtain ⟨p, hp, hmin⟩ := (active_compact v).exists_isMinOn h hc.continuousOn
    refine ⟨blend v p, fun j hj => (hv.active_pos hp).trans_le (nearest_pair ?_)⟩
    intro t ht ht'
    have hm : energy (blend v p) ≤ energy (blend v (mix p (vertex j) t)) :=
      hmin (active_mix hp (active_vertex hj) ht.le ht')
    simpa only [blend_mix, blend_vertex] using hm
  · exact ⟨0, fun _ hj => (h ⟨_, active_vertex hj⟩).elim⟩

theorem pair_blend (z : Y → ℝ) (v : J → Y → ℝ) (p : J → ℝ) :
    pair z (blend v p) = ∑ j, p j * pair z (v j) := by
  simp only [pair, blend, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

theorem sum_sq_le_sq_sum {x : J → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∑ j, x j ^ 2 ≤ (∑ j, x j) ^ 2 := by
  simp only [sq]
  rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (single_le_sum (fun i _ => hx i) (mem_univ j)) (hx j)

/-- A supplied direction gives an explicit bound for every nonnegative
mixture, with no normalization requirement. -/
theorem direction_bound {z : Y → ℝ} (hz : ∀ j, v j ≠ 0 → 0 < pair z (v j))
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) :
    ∑ j, p j ^ 2 * energy (v j) ≤
      ((∑ j, energy (v j) / pair z (v j) ^ 2) * energy z) * energy (blend v p) := by
  let R := ∑ j, energy (v j) / pair z (v j) ^ 2
  have hn (j : J) : 0 ≤ energy (v j) / pair z (v j) ^ 2 :=
    div_nonneg (energy_nonneg _) (sq_nonneg _)
  have hR : 0 ≤ R := sum_nonneg fun j _ => hn j
  have hv (j : J) : energy (v j) ≤ R * pair z (v j) ^ 2 := by
    by_cases he : v j = 0
    · rw [he, show energy (0 : Y → ℝ) = 0 from energy_eq_zero_iff.mpr fun _ => rfl]
      exact mul_nonneg hR (sq_nonneg _)
    · exact (div_le_iff (pow_pos (hz j he) _)).mp
        (single_le_sum (fun i _ => hn i) (mem_univ j))
  have hx (j : J) : 0 ≤ p j * pair z (v j) := by
    by_cases he : v j = 0
    · simp [he, pair]
    · exact mul_nonneg (hp j) (hz j he).le
  calc
    _ ≤ ∑ j, R * (p j * pair z (v j)) ^ 2 := by
      apply sum_le_sum
      intro j _
      rw [mul_pow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hv j) (sq_nonneg _)
    _ ≤ R * pair z (blend v p) ^ 2 := by
      rw [← mul_sum, pair_blend]
      exact mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum hx) hR
    _ ≤ R * (energy z * energy (blend v p)) :=
      mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ z (blend v p)) hR
    _ = _ := (mul_assoc _ _ _).symm

theorem PositiveDirection.bound (hv : PositiveDirection v) : DiagonalBound v := by
  obtain ⟨z, hz⟩ := hv
  let C := (∑ j, energy (v j) / pair z (v j) ^ 2) * energy z
  have hn : 0 ≤ C := mul_nonneg
    (sum_nonneg fun _ _ => div_nonneg (energy_nonneg _) (sq_nonneg _)) (energy_nonneg _)
  refine ⟨C + 1, by linarith, fun p hp => (direction_bound hz p hp.1).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (energy_nonneg _)

/-- Any segment through zero gives an obstruction, even if its endpoints
are mixtures rather than original vertices. -/
theorem DiagonalBound.noSegment (hv : DiagonalBound v) : NoSegment v := by
  obtain ⟨C, _, hC⟩ := hv
  intro p r hp hr t ht ht' hz
  have h := hC _ (mix_mem hp hr ht.le ht'.le)
  rw [blend_mix, hz, show energy (0 : Y → ℝ) = 0 from energy_eq_zero_iff.mpr fun _ => rfl,
    mul_zero] at h
  have hn (j : J) : 0 ≤ mix p r t j ^ 2 * energy (v j) :=
    mul_nonneg (sq_nonneg _) (energy_nonneg _)
  have hs := (sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp
    (le_antisymm h (sum_nonneg fun j _ => hn j))
  funext y
  apply sum_eq_zero
  intro j hj
  by_cases he : r j = 0
  · rw [he, zero_mul]
  have hm : 0 < mix p r t j :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) (hp.1 j))
      (mul_pos ht (lt_of_le_of_ne (hr.1 j) (Ne.symm he)))
  have h0 := (mul_eq_zero.mp (hs j hj)).resolve_left (pow_pos hm 2).ne'
  rw [energy_eq_zero_iff.mp h0 y, mul_zero]

theorem noSegment_iff_direction : NoSegment v ↔ PositiveDirection v :=
  ⟨NoSegment.direction, fun h => h.bound.noSegment⟩

theorem noSegment_iff_bound : NoSegment v ↔ DiagonalBound v :=
  ⟨fun h => h.direction.bound, DiagonalBound.noSegment⟩

/-! ## Applying the finite image test to the channels -/

theorem A_blend (P : I → Y → ℝ) (a : I → ℝ) (h : ℝ) (V : J → I → ℝ) (p : J → ℝ) :
    A P a h (blend V p) = blend (fun j => A P a h (V j)) p := by
  funext y
  simp only [A, blend, sum_mul, mul_assoc, mul_sum]
  rw [sum_comm]

/-- Equation (4), including uniformity and its converse. -/
theorem menu_iff_bound {K : Type*} [Fintype K] [Nonempty K] {L : K → Type*}
    [∀ k, Fintype (L k)] (M : ∀ k, I → L k → ℝ) (a : K → I → ℝ)
    (h : ℝ) (V : J → I → ℝ) :
    (∀ k, NoSegment (fun j => A (M k) (a k) h (V j))) ↔
    ∃ C : ℝ, 0 < C ∧ ∀ k p, Simplex p →
      ∑ j, p j ^ 2 * energy (A (M k) (a k) h (V j)) ≤
        C * energy (A (M k) (a k) h (blend V p)) := by
  simp only [A_blend]
  constructor
  · intro hv
    have ht := fun k => (hv k).direction.bound
    unfold DiagonalBound at ht
    choose C hC hb using ht
    obtain ⟨k, _, hk⟩ := exists_max_image univ C univ_nonempty
    exact ⟨C k, hC k, fun l p hp => (hb l p hp).trans
      (mul_le_mul_of_nonneg_right (hk l (mem_univ _)) (energy_nonneg _))⟩
  · rintro ⟨C, hC, hb⟩ k
    exact DiagonalBound.noSegment ⟨C, hC, hb k⟩

def matrixEnergy (P : I → Y → ℝ) (a : I → ℝ) (h : ℝ) : ℝ :=
  ∑ y, energy (fun i => U P a h i y)

theorem image_comparison (P : I → Y → ℝ) (a : I → ℝ) (h : ℝ) (x w : I → ℝ) :
    energy (A P a h x) ≤ 2 * (energy (A P a h w) + matrixEnergy P a h * energy (w - x)) := by
  have hc (y : Y) : (A P a h w y - A P a h x y) ^ 2 ≤
      energy (fun i => U P a h i y) * energy (w - x) := by
    rw [mul_comm]
    have hsub : A P a h w y - A P a h x y = pair (w - x) (fun i => U P a h i y) := by
      simp only [A, pair, Pi.sub_apply, sub_mul, sum_sub_distrib]
    rw [hsub]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  unfold matrixEnergy
  rw [sum_mul, energy, energy, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro y _
  nlinarith only [hc y, sq_nonneg (2 * A P a h w y - A P a h x y)]

/-- The absorption just after (7). The vertices need only pass the image test.
The constant is independent of both optimizing variables and the letter. -/
theorem residual_absorption [Nonempty Y] (hP : ∀ i y, 0 < P i y)
    (ha : Maximizes P a) (hh : b P a ≤ h) {V : J → I → ℝ}
    (hv : NoSegment (fun j => A P a h (V j))) :
    ∃ R : ℝ, 0 < R ∧ ∀ w p y, Simplex w → Simplex p →
      ∑ j, p j ^ 2 * (A P a h (V j) y) ^ 2 ≤
        R * (h - b P w + energy (w - blend V p)) := by
  obtain ⟨c, hc, hg⟩ := channel_uniform hP ha hh
  obtain ⟨C, hC, hd⟩ := hv.direction.bound
  let F := matrixEnergy P a h
  let R := max (1 / c) F
  have hR : 0 < R := (one_div_pos.mpr hc).trans_le (le_max_left _ _)
  refine ⟨C * (2 * R), mul_pos hC (mul_pos zero_lt_two hR), ?_⟩
  intro w p y hw hp
  have hgap : energy (A P a h w) ≤ R * (h - b P w) := calc
    _ ≤ (1 / c) * (h - b P w) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff hc, mul_comm]
      exact hg w hw
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sub_nonneg.mpr ((ha.2 w hw).trans hh))
  have hdiag := hd p hp
  rw [← A_blend] at hdiag
  calc
    _ ≤ ∑ j, p j ^ 2 * energy (A P a h (V j)) := by
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (coord_le_energy _ y) (sq_nonneg _)
    _ ≤ C * energy (A P a h (blend V p)) := hdiag
    _ ≤ C * (2 * (energy (A P a h w) + F * energy (w - blend V p))) :=
      mul_le_mul_of_nonneg_left (image_comparison P a h _ w) hC.le
    _ ≤ C * (2 * (R * (h - b P w) + R * energy (w - blend V p))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add hgap (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (energy_nonneg _))) zero_le_two) hC.le
    _ = _ := by ring

/-- Uniform absorption in the finite menu. -/
theorem menu_absorption {K : Type*} [Fintype K] [Nonempty K] {L : K → Type*}
    [∀ k, Fintype (L k)] [∀ k, Nonempty (L k)]
    {M : ∀ k, I → L k → ℝ} {a : K → I → ℝ} {V : J → I → ℝ}
    (hM : ∀ k i y, 0 < M k i y) (ha : ∀ k, Maximizes (M k) (a k))
    (hh : ∀ k, b (M k) (a k) ≤ h)
    (hv : ∀ k, NoSegment (fun j => A (M k) (a k) h (V j))) :
    ∃ R : ℝ, 0 < R ∧ ∀ k w p y, Simplex w → Simplex p →
      ∑ j, p j ^ 2 * (A (M k) (a k) h (V j) y) ^ 2 ≤
        R * (h - b (M k) w + energy (w - blend V p)) := by
  choose R hR hr using fun k => residual_absorption (hM k) (ha k) (hh k) (hv k)
  obtain ⟨k, _, hk⟩ := exists_max_image univ R univ_nonempty
  refine ⟨R k, hR k, fun l w p y hw hp => (hr l w p y hw hp).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hk l (mem_univ _))
    (add_nonneg (sub_nonneg.mpr (((ha l).2 w hw).trans (hh l))) (energy_nonneg _))

/-! ## Failure modes of the abstract gap lemma -/

/-- A letter of mass zero can hide a nonzero coordinate. -/
theorem zero_weight_counterexample :
    ∃ q u : Bool → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
      (∑ i, q i * u i ≤ 0) ∧ gap q u = 0 ∧ u false ≠ 0 := by
  let q : Bool → ℝ := fun i => if i then 1 else 0
  let u : Bool → ℝ := fun i => if i then 0 else 1
  refine ⟨q, u, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> simp [q]
  all_goals simp [q, u, gap, mass, Fintype.sum_bool]

/-- With positive normalized weights, the exact zero test fails if the
mean may be positive. The two exponentials are 1/2 and 3/2. -/
theorem positive_mean_counterexample :
    ∃ q u : Bool → ℝ, (∀ i, 0 < q i) ∧ (∑ i, q i = 1) ∧
      (0 < ∑ i, q i * u i) ∧ gap q u = 0 ∧ u true ≠ 0 := by
  let q : Bool → ℝ := fun _ => 1 / 2
  let u : Bool → ℝ := fun i => -log (if i then 1 / 2 else 3 / 2)
  have hq (i : Bool) : 0 < q i := by norm_num [q]
  have hs : ∑ i, q i = 1 := by norm_num [Fintype.sum_bool, q]
  have hu : u true ≠ 0 := neg_ne_zero.mpr
    (Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).ne
  have hz : gap q u = 0 := by
    norm_num [gap, mass, Fintype.sum_bool, q, u,
      exp_log (by norm_num : (0 : ℝ) < 1 / 2), exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
  refine ⟨q, u, hq, hs, ?_, hz, hu⟩
  by_contra! hm
  exact hu ((gap_eq_zero_iff hq hs hm).mp hz true)

/-- Even for fixed positive normalized weights, no positive quadratic
coefficient works on all columns of nonpositive mean without a size bound. -/
theorem no_global_coefficient (hs : ∑ y, q y = 1) (c : ℝ) (hc : 0 < c) :
    ∃ u : Y → ℝ, (∑ y, q y * u y ≤ 0) ∧ gap q u < c * energy u := by
  obtain ⟨i⟩ := inhabited_of_sum_one hs
  let x := 2 / c
  have hx : 0 < x := div_pos zero_lt_two hc
  have he : c * x = 2 := mul_div_cancel₀ _ hc.ne'
  let u : Y → ℝ := fun _ => -x
  refine ⟨u, ?_, ?_⟩
  · simpa only [u, ← sum_mul, hs, one_mul] using neg_nonpos.mpr hx.le
  · have hg : gap q u = x := by
      simp only [gap, mass, u, neg_neg, ← sum_mul, hs, one_mul, log_exp]
    rw [hg]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (coord_le_energy _ i) hc.le)
    dsimp [u]
    rw [neg_sq, sq, ← mul_assoc, he]
    linarith

/-- For fixed B = 1, even strictly positive weights cannot share a
coefficient independent of their smallest mass. -/
theorem no_weight_free_coefficient (c : ℝ) (hc : 0 < c) :
    ∃ q u : Bool → ℝ, (∀ i, 0 < q i) ∧ (∑ i, q i = 1) ∧ (∀ i, |u i| ≤ 1) ∧
      (∑ i, q i * u i ≤ 0) ∧ gap q u < c * energy u := by
  obtain ⟨p, hp, hp'⟩ := exists_between (lt_min zero_lt_one (div_pos hc (exp_pos 1)))
  have hp1 := lt_of_lt_of_le hp' (min_le_left _ _)
  have he := (lt_div_iff (exp_pos 1)).mp (lt_of_lt_of_le hp' (min_le_right _ _))
  let q : Bool → ℝ := fun i => if i then p else 1 - p
  let u : Bool → ℝ := fun i => if i then -1 else 0
  refine ⟨q, u, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i <;> simp [q, hp, hp1]
  · simp [q, Fintype.sum_bool]
  · intro i; cases i <;> simp [u]
  · simp [q, u, Fintype.sum_bool, hp.le]
  · simp [gap, mass, energy, q, u, Fintype.sum_bool]
    have hpos := add_pos (mul_pos hp (exp_pos 1)) (sub_pos.mpr hp1)
    linarith [Real.log_le_sub_one_of_pos hpos]

/-! ## Kernel dependency audit -/

#print axioms exp_remainder
#print axioms gap_moment
#print axioms gap_lower_bound
#print axioms uniform_gap
#print axioms gap_eq_zero_iff
#print axioms b_geometric
#print axioms Q_geometric
#print axioms Q_sum
#print axioms gap_identity
#print axioms b_direction
#print axioms direction_nonpos
#print axioms row_mean_le
#print axioms mean_le
#print axioms channel_bound
#print axioms optimal_iff_zero
#print axioms unique_tilt
#print axioms channel_uniform
#print axioms menu_uniform
#print axioms exists_maximizer
#print axioms exists_menu_optimum
#print axioms row_mean_on_support
#print axioms noSegment_iff_no_crossing
#print axioms NoSegment.direction
#print axioms direction_bound
#print axioms noSegment_iff_direction
#print axioms noSegment_iff_bound
#print axioms menu_iff_bound
#print axioms residual_absorption
#print axioms menu_absorption
#print axioms zero_weight_counterexample
#print axioms positive_mean_counterexample
#print axioms no_global_coefficient
#print axioms no_weight_free_coefficient

end TiltGap
end
