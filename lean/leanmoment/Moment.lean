import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Field.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The slope and signed remainder for repeated reports

We take the finite coefficient identities as input. Both sequences have a
zero constant term: the overlap data are used only at positive indices.
Summability of the overlaps suffices for the two identities at one. The
geometric envelope is used to supply summability and explicit error bounds.
-/

noncomputable section

open Finset Filter Topology

namespace Switch.Repeat.Moment

variable {e f r : ℕ → ℝ} {h : ℝ}

/-- Coefficient hypotheses, without any generating function assumption. -/
structure Coefficients (e f : ℕ → ℝ) : Prop where
  e_zero : e 0 = 0
  f_zero : f 0 = 0
  e_pos_index : ∀ n, 0 < n → 0 ≤ e n
  f_pos_index : ∀ n, 0 < n → 0 ≤ f n
  recurrence : ∀ n : ℕ, 0 < n →
    (n : ℝ) * f n = e n - ∑ j ∈ Ico 1 n, f j * e (n - j)

/-- The upper bound in (4), only at positive indices. -/
structure Envelope (e : ℕ → ℝ) (h : ℝ) : Prop where
  nonneg : 0 ≤ h
  lt_one : h < 1
  bound : ∀ n, 0 < n → e n ≤ h ^ n

/-- Index zero is included for direct use with the finite reconstruction lemma. -/
def Reconstruct (f r : ℕ → ℝ) : Prop :=
  ∀ n, r n = (n : ℝ) + 1 - ∑ k ∈ range (n + 1), ((n : ℝ) + 1 - k) * f k

/-- Remaining mass. Its exponential representation is proved below. -/
def sigma (f : ℕ → ℝ) : ℝ := 1 - ∑' k, f k

/-- Remove the constant coefficient of raw overlap data (typically 1 - v₀ = 1). -/
def dropConstant (a : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else a n

/-- Bridge from positive-index data. No condition is needed on the raw value at zero. -/
theorem of_overlap {a : ℕ → ℝ} (h0 : 0 ≤ h) (h1 : h < 1)
    (ha : ∀ n, 0 < n → 0 ≤ a n ∧ a n ≤ h ^ n)
    (hf0 : f 0 = 0) (hf : ∀ n, 0 < n → 0 ≤ f n)
    (rec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * f n = a n - ∑ j ∈ Ico 1 n, f j * a (n - j)) :
    Coefficients (dropConstant a) f ∧ Envelope (dropConstant a) h := by
  have pos (n : ℕ) (hn : 0 < n) : dropConstant a n = a n := if_neg hn.ne'
  refine ⟨⟨rfl, hf0, fun n hn => ?_, hf, fun n hn => ?_⟩, h0, h1, fun n hn => ?_⟩
  · rw [pos n hn]
    exact (ha n hn).1
  · rw [pos n hn, rec n hn]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [pos _ (Nat.sub_pos_of_lt (mem_Ico.mp hj).2)]
  · rw [pos n hn]
    exact (ha n hn).2

/-! ## Summability and the first moment -/

section Analysis

variable (H : Coefficients e f)

theorem e_nonneg (n : ℕ) : 0 ≤ e n := by
  cases n with
  | zero => exact H.e_zero.ge
  | succ n => exact H.e_pos_index _ (Nat.succ_pos n)

theorem f_nonneg (n : ℕ) : 0 ≤ f n := by
  cases n with
  | zero => exact H.f_zero.ge
  | succ n => exact H.f_pos_index _ (Nat.succ_pos n)

theorem reconstruct_iff : Reconstruct f r ↔
    ∀ n, r n = (n : ℝ) + 1 - ∑ k ∈ Icc 1 n, ((n : ℝ) + 1 - k) * f k := by
  unfold Reconstruct
  apply forall_congr'
  intro n
  rw [← Nat.Ico_succ_right, sum_Ico_eq_sub _ (Nat.succ_pos n), sum_range_one,
    H.f_zero, mul_zero, sub_zero]

/-- Including both endpoints makes the convolution a Cauchy product. -/
theorem convolution (n : ℕ) :
    ∑ j ∈ range (n + 1), f j * e (n - j) = e n - (n : ℝ) * f n := by
  rcases n.eq_zero_or_pos with hn | hn
  · simp [hn, H.e_zero]
  rw [H.recurrence n hn, sub_sub_cancel, sum_range_succ, Nat.sub_self, H.e_zero,
    mul_zero, add_zero, sum_Ico_eq_sub _ hn, sum_range_one, H.f_zero, zero_mul, sub_zero]

theorem moment_le (n : ℕ) : (n : ℝ) * f n ≤ e n := by
  apply sub_nonneg.mp
  rw [← convolution H n]
  exact sum_nonneg fun j _ => mul_nonneg (f_nonneg H j) (e_nonneg H _)

theorem f_le (n : ℕ) : f n ≤ e n := by
  rcases n.eq_zero_or_pos with hn | hn
  · simp [hn, H.e_zero, H.f_zero]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (le_mul_of_one_le_left (f_nonneg H n) hn').trans (moment_le H n)

theorem e_le_pow (E : Envelope e h) (n : ℕ) : e n ≤ h ^ n := by
  rcases n.eq_zero_or_pos with hn | hn
  · simp [hn, H.e_zero]
  exact E.bound n hn

theorem summable_e (E : Envelope e h) : Summable e :=
  Summable.of_nonneg_of_le (e_nonneg H) (e_le_pow H E)
    (summable_geometric_of_lt_one E.nonneg E.lt_one)

theorem summable_f (S : Summable e) : Summable f :=
  Summable.of_nonneg_of_le (f_nonneg H) (f_le H) S

theorem summable_moment (S : Summable e) :
    Summable (fun n : ℕ => (n : ℝ) * f n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg n) (f_nonneg H n))
    (moment_le H) S

theorem exponent_le (n : ℕ) : e n / (n : ℝ) ≤ e n := by
  rcases n.eq_zero_or_pos with hn | hn
  · simp [hn, H.e_zero]
  exact div_le_self (e_nonneg H n) (by exact_mod_cast hn)

theorem summable_exponent (S : Summable e) :
    Summable (fun n => e n / (n : ℝ)) :=
  Summable.of_nonneg_of_le (fun n => div_nonneg (e_nonneg H n) (Nat.cast_nonneg n))
    (exponent_le H) S

/-- Summing the recursion by an absolutely convergent Cauchy product. -/
theorem first_moment (S : Summable e) :
    ∑' k : ℕ, (k : ℝ) * f k = sigma f * ∑' k, e k := by
  have hp : (∑' k, f k) * ∑' k, e k = ∑' k, (e k - (k : ℝ) * f k) := by
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_f H S).norm S.norm]
    exact tsum_congr (convolution H)
  rw [tsum_sub S (summable_moment H S)] at hp
  unfold sigma
  rw [sub_mul, one_mul, hp, sub_sub_cancel]

/-! ## Differentiating on the open interval, evaluating on the closed one -/

private def series (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n, a n * x ^ n

private def dSeries (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) * a n) * x ^ (n - 1)

private theorem series_zero {a : ℕ → ℝ} (ha : a 0 = 0) : series a 0 = 0 := by
  unfold series
  rw [tsum_eq_single 0]
  · simp [ha]
  intro n hn
  rw [zero_pow hn, mul_zero]

private theorem series_one (a : ℕ → ℝ) : series a 1 = ∑' n, a n := by
  simp [series]

private theorem term_bound {x a : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (n : ℕ) : ‖a * x ^ n‖ ≤ a := by
  rw [Real.norm_of_nonneg (mul_nonneg ha (pow_nonneg hx.1 _))]
  exact mul_le_of_le_one_right ha (pow_le_one n hx.1 hx.2)

private theorem series_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (sa : Summable a)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : Summable (fun n => a n * x ^ n) :=
  Summable.of_norm_bounded a sa (fun n => term_bound hx (ha n) n)

private theorem series_continuous {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (sa : Summable a) :
    ContinuousOn (series a) (Set.Icc 0 1) := by
  exact continuousOn_tsum (f := fun n (x : ℝ) => a n * x ^ n)
    (fun n => (continuous_const.mul (continuous_id.pow n)).continuousOn) sa
    (fun n _ hx => term_bound hx (ha n) n)

private theorem series_deriv {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (sa : Summable a)
    (sm : Summable (fun n : ℕ => (n : ℝ) * a n))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt (series a) (dSeries a x) x := by
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n (y : ℝ) => a n * y ^ n)
    (g' := fun n (y : ℝ) => ((n : ℝ) * a n) * y ^ (n - 1))
    sm isOpen_Ioo isPreconnected_Ioo ?_ ?_ hx
    (series_summable ha sa ⟨hx.1.le, hx.2.le⟩) hx
  · intro n y _
    dsimp only
    rw [mul_comm (n : ℝ) (a n), mul_assoc]
    exact (hasDerivAt_pow n y).const_mul (a n)
  · intro n y hy
    exact term_bound ⟨hy.1.le, hy.2.le⟩ (mul_nonneg (Nat.cast_nonneg n) (ha n)) _

private theorem x_dSeries (a : ℕ → ℝ) (x : ℝ) :
    x * dSeries a x = ∑' n : ℕ, (n : ℝ) * (a n * x ^ n) := by
  unfold dSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ']; ring

/-- Dilation preserves the recursion because the exponents in each summand add to n. -/
theorem dilate {x : ℝ} (hx : 0 ≤ x) :
    Coefficients (fun n => e n * x ^ n) (fun n => f n * x ^ n) where
  e_zero := by simp [H.e_zero]
  f_zero := by simp [H.f_zero]
  e_pos_index := fun n _ => mul_nonneg (e_nonneg H n) (pow_nonneg hx _)
  f_pos_index := fun n _ => mul_nonneg (f_nonneg H n) (pow_nonneg hx _)
  recurrence := by
    intro n hn
    rw [← mul_assoc, H.recurrence n hn, sub_mul, sum_mul]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have he : x ^ n = x ^ j * x ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le (mem_Ico.mp hj).2.le]
    rw [he]
    ring

private def logCoeff (e : ℕ → ℝ) (n : ℕ) := e n / (n : ℝ)

private theorem logCoeff_nonneg (n : ℕ) : 0 ≤ logCoeff e n :=
  div_nonneg (e_nonneg H n) (Nat.cast_nonneg n)

private theorem weight_logCoeff (n : ℕ) : (n : ℝ) * logCoeff e n = e n := by
  rcases n.eq_zero_or_pos with hn | hn
  · simp [hn, H.e_zero]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')

/-- The scaled first moment gives F' = (1 - F) A' in the interior. -/
private theorem derivative_identity (S : Summable e) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    dSeries f x = (1 - series f x) * dSeries (logCoeff e) x := by
  have hs := series_summable (e_nonneg H) S (x := x) ⟨hx.1.le, hx.2.le⟩
  apply mul_left_cancel₀ hx.1.ne'
  rw [mul_left_comm x (1 - series f x), x_dSeries, x_dSeries,
    first_moment (dilate H hx.1.le) hs]
  refine congrArg (fun z => (1 - series f x) * z) (tsum_congr fun n => ?_)
  rw [← mul_assoc, weight_logCoeff H]

private def conserved (e f : ℕ → ℝ) (x : ℝ) :=
  (1 - series f x) * Real.exp (series (logCoeff e) x)

private theorem conserved_deriv (S : Summable e) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (conserved e f) 0 x := by
  have sm : Summable (fun n : ℕ => (n : ℝ) * logCoeff e n) := by
    simpa only [weight_logCoeff H] using S
  have df := series_deriv (f_nonneg H) (summable_f H S) (summable_moment H S) hx
  have da := series_deriv (logCoeff_nonneg H) (summable_exponent H S) sm hx
  have dp := (df.const_sub 1).mul da.exp
  rw [derivative_identity H S hx] at dp
  convert dp using 1
  ring

/-- The value at one follows by continuity, without differentiating at an endpoint. -/
theorem sigma_eq_exp (S : Summable e) :
    sigma f = Real.exp (-(∑' k, e k / (k : ℝ))) := by
  have hc : ContinuousOn (conserved e f) (Set.Icc 0 1) :=
    (continuousOn_const.sub (series_continuous (f_nonneg H) (summable_f H S))).mul
      (series_continuous (logCoeff_nonneg H) (summable_exponent H S)).rexp
  obtain ⟨_, _, hdiff⟩ := exists_hasDerivAt_eq_slope (conserved e f) (fun _ => 0)
    zero_lt_one hc (conserved_deriv H S)
  have ha : logCoeff e 0 = 0 := by simp [logCoeff]
  have hprod : sigma f * Real.exp (∑' k, e k / (k : ℝ)) = 1 := by
    rw [sub_zero, div_one] at hdiff
    have heq := sub_eq_zero.mp hdiff.symm
    simpa only [conserved, series_zero H.f_zero, series_zero ha, sub_zero, Real.exp_zero,
      one_mul, series_one, sigma, logCoeff] using heq
  rw [Real.exp_neg]
  exact (mul_eq_one_iff_eq_inv₀ (Real.exp_ne_zero _)).mp hprod

theorem sigma_pos (S : Summable e) : 0 < sigma f := by
  rw [sigma_eq_exp H S]
  exact Real.exp_pos _

/-- The generating function identity on the entire closed interval. -/
theorem generating_function (S : Summable e) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - (∑' k, f k * x ^ k) = Real.exp (-(∑' k, e k * x ^ k / (k : ℝ))) :=
  sigma_eq_exp (dilate H hx.1) (series_summable (e_nonneg H) S hx)

/-! ## The signed tail -/

/-- The omitted coefficient at n+1 has zero weight. The tail starts at n+2. -/
theorem remainder_eq (S : Summable e) (R : Reconstruct f r) (n : ℕ) :
    sigma f * ((n : ℝ) + 1 + ∑' k, e k) - r n =
      ∑' j : ℕ, ((j : ℝ) + 1) * f (j + (n + 2)) := by
  let d := fun k : ℕ => ((k : ℝ) - ((n : ℝ) + 1)) * f k
  have sf := summable_f H S
  have sm := summable_moment H S
  have sd : Summable d := by
    simp only [d, sub_mul]
    exact sm.sub (sf.mul_left _)
  have total : (∑' k, d k) =
      sigma f * (∑' k, e k) - ((n : ℝ) + 1) * ∑' k, f k := by
    simp only [d, sub_mul, tsum_sub sm (sf.mul_left _), tsum_mul_left, first_moment H S]
  have prefix_sum : (∑ k ∈ range (n + 2), d k) = r n - ((n : ℝ) + 1) := by
    rw [sum_range_succ, show d (n + 1) = 0 by simp [d], add_zero, R n,
      sub_right_comm, sub_self, zero_sub, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    dsimp only [d]
    ring
  have shift : ∀ j : ℕ, d (j + (n + 2)) = ((j : ℝ) + 1) * f (j + (n + 2)) := by
    intro j
    simp only [d, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hs := sum_add_tsum_nat_add (n + 2) sd
  rw [prefix_sum, total] at hs
  simp only [shift, sigma] at hs
  unfold sigma
  linarith only [hs]

/-- A data-dependent upper bound, prior to any geometric estimate. -/
theorem remainder_le_tail (S : Summable e) (R : Reconstruct f r) (n : ℕ) :
    0 ≤ sigma f * ((n : ℝ) + 1 + ∑' k, e k) - r n ∧
    sigma f * ((n : ℝ) + 1 + ∑' k, e k) - r n ≤ ∑' j, e (j + (n + 2)) := by
  rw [remainder_eq H S R]
  have lo (j : ℕ) : 0 ≤ ((j : ℝ) + 1) * f (j + (n + 2)) :=
    mul_nonneg (by positivity) (f_nonneg H _)
  have hi (j : ℕ) : ((j : ℝ) + 1) * f (j + (n + 2)) ≤ e (j + (n + 2)) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (f_nonneg H _)) (moment_le H _)
    exact_mod_cast (show j + 1 ≤ j + (n + 2) by omega)
  have st := (summable_nat_add_iff (n + 2)).mpr S
  exact ⟨tsum_nonneg lo, tsum_le_tsum hi (Summable.of_nonneg_of_le lo hi st) st⟩

private theorem geometric_tail {a : ℕ → ℝ} (ha : Summable a) (hh : 0 ≤ h)
    (hh' : h < 1) (le : ∀ k, a k ≤ h ^ k) (m : ℕ) :
    ∑' j, a (j + m) ≤ h ^ m / (1 - h) := by
  have sg := summable_geometric_of_lt_one hh hh'
  calc
    ∑' j, a (j + m) ≤ ∑' j : ℕ, h ^ (j + m) :=
      tsum_le_tsum (fun j => le (j + m)) ((summable_nat_add_iff m).mpr ha)
        ((summable_nat_add_iff m).mpr sg)
    _ = h ^ m / (1 - h) := by
      simp only [pow_add]
      rw [tsum_mul_right, tsum_geometric_of_lt_one hh hh', div_eq_mul_inv, mul_comm]

/-- Equation (11), valid also for n = 0 and h = 0. -/
theorem remainder_bound (E : Envelope e h) (R : Reconstruct f r) (n : ℕ) :
    0 ≤ sigma f * ((n : ℝ) + 1 + ∑' k, e k) - r n ∧
    sigma f * ((n : ℝ) + 1 + ∑' k, e k) - r n ≤ h ^ (n + 2) / (1 - h) := by
  have S := summable_e H E
  have err := remainder_le_tail H S R n
  exact ⟨err.1, err.2.trans (geometric_tail S E.nonneg E.lt_one (e_le_pow H E) (n + 2))⟩

/-! ## Limits and marginal gains -/

private theorem tail_tendsto {a : ℕ → ℝ} (ha : Summable a) :
    Tendsto (fun m => ∑' j, a (j + m)) atTop (𝓝 0) := by
  have ht := ha.hasSum.tendsto_sum_nat.const_sub (∑' k, a k)
  rw [sub_self] at ht
  refine ht.congr' (eventually_of_forall fun m => ?_)
  exact ((hasSum_nat_add_iff' m).mpr ha.hasSum).tsum_eq.symm

theorem remainder_tendsto (S : Summable e) (R : Reconstruct f r) :
    Tendsto (fun n : ℕ => sigma f * ((n : ℝ) + 1 + ∑' k, e k) - r n) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tail_tendsto S).comp (tendsto_add_atTop_nat 2))
    (fun n => (remainder_le_tail H S R n).1) (fun n => (remainder_le_tail H S R n).2)

/-- Exactly the normalization of Transfer.Slope, unfolded to avoid local imports. -/
theorem slope (S : Summable e) (R : Reconstruct f r) :
    Tendsto (fun n : ℕ => (r n - 1) / (n : ℝ)) atTop (𝓝 (sigma f)) := by
  have t := ((remainder_tendsto H S R).const_sub
    (sigma f * (1 + ∑' k, e k) - 1)).div_atTop tendsto_natCast_atTop_atTop
  have u := t.const_add (sigma f)
  rw [add_zero] at u
  refine u.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply (eq_div_iff nz).mpr
  rw [add_mul, div_mul_cancel₀ _ nz]
  ring

/-- Reconstruction alone determines the increments, including the first. -/
theorem increment (R : Reconstruct f r) (n : ℕ) :
    r (n + 1) - r n = 1 - ∑ k ∈ range (n + 2), f k := by
  have step : ∀ k : ℕ, ((↑(n + 1) : ℝ) + 1 - k) * f k =
      ((n : ℝ) + 1 - k) * f k + f k := by
    intro k
    push_cast
    ring
  rw [R (n + 1), R n, sum_range_succ, sum_range_succ f, add_sub_cancel_left,
    one_mul, Nat.cast_add, Nat.cast_one]
  simp_rw [Nat.cast_add, Nat.cast_one] at step
  simp_rw [step, sum_add_distrib]
  ring

theorem increments_antitone (R : Reconstruct f r) :
    Antitone (fun n => r (n + 1) - r n) := by
  apply antitone_nat_of_succ_le
  intro n
  dsimp only
  rw [increment R, increment R, sum_range_succ f (n + 2)]
  exact sub_le_sub_left (le_add_of_nonneg_right (f_nonneg H _)) _

theorem increments_tendsto (S : Summable e) (R : Reconstruct f r) :
    Tendsto (fun n => r (n + 1) - r n) atTop (𝓝 (sigma f)) := by
  have t := (summable_f H S).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  exact (t.const_sub 1).congr' (eventually_of_forall fun n => (increment R n).symm)

/-! ## Certificates from a finite prefix of the overlaps -/

private theorem truncation {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (sa : Summable a)
    (hh : 0 ≤ h) (hh' : h < 1) (le : ∀ k, a k ≤ h ^ k) (n : ℕ) :
    0 ≤ (∑' k, a k) - ∑ k ∈ range (n + 1), a k ∧
    (∑' k, a k) - ∑ k ∈ range (n + 1), a k ≤ h ^ (n + 1) / (1 - h) := by
  rw [← ((hasSum_nat_add_iff' (n + 1)).mpr sa.hasSum).tsum_eq]
  exact ⟨tsum_nonneg (fun _ => ha _), geometric_tail sa hh hh' le _⟩

theorem overlap_truncation (E : Envelope e h) (n : ℕ) :
    0 ≤ (∑' k, e k) - ∑ k ∈ range (n + 1), e k ∧
    (∑' k, e k) - ∑ k ∈ range (n + 1), e k ≤ h ^ (n + 1) / (1 - h) :=
  truncation (e_nonneg H) (summable_e H E) E.nonneg E.lt_one (e_le_pow H E) n

theorem sigma_truncation (E : Envelope e h) (n : ℕ) :
    Real.exp (-((∑ k ∈ range (n + 1), e k / (k : ℝ)) + h ^ (n + 1) / (1 - h))) ≤
      sigma f ∧ sigma f ≤ Real.exp (-(∑ k ∈ range (n + 1), e k / (k : ℝ))) := by
  have S := summable_e H E
  have t := truncation (logCoeff_nonneg H) (summable_exponent H S) E.nonneg E.lt_one
    (fun k => (exponent_le H k).trans (e_le_pow H E k)) n
  rw [sigma_eq_exp H S, Real.exp_le_exp, Real.exp_le_exp, neg_le_neg_iff, neg_le_neg_iff]
  exact ⟨sub_le_iff_le_add'.mp t.2, sub_nonneg.mp t.1⟩

/-- Joint entry point. All infinite sums are justified by the coefficient bounds. -/
theorem equation11 (E : Envelope e h) (R : Reconstruct f r) :
    sigma f = Real.exp (-(∑' k, e k / (k : ℝ))) ∧
    (∑' k : ℕ, (k : ℝ) * f k) = sigma f * (∑' k, e k) ∧
    (∀ n : ℕ, 0 ≤ sigma f * ((n : ℝ) + 1 + ∑' k, e k) - r n ∧
      sigma f * ((n : ℝ) + 1 + ∑' k, e k) - r n ≤ h ^ (n + 2) / (1 - h)) ∧
    Tendsto (fun n : ℕ => (r n - 1) / (n : ℝ)) atTop (𝓝 (sigma f)) := by
  have S := summable_e H E
  exact ⟨sigma_eq_exp H S, first_moment H S, remainder_bound H E R, slope H S R⟩

end Analysis

/-! ## Why coefficient nonnegativity needs a separate proof

For eₙ = 2 (1/4)ⁿ at positive indices, the polynomial 1 - F is
(1 - x/4)². Its quadratic coefficient gives a negative f₂.
-/

private def testE := dropConstant (fun n => 2 * (1 / 4 : ℝ) ^ n)

private def testF (k : ℕ) : ℝ :=
  if k = 1 then 1 / 2 else if k = 2 then -(1 / 16) else 0

private theorem testF_tail (n : ℕ) : testF (n + 3) = 0 := by
  simp [testF]

private theorem test_rec (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * testF n = testE n - ∑ j ∈ Ico 1 n, testF j * testE (n - j) := by
  rcases n with _ | _ | _ | n
  · exact (lt_irrefl _ hn).elim
  · norm_num [testE, testF, dropConstant]
  · norm_num [testE, testF, dropConstant, sum_Ico_eq_sum_range, sum_range_succ]
  · have tail : ∑ j ∈ Ico 3 (n + 3), testF j * testE (n + 3 - j) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hj' := (mem_Ico.mp hj).1
      simp [testF, show j ≠ 1 by omega, show j ≠ 2 by omega]
    rw [← sum_Ico_consecutive _ (show 1 ≤ 3 by decide) (show 3 ≤ n + 3 by omega),
      tail, add_zero, sum_Ico_eq_sum_range]
    rw [testF_tail, mul_zero, show 3 - 1 = 2 by decide, sum_range_succ, sum_range_succ,
      sum_range_zero, zero_add]
    change 0 = testE (n + 3) - (testF 1 * testE (n + 3 - 1) + testF 2 * testE (n + 3 - 2))
    rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega]
    norm_num [testF, testE, dropConstant, pow_succ]
    ring

private theorem test_mass : sigma testF = 9 / 16 := by
  have sf : Summable testF := by
    apply (summable_nat_add_iff 3).mp
    simp only [testF_tail]
    exact summable_zero
  unfold sigma
  rw [← sum_add_tsum_nat_add 3 sf]
  simp only [testF_tail, tsum_zero]
  norm_num [testF, sum_range_succ]

private theorem test_total : HasSum testE (2 / 3) := by
  apply (hasSum_nat_add_iff' 1).mp
  have g := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)).mul_left (1 / 2)
  norm_num [testE, dropConstant, sum_range_one, pow_succ] at g ⊢
  convert g using 1
  funext k
  ring

private theorem test_exp :
    Real.exp (-(∑' k, testE k / (k : ℝ))) = 9 / 16 := by
  have hq : |(1 / 4 : ℝ)| < 1 := abs_lt.mpr ⟨by norm_num, by norm_num⟩
  have l : HasSum (fun k => testE k / (k : ℝ)) (2 * -Real.log (1 - 1 / 4)) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa [sum_range_one, testE, dropConstant, mul_div_assoc] using
      (Real.hasSum_pow_div_log_of_abs_lt_one hq).mul_left 2
  rw [l.tsum_eq, mul_neg, neg_neg, two_mul, Real.exp_add, Real.exp_log (by norm_num)]
  norm_num

/-- Deleting only the sign condition on f can reverse (11) at n = 0,
even when both definitions of the slope agree. -/
theorem sign_is_essential :
    ∃ e f r : ℕ → ℝ, e 0 = 0 ∧ f 0 = 0 ∧ (∀ n, 0 ≤ e n) ∧ Envelope e (1 / 2) ∧
      (∀ n : ℕ, 0 < n → (n : ℝ) * f n = e n - ∑ j ∈ Ico 1 n, f j * e (n - j)) ∧
      Reconstruct f r ∧ f 2 < 0 ∧ sigma f = Real.exp (-(∑' k, e k / (k : ℝ))) ∧
      sigma f * (1 + ∑' k, e k) - r 0 = -(1 / 16) := by
  let r := fun n : ℕ => (n : ℝ) + 1 - ∑ k ∈ range (n + 1), ((n : ℝ) + 1 - k) * testF k
  refine ⟨testE, testF, r, rfl, rfl, ?_, ⟨by norm_num, by norm_num, ?_⟩,
    test_rec, fun _ => rfl, by norm_num [testF], test_mass.trans test_exp.symm, ?_⟩
  · intro n
    unfold testE dropConstant
    split
    · exact le_rfl
    · positivity
  · rintro (_ | n) hn
    · exact (lt_irrefl _ hn).elim
    simp only [testE, dropConstant, Nat.succ_ne_zero, if_false, pow_succ]
    have p := pow_le_pow_left (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) n
    linarith only [p]
  · rw [test_mass, test_total.tsum_eq]
    norm_num [r, testF]

/- Dependency audit of the public conclusions and the counterexample. -/
#print axioms of_overlap
#print axioms reconstruct_iff
#print axioms first_moment
#print axioms sigma_eq_exp
#print axioms sigma_pos
#print axioms generating_function
#print axioms remainder_eq
#print axioms remainder_le_tail
#print axioms remainder_bound
#print axioms remainder_tendsto
#print axioms slope
#print axioms increments_antitone
#print axioms increments_tendsto
#print axioms overlap_truncation
#print axioms sigma_truncation
#print axioms equation11
#print axioms sign_is_essential

end Switch.Repeat.Moment
