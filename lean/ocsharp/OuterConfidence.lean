import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Width from restricted outer coefficients

The input is a family of scalar inequalities obtained after restricting the
outer function. All costs and the exponent of 20 are real. The two scaling
lemmas separate the treatment of the additive error from the growth term.
-/

namespace Zen.OuterCoefficient

/-- Raising a relative error to the power `q` clears the denominator
in a restriction of size at most `p * t / q`. -/
theorem relative_error_pow {δ u z : ℝ} {t k p q : ℕ}
    (hδ : 0 ≤ δ) (hu : δ ≤ u ^ t) (hz : 1 ≤ z) (hk : k * q ≤ p * t) :
    (δ * z ^ k) ^ q ≤ (u ^ q * z ^ p) ^ t := by
  rw [mul_pow, mul_pow, ← pow_mul z, ← pow_mul z, ← pow_mul u,
    Nat.mul_comm q t, pow_mul u]
  exact mul_le_mul (pow_le_pow_left hδ hu q) (pow_le_pow_right hz hk)
    (pow_nonneg (zero_le_one.trans hz) _) (pow_nonneg (hδ.trans hu) _)

/-- A strict comparison at one block of size `n` scales to any real
factor `r ≥ 1`. The loss `c ≤ 1` is paid only once on the right. -/
theorem scale_growth {a B c r : ℝ} {n k : ℕ}
    (ha : 1 ≤ a) (hB : 0 ≤ B) (hc : 0 < c) (hc' : c ≤ 1)
    (hbase : B < c * a ^ n) (hr : 1 ≤ r) (hk : (n : ℝ) * r ≤ k) :
    B ^ r < c * a ^ k := by
  have ha' : 0 ≤ a := zero_le_one.trans ha
  calc
    B ^ r < (c * a ^ n) ^ r := Real.rpow_lt_rpow hB hbase (zero_lt_one.trans_le hr)
    _ = c ^ r * a ^ ((n : ℝ) * r) := by
      rw [Real.mul_rpow hc.le (pow_nonneg ha' _), Real.rpow_natCast_mul ha']
    _ ≤ c ^ (1 : ℝ) * a ^ (k : ℝ) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hc hc' hr)
        (Real.rpow_le_rpow_of_exponent_le ha hk)
        (Real.rpow_nonneg ha' _) (Real.rpow_nonneg hc.le _)
    _ = c * a ^ k := by rw [Real.rpow_one, Real.rpow_natCast]

/-- At most one eighth of the signal can be lost to the additive error.
The comparison at 30 is rational, with no rounded roots. -/
theorem error_bound {t k : ℕ} {δ : ℝ}
    (ht : 30 ≤ t) (hk : k * 3 ≤ 2 * t)
    (hδ : 0 ≤ δ) (hδt : δ ≤ (1 / 2 : ℝ) ^ t) :
    δ * 3 ^ k ≤ 1 / 8 * (13 / 11 : ℝ) ^ k := by
  have hrel : δ * (33 / 13 : ℝ) ^ k ≤ 1 / 8 := by
    apply le_of_pow_le_pow_left (n := 3) (by norm_num) (by norm_num)
    calc
      _ ≤ ((1 / 2 : ℝ) ^ 3 * (33 / 13) ^ 2) ^ t :=
        relative_error_pow hδ hδt (by norm_num) hk
      _ ≤ ((1 / 2 : ℝ) ^ 3 * (33 / 13) ^ 2) ^ 30 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
      _ ≤ (1 / 8 : ℝ) ^ 3 := by norm_num
  calc
    δ * 3 ^ k = δ * (33 / 13) ^ k * (13 / 11) ^ k := by
      rw [mul_assoc, ← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hrel (by positivity)

/-- For large `t`, a single restricted inequality in the indicated range
suffices. The exponent `x` need not be integral or bounded below in advance. -/
theorem exponent_of_restriction {t k : ℕ} {δ x : ℝ}
    (ht : 30 ≤ t) (hlo : 19 * t ≤ 30 * k) (hhi : k * 3 ≤ 2 * t)
    (hδ : 0 ≤ δ) (hδt : δ ≤ (1 / 2 : ℝ) ^ t)
    (h : (13 / 11 : ℝ) ^ k ≤ (1 + δ) * 20 ^ x + δ * 3 ^ k) :
    (t : ℝ) / 30 < x := by
  have ht' : (30 : ℝ) ≤ t := by exact_mod_cast ht
  have hlo' : 19 * (t : ℝ) ≤ 30 * k := by exact_mod_cast hlo
  have hgrowth : (20 : ℝ) ^ ((t : ℝ) / 30) < 28 / 33 * (13 / 11 : ℝ) ^ k := by
    apply scale_growth (n := 19) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    · linarith only [ht']
    · norm_num
      linarith only [hlo']
  have hsmall : δ ≤ 1 / 32 := by
    calc
      δ ≤ (1 / 2 : ℝ) ^ t := hδt
      _ ≤ (1 / 2 : ℝ) ^ 5 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 32 := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hsmall
    (Real.rpow_nonneg (show (0 : ℝ) ≤ 20 by norm_num) x)
  apply (Real.rpow_lt_rpow_left_iff (show (1 : ℝ) < 20 by norm_num)).mp
  refine hgrowth.trans_le ?_
  linarith only [h, hmul, error_bound ht hhi hδ hδt]

/-- The strict form for natural restriction sizes. The outer degree drops
out once the inequalities are available up to `t`. -/
theorem width_strict {t : ℕ} {D d δ : ℝ}
    (hD : 0 < D) (hd : D ≤ d) (hδ : 0 ≤ δ) (hδt : δ ≤ (1 / 2 : ℝ) ^ t)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      (13 / 11 : ℝ) ^ k ≤ (1 + δ) * 20 ^ (d / D) + δ * 3 ^ k) :
    (t : ℝ) * D / 30 < d := by
  rw [mul_div_right_comm]
  by_cases ht : 30 ≤ t
  · let k := 2 * t / 3
    have hk := h k (by omega) (by omega)
    exact (lt_div_iff hD).mp
      (exponent_of_restriction ht (by omega) (by omega) hδ hδt hk)
  · have ht' : (t : ℝ) < 30 := by exact_mod_cast lt_of_not_ge ht
    have hr : (t : ℝ) / 30 < 1 := by linarith only [ht']
    exact (mul_lt_mul_of_pos_right hr hD).trans_le (by simpa using hd)

/-- Statement with integer indices and the literal error budget `2 ^ (-t)`.
Only the availability of restrictions through `t` matters for this step. -/
theorem outer_coefficient_width {m t : ℤ} {D d δ : ℝ}
    (_htm : t ≤ m) (ht : 1 ≤ t) (hD : 0 < D) (hd : D ≤ d)
    (hδ : 0 ≤ δ) (hδt : δ ≤ (2 : ℝ) ^ (-t))
    (h : ∀ k : ℤ, 1 ≤ k → k ≤ t →
      (13 / 11 : ℝ) ^ k ≤ (1 + δ) * 20 ^ (d / D) + δ * 3 ^ k) :
    d ≥ (t : ℝ) * D / 30 := by
  have htZ : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
  have htR : (t.toNat : ℝ) = (t : ℝ) := by rw [← Int.cast_natCast, htZ]
  have hbound : δ ≤ (1 / 2 : ℝ) ^ t.toNat := by
    rw [one_div, inv_pow, ← zpow_natCast, htZ, ← zpow_neg]
    exact hδt
  rw [← htR]
  apply le_of_lt
  apply width_strict hD hd hδ hbound
  intro k hk hkt
  simpa only [zpow_natCast] using h (k : ℤ) (by omega) (by omega)

/-! ## Two failures of weaker premises -/

/-- With only the unrestricted inequality (`k = t`), the error term alone
can cover the entire left side, even with the baseline cost. -/
theorem top_only_insufficient (t : ℕ) (ht : 30 < t) :
    ∃ d D δ : ℝ, 0 < D ∧ D ≤ d ∧ 0 ≤ δ ∧ δ ≤ (1 / 2 : ℝ) ^ t ∧
      (13 / 11 : ℝ) ^ t ≤ (1 + δ) * 20 ^ (d / D) + δ * 3 ^ t ∧
      d < (t : ℝ) * D / 30 := by
  refine ⟨1, 1, (1 / 2 : ℝ) ^ t, zero_lt_one, le_rfl, by positivity, le_rfl, ?_, ?_⟩
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [← mul_pow]
    exact pow_le_pow_left (by norm_num) (by norm_num) t
  · have ht' : (30 : ℝ) < t := by exact_mod_cast ht
    linarith only [ht']

/-- At `t = 1` the entire family permits zero width in the absence of
the independent lower bound `D ≤ d`. -/
theorem baseline_needed :
    ∃ d D δ : ℝ, 0 < D ∧ 0 ≤ d ∧ 0 ≤ δ ∧ δ ≤ (1 / 2 : ℝ) ^ (1 : ℕ) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 1 →
        (13 / 11 : ℝ) ^ k ≤ (1 + δ) * 20 ^ (d / D) + δ * 3 ^ k) ∧
      d < 1 * D / 30 := by
  refine ⟨0, 1, 1 / 16, by norm_num, le_rfl, by norm_num, by norm_num, ?_, by norm_num⟩
  intro k hk hkt
  rw [show k = 1 by omega]
  norm_num

#print axioms relative_error_pow
#print axioms scale_growth
#print axioms error_bound
#print axioms exponent_of_restriction
#print axioms width_strict
#print axioms outer_coefficient_width
#print axioms top_only_insufficient
#print axioms baseline_needed

end Zen.OuterCoefficient
