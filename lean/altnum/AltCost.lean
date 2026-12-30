import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The numerical step in the alternating-measure lower bound

The signed evaluations of the target and the approximant enter as real
numbers S and T. No assumption about the signs of these evaluations is made.
Natural powers count blocks or levels. The power with exponent θ is real.
-/

noncomputable section
namespace AltCost

/-- Retaining just the two end terms of a positive-degree binomial. -/
theorem two_terms {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {m : ℕ} (hm : 0 < m) :
    x ^ m + y ^ m ≤ (x + y) ^ m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ, pow_succ, pow_succ, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left hx (le_add_of_nonneg_right hy) n) hx)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left hy (le_add_of_nonneg_left hx) n) hy)

/-- Recover an exponential lower bound from a noisy signed evaluation.
Here δ is the per-block error threshold, w the norm bound, and x the signal. -/
theorem exponential_bounds {m : ℕ} {δ w x ε S T u : ℝ}
    (hm : 0 < m) (hδ : 0 ≤ δ) (hw : 0 ≤ w) (hgap : δ * w ≤ x)
    (hε : ε ≤ δ ^ m) (hsignal : x ^ m ≤ |S|) (herr : |S - T| ≤ ε * w ^ m)
    (hupper : |T| ≤ (1 + ε) * Real.exp u) :
    ((x - δ * w) / (1 + δ)) ^ m ≤ (x ^ m - (δ * w) ^ m) / (1 + δ ^ m) ∧
    (x ^ m - (δ * w) ^ m) / (1 + δ ^ m) ≤ Real.exp u := by
  have hnum : (x - δ * w) ^ m ≤ x ^ m - (δ * w) ^ m := by
    have hp := two_terms (sub_nonneg.mpr hgap) (mul_nonneg hδ hw) hm
    rw [sub_add_cancel] at hp
    exact le_sub_iff_add_le.mpr hp
  have hden : 1 + δ ^ m ≤ (1 + δ) ^ m := by
    simpa only [one_pow] using two_terms zero_le_one hδ hm
  constructor
  · rw [div_pow]
    exact div_le_div ((pow_nonneg (sub_nonneg.mpr hgap) m).trans hnum) hnum
      (by positivity) hden
  · have he : |S| - |T| ≤ (δ * w) ^ m := by
      rw [mul_pow]
      exact (abs_sub_abs_le_abs_sub S T).trans
        (herr.trans (mul_le_mul_of_nonneg_right hε (pow_nonneg hw m)))
    have ht := hupper.trans
      (mul_le_mul_of_nonneg_right (add_le_add_left hε 1) (Real.exp_pos u).le)
    rw [div_le_iff (by positivity : 0 < 1 + δ ^ m), mul_comm (Real.exp u)]
    linarith only [hsignal, he, ht]

/-- The logarithmic estimate uses the tangent bound on the reciprocal. -/
theorem log_ratio : (6 : ℝ) / 107 ≤ Real.log (107 / 101) := by
  have ht := Real.log_le_sub_one_of_pos (by norm_num : 0 < ((107 : ℝ) / 101)⁻¹)
  rw [Real.log_inv] at ht
  norm_num at ht
  linarith

/-- Equation (2) of alternating.md, with width d allowed to be real. -/
theorem composition_cost {m : ℕ} {A b d ε S T : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hb : 0 < b) (hε : ε ≤ (1 / 100 : ℝ) ^ m)
    (hsignal : (11 / 10 : ℝ) ^ m ≤ |S|) (herr : |S - T| ≤ ε * 3 ^ m)
    (hupper : |T| ≤ (1 + ε) * Real.exp (12 * b * d / A)) :
    A * m / (240 * b) ≤ d := by
  obtain ⟨h₁, h₂⟩ := exponential_bounds hm (by norm_num) (by norm_num)
    (by norm_num) hε hsignal herr hupper
  have hpow : (107 / 101 : ℝ) ^ m ≤ Real.exp (12 * b * d / A) := by
    rw [show (107 / 101 : ℝ) = (11 / 10 - 1 / 100 * 3) / (1 + 1 / 100) by norm_num]
    exact h₁.trans h₂
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp, le_div_iff hA] at hl
  have hc : (1 : ℝ) / 20 ≤ Real.log (107 / 101) :=
    le_trans (by norm_num : (1 : ℝ) / 20 ≤ 6 / 107) log_ratio
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m)) hA.le
  rw [div_le_iff (by positivity : 0 < 240 * b)]
  linarith only [hmul, hl]

/-- A limitation of these three scalar tests alone. At zero width the
exponential is one, and feasibility has an exact error threshold. -/
theorem zero_width_iff (m : ℕ) (A b : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ S T : ℝ, (11 / 10 : ℝ) ^ m ≤ |S| ∧ |S - T| ≤ ε * 3 ^ m ∧
      |T| ≤ (1 + ε) * Real.exp (12 * b * 0 / A)) ↔
    ((11 / 10 : ℝ) ^ m - 1) / (1 + 3 ^ m) ≤ ε := by
  rw [div_le_iff (by positivity : (0 : ℝ) < 1 + 3 ^ m)]
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
  constructor
  · rintro ⟨S, T, hs, he, ht⟩
    linarith only [hs, he, ht, abs_sub_abs_le_abs_sub S T]
  · intro ht
    refine ⟨1 + ε + ε * 3 ^ m, 1 + ε, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg (by positivity)]
      linarith only [ht]
    · rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    · rw [abs_of_nonneg (by positivity)]

/-- In particular at m = 1, d = 0 passes the tests already at ε = 1/40. -/
theorem one_block_obstruction (A b : ℝ) :
    ∃ S T : ℝ, (11 / 10 : ℝ) ^ (1 : ℕ) ≤ |S| ∧ |S - T| ≤ 1 / 40 * 3 ^ (1 : ℕ) ∧
      |T| ≤ (1 + 1 / 40) * Real.exp (12 * b * 0 / A) := by
  apply (zero_width_iff 1 A b (by norm_num : (0 : ℝ) ≤ 1 / 40)).mpr
  norm_num

/-! ## The cut between the outer and inner trees -/

/-- The scale in escape.md for positive ε. -/
def L (h : ℕ) (ε : ℝ) : ℝ := min ((3 : ℝ) ^ h) (Real.logb 3 (1 / ε))

/-- Search only up to the available height. Used when ε ≤ 1/100. -/
def cut (h : ℕ) (ε : ℝ) : ℕ :=
  Nat.findGreatest (fun i => (3 : ℝ) ^ i ≤ Real.logb 100 (1 / ε)) h

theorem cut_le (h : ℕ) (ε : ℝ) : cut h ε ≤ h :=
  Nat.findGreatest_le h

/-- Translate the logarithmic degree test to the error required by (2). -/
theorem admissible_iff {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    (3 : ℝ) ^ k ≤ Real.logb 100 (1 / ε) ↔ ε ≤ (1 / 100 : ℝ) ^ (3 ^ k : ℕ) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), one_div_pow,
    ← one_div_le_one_div (by positivity : 0 < 1 / ε)
      (by positivity : 0 < (100 : ℝ) ^ ((3 : ℝ) ^ k)), one_div_one_div]
  rw [show (3 : ℝ) ^ k = ((3 ^ k : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- In particular a cut exists even when h = 0. -/
theorem cut_error {h : ℕ} {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1 / 100) :
    ε ≤ (1 / 100 : ℝ) ^ (3 ^ cut h ε : ℕ) := by
  apply (admissible_iff hε _).mp
  have hz : (3 : ℝ) ^ 0 ≤ Real.logb 100 (1 / ε) := by
    apply (admissible_iff hε 0).mpr
    simpa using hsmall
  exact Nat.findGreatest_spec (P := fun i => (3 : ℝ) ^ i ≤ Real.logb 100 (1 / ε))
    (Nat.zero_le h) hz

theorem cut_maximal {h k : ℕ} {ε : ℝ} (hε : 0 < ε) (hk : k ≤ h)
    (hok : ε ≤ (1 / 100 : ℝ) ^ (3 ^ k : ℕ)) : k ≤ cut h ε :=
  Nat.le_findGreatest hk ((admissible_iff hε k).mpr hok)

/-- The finite maximum agrees with the capped floor, including at exact powers. -/
theorem cut_eq_floor (h : ℕ) {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1 / 100) :
    cut h ε = min h ⌊Real.logb 3 (Real.logb 100 (1 / ε))⌋₊ := by
  have ht : 1 ≤ Real.logb 100 (1 / ε) := by
    simpa only [pow_zero] using
      (admissible_iff hε 0).mpr (by simpa only [pow_zero, pow_one] using hsmall)
  have heq (k : ℕ) : k ≤ ⌊Real.logb 3 (Real.logb 100 (1 / ε))⌋₊ ↔
      ε ≤ (1 / 100 : ℝ) ^ (3 ^ k : ℕ) := by
    rw [Nat.le_floor_iff (Real.logb_nonneg (by norm_num) ht),
      Real.le_logb_iff_rpow_le (by norm_num) (lt_of_lt_of_le zero_lt_one ht),
      Real.rpow_natCast, admissible_iff hε]
  apply le_antisymm
  · exact le_min (cut_le h ε) ((heq _).mpr (cut_error hε hsmall))
  · exact cut_maximal hε (min_le_left _ _) ((heq _).mp (min_le_right _ _))

theorem L_pos (h : ℕ) {ε : ℝ} (hε : 0 < ε) (hthird : ε ≤ 1 / 3) : 0 < L h ε := by
  have hone : 1 < 1 / ε := (lt_div_iff hε).mpr (by linarith)
  exact lt_min (by positivity) (Real.logb_pos (by norm_num) hone)

/-- Failure at degree n bounds the base-three error scale by 5n, since 100 < 3⁵. -/
theorem L_of_failure (h : ℕ) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n)
    (hfail : (1 / 100 : ℝ) ^ n < ε) : L h ε < (n : ℝ) * 5 := by
  rw [one_div_pow, ← one_div_lt_one_div hε (by positivity), one_div_one_div] at hfail
  have hlog : Real.logb 3 100 < 5 := by
    have hc := Real.logb_lt_logb (b := 3) (by norm_num) (by norm_num : (0 : ℝ) < 100)
      (by norm_num : (100 : ℝ) < 3 ^ (5 : ℕ))
    rw [Real.logb_pow (by norm_num), Real.logb_self_eq_one (by norm_num)] at hc
    norm_num at hc
    exact hc
  have ht := Real.logb_lt_logb (b := 3) (by norm_num) (by positivity) hfail
  rw [Real.logb_pow (by norm_num)] at ht
  exact lt_of_le_of_lt (min_le_right _ _) (ht.trans
    (mul_lt_mul_of_pos_left hlog (by positivity)))

/-- If the height cap binds, L ≤ m directly. Otherwise test the next level. -/
theorem cut_ratio (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    L h ε < 15 * (3 : ℝ) ^ cut h ε := by
  rcases (cut_le h ε).eq_or_lt with hcap | hroom
  · rw [hcap]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [show 0 < (3 : ℝ) ^ h by positivity])
  · have hfail : (1 / 100 : ℝ) ^ (3 ^ (cut h ε + 1) : ℕ) < ε := by
      exact lt_of_not_ge fun hok =>
        (Nat.lt_succ_self _).not_le (cut_maximal hε hroom hok)
    have ht := L_of_failure h hε (by positivity) hfail
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ] at ht
    linarith only [ht]

/-! ## Converting block counts to real powers -/

def r : ℝ := 1 + 2 * Real.sqrt 6 / 3

def θ : ℝ := 1 - Real.logb 3 r

theorem r_bounds : 21 / 8 < r ∧ r < 3 := by
  have hlo : 39 / 16 < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 6 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold r
  constructor <;> linarith

theorem r_pos : 0 < r := lt_trans (by norm_num) r_bounds.1

theorem theta_pos : 0 < θ := by
  have hl := Real.logb_lt_logb (b := 3) (by norm_num) r_pos r_bounds.2
  rw [Real.logb_self_eq_one (by norm_num)] at hl
  exact sub_pos.mpr hl

theorem degree_power (k : ℕ) : ((3 : ℝ) ^ k) ^ θ = (3 / r) ^ k := by
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
  unfold θ
  rw [Real.rpow_sub (by norm_num), Real.rpow_one,
    Real.rpow_logb (by norm_num) (by norm_num) r_pos]

theorem split_height {h k : ℕ} (hk : k ≤ h) :
    r ^ h * ((3 : ℝ) ^ k) ^ θ = 3 ^ k * r ^ (h - k) := by
  rw [degree_power, div_pow]
  calc
    _ = (r ^ k * r ^ (h - k)) * (3 ^ k / r ^ k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    _ = _ := by
      rw [mul_comm (r ^ k), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k r_pos.ne'), mul_comm]

theorem rounding_factor : (27 : ℝ) ^ θ < 3 / 2 := by
  rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, degree_power]
  have hc : 3 / r < 8 / 7 := (div_lt_iff r_pos).mpr (by linarith [r_bounds.1])
  exact lt_of_le_of_lt (pow_le_pow_left (div_nonneg (by norm_num) r_pos.le) hc.le 3)
    (by norm_num)

/-- One comparison handles both the cut and the direct estimate (k = 0). -/
theorem scale_comparison {h k : ℕ} {x : ℝ} (hk : k ≤ h) (hx : 0 ≤ x)
    (hsize : x ≤ 27 * (3 : ℝ) ^ k) :
    r ^ h * x ^ θ ≤ 3 / 2 * (3 ^ k * r ^ (h - k)) := by
  have hr := r_pos
  calc
    _ ≤ r ^ h * (27 * (3 : ℝ) ^ k) ^ θ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hsize theta_pos.le) (by positivity)
    _ = (27 : ℝ) ^ θ * (r ^ h * ((3 : ℝ) ^ k) ^ θ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      ring
    _ ≤ _ := by
      rw [split_height hk]
      exact mul_le_mul_of_nonneg_right rounding_factor.le (by positivity)

/-! ## The scalar recursion in smoothed-price.md

All gates at depth j use the same factor. The product starts at depth zero
for each fresh tree, including each inner tree of height h - k.
-/

def price : ℕ → ℝ
  | 0 => 1
  | H + 1 => price H * (r - 3 * ((7 / 8) ^ H / 16))

/-- Keep the unused geometric tail in the induction invariant. -/
theorem price_tail (H : ℕ) :
    (3 / 7 + 4 / 7 * (7 / 8) ^ H) * r ^ H ≤ price H := by
  have hr := r_pos
  induction H with
  | zero => norm_num [price]
  | succ H ih =>
    have ht : (0 : ℝ) ≤ (7 / 8) ^ H := by positivity
    have ht' : (7 / 8 : ℝ) ^ H ≤ 1 := pow_le_one H (by norm_num) (by norm_num)
    have hc : 0 ≤ r - 3 * ((7 / 8) ^ H / 16) := by linarith only [ht', r_bounds.1]
    have hstep : (3 / 7 + 4 / 7 * (7 / 8) ^ (H + 1)) * r ≤
        (3 / 7 + 4 / 7 * (7 / 8) ^ H) * (r - 3 * ((7 / 8) ^ H / 16)) := by
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right r_bounds.1.le ht,
        mul_le_mul_of_nonneg_right ht' ht]
    rw [price, pow_succ r]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih hc)
    linarith only [mul_le_mul_of_nonneg_right hstep (pow_nonneg hr.le H)]

theorem price_lower (H : ℕ) : 3 / 7 * r ^ H ≤ price H := by
  have hr := r_pos
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (by positivity)) (price_tail H)

theorem price_pos (H : ℕ) : 0 < price H := by
  have hr := r_pos
  exact lt_of_lt_of_le (by positivity) (price_lower H)

def β : ℝ := 5 - 2 * Real.sqrt 6

theorem beta_bounds : 0 < β ∧ β < 1 / 9 := by
  have hlo : 22 / 9 < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 6 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold β
  constructor <;> linarith

/-- U and V are the evaluations under μ₁ and μ₀. Y is the evaluation
under the unnormalized signed price Y₁. The last input is the weighted
cylinder inequality, before inserting the error estimates. -/
theorem direct_cost {h : ℕ} {d ε U V Y : ℝ} (hd : 0 ≤ d) (hthird : ε ≤ 1 / 3)
    (hu : U ≤ 1 + ε) (hv : V ≤ ε) (hy : price h * (1 - ε * Real.sqrt 3) ≤ Y)
    (hsum : Y - (1 + β) * price h * V ≤ d * U) :
    r ^ h / 64 ≤ d := by
  have ha := price_pos h
  have hb := beta_bounds
  have hu' := mul_le_mul_of_nonneg_left (show U ≤ 4 / 3 by linarith only [hu, hthird]) hd
  have hv' := mul_le_mul_of_nonneg_left (hv.trans hthird)
    (mul_nonneg (by linarith [hb.1] : 0 ≤ 1 + β) ha.le)
  have hs := mul_le_mul_of_nonneg_right hthird (Real.sqrt_nonneg 3)
  have hy' := mul_le_mul_of_nonneg_left
    (show 1 - Real.sqrt 3 / 3 ≤ 1 - ε * Real.sqrt 3 by linarith only [hs]) ha.le
  have hbase : price h * (1 - Real.sqrt 3 / 3 - (1 + β) / 3) ≤ 4 / 3 * d := by
    linarith only [hy', hy, hsum, hu', hv']
  have hsqrt : Real.sqrt 3 < 26 / 15 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hfactor : 7 / 144 ≤ 1 - Real.sqrt 3 / 3 - (1 + β) / 3 := by
    linarith only [hsqrt, hb.2]
  linarith only [price_lower h, hbase, mul_le_mul_of_nonneg_left hfactor ha.le]

/-! ## Application to recursive ternary majority -/

/-- The three evaluations in alternating.md specialized to b = 9/8. -/
def SignedBounds (m : ℕ) (A ε d : ℝ) : Prop :=
  ∃ S T : ℝ, (11 / 10 : ℝ) ^ m ≤ |S| ∧ |S - T| ≤ ε * 3 ^ m ∧
    |T| ≤ (1 + ε) * Real.exp (12 * (9 / 8) * d / A)

/-- The width bound before rounding, for any admissible cut. -/
theorem block_cost {h k : ℕ} {A ε d : ℝ} (hk : k ≤ h)
    (ha : 3 / 7 * r ^ (h - k) ≤ A)
    (he : ε ≤ (1 / 100 : ℝ) ^ (3 ^ k : ℕ))
    (hs : SignedBounds (3 ^ k) A ε d) :
    r ^ h * ((3 : ℝ) ^ k) ^ θ / 630 ≤ d := by
  have hr := r_pos
  have hA : 0 < A := lt_of_lt_of_le (by positivity) ha
  obtain ⟨S, T, hsignal, herr, hupper⟩ := hs
  have hc := composition_cost (by positivity) hA (by norm_num : (0 : ℝ) < 9 / 8)
    he hsignal herr hupper
  rw [Nat.cast_pow, Nat.cast_ofNat, show (240 : ℝ) * (9 / 8) = 270 by norm_num] at hc
  rw [split_height hk]
  linarith only [hc, mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ 3 ^ k)]

/-- Uniform bound for all heights. The small-error branch uses the signed
estimates only at the selected cut. The other branch uses three evaluations
of the same approximant on the whole tree, as in direct_cost. -/
theorem majority_cost {h : ℕ} {ε d : ℝ}
    (hd : 0 ≤ d) (hε : 0 < ε) (hthird : ε ≤ 1 / 3)
    (halt : ε ≤ 1 / 100 →
      SignedBounds (3 ^ cut h ε) (price (h - cut h ε)) ε d)
    (hdir : 1 / 100 < ε → ∃ U V Y : ℝ, U ≤ 1 + ε ∧ V ≤ ε ∧
      price h * (1 - ε * Real.sqrt 3) ≤ Y ∧
      Y - (1 + β) * price h * V ≤ d * U) :
    r ^ h * (L h ε) ^ θ / 1000 ≤ d := by
  have hx := (L_pos h hε hthird).le
  rcases le_or_gt ε (1 / 100) with hsmall | hlarge
  · have hk := cut_le h ε
    have hc := block_cost hk (price_lower _) (cut_error hε hsmall) (halt hsmall)
    rw [split_height hk] at hc
    have hs : L h ε ≤ 27 * (3 : ℝ) ^ cut h ε :=
      (cut_ratio h hε).le.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have hround := scale_comparison hk hx hs
    linarith only [hround, hc, hd]
  · obtain ⟨U, V, Y, hu, hv, hy, hsum⟩ := hdir hlarge
    have hc := direct_cost hd hthird hu hv hy hsum
    have hfail : (1 / 100 : ℝ) ^ (1 : ℕ) < ε := by simpa only [pow_one] using hlarge
    have hs : L h ε ≤ 27 * (3 : ℝ) ^ (0 : ℕ) := by
      have hl := L_of_failure h hε (by decide) hfail
      norm_num at hl ⊢
      linarith only [hl]
    have hround := scale_comparison (Nat.zero_le h) hx hs
    rw [pow_zero, one_mul, Nat.sub_zero] at hround
    linarith only [hround, hc, hd]

#print axioms exponential_bounds
#print axioms composition_cost
#print axioms zero_width_iff
#print axioms one_block_obstruction
#print axioms cut_error
#print axioms cut_maximal
#print axioms cut_eq_floor
#print axioms cut_ratio
#print axioms scale_comparison
#print axioms price_lower
#print axioms direct_cost
#print axioms block_cost
#print axioms majority_cost

end AltCost
