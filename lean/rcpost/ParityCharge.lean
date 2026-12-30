import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The conditional charge of a parity block

All quantities are real. The finite block and its real-weight extension
are distinguished below. The input is the *favoured* posterior expression.
-/

open Finset Real
open scoped BigOperators

noncomputable section

namespace ParityCharge

/-- Log odds of a sign with mean x. -/
def h (x : ℝ) : ℝ := log ((1 + x) / (1 - x))

/-- Conditional probability of revealing the favoured parity. -/
def gamma (r : ℝ) : ℝ := 2 * r / (1 + r)

/-- The equal-site charge per site and per reveal. -/
def multiplier (s x : ℝ) : ℝ := h x / 2 * (x ^ (1 - s) + 1 / x)

variable {ι : Type*} {I : Finset ι} {w u : ι → ℝ} {s x r : ℝ}

private theorem oddsSeries (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ => 2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1)) (h x) := by
  rw [h, log_div (by linarith [hx.1]) (by linarith [hx.2])]
  exact hasSum_log_sub_log_of_abs_lt_one (by rw [abs_of_pos hx.1]; exact hx.2)

theorem twice_le_h (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 2 * x ≤ h x := by
  have hx0 := hx.1
  have h0 := le_hasSum (oddsSeries hx) 0 (fun _ _ => by positivity)
  simpa using h0

/-- A tangent bound for each natural power, at a weighted geometric mean.
The case k = 0 is used by the constant term of h(x)/x. -/
theorem powerMean (hu : ∀ i ∈ I, 0 < u i) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hs : ∑ i ∈ I, w i = s) (hx : 0 < x)
    (hm : ∑ i ∈ I, w i * log (u i) = s * log x) (k : ℕ) :
    s * x ^ k ≤ ∑ i ∈ I, w i * u i ^ k := by
  have ht (i : ι) (hi : i ∈ I) :
      1 + (k : ℝ) * (log (u i) - log x) ≤ (u i) ^ k / x ^ k := by
    have hp := hu i hi
    have ht := log_le_sub_one_of_pos (show 0 < (u i) ^ k / x ^ k by positivity)
    rw [log_div (by positivity) (by positivity), log_pow, log_pow] at ht
    linarith
  calc
    s * x ^ k = ∑ i ∈ I, (w i + k * (w i * log (u i) - w i * log x)) * x ^ k := by
      rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, hs, hm]
      ring
    _ ≤ ∑ i ∈ I, w i * u i ^ k := by
      refine sum_le_sum fun i hi => ?_
      have hi' := (le_div_iff (pow_pos hx k)).mp (ht i hi)
      convert mul_le_mul_of_nonneg_left hi' (hw i hi) using 1
      ring

private def term (r x : ℝ) (k : ℕ) : ℝ :=
  2 * (1 / (2 * (k : ℝ) + 1)) * (x ^ (2 * k + 2) + r * x ^ (2 * k))

private theorem chargeSeries (hx : x ∈ Set.Ioo (0 : ℝ) 1) (r : ℝ) :
    HasSum (term r x) (h x * (x + r / x)) := by
  convert (oddsSeries hx).mul_right (x + r / x) using 1
  funext k
  have hx0 := hx.1
  unfold term
  rw [pow_add, pow_succ]
  field_simp
  ring

/-- Holding the log mean fixed, equal sites minimize the numerator.
The coefficient r may be any nonnegative real in this comparison. -/
theorem weightedJensen (hu : ∀ i ∈ I, u i ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i = s)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hm : ∑ i ∈ I, w i * log (u i) = s * log x) (hr : 0 ≤ r) :
    s * (h x * (x + r / x)) ≤ ∑ i ∈ I, w i * (h (u i) * (u i + r / u i)) := by
  have hseries (i : ι) (hi : i ∈ I) :
      HasSum (fun k => w i * term r (u i) k) (w i * (h (u i) * (u i + r / u i))) :=
    (chargeSeries (hu i hi) r).mul_left (w i)
  refine hasSum_le (fun k => ?_) ((chargeSeries hx r).mul_left s) (hasSum_sum hseries)
  have hp := powerMean (fun i hi => (hu i hi).1) hw hs hx.1 hm
  have ht := add_le_add (hp (2 * k + 2)) (mul_le_mul_of_nonneg_left (hp (2 * k)) hr)
  let c : ℝ := 2 * (1 / (2 * (k : ℝ) + 1))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  rw [mul_sum, ← sum_add_distrib] at ht
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ht hc).trans (le_of_eq ?_))
  · dsimp [term, c]
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp [term, c]
    ring

/-- Exact normalization for one value repeated with mass s. -/
theorem equalCharge (hx : 0 < x) (hr : x ^ s = r) :
    s * gamma r * multiplier s x = s * (h x * (x + r / x)) / (1 + r) := by
  have hr0 : 0 < r := hr ▸ rpow_pos_of_pos hx s
  rw [gamma, multiplier, rpow_sub hx, rpow_one, hr]
  field_simp
  ring

/-- Jensen comparison at the actual root of the product. -/
theorem weightedComparison (hu : ∀ i ∈ I, u i ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i = s) (hs0 : 0 < s) :
    let r := ∏ i ∈ I, (u i) ^ w i
    let x := r ^ (1 / s)
    x ∈ Set.Ioo (0 : ℝ) 1 ∧
    s * gamma r * multiplier s x ≤
      (∑ i ∈ I, w i * (h (u i) * (u i + r / u i))) / (1 + r) := by
  intro r x
  have hr : 0 < r := prod_pos fun i hi => rpow_pos_of_pos (hu i hi).1 _
  have hl : log r = ∑ i ∈ I, w i * log (u i) := by
    rw [show r = ∏ i ∈ I, u i ^ w i from rfl,
      log_prod _ _ fun i hi => (rpow_pos_of_pos (hu i hi).1 _).ne']
    exact sum_congr rfl fun i hi => log_rpow (hu i hi).1 _
  have hm : ∑ i ∈ I, w i * log (u i) = s * log x := by
    dsimp [x]
    rw [← hl, log_rpow hr]
    field_simp
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := by
    have hneg : log r < 0 := by
      rw [hl]
      obtain ⟨j, hj, hjw⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne hs0.ne')
      refine sum_neg' (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi)
        (log_neg (hu i hi).1 (hu i hi).2).le) ⟨j, hj, ?_⟩
      exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (hw j hj) (Ne.symm hjw))
        (log_neg (hu j hj).1 (hu j hj).2)
    exact ⟨rpow_pos_of_pos hr _, rpow_lt_one hr.le ((log_neg_iff hr).mp hneg) (by positivity)⟩
  have hprod : x ^ s = r := by
    dsimp [x]
    rw [← rpow_mul hr.le, one_div, inv_mul_cancel hs0.ne', rpow_one]
  refine ⟨hx, ?_⟩
  calc
    s * gamma r * multiplier s x = s * (h x * (x + r / x)) / (1 + r) :=
      equalCharge hx.1 hprod
    _ ≤ _ := div_le_div_of_nonneg_right (weightedJensen hu hw hs hx hm hr.le) (by positivity)

/-- Real Bernoulli gives an affine lower bound in the block size.
Here h(x)/2 * (1/x - 1) is h(x)/(exp(h(x)) - 1). -/
theorem bernoulliBound (hs : 2 ≤ s) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    h x + s * (h x / 2 * (1 / x - 1)) ≤ multiplier s x := by
  have hx0 := hx.1
  have ht := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ 1 / x - 1 by linarith [one_div_pos.mpr hx0])
    (show 1 ≤ s - 1 by linarith)
  rw [add_sub_cancel, one_div, inv_rpow hx0.le, ← rpow_neg hx0.le, neg_sub] at ht
  have hh : 0 ≤ h x / 2 := by linarith [twice_le_h hx]
  unfold multiplier
  rw [one_div]
  linarith only [mul_le_mul_of_nonneg_left ht hh]

/-- A tangent estimate with a sharp uniform intercept for s ≥ 2. -/
private theorem affineLogBound {z q : ℝ} (hs : 2 ≤ s) (hq : 0 < q)
    (h2 : 2 ≤ z + 2 * q) (he : exp z * q = z + q) :
    2 + log (s / 2) ≤ z + s * q := by
  have hs0 : 0 < s := by linarith
  rcases le_total (1 / 2 : ℝ) q with hb | hb
  · have ht := log_le_sub_one_of_pos (show 0 < s / 2 by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hb)]
  · have h3 : 1 ≤ log 3 := by
      have ht := twice_le_h (x := 1 / 2) (by constructor <;> norm_num)
      norm_num [h] at ht
      exact ht
    have hlow := log_le_log (show (0 : ℝ) < 3 by norm_num)
      (show 3 ≤ exp z * (2 * q) by linarith)
    rw [log_mul (exp_pos z).ne' (by positivity), log_exp] at hlow
    have ht := log_le_sub_one_of_pos (show 0 < s * q by positivity)
    rw [log_mul hs0.ne' hq.ne'] at ht
    rw [log_mul (by norm_num) hq.ne'] at hlow
    rw [log_div hs0.ne' (by norm_num)]
    linarith

/-- Sharp as a uniform additive constant when s ranges over sizes ≥ 2. -/
theorem sharpLower (hs : 2 ≤ s) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    2 + log (s / 2) ≤ multiplier s x := by
  have hx0 := hx.1
  have hx1 := hx.2
  have hh := twice_le_h hx
  have hi : 1 < 1 / x := by rw [lt_div_iff hx0]; linarith
  refine le_trans (affineLogBound hs (mul_pos (by linarith : 0 < h x / 2)
    (sub_pos.mpr hi)) ?_ ?_) (bernoulliBound hs hx)
  · field_simp
    rw [le_div_iff (by positivity)]
    linarith
  · have he : exp (h x) = (1 + x) / (1 - x) :=
      exp_log (div_pos (by linarith) (by linarith))
    rw [he]
    have hd : 0 < 1 - x := by linarith
    field_simp
    ring

theorem oneLeMultiplier (s : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ multiplier s x := by
  have hx0 := hx.1
  have hh := twice_le_h hx
  have hi : 1 ≤ h x / 2 * (1 / x) := by
    rw [← mul_div_assoc, mul_one, le_div_iff hx0]
    linarith
  unfold multiplier
  rw [mul_add]
  exact hi.trans (le_add_of_nonneg_left
    (mul_nonneg (by linarith) (rpow_pos_of_pos hx0 (1 - s)).le))

/-- The requested constant also works below mass one. -/
theorem multiplierLower (hs0 : 0 < s) (hs : s ≤ 1 ∨ 2 ≤ s)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 + log s ≤ multiplier s x := by
  rcases hs with hs | hs
  · exact le_trans (by linarith [log_le_sub_one_of_pos hs0]) (oneLeMultiplier s hx)
  · apply le_trans _ (sharpLower hs hx)
    rw [log_div hs0.ne' (by norm_num)]
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

/-- The infimum c_s from rcbetter §1, with natural logarithms. -/
def c (s : ℝ) : ℝ := sInf (multiplier s '' Set.Ioo (0 : ℝ) 1)

theorem cLower (hs : 2 ≤ s) : 2 + log (s / 2) ≤ c s := by
  apply le_csInf (Set.image_nonempty.mpr (Set.nonempty_Ioo.mpr zero_lt_one))
  rintro _ ⟨x, hx, rfl⟩
  exact sharpLower hs hx

theorem cLeMultiplier (s : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    c s ≤ multiplier s x := by
  have hb : BddBelow (multiplier s '' Set.Ioo (0 : ℝ) 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact zero_le_one.trans (oneLeMultiplier s hy)
  exact csInf_le hb ⟨x, hx, rfl⟩

/-- Weighted form of the second comparison in rcbetter (6). -/
theorem weightedInfimum (hu : ∀ i ∈ I, u i ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i = s) (hs0 : 0 < s) :
    let r := ∏ i ∈ I, (u i) ^ w i
    s * gamma r * c s ≤
      (∑ i ∈ I, w i * (h (u i) * (u i + r / u i))) / (1 + r) := by
  intro r
  have hr : 0 < r := prod_pos fun i hi => rpow_pos_of_pos (hu i hi).1 _
  obtain ⟨hx, hj⟩ := weightedComparison hu hw hs hs0
  exact le_trans (mul_le_mul_of_nonneg_left (cLeMultiplier s hx)
    (show 0 ≤ s * gamma r by unfold gamma; positivity)) hj

/-- Real-weight extension, including the small-mass branch. -/
theorem weightedCharge (hu : ∀ i ∈ I, u i ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i = s) (hs0 : 0 < s)
    (hsize : s ≤ 1 ∨ 2 ≤ s) :
    let r := ∏ i ∈ I, (u i) ^ w i
    s * gamma r * (1 + log s) ≤
      (∑ i ∈ I, w i * (h (u i) * (u i + r / u i))) / (1 + r) := by
  intro r
  have hr : 0 < r := prod_pos fun i hi => rpow_pos_of_pos (hu i hi).1 _
  obtain ⟨hx, hj⟩ := weightedComparison hu hw hs hs0
  exact le_trans (mul_le_mul_of_nonneg_left (multiplierLower hs0 hsize hx)
    (show 0 ≤ s * gamma r by unfold gamma; positivity)) hj

/-- A block of arbitrary positive integer size, with real site means.
No independent hypotheses about the product or the read probability. -/
theorem parityCharge (hne : I.Nonempty) (hu : ∀ i ∈ I, u i ∈ Set.Ioo (0 : ℝ) 1) :
    let s : ℝ := I.card
    let r := ∏ i ∈ I, u i
    s * gamma r * (1 + log s) ≤
      (∑ i ∈ I, h (u i) * (u i + r / u i)) / (1 + r) := by
  have hs0 : 0 < (I.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hsize : (I.card : ℝ) ≤ 1 ∨ 2 ≤ (I.card : ℝ) := by
    exact_mod_cast (show I.card ≤ 1 ∨ 2 ≤ I.card by omega)
  simpa using weightedCharge (w := fun _ => 1) hu (by simp) (by simp) hs0 hsize

/-- With the paper's size restriction one gets the stronger constant. -/
theorem parityChargeSharp (hs : 2 ≤ I.card) (hu : ∀ i ∈ I, u i ∈ Set.Ioo (0 : ℝ) 1) :
    let s : ℝ := I.card
    let r := ∏ i ∈ I, u i
    s * gamma r * (2 + log (s / 2)) ≤
      (∑ i ∈ I, h (u i) * (u i + r / u i)) / (1 + r) := by
  intro s r
  have hs' : 2 ≤ s := by dsimp [s]; exact_mod_cast hs
  have hs0 : 0 < s := by linarith
  have hr : 0 < r := prod_pos fun i hi => (hu i hi).1
  apply le_trans (mul_le_mul_of_nonneg_left (cLower hs')
    (show 0 ≤ s * gamma r by unfold gamma; positivity))
  simpa [s, r] using weightedInfimum (w := fun _ => 1) hu (by simp) (by simp) hs0

/-! ## Counterexamples and the sharp intercept -/

/-- An upper envelope useful for refuting proposed improvements at small x. -/
theorem multiplierUpper (s : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    multiplier s x ≤ (1 + x ^ (2 - s)) / (1 - x) := by
  have hx0 := hx.1
  have hd : 0 < 1 - x := sub_pos.mpr hx.2
  have hh : h x ≤ 2 * x / (1 - x) := by
    refine le_trans (log_le_sub_one_of_pos
      (show 0 < (1 + x) / (1 - x) by positivity)) (le_of_eq ?_)
    field_simp
    ring
  calc
    multiplier s x ≤ 2 * x / (1 - x) / 2 * (x ^ (1 - s) + 1 / x) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh (by norm_num)) (by positivity)
    _ = (1 + x ^ (2 - s)) / (1 - x) := by
      rw [show 2 - s = 1 + (1 - s) by ring, rpow_add hx0, rpow_one]
      field_simp
      ring

/-- For mass below two, every putative lower bound above one fails. -/
theorem belowTwoWitness (hs : s < 2) {t : ℝ} (ht : 1 < t) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, multiplier s x < t := by
  have ht0 : 0 < t := by linarith
  let δ := (t - 1) / 2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have he : 0 < 2 - s := by linarith
  obtain ⟨x, hx0, hx⟩ := exists_between (lt_min
    (show 0 < δ / t by positivity) (rpow_pos_of_pos hd (2 - s)⁻¹))
  obtain ⟨ha, hb⟩ := lt_min_iff.mp hx
  have hx1 : x < 1 := ha.trans ((div_lt_iff ht0).mpr (by dsimp [δ]; linarith))
  have hp := rpow_lt_rpow hx0.le hb he
  rw [← rpow_mul hd.le, inv_mul_cancel he.ne', rpow_one] at hp
  refine ⟨x, ⟨hx0, hx1⟩, lt_of_le_of_lt (multiplierUpper s ⟨hx0, hx1⟩) ?_⟩
  rw [div_lt_iff (sub_pos.mpr hx1)]
  replace ha := (lt_div_iff ht0).mp ha
  dsimp [δ] at ha hp
  linarith

theorem cBelowTwo (hs : s < 2) : c s = 1 := by
  apply le_antisymm
  · by_contra! ht
    obtain ⟨x, hx, hlt⟩ := belowTwoWitness hs ht
    exact (cLeMultiplier s hx).not_lt hlt
  · apply le_csInf (Set.image_nonempty.mpr (Set.nonempty_Ioo.mpr zero_lt_one))
    rintro _ ⟨x, hx, rfl⟩
    exact oneLeMultiplier s hx

/-- A single site of weight s refutes the proposed all-real extension.
Its product is x^s, with exactly the same normalization as weightedCharge. -/
theorem fractionalFailure (hs : 1 < s) (hs' : s < 2) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      let r := x ^ s
      s * (h x * (x + r / x)) / (1 + r) < s * gamma r * (1 + log s) := by
  obtain ⟨x, hx, hlt⟩ := belowTwoWitness hs' (lt_add_of_pos_right 1 (log_pos hs))
  have hr := rpow_pos_of_pos hx.1 s
  refine ⟨x, hx, ?_⟩
  dsimp only
  rw [← equalCharge hx.1 rfl]
  exact mul_lt_mul_of_pos_left hlt (by unfold gamma; positivity)

/-- Two equal sites approach 2 in the normalized charge. -/
theorem twoWitness {t : ℝ} (ht : 2 < t) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, multiplier 2 x < t := by
  have ht0 : 0 < t := by linarith
  obtain ⟨x, hx0, hxt⟩ := exists_between (div_pos (sub_pos.mpr ht) ht0)
  have hx1 : x < 1 := hxt.trans ((div_lt_iff ht0).mpr (by linarith))
  refine ⟨x, ⟨hx0, hx1⟩, lt_of_le_of_lt (multiplierUpper 2 ⟨hx0, hx1⟩) ?_⟩
  rw [sub_self, rpow_zero, div_lt_iff (sub_pos.mpr hx1)]
  linarith [(lt_div_iff ht0).mp hxt]

theorem cTwo : c 2 = 2 := by
  apply le_antisymm
  · by_contra! ht
    obtain ⟨x, hx, hlt⟩ := twoWitness ht
    exact (cLeMultiplier 2 hx).not_lt hlt
  · simpa using cLower (s := 2) le_rfl

/-- Every larger additive constant fails on a genuine two-site block. -/
theorem largerInterceptFails {a : ℝ} (ha : 2 - log 2 < a) :
    ∃ u : Fin 2 → ℝ, (∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) ∧
      let r := ∏ i, u i
      (∑ i, h (u i) * (u i + r / u i)) / (1 + r) <
        2 * gamma r * (a + log 2) := by
  obtain ⟨x, hx, hlt⟩ := twoWitness (show 2 < a + log 2 by linarith)
  have hx0 := hx.1
  refine ⟨fun _ => x, fun _ => hx, ?_⟩
  have he := equalCharge (s := 2) hx0 (rpow_two x)
  have ht := mul_lt_mul_of_pos_left hlt (show 0 < 2 * gamma (x ^ 2) by
    unfold gamma
    positivity)
  rw [he] at ht
  simpa [Finset.prod_const, Finset.sum_const, nsmul_eq_mul] using ht

/-! ## From evidence to the block expression -/

theorem hTanh (t : ℝ) : h (tanh (t / 2)) = t := by
  have hc := (cosh_pos (t / 2)).ne'
  rw [h, tanh_eq_sinh_div_cosh, one_add_div hc, one_sub_div hc,
    div_div_div_cancel_right _ hc, cosh_add_sinh, cosh_sub_sinh, ← exp_sub, log_exp]
  ring

theorem tanhSite {t : ℝ} (ht : 0 < t) : tanh (t / 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [tanh_eq_sinh_div_cosh]
  constructor
  · apply div_pos _ (cosh_pos _)
    rw [sinh_eq]
    exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (by norm_num)
  · rw [div_lt_iff (cosh_pos _), one_mul]
    exact sinh_lt_cosh _

/-- Use products over the other sites so the zero-evidence case has
no division by a site mean, even inside the statement. -/
theorem evidenceCharge [DecidableEq ι] (hne : I.Nonempty)
    {t : ι → ℝ} (ht : ∀ i ∈ I, 0 ≤ t i) :
    let u := fun i => tanh (t i / 2)
    let s : ℝ := I.card
    let r := ∏ i ∈ I, u i
    s * gamma r * (1 + log s) ≤
      (∑ i ∈ I, t i * (u i + ∏ j ∈ I.erase i, u j)) / (1 + r) := by
  intro u s r
  by_cases hp : ∀ i ∈ I, 0 < t i
  · have hu : ∀ i ∈ I, u i ∈ Set.Ioo (0 : ℝ) 1 := fun i hi => tanhSite (hp i hi)
    apply le_trans (parityCharge hne hu)
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have he : (∏ j ∈ I, u j) / u i = ∏ j ∈ I.erase i, u j :=
      (div_eq_iff (hu i hi).1.ne').mpr (prod_erase_mul I u hi).symm
    rw [he, show h (u i) = t i from hTanh (t i)]
  · push_neg at hp
    obtain ⟨k, hk, hk0⟩ := hp
    have hr : r = 0 := prod_eq_zero hk (by simp [u, le_antisymm hk0 (ht k hk)])
    have hu : ∀ i ∈ I, 0 ≤ u i := by
      intro i hi
      rcases (ht i hi).eq_or_lt with he | hpos
      · simp [u, ← he]
      · exact (tanhSite hpos).1.le
    rw [hr]
    simp only [gamma, mul_zero, add_zero, zero_div, zero_mul, div_one]
    refine sum_nonneg fun i hi => mul_nonneg (ht i hi) (add_nonneg (hu i hi) ?_)
    exact prod_nonneg fun j hj => hu j (mem_of_mem_erase hj)

/-- The approximation gamma(r) ≈ 2r breaks the lower bound even when
2r is a valid probability. Both sites have mean 2/3. -/
theorem linearRevealFails :
    let u : Fin 2 → ℝ := fun _ => 2 / 3
    let r := ∏ i, u i
    0 < 2 * r ∧ 2 * r < 1 ∧
    (∑ i, h (u i) * (u i + r / u i)) / (1 + r) < 2 * (2 * r) * (1 + log 2) := by
  have h5 : log 5 ≤ 2 * log 2 + 1 / 4 - 1 / 81 := by
    have he : log 5 = 2 * (log 2 + log (9 / 8)) + log (80 / 81) := by
      rw [← log_mul (by norm_num) (by norm_num),
        show (2 : ℝ) * log (2 * (9 / 8)) = log ((2 * (9 / 8)) ^ 2) by
          rw [log_pow]; norm_num,
        ← log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num),
      log_le_sub_one_of_pos (show (0 : ℝ) < 80 / 81 by norm_num)]
  norm_num [Finset.prod_const, Finset.sum_const, nsmul_eq_mul, h]
  rw [div_lt_iff (by norm_num)]
  have h2 : log 2 < 699 / 1000 := log_two_lt_d9.trans (by norm_num)
  linarith only [h5, h2]

#print axioms parityCharge
#print axioms parityChargeSharp
#print axioms weightedComparison
#print axioms weightedInfimum
#print axioms weightedCharge
#print axioms cLower
#print axioms cBelowTwo
#print axioms cTwo
#print axioms fractionalFailure
#print axioms largerInterceptFails
#print axioms evidenceCharge
#print axioms linearRevealFails
end ParityCharge

end
