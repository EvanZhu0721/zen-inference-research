import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One purchase at an arbitrary binary prior

The main results for §1 of `derivations/threshold-prices.md` are
`Fair.drift` and `Fair.pays`. We also determine how far one can increase
the hinge coefficient. No posterior or test is evaluated by a limit.
-/

noncomputable section
open Finset
namespace NuThresh

/-- The likelihood ratio of predictive mass to fair mass on a live atom. -/
def factor (m b : ℝ) : ℝ := 1 + m * b

/-- Lean's division assigns zero at an impossible observation. -/
def posterior (m b : ℝ) : ℝ := (m + b) / factor m b

/-- The optional multiplier k scales only the threshold part. -/
def score (t s k x : ℝ) : ℝ := |x| + k * (t * max (s * x - t) 0)

/-- The potential Φ of §1. -/
def phi (t s : ℝ) : ℝ → ℝ := score t s 1

variable {m b t s k : ℝ}

theorem factor_bound (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    |m + b| ≤ factor m b := by
  obtain ⟨ml, mu⟩ := abs_le.mp hm
  obtain ⟨bl, bu⟩ := abs_le.mp hb
  unfold factor
  apply abs_le.mpr
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr bl)]
  · linarith only [mul_nonneg (sub_nonneg.mpr mu) (sub_nonneg.mpr bu)]

theorem factor_nonneg (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    0 ≤ factor m b :=
  (abs_nonneg _).trans (factor_bound hm hb)

theorem factor_zero (hm : |m| ≤ 1) (hb : |b| ≤ 1) (hz : factor m b = 0) :
    m + b = 0 ∧ posterior m b = 0 := by
  have h := factor_bound hm hb
  rw [hz] at h
  exact ⟨abs_eq_zero.mp (le_antisymm h (abs_nonneg _)), by simp [posterior, hz]⟩

theorem posterior_bound (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    |posterior m b| ≤ 1 := by
  rcases (factor_nonneg hm hb).eq_or_lt with hz | hp
  · rw [(factor_zero hm hb hz.symm).2, abs_zero]
    exact zero_le_one
  · rw [posterior, abs_div, abs_of_pos hp, div_le_iff hp, one_mul]
    exact factor_bound hm hb

theorem factor_mul_posterior (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    factor m b * posterior m b = m + b := by
  by_cases hz : factor m b = 0
  · rw [hz, zero_mul, (factor_zero hm hb hz).1]
  · exact mul_div_cancel₀ _ hz

/-- Clear the denominator inside both terms, even at the opposite endpoints. -/
theorem perspective (hm : |m| ≤ 1) (hb : |b| ≤ 1) (t s k : ℝ) :
    factor m b * score t s k (posterior m b) =
      |m + b| + k * (t * max (s * (m + b) - t * factor m b) 0) := by
  have hf := factor_nonneg hm hb
  have h := factor_mul_posterior hm hb
  have ha := congrArg abs h
  rw [abs_mul, abs_of_nonneg hf] at ha
  unfold score
  rw [mul_add, ha, mul_left_comm (factor m b) k, mul_left_comm (factor m b) t,
    mul_max_of_nonneg _ _ hf, mul_zero, mul_sub, mul_left_comm (factor m b) s,
    h, mul_comm (factor m b) t]

/-- The TV term saves at least twice the negative part of the product.
The two linear inequalities factor without a case split on the signs. -/
theorem tv_atom (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    |m + b| ≤ |m| + |b| + m * b - |m| * |b| := by
  have h := sub_nonneg.mpr hb
  apply abs_le.mpr
  constructor
  · have h₁ := mul_nonneg (sub_nonneg.mpr (neg_le_abs m)) h
    have h₂ := mul_nonneg (sub_nonneg.mpr (neg_le_abs b))
      (sub_nonneg.mpr (neg_le_of_abs_le hm))
    linarith only [h₁, h₂]
  · have h₁ := mul_nonneg (sub_nonneg.mpr (le_abs_self m)) h
    have h₂ := mul_nonneg (sub_nonneg.mpr (le_abs_self b))
      (sub_nonneg.mpr (le_of_abs_le hm))
    linarith only [h₁, h₂]

private theorem strike_gap (ht : 0 ≤ t) (hu : t ≤ 1) : 0 ≤ 1 - t ^ 2 := by
  rw [pow_two]
  exact sub_nonneg.mpr ((mul_le_of_le_one_right ht hu).trans hu)

/-- On the positive quadrant the raw excess over (1-t²)xy is
`-(x-t)(y-t)` before deducting the two initial hinge payments. -/
theorem hinge_atom {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (ht : 0 ≤ t) (hu : t ≤ 1) :
    t * max (x + y - t * (1 + x * y)) 0 ≤
      t * max (x - t) 0 + t * max (y - t) 0 + (1 - t ^ 2) * max (x * y) 0 := by
  have ax := mul_nonneg ht (le_max_right (x - t) 0)
  have ay := mul_nonneg ht (le_max_right (y - t) 0)
  have az := mul_nonneg (strike_gap ht hu) (le_max_right (x * y) 0)
  have bx := mul_le_mul_of_nonneg_left (le_max_left (x - t) 0) ht
  have by' := mul_le_mul_of_nonneg_left (le_max_left (y - t) 0) ht
  rw [mul_max_of_nonneg _ _ ht, mul_zero]
  refine max_le ?_ (add_nonneg (add_nonneg ax ay) az)
  rcases le_total x 0 with h | xp
  · have h₁ := sub_nonneg.mpr ((mul_le_of_le_one_right ht hy).trans hu)
    linarith only [ax, by', az, mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg ht h₁)]
  rcases le_total y 0 with h | yp
  · have h₁ := sub_nonneg.mpr ((mul_le_of_le_one_right ht hx).trans hu)
    linarith only [bx, ay, az, mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg ht h₁)]
  have bz := mul_le_mul_of_nonneg_left (le_max_left (x * y) 0) (strike_gap ht hu)
  rcases le_total t x with h | xt
  · linarith only [bx, ay, bz, mul_nonneg (sub_nonneg.mpr h) yp]
  rcases le_total t y with h | yt
  · linarith only [ax, by', bz, mul_nonneg xp (sub_nonneg.mpr h)]
  linarith only [ax, ay, bz, mul_nonneg (sub_nonneg.mpr xt) (sub_nonneg.mpr yt)]

private theorem sign_sq (hs : |s| = 1) : s * s = 1 := by
  rw [← pow_two, ← sq_abs, hs, one_pow]

private theorem positive_product (m b : ℝ) :
    max (m * b) 0 = (|m| * |b| + m * b) / 2 := by
  rw [← abs_mul]
  rcases le_total (m * b) 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]
    ring
  · rw [max_eq_left h, abs_of_nonneg h]
    ring

/-- Guaranteed saving per unit of |m| times variation. It may be negative
if the hinge is overpriced. -/
def saving (t k : ℝ) : ℝ := 1 - k * (1 - t ^ 2) / 2

/-- The last, signed term on the right cancels only after fair averaging. -/
theorem atom_bound (hm : |m| ≤ 1) (hb : |b| ≤ 1) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hs : |s| = 1) (hk : 0 ≤ k) :
    factor m b * score t s k (posterior m b) + saving t k * |m| * |b| ≤
      score t s k m + score t s k b + (2 - saving t k) * m * b := by
  have hx : |s * m| ≤ 1 := by rw [abs_mul, hs, one_mul]; exact hm
  have hy : |s * b| ≤ 1 := by rw [abs_mul, hs, one_mul]; exact hb
  have hh := hinge_atom (le_of_abs_le hx) (le_of_abs_le hy) ht hu
  rw [mul_mul_mul_comm s m s b, sign_sq hs, one_mul, ← mul_add,
    positive_product] at hh
  rw [perspective hm hb]
  unfold factor score saving
  linarith only [tv_atom hm hb, mul_le_mul_of_nonneg_left hh hk]

/-- A single atom at the strike defeats the bound without averaging.
This is also the one-point obstruction to dropping centering. -/
theorem atom_counterexample (ht : 0 < t) (hu : t < 1) (hs : |s| = 1) :
    phi t s (s * t) + phi t s (s * t) <
      factor (s * t) (s * t) * phi t s (posterior (s * t) (s * t)) := by
  have hm : |s * t| ≤ 1 := by rw [abs_mul, hs, one_mul, abs_of_pos ht]; exact hu.le
  have gap : 0 < 1 - t ^ 2 := by
    rw [pow_two]
    exact sub_pos.mpr ((mul_le_of_le_one_right ht.le hu.le).trans_lt hu)
  have upper : 0 < t + t - t * (1 + t * t) := by linarith only [mul_pos ht gap]
  unfold phi
  rw [perspective hm hm]
  simp only [score, factor, ← mul_add s, mul_mul_mul_comm s _ s _,
    ← mul_assoc s s, sign_sq hs, one_mul, abs_mul, hs, abs_of_pos ht,
    abs_of_pos (add_pos ht ht), sub_self, max_self, max_eq_left upper.le]
  linarith only [mul_pos ht upper]

section Finite
variable {ι : Type*} [Fintype ι] {p b : ι → ℝ}

/-- Fair masses and posterior means. Repeated replies and zero masses are allowed. -/
structure Fair (p b : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  bounded : ∀ i, |b i| ≤ 1
  centered : ∑ i, p i * b i = 0

def tv (p b : ι → ℝ) : ℝ := ∑ i, p i * |b i|

def tariff (p b : ι → ℝ) (V : ℝ → ℝ) : ℝ := ∑ i, p i * V (b i)

def predictive (p b : ι → ℝ) (m : ℝ) (i : ι) : ℝ := p i * factor m (b i)

/-- The cost is nonnegative and covers one purchase at every current prior. -/
def Pays (p b : ι → ℝ) (V : ℝ → ℝ) (cost : ℝ) : Prop :=
  0 ≤ cost ∧ ∀ m : ℝ, |m| ≤ 1 →
    (∑ i, predictive p b m i * V (posterior m (b i))) ≤ V m + cost

theorem Fair.tv_nonneg (h : Fair p b) : 0 ≤ tv p b :=
  sum_nonneg fun i _ => mul_nonneg (h.nonneg i) (abs_nonneg _)

theorem Fair.predictive_nonneg (h : Fair p b) (hm : |m| ≤ 1) (i : ι) :
    0 ≤ predictive p b m i :=
  mul_nonneg (h.nonneg i) (factor_nonneg hm (h.bounded i))

theorem Fair.predictive_total (h : Fair p b) (m : ℝ) :
    ∑ i, predictive p b m i = 1 := by
  simp only [predictive, factor, mul_add, mul_one, mul_left_comm (p _) m,
    sum_add_distrib, ← mul_sum, h.total, h.centered, mul_zero, add_zero]

theorem Fair.posterior_mean (h : Fair p b) (hm : |m| ≤ 1) :
    ∑ i, predictive p b m i * posterior m (b i) = m := by
  simp only [predictive, mul_assoc, factor_mul_posterior hm (h.bounded _), mul_add,
    sum_add_distrib, ← sum_mul, h.total, h.centered, one_mul, add_zero]

/-- Removing all null branches, or choosing any value there, has no effect. -/
theorem Fair.live_sum (h : Fair p b) (hm : |m| ≤ 1) (f : ι → ℝ) :
    ∑ i ∈ univ.filter (fun i => 0 < predictive p b m i), predictive p b m i * f i =
      ∑ i, predictive p b m i * f i := by
  apply sum_filter_of_ne
  intro i _ hn
  exact (h.predictive_nonneg hm i).lt_of_ne
    (fun hz => hn (by rw [← hz, zero_mul]))

/-- Quantitative bound, valid even for a multiplier that is too large to pay. -/
theorem Fair.sharp_drift (h : Fair p b) (hm : |m| ≤ 1) (ht : 0 ≤ t)
    (hu : t ≤ 1) (hs : |s| = 1) (hk : 0 ≤ k) :
    (∑ i, predictive p b m i * score t s k (posterior m (b i))) +
      saving t k * |m| * tv p b ≤ score t s k m + tariff p b (score t s k) := by
  calc
    _ = ∑ i, p i * (factor m (b i) * score t s k (posterior m (b i)) +
        saving t k * |m| * |b i|) := by
      rw [tv, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold predictive
      ring
    _ ≤ ∑ i, p i * (score t s k m + score t s k (b i) +
        (2 - saving t k) * m * b i) := by
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (atom_bound hm (h.bounded i) ht hu hs hk) (h.nonneg i)
    _ = _ := by
      simp only [tariff, mul_add, mul_left_comm (p _) ((2 - saving t k) * m),
        sum_add_distrib, ← sum_mul, ← mul_sum, h.total, h.centered,
        one_mul, mul_zero, add_zero]

theorem Fair.pays_of_le (h : Fair p b) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hs : |s| = 1) (hk : 0 ≤ k) (hc : k * (1 - t ^ 2) ≤ 2) :
    Pays p b (score t s k) (tariff p b (score t s k)) := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (h.nonneg i)
      (add_nonneg (abs_nonneg _) (mul_nonneg hk (mul_nonneg ht (le_max_right _ _))))
  intro m hm
  have hd : 0 ≤ saving t k := by unfold saving; linarith only [hc]
  exact (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hd (abs_nonneg m)) h.tv_nonneg)).trans
    (h.sharp_drift hm ht hu hs hk)

/-- The one-sided TV plus threshold payment, with the closed strike interval. -/
theorem Fair.pays (h : Fair p b) (ht : 0 ≤ t) (hu : t ≤ 1) (hs : |s| = 1) :
    Pays p b (phi t s) (tariff p b (phi t s)) :=
  h.pays_of_le ht hu hs zero_le_one (by linarith only [sq_nonneg t])

/-- The drift inequality in §1, stated using actual Bayesian updates. -/
theorem Fair.drift (h : Fair p b) (hm : |m| ≤ 1) (ht : 0 ≤ t)
    (hu : t ≤ 1) (hs : |s| = 1) :
    (∑ i, predictive p b m i * phi t s (posterior m (b i))) - phi t s m ≤
      tariff p b (phi t s) := by
  rw [sub_le_iff_le_add']
  exact (h.pays ht hu hs).2 m hm

/-- The fair initial prior spends the entire tariff. -/
theorem fair_start (p b : ι → ℝ) (V : ℝ → ℝ) :
    ∑ i, predictive p b 0 i * V (posterior 0 (b i)) = tariff p b V := by
  simp [tariff, predictive, factor, posterior]

theorem phi_zero (ht : 0 ≤ t) (s : ℝ) : phi t s 0 = 0 := by
  simp [phi, score, max_eq_right (neg_nonpos.mpr ht)]

/-- At fixed potential, the posted tariff is the least prior-independent payment. -/
theorem Fair.pays_iff (h : Fair p b) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hs : |s| = 1) (cost : ℝ) :
    Pays p b (phi t s) cost ↔ tariff p b (phi t s) ≤ cost := by
  constructor
  · intro pay
    have h₀ := pay.2 0 (by simp)
    rwa [fair_start, phi_zero ht, zero_add] at h₀
  · intro hc
    have pay := h.pays ht hu hs
    exact ⟨pay.1.trans hc, fun m hm => (pay.2 m hm).trans (add_le_add_left hc _)⟩

/-- The normalized test, with the zero value at zero supplied by real division. -/
def test (t s x : ℝ) : ℝ := t * max (s * x - t) 0 / |x|

theorem test_zero (t s : ℝ) : test t s 0 = 0 := by simp [test]

theorem tariff_decomposition (p b : ι → ℝ) (ht : 0 ≤ t) (s : ℝ) :
    tariff p b (phi t s) = tv p b + ∑ i, p i * |b i| * test t s (b i) := by
  rw [tariff, tv, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hz : b i = 0
  · simp [phi, score, hz, max_eq_right (neg_nonpos.mpr ht)]
  · rw [test, mul_assoc, mul_div_cancel₀ _ (abs_ne_zero.mpr hz)]
    simp only [phi, score, one_mul, mul_add]

theorem normalized_price (ht : 0 ≤ t) (s : ℝ) (hv : 0 < tv p b) :
    tariff p b (phi t s) / tv p b =
      1 + ∑ i, (p i * |b i| / tv p b) * test t s (b i) := by
  rw [tariff_decomposition p b ht, add_div, div_self hv.ne', sum_div]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem Fair.drift_with_saving (h : Fair p b) (hm : |m| ≤ 1) (ht : 0 ≤ t)
    (hu : t ≤ 1) (hs : |s| = 1) :
    (∑ i, predictive p b m i * phi t s (posterior m (b i))) - phi t s m +
      (1 + t ^ 2) / 2 * |m| * tv p b ≤ tariff p b (phi t s) := by
  have h₁ := h.sharp_drift hm ht hu hs zero_le_one
  rw [show saving t 1 = (1 + t ^ 2) / 2 by unfold saving; ring] at h₁
  unfold phi
  linarith only [h₁]

end Finite

section Sharpness

/-- The high reply is exactly at the strike, the other is fully revealing. -/
def pairMass (t : ℝ) (i : Bool) : ℝ := (if i then 1 else t) / (1 + t)
def pairMean (t s : ℝ) (i : Bool) : ℝ := s * (if i then t else -1)

theorem pair_fair (ht : 0 ≤ t) (hu : t ≤ 1) (hs : |s| = 1) :
    Fair (pairMass t) (pairMean t s) := by
  have hp : 0 < 1 + t := add_pos_of_pos_of_nonneg zero_lt_one ht
  constructor
  · intro i
    cases i
    · exact div_nonneg ht hp.le
    · exact div_nonneg zero_le_one hp.le
  · simp only [Fintype.sum_bool, pairMass, if_true, Bool.false_eq_true, if_false]
    rw [← add_div, div_self hp.ne']
  · intro i
    rw [pairMean, abs_mul, hs, one_mul]
    cases i
    · simp
    · simpa [abs_of_nonneg ht] using hu
  · simp only [Fintype.sum_bool, pairMass, pairMean, if_true, Bool.false_eq_true, if_false]
    ring

theorem pair_tv (ht : 0 ≤ t) (hs : |s| = 1) :
    tv (pairMass t) (pairMean t s) = 2 * t / (1 + t) := by
  simp [tv, pairMass, pairMean, Fintype.sum_bool, abs_mul, hs, abs_of_nonneg ht]
  ring

/-- Actual drift minus price. The right side is exactly
`-saving t k * |s*t| * tv (pairMass t) (pairMean t s)`. -/
theorem pair_gap (ht : 0 ≤ t) (hu : t ≤ 1) (hs : |s| = 1) (k : ℝ) :
    (∑ i, predictive (pairMass t) (pairMean t s) (s * t) i *
      score t s k (posterior (s * t) (pairMean t s i))) -
      score t s k (s * t) - tariff (pairMass t) (pairMean t s) (score t s k) =
      (k * (1 - t ^ 2) - 2) * (t ^ 2 / (1 + t)) := by
  have hm : |s * t| ≤ 1 := by rw [abs_mul, hs, one_mul, abs_of_nonneg ht]; exact hu
  have hb : |s * (-1)| ≤ 1 := by simp [hs]
  have upper : 0 ≤ t + t - t * (1 + t * t) := by
    linarith only [mul_nonneg ht (strike_gap ht hu)]
  have lower : t + (-1) - t * (1 + t * (-1)) ≤ 0 := by
    linarith only [mul_nonneg ht (sub_nonneg.mpr hu), hu]
  simp only [Fintype.sum_bool, tariff, predictive, pairMass, pairMean,
    if_true, Bool.false_eq_true, if_false]
  rw [mul_assoc _ (factor _ _), perspective hm hm,
    mul_assoc _ (factor _ _), perspective hm hb]
  simp only [score, factor, ← mul_add s, mul_mul_mul_comm s _ s _,
    ← mul_assoc s s, sign_sq hs, one_mul, abs_mul, hs, abs_of_nonneg ht,
    abs_of_nonneg (add_nonneg ht ht), abs_of_nonpos (show t + (-1) ≤ 0 by linarith),
    abs_neg, abs_one, sub_self, max_self, max_eq_left upper, max_eq_right lower,
    max_eq_right (show -1 - t ≤ 0 by linarith)]
  have ht' : t = (t * (1 + t)) / (1 + t) :=
    (mul_div_cancel_right₀ t (show 1 + t ≠ 0 by linarith)).symm
  -- Replace just the unweighted initial score by an expression with the same denominator.
  conv_lhs =>
    lhs
    rhs
    rw [mul_zero, mul_zero, add_zero, ht']
  ring

/-- The bound in `Fair.sharp_drift` is attained throughout the strike interval. -/
theorem pair_attains (ht : 0 ≤ t) (hu : t ≤ 1) (hs : |s| = 1) (k : ℝ) :
    (∑ i, predictive (pairMass t) (pairMean t s) (s * t) i *
      score t s k (posterior (s * t) (pairMean t s i))) +
      saving t k * |s * t| * tv (pairMass t) (pairMean t s) =
      score t s k (s * t) + tariff (pairMass t) (pairMean t s) (score t s k) := by
  rw [pair_tv ht hs, abs_mul, hs, abs_of_nonneg ht, saving]
  have h := pair_gap ht hu hs k
  rw [show (1 - k * (1 - t ^ 2) / 2) * (1 * t) * (2 * t / (1 + t)) =
    -((k * (1 - t ^ 2) - 2) * (t ^ 2 / (1 + t))) by ring, ← h]
  ring

/-- For positive strikes, even testing against two replies forces the exact
coefficient constraint. A zero strike makes the hinge identically zero. -/
theorem universal_iff (ht : 0 ≤ t) (hu : t ≤ 1) (hs : |s| = 1) (hk : 0 ≤ k) :
    (∀ (ι : Type) [Fintype ι] (p b : ι → ℝ), Fair p b →
      Pays p b (score t s k) (tariff p b (score t s k))) ↔
      t = 0 ∨ k * (1 - t ^ 2) ≤ 2 := by
  constructor
  · intro hall
    rcases ht.eq_or_lt with h | hp
    · exact Or.inl h.symm
    right
    have hm : |s * t| ≤ 1 := by rw [abs_mul, hs, one_mul, abs_of_pos hp]; exact hu
    have pay := (hall Bool _ _ (pair_fair ht hu hs)).2 (s * t) hm
    have pos := div_pos (pow_pos hp 2) (add_pos zero_lt_one hp)
    by_contra! bad
    have gain := mul_pos (sub_pos.mpr bad) pos
    rw [← pair_gap ht hu hs k] at gain
    linarith only [gain, pay]
  · intro h ι _ p b hf
    rcases h with hz | hc
    · subst t
      have eq : score 0 s k = phi 0 s := by funext x; simp [phi, score]
      rw [eq]
      exact hf.pays le_rfl zero_le_one hs
    · exact hf.pays_of_le ht hu hs hk hc

end Sharpness

section Rows

/-- Posterior mean from nonnegative masses for the positive and negative sign. -/
def mean (u v : ℝ) : ℝ := (u - v) / (u + v)

/-- Potential carried by a node, weighted by the probability of reaching it. -/
def value (V : ℝ → ℝ) (u v : ℝ) : ℝ := (u + v) * V (mean u v)

variable {u v a c : ℝ}

theorem mean_spec (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |mean u v| ≤ 1 ∧ (u + v) * mean u v = u - v := by
  rcases (add_nonneg hu hv).eq_or_lt with hz | hp
  · have hd : u - v = 0 := by linarith
    simp [mean, hd]
  · constructor
    · rw [mean, abs_div, abs_of_pos hp, div_le_iff hp, one_mul, abs_le]
      constructor <;> linarith
    · exact mul_div_cancel₀ _ hp.ne'

/-- Bayes' rule for the weighted value of one child, including a null child. -/
theorem child_value (V : ℝ → ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    value V (u * a) (v * c) =
      (u + v) * ((a + c) / 2 * factor (mean u v) (mean a c) *
        V (posterior (mean u v) (mean a c))) := by
  obtain ⟨hm, dm⟩ := mean_spec hu hv
  obtain ⟨hb, db⟩ := mean_spec ha hc
  have mass : (u + v) * ((a + c) / 2 * factor (mean u v) (mean a c)) = u * a + v * c := by
    calc
      _ = ((u + v) * (a + c) + ((u + v) * mean u v) * ((a + c) * mean a c)) / 2 := by
        unfold factor
        ring
      _ = _ := by rw [dm, db]; ring
  have diff : (u * a + v * c) * posterior (mean u v) (mean a c) = u * a - v * c := by
    calc
      _ = (u + v) * ((a + c) / 2 * (mean u v + mean a c)) := by
        rw [← mass, mul_assoc, mul_assoc, factor_mul_posterior hm hb]
      _ = (((u + v) * mean u v) * (a + c) + (u + v) * ((a + c) * mean a c)) / 2 := by
        ring
      _ = _ := by rw [dm, db]; ring
  rw [value, ← mul_assoc (u + v), mass]
  by_cases hz : u * a + v * c = 0
  · rw [hz, zero_mul, zero_mul]
  · have he : mean (u * a) (v * c) = posterior (mean u v) (mean a c) := by
      rw [mean, div_eq_iff hz, mul_comm (posterior _ _), diff]
    rw [he]

variable {ι : Type*} [Fintype ι] {P Q : ι → ℝ}

/-- Conditional probabilities of replies given one specified sign. -/
structure Row (P : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ P i
  total : ∑ i, P i = 1

def fairMass (P Q : ι → ℝ) (i : ι) : ℝ := (P i + Q i) / 2
def fairMean (P Q : ι → ℝ) (i : ι) : ℝ := mean (P i) (Q i)

theorem Row.fair (hP : Row P) (hQ : Row Q) : Fair (fairMass P Q) (fairMean P Q) := by
  constructor
  · exact fun i => div_nonneg (add_nonneg (hP.nonneg i) (hQ.nonneg i)) zero_le_two
  · unfold fairMass
    rw [← sum_div, sum_add_distrib, hP.total, hQ.total]
    norm_num
  · exact fun i => (mean_spec (hP.nonneg i) (hQ.nonneg i)).1
  · calc
      _ = ∑ i, (P i - Q i) / 2 := by
        apply sum_congr rfl
        intro i _
        rw [fairMass, fairMean, div_mul_eq_mul_div, (mean_spec (hP.nonneg i) (hQ.nonneg i)).2]
      _ = 0 := by rw [← sum_div, sum_sub_distrib, hP.total, hQ.total, sub_self, zero_div]

theorem Row.tv_eq (hP : Row P) (hQ : Row Q) :
    tv (fairMass P Q) (fairMean P Q) = (∑ i, |P i - Q i|) / 2 := by
  rw [tv, sum_div]
  apply sum_congr rfl
  intro i _
  rw [fairMass, fairMean, div_mul_eq_mul_div, ← (mean_spec (hP.nonneg i) (hQ.nonneg i)).2,
    abs_mul, abs_of_nonneg (add_nonneg (hP.nonneg i) (hQ.nonneg i))]

/-- A local payment can be used at any tree node. Inputs u and v are the joint
masses of reaching it with the two signs. No normalization or positivity of
their sum is required. -/
theorem Pays.purchase {V : ℝ → ℝ} {cost : ℝ}
    (pay : Pays (fairMass P Q) (fairMean P Q) V cost)
    (hP : Row P) (hQ : Row Q) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∑ i, value V (u * P i) (v * Q i)) ≤ value V u v + (u + v) * cost := by
  have h := mul_le_mul_of_nonneg_left (pay.2 _ (mean_spec hu hv).1) (add_nonneg hu hv)
  rw [mul_sum, mul_add] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  exact fun i _ => child_value V hu hv (hP.nonneg i) (hQ.nonneg i)

/-- Direct interface with two raw probability rows and the original tariff. -/
theorem Row.purchase (hP : Row P) (hQ : Row Q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : |s| = 1) :
    (∑ i, value (phi t s) (u * P i) (v * Q i)) ≤ value (phi t s) u v +
      (u + v) * tariff (fairMass P Q) (fairMean P Q) (phi t s) :=
  ((hP.fair hQ).pays ht ht' hs).purchase hP hQ hu hv

/-- Every centered fair law comes from two genuine rows. A posterior on a
reply of zero fair mass cannot be recovered and need not be specified. -/
theorem Fair.realize {p b : ι → ℝ} (h : Fair p b) :
    ∃ P Q : ι → ℝ, Row P ∧ Row Q ∧ fairMass P Q = p ∧
      ∀ i, p i ≠ 0 → fairMean P Q i = b i := by
  refine ⟨predictive p b 1, predictive p b (-1), ?_, ?_, ?_, ?_⟩
  · exact ⟨h.predictive_nonneg (by simp), h.predictive_total _⟩
  · exact ⟨h.predictive_nonneg (by simp), h.predictive_total _⟩
  · funext i
    unfold fairMass predictive factor
    ring
  · intro i hi
    unfold fairMean mean predictive factor
    have den : p i * (1 + 1 * b i) + p i * (1 + -1 * b i) = 2 * p i := by ring
    rw [den, div_eq_iff (mul_ne_zero two_ne_zero hi)]
    ring

theorem pair_realizable (ht : 0 < t) (hu : t ≤ 1) (hs : |s| = 1) :
    ∃ P Q : Bool → ℝ, Row P ∧ Row Q ∧ fairMass P Q = pairMass t ∧
      fairMean P Q = pairMean t s := by
  obtain ⟨P, Q, hP, hQ, hmass, hb⟩ := (pair_fair ht.le hu hs).realize
  refine ⟨P, Q, hP, hQ, hmass, ?_⟩
  funext i
  apply hb
  have hp := add_pos zero_lt_one ht
  cases i
  · exact (div_pos ht hp).ne'
  · exact (div_pos zero_lt_one hp).ne'

end Rows

end NuThresh

#print axioms NuThresh.perspective
#print axioms NuThresh.Fair.live_sum
#print axioms NuThresh.Fair.predictive_total
#print axioms NuThresh.Fair.posterior_mean
#print axioms NuThresh.Fair.drift
#print axioms NuThresh.Fair.drift_with_saving
#print axioms NuThresh.Fair.sharp_drift
#print axioms NuThresh.Fair.pays
#print axioms NuThresh.Fair.pays_iff
#print axioms NuThresh.atom_counterexample
#print axioms NuThresh.normalized_price
#print axioms NuThresh.pair_attains
#print axioms NuThresh.universal_iff
#print axioms NuThresh.Row.tv_eq
#print axioms NuThresh.Pays.purchase
#print axioms NuThresh.Row.purchase
#print axioms NuThresh.Fair.realize
#print axioms NuThresh.pair_realizable
