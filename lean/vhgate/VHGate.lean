import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The linear gate in §3 of The value of a variance hint

Start with Raw.equation10 for raw observations, or equation10 for abstract
batch estimates. Repeated.unbounded tests a relaxation of the schedule.

The probability space is the law of all pilot data after fixing the history at
entry to one block. The statistics can be dependent. Only their marginal mean
square errors enter the proof. Write q for the paper's s².
-/

noncomputable section

open Finset MeasureTheory

namespace VHGate

/-! ## Finite geometric sums -/

/-- A finite set of terms separated by a factor of at least r.
No consecutive-index or nonempty-set assumption is needed. -/
theorem geometric_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) {r cap : ℝ}
    (hr : 1 < r) (hc : 0 ≤ cap) (hcap : ∀ i ∈ S, f i ≤ cap)
    (gap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r * f i ≤ f j ∨ r * f j ≤ f i) :
    ∑ i ∈ S, f i ≤ r * cap / (r - 1) := by
  classical
  have rp : 0 < r := lt_trans zero_lt_one hr
  have dp : 0 < r - 1 := sub_pos.mpr hr
  suffices aux : (r - 1) * ∑ i ∈ S, f i ≤ r * cap from
    (le_div_iff dp).mpr (by rwa [mul_comm])
  -- Negative terms may be discarded when the maximum itself is negative.
  induction S using Finset.induction_on_max_value f generalizing cap with
  | h0 => simpa only [sum_empty, mul_zero] using mul_nonneg rp.le hc
  | step a s ha hm ih =>
    have ac := hcap a (mem_insert_self a s)
    have sub := subset_insert a s
    by_cases hp : 0 ≤ f a
    · have hsmall (i) (hi : i ∈ s) : f i ≤ f a / r := by
        apply (le_div_iff rp).mpr
        rw [mul_comm]
        rcases gap i (sub hi) a (mem_insert_self a s)
            (by rintro rfl; exact ha hi) with h | h
        · exact h
        · exact (mul_le_mul_of_nonneg_left (hm i hi) rp.le).trans (h.trans (hm i hi))
      have h := ih (div_nonneg hp rp.le) hsmall
        (fun i hi j hj => gap i (sub hi) j (sub hj))
      rw [mul_div_cancel₀ _ rp.ne'] at h
      rw [sum_insert ha]
      linarith only [h, mul_le_mul_of_nonneg_left ac rp.le]
    · have hneg : ∑ i ∈ insert a s, f i ≤ 0 := by
        apply sum_nonpos
        intro i hi
        rcases mem_insert.mp hi with rfl | h
        · exact le_of_not_ge hp
        · exact (hm i h).trans (le_of_not_ge hp)
      exact (mul_nonpos_of_nonneg_of_nonpos dp.le hneg).trans (mul_nonneg rp.le hc)

/-- Each later variance proxy is at most half of every earlier one. -/
def Halving (S : Finset ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → 2 * q j ≤ q i

theorem halving_of_adjacent {N : ℕ} {q : ℕ → ℝ}
    (hq : ∀ i < N, 0 ≤ q i) (step : ∀ i, i + 1 < N → 2 * q (i + 1) ≤ q i) :
    Halving (range N) q := by
  intro i _ j hj hij
  replace hj := mem_range.mp hj
  change i + 1 ≤ j at hij
  induction j, hij using Nat.le_induction with
  | base => exact step i hj
  | succ j _ ih =>
    have hj' : j < N := Nat.lt_trans (Nat.lt_succ_self j) hj
    have prev : 2 * q j ≤ q i := ih hj'
    exact (step j hj).trans (by linarith only [prev, hq j hj'])

/-- Two disjoint regimes of the expected charge on large passes. -/
def budget (b d q : ℝ) : ℝ :=
  5 * ((if max b (2 * d) < q then 1 / √q else 0) +
       2 * (if max b (2 * d) < q then b / q else 0)) +
  15 * (if 2 * d < b ∧ q ≤ b then q / b else 0)

def tailConstant : ℝ := 5 * (1 / (√2 - 1) + 4) + 30

private theorem sqrt_two_gt : (1 : ℝ) < √2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem numeric_bound : 6 + tailConstant < 80 := by
  have h : (4 / 3 : ℝ) ≤ √2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hi : 1 / (√2 - 1) ≤ (3 : ℝ) := by
    apply (div_le_iff (sub_pos.mpr sqrt_two_gt)).mpr
    linarith
  unfold tailConstant
  linarith

/-- The two finite sums in the proof of (10).
In particular, q = b belongs only to the second sum when b > 2d. -/
theorem budget_sum {S : Finset ℕ} {q : ℕ → ℝ} {b d : ℝ}
    (hb : 0 ≤ b) (hd : 1 ≤ d) (half : Halving S q) :
    ∑ i ∈ S, budget b d (q i) ≤ tailConstant := by
  let H := S.filter (fun i => max b (2 * d) < q i)
  let L := S.filter (fun i => 2 * d < b ∧ q i ≤ b)
  have subH : H ⊆ S := filter_subset _ _
  have subL : L ⊆ S := filter_subset _ _
  have high (i) (hi : i ∈ H) : b < q i ∧ 2 < q i := by
    have h := max_lt_iff.mp (mem_filter.mp hi).2
    exact ⟨h.1, by linarith only [h.2, hd]⟩
  have pos (i) (hi : i ∈ H) : 0 < q i := hb.trans_lt (high i hi).1
  have low (i) (hi : i ∈ L) : 0 < b ∧ q i ≤ b := by
    have h := (mem_filter.mp hi).2
    exact ⟨by linarith only [h.1, hd], h.2⟩
  -- On H, the two terms grow by factors of at least √2 and 2.
  have rootGap (i) (hi : i ∈ H) (j) (hj : j ∈ H) (lt : i < j) :
      √2 * (1 / √(q i)) ≤ 1 / √(q j) := by
    have e := Real.sqrt_le_sqrt (half i (subH hi) j (subH hj) lt)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at e
    rw [← mul_div_assoc, mul_one, div_le_div_iff (Real.sqrt_pos.mpr (pos i hi))
      (Real.sqrt_pos.mpr (pos j hj)), one_mul]
    exact e
  have hroot : ∑ i ∈ H, 1 / √(q i) ≤ 1 / (√2 - 1) := by
    have e := geometric_sum H (fun i => 1 / √(q i)) sqrt_two_gt
      (show 0 ≤ 1 / √2 by positivity)
      (fun i hi => one_div_le_one_div_of_le (by positivity)
        (Real.sqrt_le_sqrt (high i hi).2.le))
      (fun i hi j hj ne => (lt_or_gt_of_ne ne).imp (rootGap i hi j hj) (rootGap j hj i hi))
    rwa [mul_div_cancel₀ _ (ne_of_gt (by positivity : (0 : ℝ) < √2))] at e
  have ratioGap (i) (hi : i ∈ H) (j) (hj : j ∈ H) (lt : i < j) :
      2 * (b / q i) ≤ b / q j := by
    rw [← mul_div_assoc, div_le_div_iff (pos i hi) (pos j hj)]
    calc
      _ = b * (2 * q j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (half i (subH hi) j (subH hj) lt) hb
  have hratio : ∑ i ∈ H, b / q i ≤ 2 := by
    have e := geometric_sum H (fun i => b / q i) (show (1 : ℝ) < 2 by norm_num)
      zero_le_one (fun i hi => (div_le_one (pos i hi)).mpr (high i hi).1.le)
      (fun i hi j hj ne => (lt_or_gt_of_ne ne).imp (ratioGap i hi j hj) (ratioGap j hj i hi))
    norm_num at e
    exact e
  -- On L, q/b runs in the opposite direction.
  have lowGap (i) (hi : i ∈ L) (j) (hj : j ∈ L) (lt : i < j) :
      2 * (q j / b) ≤ q i / b := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (half i (subL hi) j (subL hj) lt) hb
  have hlow : ∑ i ∈ L, q i / b ≤ 2 := by
    have e := geometric_sum L (fun i => q i / b) (show (1 : ℝ) < 2 by norm_num)
      zero_le_one (fun i hi => (div_le_one (low i hi).1).mpr (low i hi).2)
      (fun i hi j hj ne => (lt_or_gt_of_ne ne).symm.imp (lowGap j hj i hi) (lowGap i hi j hj))
    norm_num at e
    exact e
  simp only [H, L, sum_filter] at hroot hratio hlow
  simp only [budget, sum_add_distrib, ← Finset.mul_sum, tailConstant]
  linarith only [hroot, hratio, hlow]

/-! ## One batch and its gate -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The signed statistics T_C, T_B and the quadratic statistic V in (8). -/
structure Batch (Ω : Type*) where
  old : Ω → ℝ
  new : Ω → ℝ
  energy : Ω → ℝ

/-- A mean square error bound around a specified population target. -/
structure Moment (μ : Measure Ω) (f : Ω → ℝ) (m q : ℝ) : Prop where
  measurable : Measurable f
  integrable : Integrable (fun ω => (f ω - m) ^ 2) μ
  bound : (∫ ω, (f ω - m) ^ 2 ∂μ) ≤ q

structure Estimates (μ : Measure Ω) (X : Batch Ω) (c t q : ℝ) : Prop where
  old : Moment μ X.old c q
  new : Moment μ X.new t q
  energy : Moment μ X.energy q q

/-- At the terminal cutoff only the drift test is disabled. -/
def drift (B t : ℝ) : ℝ := if B < 1 then |t| else 0

def gate (B : ℝ) (X : Batch Ω) : Set Ω :=
  {ω | max (X.energy ω) (drift B (X.new ω)) ≤ 1 + |X.old ω| / 16}

theorem drift_nonneg (B t : ℝ) : 0 ≤ drift B t := by
  unfold drift
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem Estimates.gate_measurable {X : Batch Ω} {c t q : ℝ}
    (h : Estimates μ X c t q) (B : ℝ) : MeasurableSet (gate B X) := by
  have hm : Measurable (fun ω => drift B (X.new ω)) := by
    unfold drift
    by_cases hb : B < 1
    · simp only [if_pos hb]
      exact continuous_abs.measurable.comp h.new.measurable
    · simp only [if_neg hb]
      exact measurable_const
  exact measurableSet_le (h.energy.measurable.max hm)
    (measurable_const.add ((continuous_abs.measurable.comp h.old.measurable).div_const _))

/-- Deterministic necessity of a large error on a pass. The first error
uses signed T_B before taking absolute values when drift wins. -/
theorem pass_forces_error {c t B q : ℝ} {X : Batch Ω} {ω : Ω}
    (large : 2 * (1 + |c| / 16) < max (drift B t) q) (pass : ω ∈ gate B X) :
    max (drift B t) q / 2 <
      (if drift B t ≤ q then |X.energy ω - q| else |X.new ω - t|) +
        |X.old ω - c| / 16 := by
  obtain ⟨hv, ht⟩ := max_le_iff.mp (show max (X.energy ω) (drift B (X.new ω)) ≤
    1 + |X.old ω| / 16 from pass)
  have hc := abs_sub_abs_le_abs_sub (X.old ω) c
  split
  next h =>
    rw [max_eq_right h] at large ⊢
    linarith only [large, hv, hc, neg_le_abs (X.energy ω - q)]
  next h =>
    rw [max_eq_left (le_of_not_ge h)] at large ⊢
    have e : drift B t - drift B (X.new ω) ≤ |X.new ω - t| := by
      unfold drift
      split
      · rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      · rw [sub_self]
        exact abs_nonneg _
    linarith only [large, ht, hc, e]

/-- A direct two-error Chebyshev bound. The factor 5 uses no independence. -/
theorem two_error_bound [IsFiniteMeasure μ] {A : Set Ω} {f g : Ω → ℝ}
    {m c r q : ℝ} (hr : 0 < r) (ha : MeasurableSet A)
    (hf : Moment μ f m q) (hg : Moment μ g c q)
    (h : ∀ ω ∈ A, r / 2 < |f ω - m| + |g ω - c| / 16) :
    (μ A).toReal ≤ 5 * q / r ^ 2 := by
  have point : A.indicator (fun _ => r ^ 2) ≤
      fun ω => 9 / 2 * (f ω - m) ^ 2 + 1 / 2 * (g ω - c) ^ 2 := by
    intro ω
    by_cases hw : ω ∈ A
    · rw [Set.indicator_of_mem hw]
      have he := pow_le_pow_left (by positivity : 0 ≤ r / 2) (h ω hw).le 2
      -- The two coefficients sum to 5, even for correlated errors.
      have quad (x y : ℝ) : 4 * (|x| + |y| / 16) ^ 2 ≤ 9 / 2 * x ^ 2 + 1 / 2 * y ^ 2 := by
        nlinarith only [sq_nonneg (|x| - |y| / 2), sq_abs x, sq_abs y, sq_nonneg y]
      calc
        r ^ 2 = 4 * (r / 2) ^ 2 := by ring
        _ ≤ 4 * (|f ω - m| + |g ω - c| / 16) ^ 2 :=
          mul_le_mul_of_nonneg_left he (by norm_num)
        _ ≤ _ := quad (f ω - m) (g ω - c)
    · rw [Set.indicator_of_not_mem hw]
      positivity
  have h₁ := hf.integrable.const_mul (9 / 2)
  have h₂ := hg.integrable.const_mul (1 / 2)
  have hE := integral_mono ((integrable_const _).indicator ha) (h₁.add h₂) point
  simp only [Pi.add_apply] at hE
  rw [integral_indicator_const _ ha, smul_eq_mul, integral_add h₁ h₂,
    integral_mul_left, integral_mul_left] at hE
  apply (le_div_iff (pow_pos hr 2)).mpr
  linarith only [hE, hf.bound, hg.bound]

theorem large_pass_probability [IsFiniteMeasure μ] {X : Batch Ω} {c t B q : ℝ}
    (h : Estimates μ X c t q)
    (large : 2 * (1 + |c| / 16) < max (drift B t) q) :
    (μ (gate B X)).toReal ≤ 5 * q / (max (drift B t) q) ^ 2 := by
  have hr : 0 < max (drift B t) q := lt_trans (by positivity) large
  by_cases cmp : drift B t ≤ q
  · apply two_error_bound hr (h.gate_measurable B) h.energy h.old
    intro ω pass
    simpa only [if_pos cmp] using pass_forces_error large pass
  · apply two_error_bound hr (h.gate_measurable B) h.new h.old
    intro ω pass
    simpa only [if_neg cmp] using pass_forces_error large pass

/-! ## Charging one eligible stage -/

theorem small_charge {b a q : ℝ} (ha : 0 ≤ a)
    (small : max b q ≤ 2 * (1 + a / 16)) :
    2 * b + √q ≤ 6 + a / 2 := by
  obtain ⟨hb, hq⟩ := max_le_iff.mp small
  have hs : √q ≤ 2 * (1 + a / 16) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  linarith

theorem large_charge {b d q : ℝ} (hd : 1 ≤ d) (hq : 0 ≤ q)
    (large : 2 * d < max b q) :
    5 * q / (max b q) ^ 2 * (2 * b + √q) ≤ budget b d q := by
  by_cases h : b < q
  · rw [max_eq_right h.le] at large ⊢
    have high := max_lt_iff.mpr (And.intro h large)
    have pq : 0 < q := by linarith
    have ps : 0 < √q := Real.sqrt_pos.mpr pq
    have inv : √q / q = 1 / √q :=
      (div_eq_div_iff pq.ne' ps.ne').mpr (by rw [← sq, Real.sq_sqrt hq, one_mul])
    simp only [budget, if_pos high, not_le.mpr h, and_false, if_false, mul_zero, add_zero]
    rw [← inv]
    apply le_of_eq
    field_simp
    ring
  · have hqb := le_of_not_gt h
    rw [max_eq_left hqb] at large ⊢
    have pb : 0 < b := by linarith
    have hs : √q ≤ b := Real.sqrt_le_iff.mpr ⟨pb.le, by nlinarith⟩
    have nh : ¬max b (2 * d) < q := not_lt.mpr (hqb.trans (le_max_left _ _))
    simp only [budget, if_neg nh, if_pos (And.intro large hqb), mul_zero, zero_add]
    calc
      _ ≤ 5 * q / b ^ 2 * (3 * b) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 15 * (q / b) := by field_simp; ring

/-- A may include extra restrictions, e.g. that all earlier tests failed. -/
theorem stage_charge [IsFiniteMeasure μ] {A : Set Ω} {X : Batch Ω} {c t q B : ℝ}
    (h : Estimates μ X c t q) (hq : 0 ≤ q) (ha : A ⊆ gate B X) :
    (μ A).toReal * (2 * drift B t + √q) ≤
      (μ A).toReal * (6 + |c| / 2) + budget (drift B t) (1 + |c| / 16) q := by
  have hb := drift_nonneg B t
  by_cases large : 2 * (1 + |c| / 16) < max (drift B t) q
  · have hp := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ha)).trans
      (large_pass_probability h large)
    exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans
      ((large_charge (by linarith [abs_nonneg c]) hq large).trans
        (le_add_of_nonneg_left (by positivity)))
  · have hcost := small_charge (abs_nonneg c) (le_of_not_gt large)
    apply (mul_le_mul_of_nonneg_left hcost ENNReal.toReal_nonneg).trans
    apply le_add_of_nonneg_right
    unfold budget
    split_ifs <;> positivity

/-! ## First passage on a finite schedule -/

def anyPass (S : Finset ℕ) (P : ℕ → Set Ω) : Set Ω := ⋃ i ∈ S, P i

def firstAt (S : Finset ℕ) (P : ℕ → Set Ω) (i : ℕ) : Set Ω :=
  P i \ anyPass (S.filter (· < i)) P

private theorem mem_anyPass {S : Finset ℕ} {P : ℕ → Set Ω} {ω : Ω} :
    ω ∈ anyPass S P ↔ ∃ i ∈ S, ω ∈ P i := by
  simp only [anyPass, Set.mem_iUnion, exists_prop]

open Classical in
/-- The actual first passing index determines the payment. No pass (including
a block with zero attempts) gives zero, as at forced closure. -/
def payment (S : Finset ℕ) (P : ℕ → Set Ω) (cost : ℕ → ℝ) (ω : Ω) : ℝ :=
  if h : (S.filter (fun i => ω ∈ P i)).Nonempty then
    cost ((S.filter (fun i => ω ∈ P i)).min' h)
  else 0

theorem payment_sum (S : Finset ℕ) (P : ℕ → Set Ω) (cost : ℕ → ℝ) (ω : Ω) :
    payment S P cost ω =
      ∑ i ∈ S, (firstAt S P i).indicator (fun _ => cost i) ω := by
  classical
  unfold payment
  split
  next h =>
    let F := S.filter (fun i => ω ∈ P i)
    let k := F.min' h
    have hk : k ∈ F := F.min'_mem h
    obtain ⟨hks, hkp⟩ := mem_filter.mp hk
    have hfirst : ω ∈ firstAt S P k := by
      refine ⟨hkp, ?_⟩
      intro earlier
      obtain ⟨j, hj, hjp⟩ := mem_anyPass.mp earlier
      obtain ⟨hjs, hjk⟩ := mem_filter.mp hj
      exact (not_le.mpr hjk) (F.min'_le j (mem_filter.mpr ⟨hjs, hjp⟩))
    rw [sum_eq_single_of_mem k hks, Set.indicator_of_mem hfirst]
    intro i hi hne
    apply Set.indicator_of_not_mem
    intro hi'
    have hki : k ≤ i := F.min'_le i (mem_filter.mpr ⟨hi, hi'.1⟩)
    exact hi'.2 (mem_anyPass.mpr
      ⟨k, mem_filter.mpr ⟨hks, lt_of_le_of_ne hki (Ne.symm hne)⟩, hkp⟩)
  next h =>
    symm
    apply sum_eq_zero
    intro i hi
    exact Set.indicator_of_not_mem (fun hw => h ⟨i, mem_filter.mpr ⟨hi, hw.1⟩⟩) _

private theorem measurable_any {S : Finset ℕ} {P : ℕ → Set Ω}
    (h : ∀ i ∈ S, MeasurableSet (P i)) : MeasurableSet (anyPass S P) :=
  MeasurableSet.biUnion S.countable_toSet h

private theorem measurable_firstAt {S : Finset ℕ} {P : ℕ → Set Ω}
    (h : ∀ i ∈ S, MeasurableSet (P i)) (i) (hi : i ∈ S) :
    MeasurableSet (firstAt S P i) :=
  (h i hi).diff (measurable_any fun j hj => h j (mem_filter.mp hj).1)

/-- The Bochner integral of the payment is always well defined for
measurable pass events and real costs on a finite schedule. -/
theorem integrable_payment [IsFiniteMeasure μ] {S : Finset ℕ} {P : ℕ → Set Ω}
    (h : ∀ i ∈ S, MeasurableSet (P i)) (cost : ℕ → ℝ) :
    Integrable (payment S P cost) μ := by
  change Integrable (fun ω => payment S P cost ω) μ
  simp only [payment_sum]
  exact integrable_finset_sum S (fun i hi =>
    (integrable_const (cost i)).indicator (measurable_firstAt h i hi))

theorem integral_payment [IsFiniteMeasure μ] {S : Finset ℕ} {P : ℕ → Set Ω}
    (h : ∀ i ∈ S, MeasurableSet (P i)) (cost : ℕ → ℝ) :
    (∫ ω, payment S P cost ω ∂μ) =
      ∑ i ∈ S, (μ (firstAt S P i)).toReal * cost i := by
  have hm := measurable_firstAt h
  simp only [payment_sum]
  rw [integral_finset_sum S (fun i hi =>
    (integrable_const (cost i)).indicator (hm i hi))]
  apply sum_congr rfl
  intro i hi
  rw [integral_indicator_const _ (hm i hi), smul_eq_mul]

/-- The probability multiplying the old drift is exactly the probability
of some pass, even for overlapping pass events. -/
theorem first_mass [IsFiniteMeasure μ] {S : Finset ℕ} {P : ℕ → Set Ω}
    (h : ∀ i ∈ S, MeasurableSet (P i)) :
    ∑ i ∈ S, (μ (firstAt S P i)).toReal = (μ (anyPass S P)).toReal := by
  classical
  have one : payment S P (fun _ => 1) = (anyPass S P).indicator 1 := by
    funext ω
    have iff : (S.filter (fun i => ω ∈ P i)).Nonempty ↔ ω ∈ anyPass S P := by
      simp only [mem_anyPass, Finset.Nonempty, mem_filter, exists_prop]
    by_cases hw : ω ∈ anyPass S P
    · rw [payment, dif_pos (iff.mpr hw), Set.indicator_of_mem hw]
      rfl
    · rw [payment, dif_neg (mt iff.mp hw), Set.indicator_of_not_mem hw]
  have e := integral_payment (μ := μ) h (fun _ => 1)
  rw [one, integral_indicator_one (measurable_any h)] at e
  simpa only [mul_one] using e.symm

/-! ## One block -/

/-- Normalized (10), with its smaller unsimplified constant. -/
theorem normalized_block [IsProbabilityMeasure μ] {S : Finset ℕ} {q : ℕ → ℝ}
    {X : ℕ → Batch Ω} {c t : ℝ} (B : ℝ)
    (hq : ∀ i ∈ S, 0 ≤ q i) (half : Halving S q)
    (h : ∀ i ∈ S, Estimates μ (X i) c t (q i)) :
    (∫ ω, payment S (fun i => gate B (X i))
        (fun i => 2 * drift B t + √(q i)) ω ∂μ) ≤
      6 + tailConstant + |c| / 2 * (μ (anyPass S (fun i => gate B (X i)))).toReal := by
  let P := fun i => gate B (X i)
  have hm : ∀ i ∈ S, MeasurableSet (P i) := fun i hi => (h i hi).gate_measurable B
  have hprob : (μ (anyPass S P)).toReal ≤ 1 := by
    have u := ENNReal.toReal_mono (measure_ne_top μ Set.univ)
      (measure_mono (Set.subset_univ (anyPass S P)))
    simpa using u
  have he := budget_sum (drift_nonneg B t)
    (show 1 ≤ 1 + |c| / 16 by linarith [abs_nonneg c]) half
  rw [integral_payment hm]
  calc
    _ ≤ ∑ i ∈ S, ((μ (firstAt S P i)).toReal * (6 + |c| / 2) +
        budget (drift B t) (1 + |c| / 16) (q i)) := by
      apply sum_le_sum
      intro i hi
      exact stage_charge (h i hi) (hq i hi) (fun _ hw => hw.1)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, first_mass hm]
      change _ ≤ 6 + tailConstant + |c| / 2 * (μ (anyPass S P)).toReal
      linarith only [hprob, he]

theorem halving_of_doubling {N : ℕ} {n : ℕ → ℝ} {v δ : ℝ}
    (hv : 0 ≤ v) (hδ : 0 < δ) (hn : ∀ i < N, 0 < n i)
    (step : ∀ i, i + 1 < N → 2 * n i ≤ n (i + 1)) :
    Halving (range N) (fun i => v / (n i * δ ^ 2)) := by
  apply halving_of_adjacent
  · intro i hi
    exact div_nonneg hv (mul_nonneg (hn i hi).le (sq_nonneg δ))
  intro i hi
  have pi := hn i (Nat.lt_trans (Nat.lt_succ_self i) hi)
  have pj := hn (i + 1) hi
  rw [← mul_div_assoc, div_le_div_iff (by positivity) (by positivity)]
  calc
    _ = v * (2 * n i * δ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (step i hi) (sq_nonneg δ)) hv

private theorem scale_cost {v δ n : ℝ} (B t : ℝ) (hv : 0 ≤ v) (hδ : 0 < δ)
    (hn : 0 < n) :
    2 * drift B t + √(v / n) = δ * (2 * drift B (t / δ) + √(v / (n * δ ^ 2))) := by
  have hb : δ * drift B (t / δ) = drift B t := by
    unfold drift
    split
    · rw [abs_div, abs_of_pos hδ, mul_div_cancel₀ _ hδ.ne']
    · exact mul_zero _
  rw [mul_add, mul_left_comm δ 2, hb, div_mul_eq_div_div,
    Real.sqrt_div (div_nonneg hv hn.le), Real.sqrt_sq hδ.le, mul_div_cancel₀ _ hδ.ne']

/-- Equation (10) in the original units. Fix the block entry history.
The only distributional inputs are the three mean square error bounds
at each presampled horizon. The statement includes the terminal gate. -/
theorem equation10 [IsProbabilityMeasure μ] {N : ℕ} {n : ℕ → ℝ}
    {X : ℕ → Batch Ω} {θC θB vB δ : ℝ} (B : ℝ)
    (hv : 0 ≤ vB) (hδ : 0 < δ) (hn : ∀ i < N, 0 < n i)
    (step : ∀ i, i + 1 < N → 2 * n i ≤ n (i + 1))
    (h : ∀ i < N, Estimates μ (X i) (θC / δ) (θB / δ) (vB / (n i * δ ^ 2))) :
    (∫ ω, payment (range N) (fun i => gate B (X i))
        (fun i => 2 * drift B θB + √(vB / n i)) ω ∂μ) ≤
      80 * δ + |θC| / 2 * (μ (anyPass (range N) (fun i => gate B (X i)))).toReal := by
  let S := range N
  let P := fun i => gate B (X i)
  let q := fun i => vB / (n i * δ ^ 2)
  let unitCost := fun i => 2 * drift B (θB / δ) + √(q i)
  have hq (i) (hi : i ∈ S) : 0 ≤ q i :=
    div_nonneg hv (mul_nonneg (hn i (mem_range.mp hi)).le (sq_nonneg δ))
  have normalized := normalized_block B hq (halving_of_doubling hv hδ hn step)
    (fun i hi => h i (mem_range.mp hi))
  have scale (ω : Ω) :
      payment S P (fun i => 2 * drift B θB + √(vB / n i)) ω =
      δ * payment S P unitCost ω := by
    classical
    unfold payment
    split
    next hpass =>
      have hi := min'_mem _ hpass
      exact scale_cost B θB hv hδ (hn _ (mem_range.mp (mem_filter.mp hi).1))
    next => exact (mul_zero δ).symm
  change (∫ ω, payment S P _ ω ∂μ) ≤ 80 * δ + |θC| / 2 * (μ (anyPass S P)).toReal
  simp_rw [scale]
  rw [integral_mul_left]
  apply (mul_le_mul_of_nonneg_left normalized hδ.le).trans
  rw [abs_div, abs_of_pos hδ, mul_add, ← mul_assoc, ← mul_div_assoc,
    mul_div_cancel₀ _ hδ.ne', mul_comm δ (6 + tailConstant)]
  exact add_le_add_right (mul_le_mul_of_nonneg_right numeric_bound.le hδ.le) _

/-! ## Deriving the moment interface from observations

Within one batch, pairwise independence of the observations suffices.
Each of the three statistics is a sum of f(X), with the same nonnegative
envelope e(X) for the squared summands. For V the summand itself is e(X).
-/

namespace Raw

open ProbabilityTheory

variable {Ξ : Type*} [MeasureSpace Ξ] [IsProbabilityMeasure (volume : Measure Ξ)]

/-- Variance of a finite sum via a common second-moment envelope. -/
theorem sum_moment {n : ℕ} {X : Fin n → Ξ → ℝ} {f e : ℝ → ℝ} {m v : ℝ}
    (meas : ∀ i, Measurable (X i))
    (ind : Pairwise fun i j => IndepFun (X i) (X j) volume)
    (hf : Measurable f) (he : Measurable e)
    (dom : ∀ x, (f x) ^ 2 ≤ e x) (cap : ∀ x, e x ≤ 1)
    (mean : ∀ i, (∫ ω, f (X i ω)) = m)
    (second : ∀ i, (∫ ω, e (X i ω)) = v) :
    Moment volume (fun ω => ∑ i, f (X i ω)) (n * m) (n * v) := by
  let Y := fun i => f ∘ X i
  have ym (i) : Measurable (Y i) := hf.comp (meas i)
  have yl (i) : Memℒp (Y i) 2 volume := by
    apply Memℒp.of_bound (ym i).aestronglyMeasurable 1
    apply Filter.eventually_of_forall
    intro ω
    rw [Real.norm_eq_abs]
    have h : (Y i ω) ^ 2 ≤ 1 := (dom _).trans (cap _)
    nlinarith [sq_abs (Y i ω)]
  have hv (i) : variance (Y i) volume ≤ v := by
    apply (variance_le_expectation_sq (ym i).aestronglyMeasurable).trans
    rw [← second i]
    have el : Memℒp (fun ω => e (X i ω)) 2 volume := by
      apply Memℒp.of_bound (he.comp (meas i)).aestronglyMeasurable 1
      apply Filter.eventually_of_forall
      intro ω
      have h := (sq_nonneg _).trans (dom (X i ω))
      rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg h]
      exact cap _
    exact integral_mono (yl i).integrable_sq (el.integrable one_le_two) (fun ω => dom _)
  have sumL := memℒp_finset_sum' univ (fun i _ => yl i)
  have hmean : (∫ ω, (∑ i, Y i) ω) = n * m := by
    simp only [sum_apply]
    rw [integral_finset_sum _ (fun i _ => (yl i).integrable one_le_two)]
    simp only [Y, Function.comp_apply, mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have add := IndepFun.variance_sum (s := univ) (fun i _ => yl i)
    (fun i _ j _ ne => (ind ne).comp hf hf)
  rw [sumL.variance_eq, hmean] at add
  have bound := sum_le_sum (s := univ) (fun i _ => hv i)
  rw [← add, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at bound
  refine ⟨Finset.measurable_sum _ (fun i _ => ym i), ?_, ?_⟩
  · simpa only [Pi.sub_apply, sum_apply, Y, Function.comp_apply] using
      (sumL.sub (memℒp_const (n * m))).integrable_sq
  · simpa only [Pi.pow_apply, Pi.sub_apply, sum_apply, Y, Function.comp_apply] using bound

/-- Single truncated observation, with equality at the cutoff included. -/
def cut (D x : ℝ) : ℝ := if |x| ≤ D then x else 0

/-- The same observations supply all three statistics of (8).
The constant denominators are distributed across the finite sums. -/
def batch {n : ℕ} (C B δ : ℝ) (X : Fin n → Ξ → ℝ) : Batch Ξ where
  old ω := ∑ i, cut C (X i ω) / (n * δ)
  new ω := ∑ i, cut B (X i ω) / (n * δ)
  energy ω := ∑ i, (cut B (X i ω) / (n * δ)) ^ 2

/-- The three population moments of one observation, common to the batch. -/
structure Pilot {n : ℕ} (X : Fin n → Ξ → ℝ) (C B θC θB vB : ℝ) : Prop where
  measurable : ∀ i, Measurable (X i)
  independent : Pairwise fun i j => IndepFun (X i) (X j) volume
  old : ∀ i, (∫ ω, cut C (X i ω)) = θC
  new : ∀ i, (∫ ω, cut B (X i ω)) = θB
  second : ∀ i, (∫ ω, (cut B (X i ω)) ^ 2) = vB

/-- With B ≤ nδ the energy summand is at most one, so it bounds its
own square as well as the squares of the two signed summands. -/
theorem estimates {n : ℕ} {X : Fin n → Ξ → ℝ} {C B θC θB vB δ : ℝ}
    (h : Pilot X C B θC θB vB) (hn : 0 < n) (hδ : 0 < δ)
    (hc : C ≤ B) (hb : B ≤ n * δ) :
    Estimates volume (batch C B δ X) (θC / δ) (θB / δ) (vB / (n * δ ^ 2)) := by
  let F := fun D x => cut D x / (n * δ)
  let E := fun x => (F B x) ^ 2
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have ps : 0 < n * δ := mul_pos pn hδ
  have fm (D) : Measurable (F D) := by
    have m : Measurable (cut D) :=
      Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const
    exact m.div_const _
  have em : Measurable E := (fm B).pow_const 2
  have cap (x) : E x ≤ 1 := by
    have hu : |cut B x| ≤ n * δ := by
      unfold cut
      split
      next hx => exact hx.trans hb
      next => simpa using ps.le
    have hu' : |F B x| ≤ 1 := by
      dsimp only [F]
      rw [abs_div, abs_of_pos ps]
      exact (div_le_one ps).mpr hu
    exact (sq_le_one_iff_abs_le_one _).mpr hu'
  have oldSq (x) : (F C x) ^ 2 ≤ E x := by
    dsimp only [E, F, cut]
    by_cases hx : |x| ≤ C
    · rw [if_pos hx, if_pos (hx.trans hc)]
    · rw [if_neg hx, zero_div, zero_pow (by norm_num : 2 ≠ 0)]
      exact sq_nonneg _
  have eSq (x) : (E x) ^ 2 ≤ E x :=
    pow_two (E x) ▸ mul_le_of_le_one_right (sq_nonneg _) (cap x)
  have ev (i) : (∫ ω, E (X i ω)) = vB / (n * δ) ^ 2 := by
    simp only [E, F, div_pow]
    rw [integral_div, h.second, mul_pow]
  have ec (i) : (∫ ω, F C (X i ω)) = θC / (n * δ) := by
    dsimp only [F]
    rw [integral_div, h.old]
  have eb (i) : (∫ ω, F B (X i ω)) = θB / (n * δ) := by
    dsimp only [F]
    rw [integral_div, h.new]
  have m (θ : ℝ) : n * (θ / (n * δ)) = θ / δ := by
    rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ pn.ne']
  have q : n * (vB / (n * δ) ^ 2) = vB / (n * δ ^ 2) := by
    field_simp
    ring
  have old := sum_moment h.measurable h.independent (fm C) em oldSq cap ec ev
  have new := sum_moment h.measurable h.independent (fm B) em (fun _ => le_rfl) cap eb ev
  have energy := sum_moment h.measurable h.independent em em eSq cap ev ev
  rw [m, q] at old new
  rw [q] at energy
  exact ⟨old, new, energy⟩

/-- Equation (10) directly from pairwise independent observations within
each batch. No independence across presampled horizons is required. -/
theorem equation10 {N : ℕ} {n : ℕ → ℕ} {X : (i : ℕ) → Fin (n i) → Ξ → ℝ}
    {C B θC θB vB δ : ℝ} (hv : 0 ≤ vB) (hδ : 0 < δ) (hc : C ≤ B)
    (hn : ∀ i < N, 0 < n i) (hb : ∀ i < N, B ≤ n i * δ)
    (step : ∀ i, i + 1 < N → 2 * n i ≤ n (i + 1))
    (h : ∀ i < N, Pilot (X i) C B θC θB vB) :
    (∫ ω, payment (range N) (fun i => gate B (batch C B δ (X i)))
        (fun i => 2 * drift B θB + √(vB / n i)) ω) ≤
      80 * δ + |θC| / 2 *
        (volume (anyPass (range N) (fun i => gate B (batch C B δ (X i))))).toReal := by
  apply VHGate.equation10 (μ := volume) (n := fun i => (n i : ℝ))
    (X := fun i => batch C B δ (X i)) B hv hδ
  · intro i hi
    exact_mod_cast hn i hi
  · intro i hi
    exact_mod_cast step i hi
  · intro i hi
    exact estimates (h i hi) (hn i hi) hδ hc (hb i hi)

end Raw

/-! ## Stress test: nonincreasing q alone does not suffice

This concerns the abstract moment interface, not the law of iid raw observations.
A uniformly random index has energy zero. All other indices have energy N + 1.
The signed estimates vanish, so there is always a pass at the exceptional index.
-/

namespace Repeated

open scoped ENNReal

def uniform (N : ℕ) : Measure (Fin (N + 1)) :=
  (↑(N + 1) : ℝ≥0∞)⁻¹ • Measure.count

theorem probability (N : ℕ) : IsProbabilityMeasure (uniform N) := by
  constructor
  rw [uniform, Measure.smul_apply, smul_eq_mul, ← Finset.coe_univ,
    Measure.count_apply_finset, card_univ, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

private theorem average {N : ℕ} (i : Fin (N + 1)) (a b : ℝ) :
    Integrable (fun ω => if ω = i then a else b) (uniform N) ∧
    (∫ ω, (if ω = i then a else b) ∂uniform N) = (a + N * b) / (N + 1 : ℝ) := by
  letI := probability N
  have e : (fun ω => if ω = i then a else b) =
      fun ω => b + ({i} : Set _).indicator (fun _ => a - b) ω := by
    funext ω
    by_cases h : ω = i <;> simp [Set.indicator, h]
  have hi := (integrable_const (μ := uniform N) (a - b)).indicator (MeasurableSet.singleton i)
  rw [e]
  refine ⟨(integrable_const b).add hi, ?_⟩
  rw [integral_add (integrable_const b) hi, integral_indicator_const _ (MeasurableSet.singleton i),
    integral_const, measure_univ, smul_eq_mul, smul_eq_mul]
  simp [uniform, Measure.smul_apply, ENNReal.toReal_inv,
    ENNReal.toReal_add]
  field_simp
  ring

def pilots (N i : ℕ) : Batch (Fin (N + 1)) where
  old _ := 0
  new _ := 0
  energy ω := if ω.val = i then 0 else N + 1

theorem moments (N : ℕ) (i : ℕ) (hi : i < N + 1) :
    Estimates (uniform N) (pilots N i) 0 0 N ∧
    (∫ ω, (pilots N i).energy ω ∂uniform N) = N := by
  let j : Fin (N + 1) := ⟨i, hi⟩
  have eq (ω : Fin (N + 1)) : ω.val = i ↔ ω = j := by
    rw [Fin.ext_iff]
  have zero : Moment (uniform N) (fun _ => 0) 0 N := by
    constructor
    · exact measurable_const
    · simp
    · simp
  have sqerr : (fun ω => ((pilots N i).energy ω - (N : ℝ)) ^ 2) =
      fun ω => if ω = j then (N : ℝ) ^ 2 else 1 := by
    funext ω
    by_cases h : ω = j <;> simp [pilots, eq, h]
  refine ⟨⟨zero, zero, measurable_of_finite _, ?_, ?_⟩, ?_⟩
  · rw [sqerr]
    exact (average j ((N : ℝ) ^ 2) 1).1
  · simp_rw [show ∀ ω, ((pilots N i).energy ω - (N : ℝ)) ^ 2 =
        (if ω = j then (N : ℝ) ^ 2 else 1) from congrFun sqerr]
    rw [(average j ((N : ℝ) ^ 2) 1).2]
    apply (div_le_iff (by positivity)).mpr
    exact le_of_eq (by ring)
  · simp only [pilots, eq]
    rw [(average j 0 ((N : ℝ) + 1)).2]
    simp [mul_div_cancel_right₀ _ (by positivity : (N : ℝ) + 1 ≠ 0)]

/-- With constant q=N, the normalized expected charge grows as √N. -/
theorem repeated_cost (N : ℕ) :
    (∫ ω, payment (range (N + 1)) (fun i => gate 1 (pilots N i))
      (fun _ => 2 * drift 1 0 + √(N : ℝ)) ω ∂uniform N) = √(N : ℝ) := by
  classical
  letI := probability N
  have pass (ω : Fin (N + 1)) : ω ∈ gate 1 (pilots N ω.val) := by
    simp [gate, pilots, drift]
  have pay (ω : Fin (N + 1)) : payment (range (N + 1)) (fun i => gate 1 (pilots N i))
      (fun _ => 2 * drift 1 0 + √(N : ℝ)) ω = √(N : ℝ) := by
    unfold payment
    split
    · simp [drift]
    next h => exact (h ⟨ω.val, mem_filter.mpr ⟨mem_range.mpr ω.isLt, pass ω⟩⟩).elim
  simp_rw [pay]
  simp

/-- No universal replacement for 80 can follow from the moment hypotheses
and a merely nonincreasing sequence. The old drift is identically zero. -/
theorem unbounded (K : ℝ) :
    ∃ N : ℕ, IsProbabilityMeasure (uniform N) ∧
      (∀ i < N + 1, Estimates (uniform N) (pilots N i) 0 0 N ∧
        (∫ ω, (pilots N i).energy ω ∂uniform N) = N) ∧
      K < ∫ ω, payment (range (N + 1)) (fun i => gate 1 (pilots N i))
        (fun _ => 2 * drift 1 0 + √(N : ℝ)) ω ∂uniform N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (K ^ 2)
  exact ⟨N, probability N, moments N, (repeated_cost N).symm ▸
    Real.lt_sqrt_of_sq_lt hN⟩

end Repeated

#print axioms geometric_sum
#print axioms budget_sum
#print axioms numeric_bound
#print axioms pass_forces_error
#print axioms large_pass_probability
#print axioms integrable_payment
#print axioms first_mass
#print axioms normalized_block
#print axioms equation10
#print axioms Raw.estimates
#print axioms Raw.equation10
#print axioms Repeated.unbounded

end VHGate
