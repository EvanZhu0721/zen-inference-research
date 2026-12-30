import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small alphabets and the Huber tests

Inequality (2) of `derivations/sharp-alphabet-loss.md`. All sums use the
original outcomes, including repeated posterior means. No normalization of
the masses is needed for the centered inequality.
-/

open Finset Set Filter
open scoped BigOperators Topology

noncomputable section
namespace ShSmall

/-- The potential at a positive scale. Its value outside the domain of
admissible scales is never used as a test. -/
def huber (α t x : ℝ) : ℝ :=
  t ^ (-α) * (if |x| ≤ t then x ^ 2 else 2 * t * |x| - t ^ 2)

/-- Uniform bound on the relative shortfall, with the power p = 2 - α. -/
def penalty (α : ℝ) : ℝ :=
  α / (Real.exp 1 * ((2 - α) - 1))

variable {α β u t x : ℝ}

/-- The exponential estimate behind the coefficient, valid even for x < 0.
Use the tangent to exp twice, once at each of the two exponents. -/
theorem exp_gap_le (ha : 0 ≤ α) (hb : 0 < β) (x : ℝ) :
    Real.exp (-x * β) * (1 - Real.exp (-x * α)) ≤ α / (Real.exp 1 * β) := by
  have h : 1 - Real.exp (-x * α) ≤ x * α := by
    linarith [Real.add_one_le_exp (-x * α)]
  have he : x * β ≤ Real.exp (x * β - 1) := by
    linarith [Real.add_one_le_exp (x * β - 1)]
  apply le_div_iff (mul_pos (Real.exp_pos 1) hb) |>.mpr
  calc
    _ ≤ Real.exp (-x * β) * (x * α) * (Real.exp 1 * β) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
        (mul_pos (Real.exp_pos 1) hb).le
    _ = α * (x * β * Real.exp (1 + -x * β)) := by rw [Real.exp_add]; ring
    _ ≤ α * (Real.exp (x * β - 1) * Real.exp (1 + -x * β)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) ha
    _ = α := by rw [← Real.exp_add, show x * β - 1 + (1 + -x * β) = 0 by ring,
        Real.exp_zero, mul_one]

/-- The estimate does not require dividing by log u, even at a tie. -/
theorem rpow_gap_le (ha : 0 ≤ α) (hb : 0 < β) (hu : 0 ≤ u) :
    u ^ β * (1 - u ^ α) ≤ α / (Real.exp 1 * β) := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hb.ne', zero_mul]
    exact div_nonneg ha (mul_pos (Real.exp_pos 1) hb).le
  rw [Real.rpow_def_of_pos h, Real.rpow_def_of_pos h]
  simpa only [neg_neg] using exp_gap_le ha hb (-Real.log u)

theorem penalty_nonneg (ha : 0 ≤ α) (ha' : α < 1) : 0 ≤ penalty α :=
  div_nonneg ha (mul_nonneg (Real.exp_pos 1).le (by linarith))

/-- Two-sided convergence implies the required convergence from above. -/
theorem factor_tendsto_one :
    Tendsto (fun a : ℝ => 1 + penalty a) (𝓝 0) (𝓝 1) := by
  have h : Tendsto (fun a : ℝ => Real.exp 1 * ((2 - a) - 1)) (𝓝 0)
      (𝓝 (Real.exp 1 * ((2 - 0) - 1))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.sub tendsto_id).sub tendsto_const_nhds)
  have hn : Real.exp 1 * ((2 - 0) - 1) ≠ 0 :=
    (mul_pos (Real.exp_pos _) (by linarith : (0 : ℝ) < 2 - 0 - 1)).ne'
  have ht : Tendsto (fun a : ℝ => penalty a) (𝓝 0) (𝓝 0) := by
    simpa only [zero_div] using (tendsto_id.div h hn)
  simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add ht

/-- A larger scale recovers precisely this fraction of a smaller moment. -/
theorem huber_small (α : ℝ) (hx : 0 < |x|) (hxt : |x| ≤ t) :
    huber α t x = (|x| / t) ^ α * |x| ^ ((2 : ℝ) - α) := by
  have ht := hx.trans_le hxt
  rw [huber, if_pos hxt, ← sq_abs x, ← Real.rpow_two, Real.div_rpow hx.le ht.le,
    div_eq_mul_inv, ← Real.rpow_neg ht.le, mul_comm (|x| ^ α), mul_assoc,
    ← Real.rpow_add hx, show α + (2 - α) = 2 by ring]

theorem huber_self (α : ℝ) (hx : 0 < |x|) :
    huber α |x| x = |x| ^ ((2 : ℝ) - α) := by
  rw [huber_small α hx le_rfl, div_self hx.ne', Real.one_rpow, one_mul]

theorem huber_bounds (ha : α ≤ 1) (ht : t ∈ Ioc (0 : ℝ) 1) (x : ℝ) :
    0 ≤ huber α t x ∧ huber α t x ≤ 2 * |x| := by
  have hb : 0 ≤ (if |x| ≤ t then x ^ 2 else 2 * t * |x| - t ^ 2) ∧
      (if |x| ≤ t then x ^ 2 else 2 * t * |x| - t ^ 2) ≤ t * (2 * |x|) := by
    split_ifs with h
    · exact ⟨sq_nonneg _, by nlinarith [sq_abs x, mul_le_mul_of_nonneg_right h (abs_nonneg x)]⟩
    · constructor
      · nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) ht.1.le]
      · nlinarith [sq_nonneg t]
  refine ⟨mul_nonneg (Real.rpow_pos_of_pos ht.1 _).le hb.1, ?_⟩
  calc
    _ ≤ t ^ (-α) * (t * (2 * |x|)) :=
      mul_le_mul_of_nonneg_left hb.2 (Real.rpow_pos_of_pos ht.1 _).le
    _ = t ^ (-α + 1) * (2 * |x|) := by rw [Real.rpow_add_one ht.1.ne', mul_assoc]
    _ ≤ 1 * (2 * |x|) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_one ht.1.le ht.2 (by linarith)) (mul_nonneg zero_le_two (abs_nonneg x))
    _ = _ := one_mul _

/-- A nonnegative, nondecreasing weight on the scale interval. No
regularity at jumps or constraint on d 0 is imposed. -/
structure Weight (d : ℝ → ℝ) : Prop where
  nonneg : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ d t
  mono : MonotoneOn d (Ioc 0 1)

variable {ι : Type*} {S : Finset ι} {w b : ι → ℝ} {d : ℝ → ℝ} {i j : ι}

/-- Fair masses and posterior means. The center condition is homogeneous. -/
structure Centered (S : Finset ι) (w b : ι → ℝ) : Prop where
  mass : ∀ i ∈ S, 0 ≤ w i
  bound : ∀ i ∈ S, |b i| ≤ 1
  mean : ∑ i ∈ S, w i * b i = 0

def moment (α : ℝ) (d : ℝ → ℝ) (w b : ι → ℝ) (i : ι) : ℝ :=
  w i * (d |b i| * |b i| ^ ((2 : ℝ) - α))

def test (S : Finset ι) (α : ℝ) (d : ℝ → ℝ) (w b : ι → ℝ) (t : ℝ) : ℝ :=
  d t * ∑ i ∈ S, w i * huber α t (b i)

/-- Only the list of candidate scales is filtered. Each test is evaluated
on the full experiment. -/
def active (S : Finset ι) (w b : ι → ℝ) : Finset ι :=
  S.filter fun i => 0 < w i ∧ 0 < |b i|

theorem mem_active :
    i ∈ active S w b ↔ i ∈ S ∧ 0 < w i ∧ 0 < |b i| := mem_filter

theorem scale_mem (hc : Centered S w b) (hi : i ∈ active S w b) :
    |b i| ∈ Ioc (0 : ℝ) 1 :=
  ⟨(mem_active.mp hi).2.2, hc.bound i (mem_active.mp hi).1⟩

theorem sum_active (hc : Centered S w b) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i ∈ active S w b, w i * f (b i) = ∑ i ∈ S, w i * f (b i) := by
  apply sum_filter_of_ne
  intro i hi hn
  obtain ⟨hw, hb⟩ := mul_ne_zero_iff.mp hn
  exact ⟨(hc.mass i hi).lt_of_ne hw.symm, abs_pos.mpr (fun e => hb (e ▸ hf : f (b i) = 0))⟩

theorem moment_active (ha' : α < 1) (hc : Centered S w b) (d : ℝ → ℝ) :
    ∑ i ∈ active S w b, moment α d w b i = ∑ i ∈ S, moment α d w b i := by
  apply sum_active hc (fun x => d |x| * |x| ^ ((2 : ℝ) - α))
  rw [abs_zero, Real.zero_rpow (by linarith : (2 : ℝ) - α ≠ 0), mul_zero]

theorem moment_nonneg (α : ℝ) (hc : Centered S w b) (hd : Weight d)
    (hi : i ∈ active S w b) : 0 ≤ moment α d w b i :=
  mul_nonneg (hc.mass i (mem_active.mp hi).1)
    (mul_nonneg (hd.nonneg _ (scale_mem hc hi)) (Real.rpow_nonneg (abs_nonneg _) _))

theorem test_nonneg (ha' : α ≤ 1) (hc : Centered S w b) (hd : Weight d)
    (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ test S α d w b t :=
  mul_nonneg (hd.nonneg t ht) (sum_nonneg fun i hi =>
    mul_nonneg (hc.mass i hi) (huber_bounds ha' ht (b i)).1)

/-- In particular the supremum in (2) exists in the conditionally
complete order on the reals, even for a discontinuous weight. -/
theorem tests_bddAbove (ha' : α ≤ 1) (hc : Centered S w b) (hd : Weight d) :
    BddAbove (test S α d w b '' Ioc 0 1) := by
  refine ⟨d 1 * ∑ i ∈ S, w i * (2 * |b i|), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  apply mul_le_mul (hd.mono ht h1 ht.2) _ _ (hd.nonneg _ h1)
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (huber_bounds ha' ht (b i)).2 (hc.mass i hi)
  · exact sum_nonneg fun i hi => mul_nonneg (hc.mass i hi) (huber_bounds ha' ht (b i)).1

section Erase
variable [DecidableEq ι]

/-- A single letter cannot carry more absolute first moment than all
remaining letters together. This is the only use of the centering equation. -/
theorem balance (hc : Centered S w b) (hi : i ∈ active S w b) :
    w i * |b i| ≤ ∑ r ∈ (active S w b).erase i, w r * |b r| := by
  have hzero : ∑ r ∈ active S w b, w r * b r = 0 :=
    (sum_active hc (fun x => x) rfl).trans hc.mean
  rw [← sum_erase_add _ _ hi] at hzero
  have hsum := Finset.abs_sum_le_sum_abs (fun r => w r * b r) ((active S w b).erase i)
  rw [eq_neg_of_add_eq_zero_left hzero, abs_neg, abs_mul,
    abs_of_pos (mem_active.mp hi).2.1] at hsum
  refine hsum.trans (le_of_eq (sum_congr rfl ?_))
  intro r hr
  rw [abs_mul, abs_of_pos (mem_active.mp (mem_of_mem_erase hr)).2.1]

theorem rest_nonempty (hc : Centered S w b) (hi : i ∈ active S w b) :
    ((active S w b).erase i).Nonempty := by
  by_contra he
  have h := balance hc hi
  rw [Finset.not_nonempty_iff_eq_empty.mp he, sum_empty] at h
  exact (mul_pos (mem_active.mp hi).2.1 (mem_active.mp hi).2.2).not_le h

/-- Distribute the omitted moment over the survivors using their individual
scale ratios. The exponent here need not be positive. -/
theorem scaled_balance (α : ℝ) (hc : Centered S w b) (hd : Weight d)
    (hi : i ∈ active S w b) (hmin : ∀ r ∈ active S w b, |b i| ≤ |b r|) :
    moment α d w b i ≤ ∑ r ∈ (active S w b).erase i,
      (|b i| / |b r|) ^ ((2 : ℝ) - α - 1) * moment α d w b r := by
  let q := (2 : ℝ) - α - 1
  have hx := scale_mem hc hi
  have factor (r : ι) (hr : r ∈ active S w b) :
      moment α d w b r = w r * |b r| * (d |b r| * |b r| ^ q) := by
    unfold moment
    rw [show (2 : ℝ) - α = q + 1 by dsimp [q]; ring, Real.rpow_add_one (scale_mem hc hr).1.ne']
    ring
  calc
    _ = w i * |b i| * (d |b i| * |b i| ^ q) := factor i hi
    _ ≤ (∑ r ∈ (active S w b).erase i, w r * |b r|) * (d |b i| * |b i| ^ q) :=
      mul_le_mul_of_nonneg_right (balance hc hi)
        (mul_nonneg (hd.nonneg _ hx) (Real.rpow_nonneg hx.1.le q))
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun r hr => ?_
      have hr' := mem_of_mem_erase hr
      have hy := scale_mem hc hr'
      calc
        _ ≤ w r * |b r| * (d |b r| * |b i| ^ q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (hd.mono hx hy (hmin r hr')) (Real.rpow_nonneg hx.1.le q))
            (mul_nonneg (hc.mass _ (mem_active.mp hr').1) hy.1.le)
        _ = _ := by
          rw [factor r hr', Real.div_rpow hx.1.le hy.1.le, mul_left_comm _ (w r * |b r|),
            mul_left_comm (|b i| ^ q / |b r| ^ q) (d |b r|),
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy.1 q).ne']

/-- Each retained test contains its own diagonal term and a contribution
from the omitted outcome. The two indices must be distinct even at a tie. -/
theorem test_pair (ha' : α ≤ 1) (hc : Centered S w b) (hd : Weight d)
    (hi : i ∈ active S w b) (hj : j ∈ (active S w b).erase i)
    (hij : |b i| ≤ |b j|) :
    moment α d w b j + (|b i| / |b j|) ^ α * moment α d w b i ≤
      test S α d w b |b j| := by
  have hx := scale_mem hc hi
  have hj' := mem_of_mem_erase hj
  have hy := scale_mem hc hj'
  let f := fun r => w r * huber α |b j| (b r)
  have hpair : f j + f i ≤ ∑ r ∈ S, f r := by
    rw [← sum_erase_add S f (mem_active.mp hi).1]
    refine add_le_add (single_le_sum ?_ ?_) le_rfl
    · exact fun r hr => mul_nonneg (hc.mass r (mem_of_mem_erase hr))
        (huber_bounds ha' hy _).1
    · exact mem_erase.mpr ⟨(mem_erase.mp hj).1, (mem_active.mp hj').1⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpair (hd.nonneg _ hy))
  dsimp only [f, moment]
  rw [huber_self α hy.1, huber_small α hx.1 hij, mul_add]
  apply add_le_add
  · exact le_of_eq (by ring)
  · calc
      _ = d |b i| * (w i * ((|b i| / |b j|) ^ α * |b i| ^ ((2 : ℝ) - α))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hd.mono hx hy hij) (mul_nonneg
        (hc.mass i (mem_active.mp hi).1) (mul_nonneg
          (Real.rpow_nonneg (div_nonneg hx.1.le hy.1.le) α) (Real.rpow_nonneg hx.1.le _)))

/-- Use the extra contribution only once, at the designated index j. -/
theorem retained_tests (ha' : α ≤ 1) (hc : Centered S w b) (hd : Weight d)
    (hi : i ∈ active S w b) (hmin : ∀ r ∈ active S w b, |b i| ≤ |b r|)
    (hj : j ∈ (active S w b).erase i) :
    (∑ r ∈ (active S w b).erase i, moment α d w b r) +
      (|b i| / |b j|) ^ α * moment α d w b i ≤
    ∑ r ∈ (active S w b).erase i, test S α d w b |b r| := by
  have hm := moment_nonneg α hc hd hi
  rw [← sum_erase_add _ (moment α d w b) hj,
    ← sum_erase_add _ (fun r => test S α d w b |b r|) hj, add_assoc]
  refine add_le_add (sum_le_sum ?_) (test_pair ha' hc hd hi hj (hmin j (mem_of_mem_erase hj)))
  intro r hr
  have hr' := mem_of_mem_erase hr
  have h0 := Real.rpow_nonneg (div_nonneg (abs_nonneg (b i)) (abs_nonneg (b r))) α
  exact (le_add_of_nonneg_right (mul_nonneg h0 hm)).trans
    (test_pair ha' hc hd hi hr' (hmin r (mem_of_mem_erase hr')))

/-- Allocate the unpaid fraction at j to individual tests. The auxiliary
function δ lets us keep the individual errors or take a common bound. -/
theorem cover_with_errors {δ : ι → ℝ} (ha : 0 ≤ α) (ha' : α < 1)
    (hc : Centered S w b) (hd : Weight d) (hi : i ∈ active S w b)
    (hmin : ∀ r ∈ active S w b, |b i| ≤ |b r|) (hj : j ∈ (active S w b).erase i)
    (hδ : ∀ r ∈ (active S w b).erase i, (|b i| / |b r|) ^ ((2 : ℝ) - α - 1) *
      (1 - (|b i| / |b j|) ^ α) ≤ δ r) :
    ∑ r ∈ S, moment α d w b r ≤
      ∑ r ∈ (active S w b).erase i, (1 + δ r) * test S α d w b |b r| := by
  let u := |b i| / |b j|
  let q := (2 : ℝ) - α - 1
  let F := moment α d w b i
  let M := ∑ r ∈ (active S w b).erase i, moment α d w b r
  have hx := scale_mem hc hi
  have hy := scale_mem hc (mem_of_mem_erase hj)
  have hu : 0 ≤ u := div_nonneg hx.1.le hy.1.le
  have hu' : u ≤ 1 := (div_le_one hy.1).mpr (hmin j (mem_of_mem_erase hj))
  have hK := sub_nonneg.mpr (Real.rpow_le_one hu hu' ha)
  rw [← moment_active ha' hc d, ← add_sum_erase _ _ hi]
  calc
    F + M = (M + u ^ α * F) + (1 - u ^ α) * F := by ring
    _ ≤ (∑ r ∈ (active S w b).erase i, test S α d w b |b r|) +
        (1 - u ^ α) * ∑ r ∈ (active S w b).erase i,
          (|b i| / |b r|) ^ q * moment α d w b r :=
      add_le_add (retained_tests ha'.le hc hd hi hmin hj)
        (mul_le_mul_of_nonneg_left (scaled_balance α hc hd hi hmin) hK)
    _ ≤ _ := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun r hr => ?_
      have hr' := mem_of_mem_erase hr
      have hv := div_nonneg hx.1.le (scale_mem hc hr').1.le
      have hδ0 := (mul_nonneg (Real.rpow_nonneg hv q) hK).trans (hδ r hr)
      have hdiag : moment α d w b r ≤ test S α d w b |b r| :=
        (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hv α)
          (moment_nonneg α hc hd hi))).trans (test_pair ha'.le hc hd hi hr (hmin r hr'))
      rw [mul_left_comm (1 - u ^ α), ← mul_assoc ((|b i| / |b r|) ^ q), add_mul, one_mul]
      exact add_le_add le_rfl (mul_le_mul (hδ r hr) hdiag (moment_nonneg α hc hd hr') hδ0)

/-- Finite, data-dependent form before replacing the shortfall by its
uniform exponential bound. In particular there is no loss at a tie. -/
theorem cover_at_ratio (ha : 0 ≤ α) (ha' : α < 1) (hc : Centered S w b) (hd : Weight d)
    (hi : i ∈ active S w b) (hmin : ∀ r ∈ active S w b, |b i| ≤ |b r|)
    (hj : j ∈ (active S w b).erase i)
    (hsecond : ∀ r ∈ (active S w b).erase i, |b j| ≤ |b r|) :
    ∑ r ∈ S, moment α d w b r ≤
      (1 + (|b i| / |b j|) ^ ((2 : ℝ) - α - 1) * (1 - (|b i| / |b j|) ^ α)) *
        ∑ r ∈ (active S w b).erase i, test S α d w b |b r| := by
  rw [mul_sum]
  refine cover_with_errors (δ := fun _ =>
    (|b i| / |b j|) ^ ((2 : ℝ) - α - 1) * (1 - (|b i| / |b j|) ^ α))
    ha ha' hc hd hi hmin hj ?_
  intro r hr
  have hx := scale_mem hc hi
  have hy := scale_mem hc (mem_of_mem_erase hj)
  have hu := (div_le_one hy.1).mpr (hmin j (mem_of_mem_erase hj))
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (div_nonneg hx.1.le (abs_nonneg _))
      (div_le_div_of_nonneg_left hx.1.le hy.1 (hsecond r hr)) (by linarith))
    (sub_nonneg.mpr (Real.rpow_le_one (div_nonneg hx.1.le hy.1.le) hu ha))

/-- Finite exponential form. Instead of using the worst ratio everywhere,
charge each surviving test according to its own log scale separation. -/
theorem cover_exponential (ha : 0 ≤ α) (ha' : α < 1) (hc : Centered S w b) (hd : Weight d)
    (hi : i ∈ active S w b) (hmin : ∀ r ∈ active S w b, |b i| ≤ |b r|) :
    ∑ r ∈ S, moment α d w b r ≤ ∑ r ∈ (active S w b).erase i,
      (1 + Real.exp (Real.log (|b i| / |b r|) * ((2 - α) - 1)) *
        (1 - Real.exp (Real.log (|b i| / |b r|) * α))) * test S α d w b |b r| := by
  obtain ⟨j, hj, hsecond⟩ := exists_min_image _ (fun r => |b r|) (rest_nonempty hc hi)
  refine cover_with_errors ha ha' hc hd hi hmin hj ?_
  intro r hr
  have hx := scale_mem hc hi
  have hy := scale_mem hc (mem_of_mem_erase hj)
  have hv := div_pos hx.1 (scale_mem hc (mem_of_mem_erase hr)).1
  rw [← Real.rpow_def_of_pos hv, ← Real.rpow_def_of_pos hv]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.rpow_le_rpow hv.le
      (div_le_div_of_nonneg_left hx.1.le hy.1 (hsecond r hr)) ha) _)
    (Real.rpow_nonneg hv.le _)

/-- Use all active scales except *any* chosen minimum. The argument
selects a second minimum internally, including in the case of ties. -/
theorem cover_after_erase (ha : 0 ≤ α) (ha' : α < 1) (hc : Centered S w b) (hd : Weight d)
    (hi : i ∈ active S w b) (hmin : ∀ r ∈ active S w b, |b i| ≤ |b r|) :
    ∑ r ∈ S, moment α d w b r ≤ (1 + penalty α) *
      ∑ r ∈ (active S w b).erase i, test S α d w b |b r| := by
  obtain ⟨j, hj, hsecond⟩ := exists_min_image _ (fun r => |b r|) (rest_nonempty hc hi)
  refine (cover_at_ratio ha ha' hc hd hi hmin hj hsecond).trans ?_
  apply mul_le_mul_of_nonneg_right
  · exact add_le_add le_rfl (rpow_gap_le ha (by linarith : 0 < (2 : ℝ) - α - 1)
      (div_nonneg (abs_nonneg (b i)) (abs_nonneg (b j))))
  · exact sum_nonneg fun r hr => test_nonneg ha'.le hc hd (scale_mem hc (mem_of_mem_erase hr))

end Erase

/-- An explicit finite cover also in the zero-moment case. The cardinal
subtraction here is in the naturals, so the empty support uses zero tests. -/
theorem finite_cover (ha : 0 ≤ α) (ha' : α < 1) (hc : Centered S w b) (hd : Weight d) :
    ∃ R ⊆ active S w b, R.card = (active S w b).card - 1 ∧
      ∑ r ∈ S, moment α d w b r ≤ (1 + penalty α) * ∑ r ∈ R, test S α d w b |b r| := by
  classical
  by_cases h : (active S w b).Nonempty
  · obtain ⟨i, hi, hmin⟩ := exists_min_image _ (fun r => |b r|) h
    exact ⟨_, erase_subset i _, card_erase_of_mem hi, cover_after_erase ha ha' hc hd hi hmin⟩
  · refine ⟨∅, empty_subset _, ?_, ?_⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
    · rw [← moment_active ha' hc d, Finset.not_nonempty_iff_eq_empty.mp h]
      simp

variable {k : ℕ}

/-- A single scale witnesses (2). Only a finite maximum is needed,
so the test need not attain its supremum on the continuous interval. -/
theorem exists_scale (ha : 0 ≤ α) (ha' : α < 1) (hc : Centered S w b) (hd : Weight d)
    (hk : S.card ≤ k) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∑ r ∈ S, moment α d w b r ≤
      (1 + penalty α) * (↑(k - 1) : ℝ) * test S α d w b t := by
  obtain ⟨R, hR, hcard, hcover⟩ := finite_cover ha ha' hc hd
  have hsize : R.card ≤ k - 1 := by
    rw [hcard]
    exact Nat.sub_le_sub_right ((card_filter_le _ _).trans hk) 1
  have hmax : ∃ t ∈ Ioc (0 : ℝ) 1, ∀ r ∈ R, test S α d w b |b r| ≤ test S α d w b t := by
    by_cases he : R.Nonempty
    · obtain ⟨r, hr, hmax⟩ := exists_max_image R (fun y => test S α d w b |b y|) he
      exact ⟨|b r|, scale_mem hc (hR hr), hmax⟩
    · exact ⟨1, ⟨zero_lt_one, le_rfl⟩, fun r hr => (he ⟨r, hr⟩).elim⟩
  obtain ⟨t, ht, hmax⟩ := hmax
  refine ⟨t, ht, hcover.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg zero_le_one (penalty_nonneg ha ha'))
  have hsum := sum_le_card_nsmul R (fun r => test S α d w b |b r|) (test S α d w b t) hmax
  rw [nsmul_eq_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) (test_nonneg ha'.le hc hd ht))

/-- Interface for a downstream argument that already bounds each test
by a common budget B. The natural coefficient also works when k = 0. -/
theorem moment_le_of_tests_le {B : ℝ} (ha : 0 ≤ α) (ha' : α < 1) (hc : Centered S w b)
    (hd : Weight d) (hk : S.card ≤ k) (hB : ∀ t ∈ Ioc (0 : ℝ) 1, test S α d w b t ≤ B) :
    ∑ r ∈ S, moment α d w b r ≤ (1 + penalty α) * (↑(k - 1) : ℝ) * B := by
  obtain ⟨t, ht, h⟩ := exists_scale ha ha' hc hd hk
  exact h.trans (mul_le_mul_of_nonneg_left (hB t ht)
    (mul_nonneg (add_nonneg zero_le_one (penalty_nonneg ha ha')) (Nat.cast_nonneg _)))

/-- Equation (2) with explicit sums, real powers, and the actual real
supremum over all positive scales up to one. -/
theorem sharp_alphabet_loss (ha : 0 ≤ α) (ha' : α < 1) (hc : Centered S w b)
    (hd : Weight d) (hk : S.card ≤ k) (hk1 : 1 ≤ k) :
    (∑ i ∈ S, w i * (d |b i| * |b i| ^ ((2 : ℝ) - α))) ≤
      (1 + α / (Real.exp 1 * ((2 - α) - 1))) * ((k : ℝ) - 1) *
      sSup ((fun t : ℝ => d t * ∑ i ∈ S, w i * huber α t (b i)) '' Ioc 0 1) := by
  have h := moment_le_of_tests_le ha ha' hc hd hk
    (fun t ht => le_csSup (tests_bddAbove ha'.le hc hd) (mem_image_of_mem _ ht))
  rw [Nat.cast_sub hk1, Nat.cast_one] at h
  exact h

/-! ## Specialization to two rows with a fair prior -/

def midpoint (pos neg : ι → ℝ) (i : ι) : ℝ := (pos i + neg i) / 2

/-- Lean's real division assigns 0 to the null letter 0/0. Its fair mass
is zero, so this choice affects neither side of (2). -/
def posterior (pos neg : ι → ℝ) (i : ι) : ℝ := (pos i - neg i) / (pos i + neg i)

variable {pos neg : ι → ℝ}

theorem midpoint_mul_posterior (hp : 0 ≤ pos i) (hn : 0 ≤ neg i) :
    midpoint pos neg i * posterior pos neg i = (pos i - neg i) / 2 := by
  unfold midpoint posterior
  rcases (add_nonneg hp hn).eq_or_lt with he | h
  · rw [show pos i = 0 by linarith, show neg i = 0 by linarith]
    simp
  · rw [div_mul_eq_mul_div, mul_div_cancel₀ _ h.ne']

theorem centered_rows (hp : ∀ i ∈ S, 0 ≤ pos i) (hn : ∀ i ∈ S, 0 ≤ neg i)
    (heq : ∑ i ∈ S, pos i = ∑ i ∈ S, neg i) :
    Centered S (midpoint pos neg) (posterior pos neg) := by
  constructor
  · exact fun i hi => div_nonneg (add_nonneg (hp i hi) (hn i hi)) zero_le_two
  · intro i hi
    unfold posterior
    have hp' := hp i hi
    have hn' := hn i hi
    rcases (add_nonneg hp' hn').eq_or_lt with he | h
    · rw [← he, div_zero, abs_zero]
      exact zero_le_one
    rw [abs_div, abs_of_pos h, div_le_one h, abs_le]
    constructor <;> linarith
  · calc
      _ = ∑ i ∈ S, (pos i - neg i) / 2 :=
        sum_congr rfl (fun i hi => midpoint_mul_posterior (hp i hi) (hn i hi))
      _ = 0 := by rw [← sum_div, sum_sub_distrib, heq, sub_self, zero_div]

/-- The weight in the manuscript, with the lower value at the threshold. -/
def stepWeight (τ t : ℝ) : ℝ := if t ≤ τ then 1 else 2

theorem weight_step (τ : ℝ) : Weight (stepWeight τ) := by
  constructor
  · intro t _
    unfold stepWeight
    split <;> norm_num
  · intro x _ y _ h
    unfold stepWeight
    split_ifs <;> linarith

/-- The paper's channel formulation. Neither strict positivity of the rows
nor a restriction on τ is needed for this inequality. -/
theorem channel_bound (τ : ℝ) (ha : 0 < α) (ha' : α < 1 / 4)
    (hp : ∀ i ∈ S, 0 ≤ pos i) (hn : ∀ i ∈ S, 0 ≤ neg i)
    (hp1 : ∑ i ∈ S, pos i = 1) (hn1 : ∑ i ∈ S, neg i = 1)
    (hk : S.card ≤ k) (hk2 : 2 ≤ k) :
    ∑ i ∈ S, moment α (stepWeight τ) (midpoint pos neg) (posterior pos neg) i ≤
      (1 + penalty α) * ((k : ℝ) - 1) *
        sSup (test S α (stepWeight τ) (midpoint pos neg) (posterior pos neg) '' Ioc 0 1) :=
  sharp_alphabet_loss ha.le (by linarith)
    (centered_rows hp hn (hp1.trans hn1.symm)) (weight_step τ) hk ((by decide : 1 ≤ 2).trans hk2)

/-! ## Can the leading factor be dropped, even for two outcomes? -/

/-- Tuning the scale can improve this binary example's fair Huber
expectation above its value at t = 1 by at most a quadratic term. -/
theorem binary_test_upper (ha : 0 ≤ α) (ha' : α ≤ 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (1 / 3 : ℝ) * huber α t 1 + 2 / 3 * huber α t (-(1 / 2)) ≤
      1 / 2 + 4 / 3 * α ^ 2 := by
  -- H is the unscaled average. Use its quadratic and linear bounds separately.
  let H := (1 / 3 : ℝ) * (2 * t - t ^ 2) +
    2 / 3 * (if 1 / 2 ≤ t then 1 / 4 else t - t ^ 2)
  have hsq : H ≤ 1 / 2 - 1 / 3 * (1 - t) ^ 2 := by
    dsimp [H]
    split <;> nlinarith [sq_nonneg (t - 1 / 2)]
  have hlin : H ≤ 4 / 3 * t := by
    dsimp [H]
    split <;> nlinarith [sq_nonneg t]
  have htan : (t ^ (-α) - 1) * t ≤ α * (1 - t) := by
    have h := rpow_one_add_le_one_add_mul_self
      (by linarith [ht.1] : -1 ≤ t - 1) (by linarith : 0 ≤ -α + 1) (by linarith)
    rw [show 1 + (t - 1) = t by ring, Real.rpow_add_one ht.1.ne'] at h
    linarith
  have hnonneg : 0 ≤ t ^ (-α) - 1 := by
    have h := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (neg_nonpos.mpr ha)
    rw [Real.rpow_zero] at h
    exact sub_nonneg.mpr h
  calc
    _ = t ^ (-α) * H := by
      unfold huber
      dsimp [H]
      rw [abs_one, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 : (if 1 ≤ t then (1 : ℝ) ^ 2 else 2 * t * 1 - t ^ 2) = 2 * t - t ^ 2 := by
        split
        · next h => rw [le_antisymm ht.2 h]; ring
        · ring
      rw [h1]
      split <;> ring
    _ = H + (t ^ (-α) - 1) * H := by ring
    _ ≤ 1 / 2 - 1 / 3 * (1 - t) ^ 2 + (t ^ (-α) - 1) * (4 / 3 * t) :=
      add_le_add hsq (mul_le_mul_of_nonneg_left hlin hnonneg)
    _ ≤ _ := by nlinarith [sq_nonneg (1 - t - 2 * α)]

/-- In contrast the moment increases at least linearly, using
exp x ≥ 1 + x and log(1/2) ≤ -1/2. -/
theorem half_power_lower (ha : 0 ≤ α) :
    1 / 4 + α / 8 ≤ ((1 : ℝ) / 2) ^ ((2 : ℝ) - α) := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have he := Real.add_one_le_exp (Real.log (1 / 2) * -α)
  have hl := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hh) ha
  rw [sub_eq_add_neg, Real.rpow_add hh, Real.rpow_two, Real.rpow_def_of_pos hh]
  linarith

/-- The two rows are (2/3, 1/3) and (0, 1) in true, false order. -/
def rowPlus (i : Bool) : ℝ := if i then 2 / 3 else 1 / 3
def rowMinus (i : Bool) : ℝ := if i then 0 else 1

theorem binary_rows :
    (∀ i, 0 ≤ rowPlus i ∧ 0 ≤ rowMinus i) ∧
    (∑ i, rowPlus i) = 1 ∧ (∑ i, rowMinus i) = 1 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · cases i <;> norm_num [rowPlus, rowMinus]
  · norm_num [Fintype.sum_bool, rowPlus]
  · norm_num [Fintype.sum_bool, rowMinus]

/-- Even the supremum over the entire interval falls short for this
two-outcome channel, by at least α/6 - (8/3)α². -/
theorem binary_gap {τ : ℝ} (hτ : τ < 1 / 2) (ha : 0 ≤ α) (ha' : α ≤ 1) :
    sSup (test univ α (stepWeight τ) (midpoint rowPlus rowMinus)
      (posterior rowPlus rowMinus) '' Ioc 0 1) + α / 6 - 8 / 3 * α ^ 2 ≤
    ∑ i, moment α (stepWeight τ) (midpoint rowPlus rowMinus) (posterior rowPlus rowMinus) i := by
  let w := midpoint rowPlus rowMinus
  let b := posterior rowPlus rowMinus
  have hw : w true = 1 / 3 := by norm_num [w, midpoint, rowPlus, rowMinus]
  have hw' : w false = 2 / 3 := by norm_num [w, midpoint, rowPlus, rowMinus]
  have hb : b true = 1 := by norm_num [b, posterior, rowPlus, rowMinus]
  have hb' : b false = -(1 / 2) := by norm_num [b, posterior, rowPlus, rowMinus]
  have ht : sSup (test univ α (stepWeight τ) w b '' Ioc 0 1) ≤ 1 + 8 / 3 * α ^ 2 := by
    refine csSup_le ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [test, Fintype.sum_bool, hw, hw', hb, hb']
    have hd : stepWeight τ t ≤ 2 := by unfold stepWeight; split <;> norm_num
    have hc := binary_test_upper ha ha' ht
    apply le_trans (mul_le_mul_of_nonneg_left hc ((weight_step τ).nonneg t ht))
    apply le_trans (mul_le_mul_of_nonneg_right hd (by nlinarith [sq_nonneg α]))
    exact le_of_eq (by ring)
  have hm : 1 + α / 6 ≤ ∑ i, moment α (stepWeight τ) w b i := by
    rw [Fintype.sum_bool]
    unfold moment
    rw [hw, hw', hb, hb', abs_one, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      Real.one_rpow, stepWeight, stepWeight, if_neg (by linarith : ¬ 1 ≤ τ), if_neg hτ.not_le]
    linarith [half_power_lower ha]
  exact le_trans (by linarith only [ht] :
    sSup (test univ α (stepWeight τ) w b '' Ioc 0 1) + α / 6 - 8 / 3 * α ^ 2 ≤ 1 + α / 6) hm

/-- Dropping the factor in (2) is false already for k = 2. -/
theorem no_unit_factor {τ : ℝ} (hτ : τ < 1 / 2) (ha : 0 < α) (ha' : α < 1 / 16) :
    sSup (test univ α (stepWeight τ) (midpoint rowPlus rowMinus)
      (posterior rowPlus rowMinus) '' Ioc 0 1) <
    ∑ i, moment α (stepWeight τ) (midpoint rowPlus rowMinus) (posterior rowPlus rowMinus) i := by
  have h := binary_gap hτ ha.le (by linarith)
  nlinarith [mul_pos ha (sub_pos.mpr ha')]

#print axioms exp_gap_le
#print axioms rpow_gap_le
#print axioms factor_tendsto_one
#print axioms cover_at_ratio
#print axioms cover_exponential
#print axioms cover_after_erase
#print axioms finite_cover
#print axioms exists_scale
#print axioms moment_le_of_tests_le
#print axioms sharp_alphabet_loss
#print axioms channel_bound
#print axioms binary_rows
#print axioms binary_gap
#print axioms no_unit_factor

end ShSmall
