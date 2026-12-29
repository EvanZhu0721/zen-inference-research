import RepeatLimit
import Renewal
import Moment

/-!
# Equation (11) for the finite switch experiment

The slopes obtained from finite switch maxima, total renewal mass and
positive-index overlaps coincide. The only hypotheses on the two rows
are normalization, nonnegativity and positive total variation.
-/

noncomputable section
open Finset Filter Topology
namespace Switch.Repeat.AllMoments

open Affinity (rho rate)
open Renewal (f)

variable {Z : Type} [Fintype Z] {p q : Z → ℝ}

/-- The book sums overlaps starting at one, excluding the empty word. -/
def B (p q : Z → ℝ) : ℝ := ∑' k : ℕ, (1 - v p q (k + 1))

/-- Only the auxiliary convolution uses zero padding at index zero. -/
def coeff (p q : Z → ℝ) : ℕ → ℝ :=
  Moment.dropConstant (fun k => 1 - v p q k)

/-- Discharge every analytic input using the actual switch and product tests. -/
theorem inputs (hp : Prob p) (hq : Prob q) (hd : 0 < tv p q) :
    Moment.Coefficients (coeff p q) (f (R p q)) ∧
    Moment.Envelope (coeff p q) (rho p q) ∧
    Moment.Reconstruct (f (R p q)) (R p q) := by
  obtain ⟨hc, he⟩ := Moment.of_overlap (a := fun k => 1 - v p q k)
    (Affinity.rho_nonneg p q) (Affinity.rho_lt_one hp hq hd)
    (fun k _ => ⟨Renewal.overlap_nonneg hp hq k, Affinity.one_sub_v_le_pow hp hq k⟩)
    (Renewal.f_zero (R p q)) (fun k _ => Renewal.f_nonneg hp hq k)
    (fun _ hk => Renewal.repeated_renewal hp hq hk)
  exact ⟨hc, he, Renewal.repeated_reconstruct hp hq⟩

/-- Identify the mass left over with the infimum of the normalized maxima.
Both proofs of the limit use the same excess price divided by length. -/
theorem sigma_eq_rate (hp : Prob p) (hq : Prob q) (hd : 0 < tv p q) :
    Moment.sigma (f (R p q)) = rate p q := by
  obtain ⟨hc, he, hr⟩ := inputs hp hq hd
  exact tendsto_nhds_unique (Moment.slope hc (Moment.summable_e hc he) hr)
    (Affinity.slope_rate hp hq)

private theorem shift {a : ℕ → ℝ} {s : ℝ} (h0 : a 0 = 0) (hs : HasSum a s) :
    HasSum (fun k => a (k + 1)) s := by
  simpa only [sum_range_one, h0, sub_zero] using (hasSum_nat_add_iff' 1).mpr hs

/-- Both overlap series actually converge. The exponent uses a strictly
positive denominator and the same positive-index convention as B. -/
theorem overlap_sums (hp : Prob p) (hq : Prob q) (hd : 0 < tv p q) :
    HasSum (fun k : ℕ => 1 - v p q (k + 1)) (∑' k, coeff p q k) ∧
    HasSum (fun k : ℕ => (1 - v p q (k + 1)) / ((k : ℝ) + 1))
      (∑' k, coeff p q k / (k : ℝ)) := by
  obtain ⟨hc, he, _⟩ := inputs hp hq hd
  have hs := Moment.summable_e hc he
  refine ⟨?_, ?_⟩
  · simpa only [coeff, Moment.dropConstant, Nat.succ_ne_zero, if_false] using
      shift hc.e_zero hs.hasSum
  · have hz : coeff p q 0 / ((0 : ℕ) : ℝ) = 0 := by simp
    simpa only [coeff, Moment.dropConstant, Nat.succ_ne_zero, if_false, Nat.cast_succ] using
      shift hz (Moment.summable_exponent hc hs).hasSum

theorem rate_eq_exp (hp : Prob p) (hq : Prob q) (hd : 0 < tv p q) :
    rate p q = Real.exp (-(∑' k : ℕ, (1 - v p q (k + 1)) / ((k : ℝ) + 1))) := by
  obtain ⟨hc, he, _⟩ := inputs hp hq hd
  rw [← sigma_eq_rate hp hq hd, Moment.sigma_eq_exp hc (Moment.summable_e hc he),
    (overlap_sums hp hq hd).2.tsum_eq]

/-- Zeroth and first moments, with convergence included in the statements. -/
theorem moments (hp : Prob p) (hq : Prob q) (hd : 0 < tv p q) :
    HasSum (fun k => f (R p q) (k + 1)) (1 - rate p q) ∧
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * f (R p q) (k + 1)) (rate p q * B p q) := by
  obtain ⟨hc, he, _⟩ := inputs hp hq hd
  have hs := Moment.summable_e hc he
  rw [← sigma_eq_rate hp hq hd, B, (overlap_sums hp hq hd).1.tsum_eq,
    ← Moment.first_moment hc hs]
  constructor
  · rw [Moment.sigma, sub_sub_cancel]
    exact shift hc.f_zero (Moment.summable_f hc hs).hasSum
  · have hz : ((0 : ℕ) : ℝ) * f (R p q) 0 = 0 := by simp
    simpa only [Nat.cast_succ] using shift hz (Moment.summable_moment hc hs).hasSum

/-- The omitted term of degree n+1 has zero weight. The tail starts at
n+2, and the weighted series converges even for n = 0. -/
theorem remainder_sum (hp : Prob p) (hq : Prob q) (hd : 0 < tv p q) (n : ℕ) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * f (R p q) (j + (n + 2)))
      (rate p q * ((n : ℝ) + 1 + B p q) - R p q n) := by
  obtain ⟨hc, he, hr⟩ := inputs hp hq hd
  have hs := Moment.summable_e hc he
  rw [← sigma_eq_rate hp hq hd, B, (overlap_sums hp hq hd).1.tsum_eq,
    Moment.remainder_eq hc hs hr]
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (by positivity) (Renewal.f_nonneg hp hq _))
    (fun j => ?_) ((summable_nat_add_iff (n + 2)).mpr (Moment.summable_moment hc hs))
  apply mul_le_mul_of_nonneg_right _ (Renewal.f_nonneg hp hq _)
  exact_mod_cast (show j + 1 ≤ j + (n + 2) by omega)

/-- The signed error from (11), at every finite length. -/
theorem remainder_bound (hp : Prob p) (hq : Prob q) (hd : 0 < tv p q) (n : ℕ) :
    0 ≤ rate p q * ((n : ℝ) + 1 + B p q) - R p q n ∧
    rate p q * ((n : ℝ) + 1 + B p q) - R p q n ≤ rho p q ^ (n + 2) / (1 - rho p q) := by
  obtain ⟨hc, he, hr⟩ := inputs hp hq hd
  rw [← sigma_eq_rate hp hq hd, B, (overlap_sums hp hq hd).1.tsum_eq]
  exact Moment.remainder_bound hc he hr n

theorem remainder_tendsto (hp : Prob p) (hq : Prob q) (hd : 0 < tv p q) :
    Tendsto (fun n : ℕ => rate p q * ((n : ℝ) + 1 + B p q) - R p q n) atTop (𝓝 0) := by
  obtain ⟨hc, he, hr⟩ := inputs hp hq hd
  rw [← sigma_eq_rate hp hq hd, B, (overlap_sums hp hq hd).1.tsum_eq]
  exact Moment.remainder_tendsto hc (Moment.summable_e hc he) hr

/-- The intercept of R is σ(1+B). Centering at n+1 instead leaves σB. -/
theorem intercepts (hp : Prob p) (hq : Prob q) (hd : 0 < tv p q) :
    Tendsto (fun n : ℕ => R p q n - rate p q * (n : ℝ)) atTop
      (𝓝 (rate p q * (1 + B p q))) ∧
    Tendsto (fun n : ℕ => R p q n - rate p q * ((n : ℝ) + 1)) atTop
      (𝓝 (rate p q * B p q)) := by
  have t := remainder_tendsto hp hq hd
  constructor
  · have u := t.const_sub (rate p q * (1 + B p q))
    rw [sub_zero] at u
    exact u.congr' (eventually_of_forall fun n => by ring)
  · have u := t.const_sub (rate p q * B p q)
    rw [sub_zero] at u
    exact u.congr' (eventually_of_forall fun n => by ring)

/-- Subtracting the fixed unit from R to get J leaves these gains unchanged. -/
theorem increments (hp : Prob p) (hq : Prob q) (hd : 0 < tv p q) :
    Antitone (fun n => R p q (n + 1) - R p q n) ∧
    Tendsto (fun n => R p q (n + 1) - R p q n) atTop (𝓝 (rate p q)) := by
  obtain ⟨hc, he, hr⟩ := inputs hp hq hd
  rw [← sigma_eq_rate hp hq hd]
  exact ⟨Moment.increments_antitone hc hr, Moment.increments_tendsto hc
    (Moment.summable_e hc he) hr⟩

/-- Dividing the full price by n gives the same slope even at zero variation. -/
theorem price_per_report (hp : Prob p) (hq : Prob q) :
    Tendsto (fun n : ℕ => R p q n / (n : ℝ)) atTop (𝓝 (rate p q)) := by
  have h : Tendsto (fun n : ℕ => (R p q n - 1) / (n : ℝ)) atTop (𝓝 (rate p q)) :=
    Affinity.slope_rate hp hq
  have u : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [← add_div, sub_add_cancel, add_zero] using h.add u

/-- Equation (11) in the book's positive-index notation. All constants
are given directly by the product tests on the two input rows. -/
theorem equation11 (hp : Prob p) (hq : Prob q) (hd : 0 < tv p q) :
    let σ := Real.exp (-(∑' k : ℕ, (1 - v p q (k + 1)) / ((k : ℝ) + 1)))
    rate p q = σ ∧
    Moment.sigma (f (R p q)) = σ ∧
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * f (R p q) (k + 1)) (σ * B p q) ∧
    (∀ n : ℕ, 0 ≤ σ * ((n : ℝ) + 1 + B p q) - R p q n ∧
      σ * ((n : ℝ) + 1 + B p q) - R p q n ≤ rho p q ^ (n + 2) / (1 - rho p q)) ∧
    Tendsto (fun n : ℕ => R p q n - σ * (n : ℝ)) atTop (𝓝 (σ * (1 + B p q))) ∧
    Tendsto (fun n : ℕ => (R p q n - 1) / (n : ℝ)) atTop (𝓝 σ) ∧
    Tendsto (fun n : ℕ => R p q n / (n : ℝ)) atTop (𝓝 σ) ∧
    Tendsto (fun n : ℕ => R p q n / ((n : ℝ) + 1)) atTop (𝓝 σ) ∧
    Antitone (fun n => R p q (n + 1) - R p q n) ∧
    Tendsto (fun n => R p q (n + 1) - R p q n) atTop (𝓝 σ) := by
  dsimp only
  rw [← rate_eq_exp hp hq hd]
  exact ⟨rfl, sigma_eq_rate hp hq hd, (moments hp hq hd).2, remainder_bound hp hq hd,
    (intercepts hp hq hd).1, Affinity.slope_rate hp hq, price_per_report hp hq,
    Affinity.tendsto_normalized hp hq, increments hp hq hd⟩

/-- The exact domain of the finite overlap constant. For identical rows
the positive-index terms are all one. -/
theorem summable_iff (hp : Prob p) (hq : Prob q) :
    Summable (fun k : ℕ => 1 - v p q (k + 1)) ↔ 0 < tv p q := by
  refine ⟨fun hs => ?_, fun hd => (overlap_sums hp hq hd).1.summable⟩
  by_contra hn
  have hz := le_antisymm (not_lt.mp hn) (Affinity.tv_nonneg p q)
  have hv (k : ℕ) := ((Affinity.zero_tv hp hq hz).2.2 k).1
  simp only [hv, sub_zero, summable_const_iff, one_ne_zero] at hs

/-- Including the empty word adds one to B. The resulting error converges
to the strictly positive slope, ruling out any vanishing upper bound. -/
theorem raw_overlaps (hp : Prob p) (hq : Prob q) (hd : 0 < tv p q) :
    HasSum (fun k => 1 - v p q k) (1 + B p q) ∧
    0 < rate p q ∧
    Tendsto (fun n : ℕ => rate p q * ((n : ℝ) + 1 + ∑' k, (1 - v p q k)) - R p q n)
      atTop (𝓝 (rate p q)) := by
  have hs : HasSum (fun k => 1 - v p q k) (1 + B p q) := by
    apply (hasSum_nat_add_iff' 1).mp
    have hv : v p q 0 = 0 := by simp [v, tv, iid]
    rw [sum_range_one, hv, sub_zero, add_sub_cancel_left]
    exact (overlap_sums hp hq hd).1.summable.hasSum
  refine ⟨hs, Affinity.rate_pos hp hq hd, ?_⟩
  rw [hs.tsum_eq]
  have t := (remainder_tendsto hp hq hd).const_add (rate p q)
  rw [add_zero] at t
  exact t.congr' (eventually_of_forall fun n => by ring)

/-- A certificate using only the first n tests. The exponent error has
an extra factor 1/(n+1) since each omitted denominator is at least n+1. -/
theorem prefix_bounds (hp : Prob p) (hq : Prob q) (hd : 0 < tv p q) (n : ℕ) :
    let b := fun k : ℕ => 1 - v p q (k + 1)
    let a := fun k : ℕ => b k / ((k : ℝ) + 1)
    let t := rho p q ^ (n + 1) / (1 - rho p q)
    (0 ≤ B p q - ∑ k ∈ range n, b k ∧ B p q - ∑ k ∈ range n, b k ≤ t) ∧
    Real.exp (-((∑ k ∈ range n, a k) + t / ((n : ℝ) + 1))) ≤ rate p q ∧
    rate p q ≤ Real.exp (-(∑ k ∈ range n, a k)) := by
  intro b a t
  obtain ⟨hc, he, _⟩ := inputs hp hq hd
  obtain ⟨sb, sa⟩ := overlap_sums hp hq hd
  have partial_sum : (∑ k ∈ range (n + 1), coeff p q k) = ∑ k ∈ range n, b k := by
    rw [sum_range_succ', hc.e_zero, add_zero]
    simp [coeff, Moment.dropConstant, b]
  have eb := Moment.overlap_truncation hc he n
  rw [← sb.tsum_eq, partial_sum] at eb
  have hb := (hasSum_nat_add_iff' n).mpr (show HasSum b (B p q) from sb.summable.hasSum)
  have ha := (hasSum_nat_add_iff' n).mpr (show HasSum a (∑' k, a k) from sa.summable.hasSum)
  have weighted : ((n : ℝ) + 1) * ((∑' k, a k) - ∑ k ∈ range n, a k) ≤
      B p q - ∑ k ∈ range n, b k := by
    apply hasSum_le _ (ha.mul_left _) hb
    intro j
    change ((n : ℝ) + 1) * (b (j + n) / ((↑(j + n) : ℝ) + 1)) ≤ b (j + n)
    rw [← mul_div_assoc, div_le_iff (by positivity), mul_comm (b (j + n))]
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
      (Renewal.overlap_nonneg hp hq _)
  refine ⟨eb, ?_⟩
  rw [rate_eq_exp hp hq hd, Real.exp_le_exp, Real.exp_le_exp, neg_le_neg_iff, neg_le_neg_iff]
  refine ⟨sub_le_iff_le_add'.mp ((le_div_iff' (by positivity)).mpr (weighted.trans eb.2)), ?_⟩
  apply sub_nonneg.mp
  change 0 ≤ (∑' k, a k) - ∑ k ∈ range n, a k
  rw [← ha.tsum_eq]
  exact tsum_nonneg fun j => div_nonneg (Renewal.overlap_nonneg hp hq _) (by positivity)

#print axioms inputs
#print axioms sigma_eq_rate
#print axioms overlap_sums

#print axioms rate_eq_exp
#print axioms moments
#print axioms remainder_sum
#print axioms remainder_bound
#print axioms remainder_tendsto
#print axioms intercepts
#print axioms increments
#print axioms price_per_report
#print axioms equation11
#print axioms summable_iff
#print axioms raw_overlaps
#print axioms prefix_bounds

end Switch.Repeat.AllMoments
