import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
The numerical part of "Every fixed error below one half" in smoothed-price.md.
Natural powers count levels. Real powers carry the error exponent.
-/

noncomputable section
namespace SmoothLimit

open Finset
open scoped BigOperators

def r : ℝ := 1 + 2 * Real.sqrt 6 / 3
def beta : ℝ := 5 - 2 * Real.sqrt 6
def alpha : ℝ := Real.logb 2 (r / 2)
def gamma : ℝ := 2 * Real.logb 2 r - 1

/-! ### Constants and the choice of the cut -/

theorem radical_bounds : (22 : ℝ) / 9 ≤ Real.sqrt 6 ∧ Real.sqrt 6 ≤ 49 / 20 := by
  constructor
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  · exact Real.sqrt_le_iff.2 (by norm_num)

theorem two_lt_r : 2 < r := by
  unfold r
  linarith only [radical_bounds.1]

theorem r_pos : 0 < r := lt_trans (by norm_num) two_lt_r

theorem beta_le : beta ≤ 1 / 9 := by
  unfold beta
  linarith only [radical_bounds.1]

theorem alpha_pos : 0 < alpha :=
  Real.logb_pos (by norm_num) (by linarith only [two_lt_r])

theorem alpha_lt : alpha < 2 / 5 := by
  have hpos : 0 < r / 2 := half_pos r_pos
  have hpow : (r / 2) ^ 5 < (2 : ℝ) ^ 2 := calc
    _ ≤ ((79 : ℝ) / 60) ^ 5 := pow_le_pow_left hpos.le
      (by unfold r; linarith only [radical_bounds.2]) _
    _ < _ := by norm_num
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (pow_pos hpos 5) hpow
  rw [Real.logb_pow hpos, Real.logb_pow (by norm_num : (0 : ℝ) < 2),
    Real.logb_self_eq_one (by norm_num)] at hlog
  norm_num at hlog
  unfold alpha
  linarith only [hlog]

theorem gamma_eq : gamma = 1 + 2 * alpha := by
  unfold gamma alpha
  rw [Real.logb_div r_pos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
  ring

/-- The first power of two reaching the threshold. -/
def IsCut (δ : ℝ) (k : ℕ) : Prop :=
  8 / (3 * δ ^ 2) ≤ (2 : ℝ) ^ k ∧
  ∀ j : ℕ, j < k → (2 : ℝ) ^ j < 8 / (3 * δ ^ 2)

theorem exists_cut (δ : ℝ) : ∃ k, IsCut δ k := by
  have ex : ∃ k : ℕ, 8 / (3 * δ ^ 2) ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (8 / (3 * δ ^ 2)) (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ hj => lt_of_not_ge (Nat.find_min ex hj)⟩

theorem cut_upper {δ : ℝ} {k : ℕ} (hδ : 0 < δ) (h1 : δ ≤ 1) (hk : IsCut δ k) :
    (2 : ℝ) ^ k * δ ^ 2 < 16 / 3 := by
  cases k with
  | zero =>
    rw [pow_zero, one_mul]
    have h := pow_le_pow_left hδ.le h1 2
    linarith only [h]
  | succ j =>
    have h := (lt_div_iff (show 0 < 3 * δ ^ 2 by positivity)).1 (hk.2 j (Nat.lt_succ_self j))
    rw [pow_succ]
    linarith only [h]

/-! ### Removing the rounding loss without rounding the exponent -/

theorem rounding_constant : ((16 : ℝ) / 3) ^ alpha < 2 := by
  calc
    _ ≤ ((16 : ℝ) / 3) ^ ((2 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) alpha_lt.le
    _ < 2 := by
      apply (pow_lt_pow_iff_left (by positivity) (by norm_num) (by decide : 5 ≠ (0 : ℕ))).1
      rw [← Real.rpow_mul_natCast (by norm_num),
        show (2 : ℝ) / 5 * (↑(5 : ℕ) : ℝ) = ↑(2 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num

theorem scaling_identity {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    δ ^ gamma * r ^ k = ((2 : ℝ) ^ k * δ ^ 2) ^ alpha * ((2 : ℝ) ^ k * δ) := by
  have htwo : ((2 : ℝ) ^ k) ^ alpha = (r / 2) ^ k := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (k : ℝ),
      Real.rpow_mul_natCast (by norm_num)]
    unfold alpha
    rw [Real.rpow_logb (by norm_num) (by norm_num) (half_pos r_pos)]
  rw [Real.mul_rpow (by positivity) (sq_nonneg δ), htwo, gamma_eq,
    Real.rpow_add hδ, Real.rpow_one, Real.rpow_mul hδ.le, Real.rpow_two, div_pow]
  field_simp
  ring

/-- This form works even if the cut is deeper than the tree. -/
theorem absorb_cut {δ : ℝ} {k : ℕ} (hδ : 0 < δ) (h1 : δ ≤ 1) (hk : IsCut δ k) (h : ℕ) :
    1 / 16 * δ ^ gamma * r ^ h ≤ 8 / 63 * δ * (2 : ℝ) ^ k * (r ^ h / r ^ k) := by
  have hpow : ((2 : ℝ) ^ k * δ ^ 2) ^ alpha < 2 :=
    lt_trans (Real.rpow_lt_rpow (by positivity) (cut_upper hδ h1 hk) alpha_pos) rounding_constant
  have hstep : 1 / 16 * (δ ^ gamma * r ^ k) ≤ 8 / 63 * δ * (2 : ℝ) ^ k := by
    rw [scaling_identity hδ]
    have hfactor : (1 : ℝ) / 16 * ((2 : ℝ) ^ k * δ ^ 2) ^ alpha ≤ 8 / 63 := by
      linarith only [hpow]
    rw [← mul_assoc, mul_comm ((2 : ℝ) ^ k) δ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hδ.le) (by positivity)
  have hr := r_pos
  calc
    _ = 1 / 16 * (δ ^ gamma * r ^ k) * (r ^ h / r ^ k) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hstep (by positivity)

/-! ### The weighted inequality -/

/-- At the chosen scale the covariance allowance costs at most four ninths of the gap. -/
theorem noise_cost {δ ε L : ℝ} (hδ : 0 < δ) (hε : ε ≤ 1 / 2) (hL : 0 < L)
    (threshold : 8 / (3 * δ ^ 2) ≤ L) :
    ε * Real.sqrt (2 / L) ≤ 4 / 9 * δ := by
  have ht := (div_le_iff (show 0 < 3 * δ ^ 2 by positivity)).1 threshold
  have hsq : 2 / L ≤ 3 / 4 * δ ^ 2 := (div_le_iff hL).2 (by linarith only [ht])
  have hs : Real.sqrt (2 / L) ≤ 8 / 9 * δ := by
    apply Real.sqrt_le_iff.2
    exact ⟨by positivity, by linarith only [hsq, sq_nonneg δ]⟩
  calc
    _ ≤ 1 / 2 * Real.sqrt (2 / L) :=
      mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _)
    _ ≤ _ := by linarith only [hs]

theorem bracket_bound {δ ε L p q c : ℝ} (hδ : 0 < δ) (hε : ε ≤ 1 / 2)
    (hL : 0 < L) (threshold : 8 / (3 * δ ^ 2) ≤ L) (gap : δ ≤ p - q)
    (cov : -(ε * Real.sqrt (2 / L)) ≤ c) :
    4 / 9 * δ ≤ (1 - beta) * (p - q) + c := by
  have hs : 8 / 9 * δ ≤ (1 - beta) * (p - q) :=
    mul_le_mul (by linarith only [beta_le]) gap hδ.le (by linarith only [beta_le])
  linarith only [hs, cov, noise_cost hδ hε hL threshold]

/-- Scalar inputs from the positive law, the one-negative mixture and the price.
Here H is the height of each surviving block. The last line is the weighted inequality. -/
def BlockEstimate (H k : ℕ) (ε d : ℝ) : Prop :=
  ∃ A p q c : ℝ, 3 / 7 * r ^ H ≤ A ∧ 1 - ε ≤ p ∧ q ≤ ε ∧
    -(ε * Real.sqrt (2 / (2 : ℝ) ^ k)) ≤ c ∧
    (2 : ℝ) ^ k * A * ((1 - beta) * (p - q) + c) ≤ (1 + ε) * d

theorem blocks_bound {H k : ℕ} {ε d : ℝ} (h0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hk : IsCut (1 - 2 * ε) k) (block : BlockEstimate H k ε d) :
    8 / 63 * (1 - 2 * ε) * (2 : ℝ) ^ k * r ^ H ≤ d := by
  obtain ⟨A, p, q, c, price, hp, hq, cov, weighted⟩ := block
  have hδ : 0 < 1 - 2 * ε := by linarith only [hε]
  have hr := r_pos
  have hA : 0 ≤ A := le_trans (by positivity) price
  have hb := bracket_bound hδ hε.le (by positivity) hk.1
    (show 1 - 2 * ε ≤ p - q by linarith only [hp, hq]) cov
  apply le_of_mul_le_mul_left _ (show 0 < 1 + ε by positivity)
  calc
    _ ≤ 3 / 2 * (8 / 63 * (1 - 2 * ε) * (2 : ℝ) ^ k * r ^ H) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε]) (by positivity)
    _ = (2 : ℝ) ^ k * (3 / 7 * r ^ H) * (4 / 9 * (1 - 2 * ε)) := by ring
    _ ≤ (2 : ℝ) ^ k * A * ((1 - beta) * (p - q) + c) :=
      mul_le_mul (mul_le_mul_of_nonneg_left price (by positivity)) hb
        (by positivity) (by positivity)
    _ ≤ _ := weighted

/-! ### The two height regimes -/

/-- If the cut fits, the ratio is a natural power at the remaining height. -/
theorem height_ratio {h k : ℕ} (hkh : k ≤ h) : r ^ h / r ^ k = r ^ (h - k) := by
  apply (div_eq_iff (pow_pos r_pos k).ne').2
  rw [← pow_add, Nat.sub_add_cancel hkh]

/-- For a deeper cut use the ratio directly. Natural subtraction would saturate at zero. -/
theorem shallow_ratio {h k : ℕ} (hhk : h ≤ k) :
    (2 : ℝ) ^ k * (r ^ h / r ^ k) ≤ 2 ^ h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hhk
  rw [← mul_div_assoc, div_le_iff (pow_pos r_pos _), pow_add, pow_add]
  calc
    _ = (2 : ℝ) ^ h * r ^ h * 2 ^ m := by ring
    _ ≤ (2 : ℝ) ^ h * r ^ h * r ^ m := mul_le_mul_of_nonneg_left
      (pow_le_pow_left (by norm_num) two_lt_r.le _) (mul_nonneg (by positivity) (pow_pos r_pos _).le)
    _ = _ := by ring

theorem sensitivity_bound {h k : ℕ} {ε d : ℝ} (h0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hhk : h < k) (sens : (2 : ℝ) ^ h * (1 - 2 * ε) ≤ (1 + ε) * d) :
    8 / 63 * (1 - 2 * ε) * (2 : ℝ) ^ k * (r ^ h / r ^ k) ≤ d := by
  have hδ : 0 < 1 - 2 * ε := by linarith only [hε]
  apply le_of_mul_le_mul_left _ (show 0 < 1 + ε by positivity)
  calc
    _ = (1 + ε) * (8 / 63) * (1 - 2 * ε) * ((2 : ℝ) ^ k * (r ^ h / r ^ k)) := by ring
    _ ≤ (1 + ε) * (8 / 63) * (1 - 2 * ε) * (2 : ℝ) ^ h :=
      mul_le_mul_of_nonneg_left (shallow_ratio hhk.le) (by positivity)
    _ = (1 + ε) * (8 / 63) * ((2 : ℝ) ^ h * (1 - 2 * ε)) := by ring
    _ ≤ 1 * ((2 : ℝ) ^ h * (1 - 2 * ε)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε]) (by positivity)
    _ ≤ _ := by rw [one_mul]; exact sens

/-- Equation (1) from scalar data. Only the applicable branch at the least cut is used. -/
theorem formula_one {h : ℕ} {ε d : ℝ} (h0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (blocks : ∀ k, IsCut (1 - 2 * ε) k → k ≤ h → BlockEstimate (h - k) k ε d)
    (sensitive : ∀ k, IsCut (1 - 2 * ε) k → h < k →
      (2 : ℝ) ^ h * (1 - 2 * ε) ≤ (1 + ε) * d) :
    1 / 16 * (1 - 2 * ε) ^ gamma * r ^ h ≤ d := by
  obtain ⟨k, hk⟩ := exists_cut (1 - 2 * ε)
  refine (absorb_cut (by linarith only [hε]) (by linarith only [h0]) hk h).trans ?_
  rcases le_or_gt k h with hkh | hhk
  · rw [height_ratio hkh]
    exact blocks_bound h0 hε hk (blocks k hk hkh)
  · exact sensitivity_bound h0 hε hhk (sensitive k hk hhk)

/-- At height zero, error one third and degree one, the truncated-power reading
of the intermediate bound fails even though the sensitivity inequality holds. -/
theorem truncation_counterexample :
    IsCut (1 - 2 * (1 / 3)) 5 ∧
    (2 : ℝ) ^ 0 * (1 - 2 * (1 / 3)) ≤ (1 + 1 / 3) * 1 ∧
    (1 : ℝ) < 8 / 63 * (1 - 2 * (1 / 3)) * (2 : ℝ) ^ 5 * r ^ (0 - 5 : ℕ) := by
  refine ⟨⟨by norm_num, ?_⟩, by norm_num, by norm_num⟩
  intro j hj
  exact lt_of_le_of_lt (pow_le_pow_right (by norm_num : (1 : ℝ) ≤ 2)
    (show j ≤ 4 from Nat.le_of_lt_succ hj)) (by norm_num)

/-! ### Finite inputs for the scalar theorem

A law is a normalized table of nonnegative masses. The positive and negative
experiments may use different sample spaces.
-/

structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

def Law.mean (P : Law Ω) (f : Ω → ℝ) : ℝ := ∑ x, P.mass x * f x

theorem Law.mean_const (P : Law Ω) (a : ℝ) : P.mean (fun _ => a) = a := by
  unfold mean
  rw [← sum_mul, P.total, one_mul]

theorem Law.mono (P : Law Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : P.mean f ≤ P.mean g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

/-- Cauchy–Schwarz with the same nonnegative masses on all three sums. -/
theorem Law.cauchy (P : Law Ω) (f g : Ω → ℝ) :
    P.mean (fun x => f x * g x) ^ 2 ≤
      P.mean (fun x => f x ^ 2) * P.mean (fun x => g x ^ 2) := by
  have hs (x : Ω) := Real.sq_sqrt (P.nonneg x)
  have hm (x : Ω) : Real.sqrt (P.mass x) * f x * (Real.sqrt (P.mass x) * g x) =
      P.mass x * (f x * g x) := by
    rw [mul_mul_mul_comm, ← sq, hs]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (P.mass x) * f x)
    (fun x => Real.sqrt (P.mass x) * g x)
  simpa only [mean, hm, mul_pow, hs] using h

/-- Pairwise orthogonality of the deviations suffices for the second moment of their sum. -/
theorem Law.sum_square (P : Law Ω) (z : ι → Ω → ℝ) {V : ℝ}
    (diag : ∀ i, P.mean (fun x => z i x ^ 2) ≤ V)
    (cross : ∀ i j, i ≠ j → P.mean (fun x => z i x * z j x) = 0) :
    P.mean (fun x => (∑ i, z i x) ^ 2) ≤ (Fintype.card ι : ℝ) * V := by
  calc
    _ = ∑ i, ∑ j, P.mean (fun x => z i x * z j x) := by
      unfold mean
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _i : ι, V := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_eq_single i]
      · simpa only [sq] using diag i
      · exact fun j _ hji => cross i j hji.symm
      · simp
    _ = _ := by simp

def average (Z : ι → Ω → ℝ) (x : Ω) : ℝ := (∑ i, Z i x) / (Fintype.card ι : ℝ)

/-- The offset is one, as in the manuscript. Nothing identifies it with a mean
by definition. The moment hypotheses are explicitly about deviations from one. -/
theorem Law.average_square [Nonempty ι] (P : Law Ω) (Z : ι → Ω → ℝ) {V : ℝ}
    (diag : ∀ i, P.mean (fun x => (Z i x - 1) ^ 2) ≤ V)
    (cross : ∀ i j, i ≠ j → P.mean (fun x => (Z i x - 1) * (Z j x - 1)) = 0) :
    P.mean (fun x => (average Z x - 1) ^ 2) ≤ V / (Fintype.card ι : ℝ) := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hshift (x : Ω) :
      average Z x - 1 = (∑ i, (Z i x - 1)) / (Fintype.card ι : ℝ) := by
    unfold average
    rw [sum_sub_distrib, sub_div, sum_const, card_univ, nsmul_eq_mul, mul_one, div_self hc.ne']
  calc
    _ = P.mean (fun x => (∑ i, (Z i x - 1)) ^ 2) / (Fintype.card ι : ℝ) ^ 2 := by
      unfold mean
      simp_rw [hshift, div_pow, ← mul_div_assoc, sum_div]
    _ ≤ ((Fintype.card ι : ℝ) * V) / (Fintype.card ι : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (P.sum_square (fun i x => Z i x - 1) diag cross) (sq_nonneg _)
    _ = _ := by field_simp; ring

/-- No independence between the observed function g and the block deviations is required. -/
theorem Law.noise [Nonempty ι] (P : Law Ω) (Z : ι → Ω → ℝ) (g : Ω → ℝ) {V ε : ℝ}
    (hV : 0 ≤ V) (h0 : 0 ≤ ε) (err : ∀ x, |g x - 1| ≤ ε)
    (diag : ∀ i, P.mean (fun x => (Z i x - 1) ^ 2) ≤ V)
    (cross : ∀ i j, i ≠ j → P.mean (fun x => (Z i x - 1) * (Z j x - 1)) = 0) :
    -(ε * Real.sqrt (V / (Fintype.card ι : ℝ))) ≤
      P.mean (fun x => (average Z x - 1) * (g x - 1)) := by
  have he : P.mean (fun x => (g x - 1) ^ 2) ≤ ε ^ 2 := by
    apply le_trans _ (P.mean_const (ε ^ 2)).le
    exact P.mono fun x => sq_le_sq' (abs_le.mp (err x)).1 (abs_le.mp (err x)).2
  have hg : 0 ≤ P.mean (fun x => (g x - 1) ^ 2) :=
    sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (sq_nonneg _)
  apply (abs_le_of_sq_le_sq' _ (by positivity)).1
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm (ε ^ 2)]
  exact (P.cauchy (fun x => average Z x - 1) (fun x => g x - 1)).trans
    (mul_le_mul (P.average_square Z diag cross) he hg (by positivity))

/-- A term can lose at most its weight on each flip where it decreases.
This also allows terms which gain weight on some flips. -/
theorem flip_sum_bound {τ : Type*} [Fintype τ] {d δ : ℝ}
    (u : τ → ℝ) (v : ι → τ → ℝ)
    (hu : ∀ t, 0 ≤ u t) (hv : ∀ i t, 0 ≤ v i t)
    (losses : ∀ t, (∑ i, if v i t < u t then (1 : ℝ) else 0) ≤ d)
    (gap : ∀ i, δ ≤ (∑ t, u t) - ∑ t, v i t) :
    (Fintype.card ι : ℝ) * δ ≤ d * ∑ t, u t := by
  have hterm (t : τ) : ∑ i, (u t - v i t) ≤ d * u t := by
    calc
      _ ≤ ∑ i, (if v i t < u t then (1 : ℝ) else 0) * u t := by
        apply sum_le_sum
        intro i _
        split
        · rw [one_mul]
          exact sub_le_self _ (hv i t)
        · rw [zero_mul]
          exact sub_nonpos.mpr (le_of_not_gt ‹¬v i t < u t›)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (losses t) (hu t)
  calc
    _ = ∑ _i : ι, δ := by simp
    _ ≤ ∑ i, ((∑ t, u t) - ∑ t, v i t) := sum_le_sum fun i _ => gap i
    _ = ∑ t, ∑ i, (u t - v i t) := by simp_rw [← sum_sub_distrib]; rw [sum_comm]
    _ ≤ ∑ t, d * u t := sum_le_sum fun t _ => hterm t
    _ = _ := (mul_sum _ _ _).symm

/-- Finite numerical inputs at a cut that fits.
P and Q enumerate the two supports, with g and gQ the respective function values.
The final field is the original multiblock inequality before estimating its bracket. -/
structure BlockWitness (H k : ℕ) (ε d : ℝ) where
  n : ℕ
  m : ℕ
  P : Law (Fin n)
  Q : Law (Fin m)
  g : Fin n → ℝ
  gQ : Fin m → ℝ
  Z : Fin (2 ^ k) → Fin n → ℝ
  A : ℝ
  price : 3 / 7 * r ^ H ≤ A
  positive_error : ∀ x, |g x - 1| ≤ ε
  negative_upper : ∀ x, gQ x ≤ ε
  diag : ∀ i, P.mean (fun x => (Z i x - 1) ^ 2) ≤ 2
  cross : ∀ i j, i ≠ j → P.mean (fun x => (Z i x - 1) * (Z j x - 1)) = 0
  weighted : (2 : ℝ) ^ k * A * ((1 - beta) * (P.mean g - Q.mean gQ) +
    P.mean (fun x => (average Z x - 1) * (g x - 1))) ≤ (1 + ε) * d

theorem BlockWitness.estimate {H k : ℕ} {ε d : ℝ} (w : BlockWitness H k ε d) (h0 : 0 ≤ ε) :
    BlockEstimate H k ε d := by
  refine ⟨w.A, w.P.mean w.g, w.Q.mean w.gQ,
    w.P.mean (fun x => (average w.Z x - 1) * (w.g x - 1)), w.price, ?_, ?_, ?_, w.weighted⟩
  · apply le_trans (w.P.mean_const (1 - ε)).ge
    exact w.P.mono fun x => by linarith only [(abs_le.mp (w.positive_error x)).1]
  · exact (w.Q.mono w.negative_upper).trans (w.Q.mean_const ε).le
  · simpa using w.P.noise w.Z w.g (by norm_num) h0 w.positive_error w.diag w.cross

/-- Values of the nonnegative terms at a positive input and at its sensitive flips. -/
structure SensitivityWitness (h : ℕ) (ε d : ℝ) where
  terms : ℕ
  here : Fin terms → ℝ
  flipped : Fin (2 ^ h) → Fin terms → ℝ
  nonneg : ∀ t, 0 ≤ here t
  flip_nonneg : ∀ i t, 0 ≤ flipped i t
  positive_error : |(∑ t, here t) - 1| ≤ ε
  negative_upper : ∀ i, (∑ t, flipped i t) ≤ ε
  losses : ∀ t, (∑ i, if flipped i t < here t then (1 : ℝ) else 0) ≤ d

theorem SensitivityWitness.bound {h : ℕ} {ε d : ℝ} (w : SensitivityWitness h ε d)
    (hε : ε < 1) :
    (2 : ℝ) ^ h * (1 - 2 * ε) ≤ (1 + ε) * d := by
  have herr := abs_le.mp w.positive_error
  have gap (i : Fin (2 ^ h)) : 1 - 2 * ε ≤ (∑ t, w.here t) - ∑ t, w.flipped i t := by
    linarith only [herr.1, w.negative_upper i]
  have hsum := flip_sum_bound w.here w.flipped w.nonneg w.flip_nonneg w.losses gap
  have hd : 0 ≤ d := by
    have hex : ∃ t, 0 < w.here t := by
      by_contra hn
      have hsum0 : (∑ t, w.here t) ≤ 0 :=
        sum_nonpos fun t _ => le_of_not_gt fun ht => hn ⟨t, ht⟩
      linarith only [herr.1, hε, hsum0]
    obtain ⟨t, _⟩ := hex
    exact le_trans (sum_nonneg fun i _ => by split <;> norm_num) (w.losses t)
  rw [mul_comm (1 + ε)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (∑ t, w.here t) ≤ 1 + ε by
    linarith only [herr.2]) hd)
  simpa using hsum

/-- Equation (1) with pointwise errors, second moments and term-level sensitivity.
The cut is chosen in the proof. No scalar gap, covariance or degree bound is supplied. -/
theorem formula_one_finite {h : ℕ} {ε d : ℝ} (h0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (blocks : ∀ k, IsCut (1 - 2 * ε) k → k ≤ h → BlockWitness (h - k) k ε d)
    (sensitive : ∀ k, IsCut (1 - 2 * ε) k → h < k → SensitivityWitness h ε d) :
    1 / 16 * (1 - 2 * ε) ^ gamma * r ^ h ≤ d := by
  apply formula_one h0 hε
  · exact fun k hk hkh => (blocks k hk hkh).estimate h0
  · exact fun k hk hhk => (sensitive k hk hhk).bound (by linarith only [hε])

#print axioms formula_one
#print axioms formula_one_finite
#print axioms truncation_counterexample

end SmoothLimit
end
