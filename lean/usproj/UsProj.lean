import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Uniform projection in equation (4) of the bounded-score profile

All subsets are subsets of *indices*. The population is a fixed finset, with no
probability law on its values. First count extensions of a fixed subset. Then
exchange two finite sums, keeping the kernel on the inner subset arbitrary.
-/

open Finset
noncomputable section
namespace UsProj

variable {ι : Type*} {s D : Finset ι} {d m M : ℕ}

section Counting

/-- Delete the prescribed indices. The inverse adds them back by union. -/
theorem card_extensions [DecidableEq ι] (hD : D ⊆ s) (hd : D.card ≤ m) :
    ((s.powersetCard m).filter fun t => D ⊆ t).card =
      (s.card - D.card).choose (m - D.card) := by
  rw [← card_sdiff hD, ← card_powersetCard]
  refine card_bij (fun t _ => t \ D) ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, hDt⟩ := mem_filter.mp ht
    obtain ⟨hts, htm⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr
      ⟨sdiff_subset_sdiff hts (Subset.refl D), by rw [card_sdiff hDt, htm]⟩
  · intro t ht u hu he
    change t \ D = u \ D at he
    rw [← sdiff_union_of_subset (mem_filter.mp ht).2, he,
      sdiff_union_of_subset (mem_filter.mp hu).2]
  · intro r hr
    obtain ⟨hrs, hrc⟩ := mem_powersetCard.mp hr
    have hdis : Disjoint D r := disjoint_of_subset_right hrs disjoint_sdiff
    refine ⟨D ∪ r, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, subset_union_left⟩,
      union_sdiff_cancel_left hdis⟩
    · exact union_subset hD (Subset.trans hrs sdiff_subset)
    · rw [card_union_of_disjoint hdis, hrc, Nat.add_sub_of_le hd]

/-- A kernel on each d-subset occurs once for every m-subset extending it. -/
theorem sum_nested {A : Type*} [AddCommMonoid A] (s : Finset ι) (hd : d ≤ m)
    (f : Finset ι → A) :
    (∑ t ∈ s.powersetCard m, ∑ D ∈ t.powersetCard d, f D) =
      (s.card - d).choose (m - d) • ∑ D ∈ s.powersetCard d, f D := by
  classical
  calc
    _ = ∑ t ∈ s.powersetCard m, ∑ D ∈ s.powersetCard d,
          if D ⊆ t then f D else 0 := by
      refine sum_congr rfl fun t ht => ?_
      have hts := (mem_powersetCard.mp ht).1
      have eq : t.powersetCard d = (s.powersetCard d).filter fun D => D ⊆ t := by
        ext D
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨⟨Subset.trans h.1 hts, h.2⟩, h.1⟩,
          fun h => ⟨h.2, h.1.2⟩⟩
      rw [eq, sum_filter]
    _ = _ := by
      rw [sum_comm, ← sum_nsmul]
      refine sum_congr rfl fun D hD => ?_
      obtain ⟨hDs, hDd⟩ := mem_powersetCard.mp hD
      have hDm : D.card ≤ m := hDd.symm ▸ hd
      rw [← sum_filter, sum_const, card_extensions hDs hDm, hDd]

end Counting

section Averaging

variable {K : Type*} [Field K]

/-- Uniform mean over all m-subsets of s. Use it with m ≤ s.card. -/
def uniform (m : ℕ) (s : Finset ι) (f : Finset ι → K) : K :=
  (∑ t ∈ s.powersetCard m, f t) / (s.card.choose m : K)

theorem uniform_eq_mean (m : ℕ) (s : Finset ι) (f : Finset ι → K) :
    uniform m s f = (∑ t ∈ s.powersetCard m, f t) / ((s.powersetCard m).card : K) := by
  rw [card_powersetCard, uniform]

theorem uniform_div (m : ℕ) (s : Finset ι) (f : Finset ι → K) (b : K) :
    uniform m s (fun t => f t / b) = uniform m s f / b := by
  unfold uniform
  rw [← sum_div, div_right_comm]

theorem uniform_mul (m : ℕ) (s : Finset ι) (f : Finset ι → K) (b : K) :
    uniform m s (fun t => b * f t) = b * uniform m s f := by
  unfold uniform
  rw [← mul_sum, mul_div_assoc]

private theorem uniform_div_card (m : ℕ) (s : Finset ι) (f : Finset ι → K) (b : ℕ → K) :
    uniform m s (fun t => f t / b t.card) = uniform m s f / b m := by
  rw [← uniform_div]
  unfold uniform
  congr 1
  refine sum_congr rfl fun t ht => ?_
  simp only [(mem_powersetCard.mp ht).2]

theorem uniform_sum {β : Type*} (m : ℕ) (s : Finset ι) (b : Finset β)
    (f : β → Finset ι → K) :
    uniform m s (fun t => ∑ i ∈ b, f i t) = ∑ i ∈ b, uniform m s (f i) := by
  unfold uniform
  rw [sum_comm, sum_div]

variable [CharZero K]

private theorem choose_ne (h : d ≤ m) : (m.choose d : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne'

private theorem falling_ne (h : d ≤ m) : (m.descFactorial d : K) ≠ 0 := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne') (choose_ne h)

private theorem extension_ratio (hd : d ≤ m) (hm : m ≤ M) :
    ((M - d).choose (m - d) : K) / M.choose m = (m.choose d : K) / M.choose d := by
  apply (div_eq_div_iff (choose_ne hm) (choose_ne (hd.trans hm))).mpr
  rw [mul_comm, ← Nat.cast_mul, ← Nat.choose_mul hm hd, Nat.cast_mul, mul_comm]

private theorem falling_ratio (d m M : ℕ) :
    (m.choose d : K) / M.choose d = (m.descFactorial d : K) / M.descFactorial d := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  exact (mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne')).symm

/-- The inclusion probability for a prescribed subset, as an actual indicator mean. -/
theorem survival [DecidableEq ι] (hD : D ⊆ s) (hd : D.card ≤ m) (hm : m ≤ s.card) :
    uniform m s (fun t => if D ⊆ t then (1 : K) else 0) =
      (m.descFactorial D.card : K) / s.card.descFactorial D.card := by
  unfold uniform
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_extensions hD hd,
    extension_ratio hd hm, falling_ratio]

/-- Project the raw sum before choosing its normalization. -/
theorem uniform_raw (hd : d ≤ m) (hm : m ≤ s.card) (f : Finset ι → K) :
    uniform m s (fun t => ∑ D ∈ t.powersetCard d, f D) =
      (m.choose d : K) / s.card.choose d * ∑ D ∈ s.powersetCard d, f D := by
  rw [uniform, sum_nested s hd, nsmul_eq_mul, ← div_mul_eq_mul_div, extension_ratio hd hm]

/-- Uniform subsampling in two stages gives the same mean as a single draw. -/
theorem tower (hd : d ≤ m) (hm : m ≤ s.card) (f : Finset ι → K) :
    uniform m s (fun t => uniform d t f) = uniform d s f := by
  change uniform m s (fun t => (∑ D ∈ t.powersetCard d, f D) / (t.card.choose d : K)) = _
  rw [uniform_div_card m s _ (fun k => (k.choose d : K)),
    uniform_raw hd hm, div_mul_eq_mul_div, div_right_comm,
    mul_div_cancel_left₀ _ (choose_ne hd)]
  rfl

/-- The falling factorial cancels the inclusion factor for every d-subset kernel. -/
theorem uniform_normalized (hd : d ≤ m) (hm : m ≤ s.card) (f : Finset ι → K) :
    uniform m s (fun t => (∑ D ∈ t.powersetCard d, f D) / (t.card.descFactorial d : K)) =
      (∑ D ∈ s.powersetCard d, f D) / (s.card.descFactorial d : K) := by
  rw [uniform_div_card m s _ (fun k => (k.descFactorial d : K)), uniform_raw hd hm,
    falling_ratio, div_mul_eq_mul_div,
    div_right_comm, mul_div_cancel_left₀ _ (falling_ne hd)]

end Averaging

section Symmetric

/-- Elementary symmetric polynomial, evaluated on the indexed observations in s. -/
def elementary (x : ι → ℝ) (d : ℕ) (s : Finset ι) : ℝ :=
  ∑ D ∈ s.powersetCard d, ∏ i ∈ D, x i

/-- Transport along an injection, in particular a permutation, preserves the value. -/
theorem elementary_map {κ : Type*} (e : ι ↪ κ) (x : κ → ℝ) (d : ℕ) (s : Finset ι) :
    elementary x d (s.map e) = elementary (x ∘ e) d s := by
  unfold elementary
  rw [powersetCard_map, sum_map]
  refine sum_congr rfl fun D _ => ?_
  exact prod_map D e x

/-- This is the falling-factorial normalization, with no hidden factor of d!. -/
theorem uniform_elementary (x : ι → ℝ) (hd : d ≤ m) (hm : m ≤ s.card) :
    uniform m s (fun t => elementary x d t / (t.card.descFactorial d : ℝ)) =
      elementary x d s / (s.card.descFactorial d : ℝ) :=
  uniform_normalized hd hm (fun D => ∏ i ∈ D, x i)

/-- The same coefficient sequence is used on every sample size. -/
def series (x : ι → ℝ) (h : ℕ) (w : ℕ → ℝ) (s : Finset ι) : ℝ :=
  ∑ d ∈ range (h + 1), w d * (elementary x d s / (s.card.descFactorial d : ℝ))

variable {h : ℕ}

theorem uniform_series (x : ι → ℝ) (w : ℕ → ℝ) (hh : h ≤ m) (hm : m ≤ s.card) :
    uniform m s (series x h w) = series x h w s := by
  unfold series
  rw [uniform_sum]
  refine sum_congr rfl fun d hd => ?_
  have hdm := (Nat.le_of_lt_succ (mem_range.mp hd)).trans hh
  rw [uniform_mul, uniform_elementary x hdm hm]

/-- U in (4), with the imaginary part outside the entire complex sum. -/
def U (x : ι → ℝ) (h : ℕ) (a : ℝ) (s : Finset ι) : ℝ :=
  (∑ d ∈ range (h + 1),
    (Complex.I * (a : ℂ)) ^ d * (elementary x d s : ℂ) / (s.card.descFactorial d : ℂ)).im

def gamma (h : ℕ) (a v : ℝ) : ℝ :=
  (∑ d ∈ range (h + 1),
    (Complex.I * (a : ℂ) * (v : ℂ)) ^ d / (d.factorial : ℂ)).im

def Z (x : ι → ℝ) (h : ℕ) (a v δ : ℝ) (s : Finset ι) : ℝ :=
  δ * U x h a s / gamma h a v

/-- Derive the real coefficients from the literal complex expression. -/
theorem U_eq_series (x : ι → ℝ) (h : ℕ) (a : ℝ) :
    U x h a = series x h (fun d => ((Complex.I * (a : ℂ)) ^ d).im) := by
  funext s
  unfold U series
  rw [Complex.im_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [Complex.div_natCast_im, Complex.im_mul_ofReal]
  rw [mul_div_assoc]

theorem uniform_U (x : ι → ℝ) (a : ℝ) (hh : h ≤ m) (hm : m ≤ s.card) :
    uniform m s (U x h a) = U x h a s := by
  rw [U_eq_series, uniform_series x _ hh hm]

/-- Equation (4), projected over all m-subsets of a *fixed* longer sample. -/
theorem uniform_Z (x : ι → ℝ) (a v δ : ℝ) (hh : h ≤ m) (hm : m ≤ s.card) :
    uniform m s (Z x h a v δ) = Z x h a v δ s := by
  unfold Z
  rw [uniform_div, uniform_mul, uniform_U x a hh hm]

end Symmetric

section Scale

/-- Powers of i only rotate or reflect the coordinates. -/
private theorem im_I_pow_le (d : ℕ) : |(Complex.I ^ d).im| ≤ 1 := by
  suffices |(Complex.I ^ d).re| ≤ 1 ∧ |(Complex.I ^ d).im| ≤ 1 from this.2
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', Complex.I_mul_re, Complex.I_mul_im, abs_neg]
    exact ih.symm

private theorem term_bound (a v : ℝ) (ht : 0 ≤ a * v) (d : ℕ) :
    |((Complex.I * (a : ℂ) * (v : ℂ)) ^ d / (d.factorial : ℂ)).im| ≤ (a * v) ^ d := by
  have hf : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hp := pow_nonneg ht d
  rw [mul_assoc, ← Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow,
    Complex.div_natCast_im, Complex.im_mul_ofReal, abs_div, abs_mul,
    abs_of_nonneg hp, abs_of_nonneg (show 0 ≤ (d.factorial : ℝ) from Nat.cast_nonneg _)]
  exact (div_le_self (mul_nonneg (abs_nonneg _) hp) hf).trans
    (mul_le_of_le_one_left hp (im_I_pow_le d))

/-- A finite geometric bound after the linear term. No limiting series is needed. -/
theorem gamma_remainder (a v : ℝ) (ht : 0 ≤ a * v) (ht' : a * v ≤ 1) (k : ℕ) :
    (1 - a * v) * |gamma (k + 1) a v - a * v| + (a * v) ^ (k + 2) ≤ (a * v) ^ 2 := by
  induction k with
  | zero =>
    have he : gamma 1 a v = a * v := by
      simp [gamma, sum_range_succ]
    rw [he, sub_self, abs_zero, mul_zero, zero_add]
  | succ k ih =>
    let z := (Complex.I * (a : ℂ) * (v : ℂ)) ^ (k + 2) / ((k + 2).factorial : ℂ)
    have he : gamma (k + 2) a v = gamma (k + 1) a v + z.im := by
      unfold gamma
      rw [sum_range_succ, Complex.add_im]
    have hu : |gamma (k + 2) a v - a * v| ≤
        |gamma (k + 1) a v - a * v| + (a * v) ^ (k + 2) := by
      rw [he, add_sub_right_comm]
      exact (abs_add _ _).trans (add_le_add_left (term_bound a v ht _) _)
    calc
      _ ≤ (1 - a * v) * (|gamma (k + 1) a v - a * v| + (a * v) ^ (k + 2)) +
          (a * v) ^ (k + 2 + 1) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht')) _
      _ = (1 - a * v) * |gamma (k + 1) a v - a * v| + (a * v) ^ (k + 2) := by
        rw [pow_succ (a * v) (k + 2)]
        ring
      _ ≤ _ := ih

/-- The scale in (4) lies strictly between 0.0077 and 0.008 for every positive cutoff. -/
theorem gamma_bounds {h : ℕ} {a v : ℝ} (hh : 1 ≤ h) (hav : a * v = 1 / 128) :
    77 / 10000 < gamma h a v ∧ gamma h a v < 1 / 125 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  have ht : 0 ≤ a * v := by rw [hav]; norm_num
  have ht' : a * v ≤ 1 := by rw [hav]; norm_num
  have hb := (le_add_of_nonneg_right (pow_nonneg ht (k + 2))).trans
    (gamma_remainder a v ht ht' k)
  rw [hav] at hb
  constructor
  · linarith only [hb, neg_le_abs (gamma (k + 1) a v - 1 / 128)]
  · linarith only [hb, le_abs_self (gamma (k + 1) a v - 1 / 128)]

/-- Specialize the projection and its scale to the paper's actual stage parameters.
The upper sample may be any length at least 128 n j. -/
theorem stage_projection (x : ι → ℝ) {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j)
    (hm : 128 * n * j ≤ s.card) :
    let h := 24 * n
    let a := (n : ℝ) / 4
    let v := 1 / (32 * (n : ℝ))
    let score := Z x h a v (1 / 4096)
    (77 / 10000 < gamma h a v ∧ gamma h a v < 1 / 125) ∧
      uniform (128 * n * j) s score = score s := by
  have hn' : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  have hsize : 24 * n ≤ 128 * n * j :=
    (Nat.mul_le_mul_right n (by decide : 24 ≤ 128)).trans (Nat.le_mul_of_pos_right _ hj)
  have hav : (n : ℝ) / 4 * (1 / (32 * n)) = 1 / 128 := by
    rw [div_mul_div_comm, mul_one, ← mul_assoc, mul_comm ((4 : ℝ) * 32),
      ← div_div, div_self (Nat.cast_ne_zero.mpr hn'.ne')]
    norm_num
  exact ⟨gamma_bounds (Nat.mul_pos (by decide) hn') hav, uniform_Z x _ _ _ hsize hm⟩

end Scale

section Application

/-- The pointwise error estimate used just before the reserve comparison.
No relation between C and R beyond the displayed local bound is needed. -/
theorem project_error (x : ι → ℝ) (a v δ η : ℝ) (C R : Finset ι → ℝ)
    {h : ℕ} (hh : h ≤ m) (hm : m ≤ s.card)
    (hb : ∀ t ∈ s.powersetCard m, |Z x h a v δ t / (1 - η) - C t| ≤ R t / 4) :
    |Z x h a v δ s / (1 - η) - uniform m s C| ≤ uniform m s R / 4 := by
  rw [← uniform_Z x a v δ hh hm, ← uniform_div, ← uniform_div m s R]
  unfold uniform
  have hc : (0 : ℝ) ≤ s.card.choose m := Nat.cast_nonneg _
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg hc]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hb)) hc

end Application

section Cutoff

/-- Increasing the cutoff by one when the population grows by one leaves
exactly the top monomial unaccounted for by the smaller projections. -/
theorem cutoff_gap (x : ι → ℝ) (w : ℕ → ℝ) (hs : s.card = m + 1) :
    series x (m + 1) w s - uniform m s (series x m w) =
      w (m + 1) * ((∏ i ∈ s, x i) / ((m + 1).factorial : ℝ)) := by
  have hm : m ≤ s.card := hs.symm ▸ Nat.le_succ m
  rw [uniform_series x w le_rfl hm]
  unfold series
  rw [sum_range_succ, add_sub_cancel_left]
  have he : elementary x (m + 1) s = ∏ i ∈ s, x i := by
    unfold elementary
    rw [← hs, powersetCard_self, sum_singleton]
  rw [he, hs, Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_self, mul_one]

/-- Even when all three scores are identical, raising the cutoff from 2 to 3
changes Z. Both sides use valid factorials and the corresponding gamma. -/
theorem varying_cutoff_counterexample :
    uniform 2 (range 3) (Z (fun _ => 1) 2 1 (1 / 128) (1 / 4096)) ≠
      Z (fun _ => 1) 3 1 (1 / 128) (1 / 4096) (range 3) := by
  rw [uniform_Z _ _ _ _ le_rfl (by simp)]
  have he (d : ℕ) : elementary (fun _ => 1) d (range 3) = (Nat.choose 3 d : ℝ) := by
    simp [elementary]
  simp only [Z, U_eq_series, series, gamma, sum_range_succ, sum_range_zero, he, card_range,
    Complex.add_im, Complex.div_natCast_im, pow_succ, pow_zero, Complex.mul_im, Complex.mul_re]
  norm_num [Nat.choose, Nat.descFactorial, Nat.factorial]

end Cutoff

section FiniteLaw

/- The rest of the file concerns the adjacent expectation claim only.
None of the fixed-population results require a law or independence. -/

theorem elementary_const (r : ℝ) (d : ℕ) (s : Finset ι) :
    elementary (fun _ => r) d s = (s.card.choose d : ℝ) * r ^ d := by
  calc
    _ = ∑ _ ∈ s.powersetCard d, r ^ d := by
      refine sum_congr rfl fun D hD => ?_
      simp only [prod_const, (mem_powersetCard.mp hD).2]
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]

theorem U_const (r a : ℝ) {h : ℕ} (hh : h ≤ s.card) :
    U (fun _ => r) h a s = gamma h a r := by
  rw [U_eq_series, series, gamma, Complex.im_sum]
  refine sum_congr rfl fun d hd => ?_
  have hds := (Nat.le_of_lt_succ (mem_range.mp hd)).trans hh
  simp only [elementary_const, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    Complex.div_natCast_im]
  rw [mul_comm (d.factorial : ℝ), mul_div_mul_left _ _ (choose_ne hds),
    mul_pow (Complex.I * (a : ℂ)), ← Complex.ofReal_pow, Complex.im_mul_ofReal, mul_div_assoc]

theorem gamma_neg (h : ℕ) (a v : ℝ) : gamma h a (-v) = -gamma h a v := by
  unfold gamma
  rw [← Complex.conj_im]
  simp only [map_sum, map_div₀, map_natCast, map_pow, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, mul_neg, neg_mul]

variable {Ω : Type*} [Fintype ι] [Fintype Ω]

/-- Weight of an entire assignment, including the coordinates outside the monomial. -/
def mass (p : Ω → ℝ) (y : ι → Ω) : ℝ := ∏ i, p (y i)

variable [DecidableEq ι]

/-- Factor the actual sum over assignments. Unused coordinates contribute total mass one. -/
theorem product_monomial (p x : Ω → ℝ) (hp : ∑ y, p y = 1) (D : Finset ι) :
    (∑ y : ι → Ω, mass p y * ∏ i ∈ D, x (y i)) = ∏ _ ∈ D, ∑ z, p z * x z := by
  let g : ι → Ω → ℝ := fun i z => p z * (if i ∈ D then x z else 1)
  calc
    _ = ∑ y : ι → Ω, ∏ i, g i (y i) := by
      refine sum_congr rfl fun y _ => ?_
      simp only [g, prod_mul_distrib, prod_ite_mem, inter_eq_right.mpr (subset_univ D), mass]
    _ = ∏ i, ∑ z, g i z := (Fintype.prod_sum (κ := fun _ : ι => Ω) g).symm
    _ = _ := by
      have hg (i : ι) : (∑ z, g i z) = if i ∈ D then ∑ z, p z * x z else 1 := by
        by_cases hi : i ∈ D <;> simp [hi, g, hp]
      simp_rw [hg]
      rw [prod_ite_mem, inter_eq_right.mpr (subset_univ D)]

theorem product_elementary (p x : Ω → ℝ) (hp : ∑ y, p y = 1) (d : ℕ) (s : Finset ι) :
    (∑ y : ι → Ω, mass p y * elementary (x ∘ y) d s) =
      elementary (fun _ => ∑ z, p z * x z) d s := by
  simp only [elementary, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun D _ => product_monomial p x hp D

theorem product_U (p x : Ω → ℝ) (hp : ∑ y, p y = 1) (a : ℝ) {h : ℕ} (hh : h ≤ s.card) :
    (∑ y : ι → Ω, mass p y * U (x ∘ y) h a s) = gamma h a (∑ z, p z * x z) := by
  rw [← U_const _ _ hh]
  simp only [U_eq_series, series, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp_rw [mul_left_comm (mass p _) (((Complex.I * (a : ℂ)) ^ d).im),
    ← mul_div_assoc (mass p _)]
  rw [← mul_sum, ← sum_div, product_elementary p x hp]

/-- The finite-support iid expectation in (4). Normalized signed weights also work. -/
theorem product_Z (p x : Ω → ℝ) (hp : ∑ y, p y = 1) {a v δ σ : ℝ} {h : ℕ}
    (hh : h ≤ s.card) (hγ : gamma h a v ≠ 0) (hσ : σ = -1 ∨ σ = 0 ∨ σ = 1)
    (hμ : ∑ y, p y * x y = σ * v) :
    (∑ y : ι → Ω, mass p y * Z (x ∘ y) h a v δ s) = δ * σ := by
  have he : gamma h a (σ * v) = σ * gamma h a v := by
    rcases hσ with rfl | rfl | rfl
    · rw [neg_one_mul, gamma_neg, neg_one_mul]
    · rw [zero_mul, zero_mul]
      exact eq_neg_self_iff.mp (by simpa only [neg_zero] using gamma_neg h a 0)
    · rw [one_mul, one_mul]
  simp only [Z, ← mul_div_assoc, mul_left_comm (mass p _) δ]
  rw [← sum_div, ← mul_sum, product_U p x hp a hh, hμ, he, ← mul_assoc,
    mul_div_cancel_right₀ _ hγ]

end FiniteLaw

end UsProj
end

#print axioms UsProj.card_extensions
#print axioms UsProj.sum_nested
#print axioms UsProj.survival
#print axioms UsProj.tower
#print axioms UsProj.uniform_normalized
#print axioms UsProj.elementary_map
#print axioms UsProj.uniform_series
#print axioms UsProj.uniform_U
#print axioms UsProj.uniform_Z
#print axioms UsProj.gamma_bounds
#print axioms UsProj.stage_projection
#print axioms UsProj.project_error
#print axioms UsProj.cutoff_gap
#print axioms UsProj.varying_cutoff_counterexample
#print axioms UsProj.product_Z
