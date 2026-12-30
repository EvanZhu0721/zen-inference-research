import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hidden labels and the survival of an alternating coefficient

Equation (3) in `monograph/derivations/query-prices.md`. A subset of `s` records
the hidden labels. A separate subset records the ones in a Boolean input.
All sums are finite. In particular the hiding law is the same for every input.
-/

noncomputable section

open Finset
open scoped Classical

namespace HiddenCoefficient

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {p w : ι → ℝ}

/-! ## The product law and its generating function -/

/-- Each label is hidden with probability `p i`, independently of the rest.
Only subsets of `s` occur in the sample space. -/
def mass (s : Finset ι) (p : ι → ℝ) (I : Finset ι) : ℝ :=
  (∏ i ∈ I, p i) * ∏ i ∈ s \ I, (1 - p i)

def mean (s : Finset ι) (p : ι → ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ I ∈ s.powerset, mass s p I * f I

def prob (s : Finset ι) (p : ι → ℝ) (E : Finset ι → Prop) : ℝ :=
  mean s p (fun I => if E I then 1 else 0)

def Rates (s : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1

theorem mass_nonneg (hp : Rates s p) {I : Finset ι} (hI : I ⊆ s) :
    0 ≤ mass s p I :=
  mul_nonneg (prod_nonneg fun i hi => (hp i (hI hi)).1)
    (prod_nonneg fun i hi => sub_nonneg.mpr (hp i (mem_sdiff.mp hi).1).2)

/-- Expansion over the hidden set, allowing a distinct factor for each label. -/
theorem mean_prod (s : Finset ι) (p t : ι → ℝ) :
    mean s p (fun I => ∏ i ∈ I, t i) =
      ∏ i ∈ s, (p i * t i + (1 - p i)) := by
  rw [prod_add (fun i => p i * t i) (fun i => 1 - p i)]
  refine sum_congr rfl fun I _ => ?_
  rw [mass, prod_mul_distrib, mul_right_comm]

theorem total_mass (s : Finset ι) (p : ι → ℝ) :
    ∑ I ∈ s.powerset, mass s p I = 1 := by
  simpa [mean, add_sub_cancel, add_sub_right_comm] using mean_prod s p (fun _ => 1)

/-- The probability generating function of the number of hidden labels. -/
theorem mean_pow_card (s : Finset ι) (a z : ℝ) :
    mean s (fun _ => a) (fun I => z ^ I.card) =
      (a * z + (1 - a)) ^ s.card := by
  simpa only [prod_const] using mean_prod s (fun _ => a) (fun _ => z)

/-! ## Lower tails from a pointwise inequality -/

theorem prob_mono (hp : Rates s p) {E F : Finset ι → Prop}
    (h : ∀ I ⊆ s, E I → F I) : prob s p E ≤ prob s p F := by
  refine sum_le_sum fun I hi => ?_
  have hI := mem_powerset.mp hi
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp hI)
  by_cases he : E I
  · simp [he, h I hI he]
  · simp [he]
    split <;> norm_num

/-- On `X ≤ d` the majorant `a^(d-X)` is at least one. Elsewhere it is positive. -/
theorem lower_tail (hp : Rates s p) (X : Finset ι → ℝ) (d : ℝ)
    {a : ℝ} (ha : 1 ≤ a) :
    prob s p (fun I => X I ≤ d) ≤
      a ^ d * mean s p (fun I => a ^ (-X I)) := by
  have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha
  unfold prob mean
  rw [mul_sum]
  refine sum_le_sum fun I hi => ?_
  rw [mul_left_comm, ← Real.rpow_add ha₀]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp (mem_powerset.mp hi))
  dsimp only
  split
  · rw [← Real.rpow_zero a]
    exact Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  · exact Real.rpow_nonneg ha₀.le _

/-- Direct transform for the total hidden price. Zero prices are allowed. -/
theorem mean_weight (s : Finset ι) (p w : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    mean s p (fun I => a ^ (-(∑ i ∈ I, w i))) =
      ∏ i ∈ s, (p i * a ^ (-w i) + (1 - p i)) := by
  simp_rw [← sum_neg_distrib, Real.rpow_sum_of_pos ha]
  exact mean_prod s p (fun i => a ^ (-w i))

theorem weighted_tail (hp : Rates s p) (w : ι → ℝ) (d : ℝ)
    {a : ℝ} (ha : 1 ≤ a) :
    prob s p (fun I => ∑ i ∈ I, w i ≤ d) ≤
      a ^ d * ∏ i ∈ s, (p i * a ^ (-w i) + (1 - p i)) := by
  rw [← mean_weight s p w (lt_of_lt_of_le zero_lt_one ha)]
  exact lower_tail hp (fun I => ∑ i ∈ I, w i) d ha

/-- With a positive common floor `b`, every surviving set has size at most `d/b`. -/
theorem weight_to_count (hp : Rates s p) (d : ℝ) {b : ℝ} (hb : 0 < b)
    (hw : ∀ i ∈ s, b ≤ w i) :
    prob s p (fun I => ∑ i ∈ I, w i ≤ d) ≤
      prob s p (fun I => (I.card : ℝ) ≤ d / b) := by
  refine prob_mono hp fun I hI h => (le_div_iff hb).mpr ?_
  calc
    (I.card : ℝ) * b = ∑ _i ∈ I, b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ I, w i := sum_le_sum fun i hi => hw i (hI hi)
    _ ≤ d := h

/-! ## Constants for independent hiding at rate four fifths -/

def hide (_ : ι) : ℝ := 4 / 5

theorem hide_rates (s : Finset ι) : Rates s hide := by
  intro i _
  norm_num [hide]

theorem mean_sixteen (s : Finset ι) :
    mean s hide (fun I => (16 : ℝ) ^ (-(I.card : ℝ))) =
      ((4 : ℝ)⁻¹) ^ s.card := by
  simp_rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), Real.rpow_natCast, ← inv_pow]
  unfold hide
  rw [mean_pow_card]
  norm_num

theorem count_tail (s : Finset ι) (t : ℝ) :
    prob s hide (fun I => (I.card : ℝ) ≤ t) ≤
      (16 : ℝ) ^ t * ((4 : ℝ)⁻¹) ^ s.card := by
  rw [← mean_sixteen]
  exact lower_tail (hide_rates s) (fun I => (I.card : ℝ)) t (by norm_num)

/-! ## From fixed-set coefficients to the three inequalities -/

variable {d b : ℝ} {A : Finset ι → ℝ}

/-- A coefficient supported on affordable sets. No sign agreement is needed. -/
theorem coefficient_bound (hp : Rates s p) {M : ℝ}
    (hz : ∀ I ⊆ s, d < ∑ i ∈ I, w i → A I = 0)
    (hM : ∀ I ⊆ s, ∑ i ∈ I, w i ≤ d → |A I| ≤ M) :
    |mean s p A| ≤ M * prob s p (fun I => ∑ i ∈ I, w i ≤ d) := by
  unfold prob mean
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I hi => ?_)
  have hI := mem_powerset.mp hi
  rw [abs_mul, abs_of_nonneg (mass_nonneg hp hI), mul_left_comm M]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp hI)
  by_cases h : ∑ i ∈ I, w i ≤ d
  · simpa [h] using hM I hI h
  · simp [h, hz I hI (lt_of_not_ge h)]

theorem scaled_count_tail (s : Finset ι) (hs : s.Nonempty) (t : ℝ) :
    (2 : ℝ) ^ (s.card - 1) * prob s hide (fun I => (I.card : ℝ) ≤ t) ≤
      1 / 2 * (16 : ℝ) ^ t * ((2 : ℝ)⁻¹) ^ s.card := by
  have htwo : (2 : ℝ) ^ (s.card - 1) * 2 = 2 ^ s.card := by
    rw [← pow_succ, Nat.sub_add_cancel (card_pos.mpr hs)]
  refine (mul_le_mul_of_nonneg_left (count_tail s t)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (s.card - 1))).trans_eq ?_
  calc
    _ = 1 / 2 * (16 : ℝ) ^ t * ((2 : ℝ) ^ (s.card - 1) * 2 * ((4 : ℝ)⁻¹) ^ s.card) := by
          ring
    _ = _ := by
      rw [htwo, ← mul_pow]
      norm_num

/-- The three links are kept separate, including the count event with a real threshold. -/
theorem fixed_set_chain (hs : s.Nonempty) (hb : 0 < b) (hw : ∀ i ∈ s, b ≤ w i)
    (hz : ∀ I ⊆ s, d < ∑ i ∈ I, w i → A I = 0)
    (hM : ∀ I ⊆ s, ∑ i ∈ I, w i ≤ d → |A I| ≤ (2 : ℝ) ^ (s.card - 1)) :
    |mean s hide A| ≤ (2 : ℝ) ^ (s.card - 1) *
      prob s hide (fun I => ∑ i ∈ I, w i ≤ d) ∧
    (2 : ℝ) ^ (s.card - 1) * prob s hide (fun I => ∑ i ∈ I, w i ≤ d) ≤
      (2 : ℝ) ^ (s.card - 1) * prob s hide (fun I => (I.card : ℝ) ≤ d / b) ∧
    (2 : ℝ) ^ (s.card - 1) * prob s hide (fun I => (I.card : ℝ) ≤ d / b) ≤
      1 / 2 * (16 : ℝ) ^ (d / b) * ((2 : ℝ)⁻¹) ^ s.card :=
  ⟨coefficient_bound (hide_rates s) hz hM,
   mul_le_mul_of_nonneg_left (weight_to_count (hide_rates s) d hb hw)
     (pow_nonneg (by norm_num) _),
   scaled_count_tail s hs _⟩

/-- The right endpoint of (3) is at most one half even at equality in the cap. -/
theorem endpoint_le_half (j : ℕ) (hb : 0 < b) (hd : d ≤ j * b / 4) :
    1 / 2 * (16 : ℝ) ^ (d / b) * ((2 : ℝ)⁻¹) ^ j ≤ 1 / 2 := by
  have ht : d / b ≤ (j : ℝ) / 4 := (div_le_iff hb).mpr (by linarith)
  have hpow : (16 : ℝ) ^ ((j : ℝ) / 4) = (2 : ℝ) ^ j := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num,
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show ((4 : ℕ) : ℝ) * (j / (4 : ℝ)) = j by push_cast; ring, Real.rpow_natCast]
  have h := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) ht).trans_eq hpow
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) j)).trans_eq ?_
  rw [mul_assoc, ← mul_pow]
  norm_num

/-- An intermediate implication. `strict_cap` proves its signal premise from the gate. -/
theorem strict_cap_of_mean (hs : s.Nonempty) (hb : 0 < b) (hw : ∀ i ∈ s, b ≤ w i)
    (hz : ∀ I ⊆ s, d < ∑ i ∈ I, w i → A I = 0)
    (hM : ∀ I ⊆ s, ∑ i ∈ I, w i ≤ d → |A I| ≤ (2 : ℝ) ^ (s.card - 1))
    (h : 1 / 2 < |mean s hide A|) :
    (s.card : ℝ) * b / 4 < d := by
  obtain ⟨h₁, h₂, h₃⟩ := fixed_set_chain hs hb hw hz hM
  exact lt_of_not_ge fun hd =>
    h.not_le (h₁.trans (h₂.trans (h₃.trans (endpoint_le_half s.card hb hd))))

/-! ## The actual alternating coefficient

A word `T ⊆ s` sets exactly the coordinates of `T` to one. The sign convention
agrees with the coefficient of the full monomial in the multilinear extension.
-/

def top (s : Finset ι) (f : Finset ι → ℝ) : ℝ :=
  ∑ T ∈ s.powerset, (-1 : ℝ) ^ (s.card - T.card) * f T

/-- The signed sum of a constant vanishes if at least one variable remains. -/
theorem sign_sum (hs : s.Nonempty) :
    ∑ T ∈ s.powerset, (-1 : ℝ) ^ (s.card - T.card) = 0 := by
  calc
    _ = ∏ _i ∈ s, ((1 : ℝ) + -1) := by
      rw [prod_add (fun _ => (1 : ℝ)) (fun _ => -1)]
      refine sum_congr rfl fun T hT => ?_
      rw [prod_const, prod_const, one_pow, one_mul, card_sdiff (mem_powerset.mp hT)]
    _ = 0 := by rw [prod_const, show (1 : ℝ) + -1 = 0 by norm_num, zero_pow (card_pos.mpr hs).ne']

theorem top_affine (hs : s.Nonempty) (f : Finset ι → ℝ) (q r : ℝ) :
    top s (fun T => q + r * f T) = r * top s f := by
  unfold top
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, sign_sum hs, zero_mul, zero_add, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Center each event probability at one half before applying the triangle inequality. -/
theorem top_bound (hs : s.Nonempty) {f : Finset ι → ℝ}
    (hf : ∀ T ⊆ s, 0 ≤ f T ∧ f T ≤ 1) :
    |top s f| ≤ (2 : ℝ) ^ (s.card - 1) := by
  have center : top s f = top s (fun T => -(1 / 2) + 1 * f T) := by
    rw [top_affine hs, one_mul]
  rw [center, top]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _T ∈ s.powerset, (1 / 2 : ℝ) := by
      refine sum_le_sum fun T hT => ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul]
      obtain ⟨hl, hu⟩ := hf T (mem_powerset.mp hT)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = _ := by
      rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have he : (2 : ℝ) ^ s.card = 2 ^ (s.card - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (card_pos.mpr hs)]
      rw [he]
      ring

/-- Integrality supplies the unit gap for a nonzero Boolean coefficient. -/
theorem unit_gap {G : Finset ι → ℝ} (hG : ∀ T ⊆ s, G T = 0 ∨ G T = 1)
    (hc : top s G ≠ 0) : 1 ≤ |top s G| := by
  let z : ℤ := ∑ T ∈ s.powerset,
    (-1 : ℤ) ^ (s.card - T.card) * (if G T = 1 then 1 else 0)
  have hz : (z : ℝ) = top s G := by
    dsimp only [z, top]
    rw [Int.cast_sum]
    refine sum_congr rfl fun T hT => ?_
    rcases hG T (mem_powerset.mp hT) with h | h <;> simp [h]
  have hn : z ≠ 0 := fun h => hc (by rw [← hz, h, Int.cast_zero])
  rw [← hz, ← Int.cast_abs, ← Int.cast_one (R := ℝ)]
  exact Int.cast_le.mpr (Int.one_le_abs hn)

/-- Exchange the two finite sums. The mass of `I` cannot depend on the word `T`. -/
theorem top_mean (s : Finset ι) (p : ι → ℝ) (F : Finset ι → Finset ι → ℝ) :
    top s (fun T => mean s p (fun I => F I T)) =
      mean s p (fun I => top s (F I)) := by
  simp only [top, mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {F : Finset ι → Finset ι → ℝ} {G : Finset ι → ℝ} {q δ : ℝ}

/-- Exactness is required only after averaging over hidden sets, word by word. -/
theorem exact_top (hs : s.Nonempty)
    (hex : ∀ T ⊆ s, mean s hide (fun I => F I T) = q + (1 - δ) * G T) :
    mean s hide (fun I => top s (F I)) = (1 - δ) * top s G := by
  rw [← top_mean, ← top_affine hs G q (1 - δ)]
  exact sum_congr rfl fun T hT => congrArg (_ * ·) (hex T (mem_powerset.mp hT))

/-- Equation (3) for a pointwise exact mixture of event probabilities. -/
theorem equation_three (hs : s.Nonempty) (hb : 0 < b) (hw : ∀ i ∈ s, b ≤ w i)
    (hδ : δ ≤ 1)
    (hex : ∀ T ⊆ s, mean s hide (fun I => F I T) = q + (1 - δ) * G T)
    (hz : ∀ I ⊆ s, d < ∑ i ∈ I, w i → top s (F I) = 0)
    (hF : ∀ I ⊆ s, ∀ T ⊆ s, 0 ≤ F I T ∧ F I T ≤ 1) :
    (1 - δ) * |top s G| ≤ (2 : ℝ) ^ (s.card - 1) *
      prob s hide (fun I => ∑ i ∈ I, w i ≤ d) ∧
    (2 : ℝ) ^ (s.card - 1) * prob s hide (fun I => ∑ i ∈ I, w i ≤ d) ≤
      (2 : ℝ) ^ (s.card - 1) * prob s hide (fun I => (I.card : ℝ) ≤ d / b) ∧
    (2 : ℝ) ^ (s.card - 1) * prob s hide (fun I => (I.card : ℝ) ≤ d / b) ≤
      1 / 2 * (16 : ℝ) ^ (d / b) * ((2 : ℝ)⁻¹) ^ s.card := by
  have h := fixed_set_chain (A := fun I => top s (F I)) hs hb hw hz
    (fun I hI _ => top_bound hs (hF I hI))
  rw [exact_top hs hex, abs_mul, abs_of_nonneg (sub_nonneg.mpr hδ)] at h
  exact h

/-- The numerical conclusion for a Boolean gate with nonzero full coefficient. -/
theorem strict_cap (hs : s.Nonempty) (hb : 0 < b) (hw : ∀ i ∈ s, b ≤ w i)
    (hδ : δ ≤ 1 / 3) (hG : ∀ T ⊆ s, G T = 0 ∨ G T = 1) (hc : top s G ≠ 0)
    (hex : ∀ T ⊆ s, mean s hide (fun I => F I T) = q + (1 - δ) * G T)
    (hz : ∀ I ⊆ s, d < ∑ i ∈ I, w i → top s (F I) = 0)
    (hF : ∀ I ⊆ s, ∀ T ⊆ s, 0 ≤ F I T ∧ F I T ≤ 1) :
    (s.card : ℝ) * b / 4 < d := by
  refine strict_cap_of_mean (A := fun I => top s (F I)) hs hb hw hz
    (fun I hI _ => top_bound hs (hF I hI)) ?_
  rw [exact_top hs hex, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - δ)]
  calc
    (1 : ℝ) / 2 < 1 - δ := by linarith
    _ ≤ _ := le_mul_of_one_le_right (by linarith) (unit_gap hG hc)

/-- Complete statement for nonnegative floors and caps, including the degenerate case. -/
theorem cap_or_zero (hs : s.Nonempty) (hb : 0 ≤ b) (hd : 0 ≤ d) (hw : ∀ i ∈ s, b ≤ w i)
    (hδ : δ ≤ 1 / 3) (hG : ∀ T ⊆ s, G T = 0 ∨ G T = 1) (hc : top s G ≠ 0)
    (hex : ∀ T ⊆ s, mean s hide (fun I => F I T) = q + (1 - δ) * G T)
    (hz : ∀ I ⊆ s, d < ∑ i ∈ I, w i → top s (F I) = 0)
    (hF : ∀ I ⊆ s, ∀ T ⊆ s, 0 ≤ F I T ∧ F I T ≤ 1) :
    (s.card : ℝ) * b / 4 < d ∨ (b = 0 ∧ d = 0) := by
  rcases hb.eq_or_lt with he | hp
  · rcases hd.eq_or_lt with he' | hd'
    · exact Or.inr ⟨he.symm, he'.symm⟩
    · exact Or.inl (by simpa [← he] using hd')
  · exact Or.inl (strict_cap hs hp hw hδ hG hc hex hz hF)

/-! ## Boundary cases -/

/-- The strict version fails for zero prices. Take the full AND gate and report
it on every hidden set. The event is exact with baseline and overlap both zero. -/
theorem zero_price_counterexample (s : Finset ι) (hs : s.Nonempty) :
    ∃ (w : ι → ℝ) (d : ℝ) (G : Finset ι → ℝ) (F : Finset ι → Finset ι → ℝ),
      (∀ i ∈ s, 0 ≤ w i) ∧ (∃ i ∈ s, w i = 0) ∧ 0 ≤ d ∧
      (∀ T ⊆ s, G T = 0 ∨ G T = 1) ∧ top s G ≠ 0 ∧
      (∀ T ⊆ s, mean s hide (fun I => F I T) = G T) ∧
      (∀ I ⊆ s, d < ∑ i ∈ I, w i → top s (F I) = 0) ∧
      (∀ I ⊆ s, ∀ T ⊆ s, 0 ≤ F I T ∧ F I T ≤ 1) ∧
      ¬ (s.card : ℝ) * 0 / 4 < d := by
  let G : Finset ι → ℝ := fun T => if T = s then 1 else 0
  have hG (T : Finset ι) : G T = 0 ∨ G T = 1 := by
    dsimp only [G]
    split <;> simp
  obtain ⟨i, hi⟩ := hs
  refine ⟨fun _ => 0, 0, G, fun _ => G, fun _ _ => le_rfl, ⟨i, hi, rfl⟩, le_rfl, fun T _ => hG T,
    ?_, ?_, ?_, ?_, by norm_num⟩
  · have htop : top s G = 1 := by
      rw [top, sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl s))]
      · simp [G]
      · intro T _ h
        simp [G, h]
    rw [htop]
    norm_num
  · intro T _
    rw [mean, ← sum_mul, total_mass, one_mul]
  · intro I _ h
    simp at h
  · intro _ _ T _
    rcases hG T with h | h <;> norm_num [h]

/-- Equal one-label marginals do not imply the count tail. A single coin hides
either every label or none. With at least two labels the bound fails at zero. -/
theorem correlated_counterexample (s : Finset ι) (hs : 2 ≤ s.card) :
    ∃ m : Finset ι → ℝ,
      (∀ I ⊆ s, 0 ≤ m I) ∧ (∑ I ∈ s.powerset, m I) = 1 ∧
      (∀ i ∈ s, (∑ I ∈ s.powerset, m I * (if i ∈ I then 1 else 0)) = 4 / 5) ∧
      (16 : ℝ) ^ (0 : ℝ) * ((4 : ℝ)⁻¹) ^ s.card <
        ∑ I ∈ s.powerset, m I * (if (I.card : ℝ) ≤ 0 then 1 else 0) := by
  let m : Finset ι → ℝ := fun I =>
    (if I = ∅ then 1 / 5 else 0) + (if I = s then 4 / 5 else 0)
  have avg (f : Finset ι → ℝ) :
      (∑ I ∈ s.powerset, m I * f I) = 1 / 5 * f ∅ + 4 / 5 * f s := by
    simp [m, add_mul, sum_add_distrib, ite_mul]
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · intro I _
    dsimp only [m]
    split <;> split <;> norm_num
  · have h := avg (fun _ => 1)
    norm_num at h
    exact h
  · intro i hi
    rw [avg]
    simp [hi]
  · rw [avg]
    have hpos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hs)
    simp only [Real.rpow_zero, one_mul, card_empty, Nat.cast_zero, le_refl,
      if_true, if_neg hpos.not_le, mul_zero, add_zero, mul_one]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 4⁻¹)
      (by norm_num) hs) (by norm_num)

#print axioms mass_nonneg
#print axioms mean_prod
#print axioms total_mass
#print axioms mean_pow_card
#print axioms prob_mono
#print axioms lower_tail
#print axioms mean_weight
#print axioms weighted_tail
#print axioms weight_to_count
#print axioms hide_rates
#print axioms mean_sixteen
#print axioms count_tail
#print axioms coefficient_bound
#print axioms scaled_count_tail
#print axioms fixed_set_chain
#print axioms endpoint_le_half
#print axioms strict_cap_of_mean
#print axioms sign_sum
#print axioms top_affine
#print axioms top_bound
#print axioms unit_gap
#print axioms top_mean
#print axioms exact_top
#print axioms equation_three
#print axioms strict_cap
#print axioms cap_or_zero
#print axioms zero_price_counterexample
#print axioms correlated_counterexample

end HiddenCoefficient
