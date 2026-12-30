import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One finite race, equation (6) of finite-nuisance.md

The minus count comes first. The acceptance and sign coins are specified by
their real probabilities. The last section constructs the joint count law
from independent draws, without assuming independence of the two counts.
-/

noncomputable section
namespace FiniteNuisance.Race

open Finset

def v (n : ℕ) : ℝ := 1 / (32 * n)

def H (n : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  (1 + t) ^ (n - j) * (1 / 2 + t) ^ j

def D (n i j : ℕ) : ℝ := (H n 0 i - H n 0 j) / 16

def A (n i j : ℕ) : ℝ :=
  8 * (H n 0 i - H n (-(v n / 2)) i + (H n (v n / 2) j - H n 0 j))

variable {n i j : ℕ}

lemma scale (hn : 0 < n) : (n : ℝ) * v n = 1 / 32 := by
  unfold v
  rw [← mul_div_assoc, div_eq_iff (by positivity : (32 : ℝ) * n ≠ 0)]
  ring

lemma scale_range (hn : 0 < n) : 0 < v n ∧ v n ≤ 1 / 32 := by
  have h : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hp : 0 < v n := by unfold v; positivity
  exact ⟨hp, by simpa only [one_mul, scale hn] using mul_le_mul_of_nonneg_right h hp.le⟩

lemma base_range (n j : ℕ) : 0 < H n 0 j ∧ H n 0 j ≤ 1 := by
  simp only [H, add_zero, one_pow, one_mul]
  exact ⟨pow_pos (by norm_num) _, pow_le_one _ (by norm_num) (by norm_num)⟩

/-- Multiplying each of the n factors by c multiplies the statistic by c^n. -/
private lemma rescale (hj : j ≤ n) (c : ℝ) :
    c ^ n * H n 0 j = (c * 1) ^ (n - j) * (c * (1 / 2)) ^ j := by
  have hc : c ^ n = c ^ (n - j) * c ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [hc, H, add_zero, add_zero, mul_pow, mul_pow]
  ring

/-- The two factor types have relative changes u and 2u in magnitude. -/
theorem shifted_factors (hj : j ≤ n) {u : ℝ} (hu : 0 ≤ u) (hu' : 2 * u ≤ 1) :
    ((1 - 2*u)^n * H n 0 j ≤ H n (-u) j ∧
      H n (-u) j ≤ (1 - u)^n * H n 0 j) ∧
    ((1 + u)^n * H n 0 j ≤ H n u j ∧
      H n u j ≤ (1 + 2*u)^n * H n 0 j) := by
  simp only [rescale hj]
  unfold H
  constructor <;> constructor <;>
    apply mul_le_mul <;> first
      | apply pow_le_pow_left <;> linarith
      | apply pow_nonneg; linarith

/-- The lower bound for the negative shift uses
(1-u)^n (1+n u) ≤ ((1-u)(1+u))^n ≤ 1. -/
theorem relative_bounds (hn : 0 < n) (hj : j ≤ n) :
    (H n 0 j / 65 ≤ H n 0 j - H n (-(v n / 2)) j ∧
      H n 0 j - H n (-(v n / 2)) j ≤ (Real.exp (1 / 32) - 1) * H n 0 j) ∧
    (H n 0 j / 64 ≤ H n (v n / 2) j - H n 0 j ∧
      H n (v n / 2) j - H n 0 j ≤ (Real.exp (1 / 32) - 1) * H n 0 j) := by
  obtain ⟨hv, hv'⟩ := scale_range hn
  have h0 := (base_range n j).1.le
  have hs := shifted_factors hj (u := v n / 2) (by linarith) (by linarith)
  rw [show 2 * (v n / 2) = v n by ring] at hs
  obtain ⟨⟨hm, hm'⟩, hp, hp'⟩ := hs
  have hpLo : (65 : ℝ) / 64 ≤ (1 + v n / 2) ^ n := by
    have h := one_add_mul_le_pow (by linarith : -2 ≤ v n / 2) n
    linarith [scale hn]
  have hmHi : (1 - v n / 2) ^ n ≤ 64 / 65 := by
    have h : (1 - v n / 2) ^ n * (65 / 64) ≤ 1 := calc
      _ ≤ (1 - v n / 2) ^ n * (1 + v n / 2) ^ n :=
        mul_le_mul_of_nonneg_left hpLo (pow_nonneg (by linarith) _)
      _ = ((1 - v n / 2) * (1 + v n / 2)) ^ n := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one _ (mul_nonneg (by linarith) (by linarith))
        (by nlinarith [sq_nonneg (v n)])
    linarith
  have hpHi : (1 + v n) ^ n ≤ Real.exp (1 / 32) := calc
    _ ≤ Real.exp (v n) ^ n :=
      pow_le_pow_left (by linarith) (by linarith [Real.add_one_le_exp (v n)]) _
    _ = _ := by rw [← Real.exp_nat_mul, scale hn]
  have hmLo : 2 - Real.exp (1 / 32) ≤ (1 - v n) ^ n := by
    have h := one_add_mul_le_pow (by linarith : -2 ≤ -(v n)) n
    rw [← sub_eq_add_neg] at h
    linarith [Real.add_one_le_exp (1 / 32), scale hn]
  exact ⟨⟨by linarith [mul_le_mul_of_nonneg_right hmHi h0],
          by linarith [mul_le_mul_of_nonneg_right hmLo h0]⟩,
         ⟨by linarith [mul_le_mul_of_nonneg_right hpLo h0],
          by linarith [mul_le_mul_of_nonneg_right hpHi h0]⟩⟩

lemma exp_cap : 16 * (Real.exp (1 / 32) - 1) ≤ 16 / 31 := by
  have h := Real.add_one_le_exp (-(1 / 32))
  rw [Real.exp_neg] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (1 / 32)).le
  rw [mul_inv_cancel (Real.exp_pos (1 / 32)).ne'] at h'
  linarith

/-- No constraint on i+j is needed, even though actual counts have i+j ≤ n. -/
theorem acceptance_bounds (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) :
    8 / 65 * (H n 0 i + H n 0 j) ≤ A n i j ∧
    A n i j ≤ 16 * (Real.exp (1 / 32) - 1) := by
  obtain ⟨h₁, h₂⟩ := (relative_bounds hn hi).1
  obtain ⟨h₃, h₄⟩ := (relative_bounds hn hj).2
  have he : 0 ≤ Real.exp (1 / 32) - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have hb (k : ℕ) : (Real.exp (1 / 32) - 1) * H n 0 k ≤ Real.exp (1 / 32) - 1 :=
    mul_le_of_le_one_right he (base_range n k).2
  unfold A
  constructor
  · linarith only [h₁, h₃, (base_range n j).1]
  · linarith only [h₂, h₄, hb i, hb j]

theorem acceptance_strict (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) :
    0 < A n i j ∧ A n i j < 1 := by
  obtain ⟨hl, hu⟩ := acceptance_bounds hn hi hj
  exact ⟨by linarith [(base_range n i).1, (base_range n j).1], by linarith [exp_cap]⟩

theorem ratio_bound (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) :
    |D n i j| / A n i j ≤ 65 / 128 := by
  apply (div_le_iff (acceptance_strict hn hi hj).1).mpr
  have hl := (acceptance_bounds hn hi hj).1
  rw [abs_le, D]
  constructor <;> linarith [(base_range n i).1, (base_range n j).1]

/-- Conditional probability of +1 at a fixed pair of counts. -/
def plus (a d : ℝ) : ℝ := (1 + (d / a - 1 / 512)) / 2

lemma sign_identity (a d : ℝ) :
    plus a d - (1 - plus a d) = d / a - 1 / 512 := by unfold plus; ring

/-- Both the acceptance rate and the conditional plus probability lie in (0,1). -/
theorem coin_bounds (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) :
    A n i j ∈ Set.Ioo (0 : ℝ) 1 ∧
    plus (A n i j) (D n i j) ∈ Set.Ioo (0 : ℝ) 1 := by
  have ha := acceptance_strict hn hi hj
  have hr : |D n i j / A n i j| ≤ 65 / 128 := by
    rw [abs_div, abs_of_pos ha.1]
    exact ratio_bound hn hi hj
  obtain ⟨hl, hu⟩ := abs_le.mp hr
  refine ⟨ha, ?_, ?_⟩ <;> unfold plus <;> linarith

/-- The one-round kernel in order decline, emit +1, emit -1. -/
theorem branches (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) :
    let a := A n i j
    let p := plus a (D n i j)
    1 - a ∈ Set.Icc (0 : ℝ) 1 ∧
    a * p ∈ Set.Icc (0 : ℝ) 1 ∧
    a * (1 - p) ∈ Set.Icc (0 : ℝ) 1 ∧
    (1 - a) + a * p + a * (1 - p) = 1 := by
  obtain ⟨⟨ha, ha'⟩, hp, hp'⟩ := coin_bounds hn hi hj
  dsimp only
  refine ⟨⟨by linarith, by linarith⟩, ⟨mul_nonneg ha.le hp.le, ?_⟩,
    ⟨mul_nonneg ha.le (sub_nonneg.mpr hp'.le), ?_⟩, by ring⟩
  · exact (mul_le_of_le_one_right ha.le hp'.le).trans ha'.le
  · exact (mul_le_of_le_one_right ha.le (by linarith)).trans ha'.le

section FiniteLaw

variable {Ω : Type*} [Fintype Ω]

/-- Finite weighted sum. Normalization is imposed when using this as a law. -/
def avg (w f : Ω → ℝ) : ℝ := ∑ z, w z * f z

/-- p is the probability of an event after acceptance at each observation.
The numerator is its joint probability with acceptance. -/
def givenAccept (w acc p : Ω → ℝ) : ℝ :=
  avg w (fun z => acc z * p z) / avg w acc

/-- Cancellation occurs inside the weighted sum. The only divisions needed
are by the individual acceptance rates and by their weighted total. -/
theorem reweight (w acc d : Ω → ℝ) (c : ℝ)
    (ha : ∀ z, 0 < acc z) (he : 0 < avg w acc) :
    givenAccept w acc (fun z => (1 + (d z / acc z - c)) / 2) =
      (1 + (avg w d / avg w acc - c)) / 2 := by
  have h : avg w (fun z => acc z * ((1 + (d z / acc z - c)) / 2)) =
      ((1 - c) * avg w acc + avg w d) / 2 := by
    unfold avg
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    calc
      _ = ((1 - c) * (w z * acc z) + w z * (acc z * (d z / acc z))) / 2 := by ring
      _ = _ := by rw [mul_div_cancel₀ _ (ha z).ne']
  unfold givenAccept
  rw [h, div_eq_iff he.ne']
  calc
    _ = ((1 - c) * avg w acc + avg w acc * (avg w d / avg w acc)) / 2 := by
      rw [mul_div_cancel₀ _ he.ne']
    _ = _ := by ring

lemma given_complement (w acc p : Ω → ℝ) (he : 0 < avg w acc) :
    givenAccept w acc (fun z => 1 - p z) = 1 - givenAccept w acc p := by
  have h : avg w (fun z => acc z * (1 - p z)) =
      avg w acc - avg w (fun z => acc z * p z) := by
    simp only [avg, mul_sub, mul_one, Finset.sum_sub_distrib]
  unfold givenAccept
  rw [h, sub_div, div_self he.ne']

/-- Both probabilities and the mean of a sign conditional on acceptance. -/
structure SignLaw (w acc p : Ω → ℝ) (m : ℝ) : Prop where
  positive : givenAccept w acc p = (1 + m) / 2
  negative : givenAccept w acc (fun z => 1 - p z) = (1 - m) / 2
  mean : givenAccept w acc p - givenAccept w acc (fun z => 1 - p z) = m

theorem accepted_sign (w acc d : Ω → ℝ)
    (ha : ∀ z, 0 < acc z) (he : 0 < avg w acc) :
    SignLaw w acc (fun z => plus (acc z) (d z)) (avg w d / avg w acc - 1 / 512) := by
  let p := fun z => plus (acc z) (d z)
  have hp : givenAccept w acc p = (1 + (avg w d / avg w acc - 1 / 512)) / 2 :=
    reweight w acc d (1 / 512) ha he
  have hm := given_complement w acc p he
  change SignLaw w acc p _
  exact ⟨hp, by rw [hm, hp]; ring, by rw [hm, hp]; ring⟩

/-- Exactly the four marginal moments used by the race. The letters may
have dependent counts. Here b is the minus probability and a the plus. -/
structure Moments (n : ℕ) (w : Ω → ℝ) (minusCount plusCount : Ω → ℕ) (b a : ℝ) : Prop where
  minusBase : avg w (fun z => H n 0 (minusCount z)) = (1 - b / 2)^n
  minusShift : avg w (fun z => H n (-(v n / 2)) (minusCount z)) = (1 - b / 2 - v n / 2)^n
  plusBase : avg w (fun z => H n 0 (plusCount z)) = (1 - a / 2)^n
  plusShift : avg w (fun z => H n (v n / 2) (plusCount z)) = (1 - a / 2 + v n / 2)^n

def accept (n : ℕ) (i j : Ω → ℕ) (z : Ω) := A n (i z) (j z)
def signal (n : ℕ) (i j : Ω → ℕ) (z : Ω) := D n (i z) (j z)
def coin (n : ℕ) (i j : Ω → ℕ) (z : Ω) := plus (accept n i j z) (signal n i j z)

variable {w : Ω → ℝ} {I J : Ω → ℕ} {a b : ℝ}

lemma mean_signal (hm : Moments n w I J b a) :
    avg w (signal n I J) = ((1 - b / 2)^n - (1 - a / 2)^n) / 16 := by
  rw [← hm.minusBase, ← hm.plusBase]
  simp only [avg, signal, D, ← mul_div_assoc, mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib]

lemma mean_accept (hm : Moments n w I J b a) :
    avg w (accept n I J) =
    8 * ((1 - b / 2)^n - (1 - b / 2 - v n / 2)^n +
         ((1 - a / 2 + v n / 2)^n - (1 - a / 2)^n)) := by
  rw [← hm.minusBase, ← hm.minusShift, ← hm.plusShift, ← hm.plusBase]
  unfold avg accept A
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

lemma avg_mono (hw : ∀ z, 0 ≤ w z) {f g : Ω → ℝ} (h : ∀ z, f z ≤ g z) :
    avg w f ≤ avg w g :=
  Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (h z) (hw z))

lemma avg_const (hw : ∑ z, w z = 1) (c : ℝ) : avg w (fun _ => c) = c := by
  unfold avg
  rw [← Finset.sum_mul, hw, one_mul]

theorem success_bounds (hn : 0 < n) (hw : ∀ z, 0 ≤ w z) (hw' : ∑ z, w z = 1)
    (hi : ∀ z, I z ≤ n) (hj : ∀ z, J z ≤ n)
    (hb : b ≤ 2 * v n) (ha : a ≤ 2 * v n) (hm : Moments n w I J b a) :
    1 / 5 < 16 / 65 * (1 - v n)^n ∧
    16 / 65 * (1 - v n)^n ≤ avg w (accept n I J) ∧
    avg w (accept n I J) ≤ 16 / 31 := by
  have hv := (scale_range hn).2
  have h0 : 0 ≤ 1 - v n := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h := one_add_mul_le_pow (by linarith : -2 ≤ -(v n)) n
    rw [← sub_eq_add_neg] at h
    linarith only [h, scale hn]
  · calc
      _ ≤ 8 / 65 * ((1 - b / 2)^n + (1 - a / 2)^n) := by
        have h₁ := pow_le_pow_left h0 (by linarith : 1 - v n ≤ 1 - b / 2) n
        have h₂ := pow_le_pow_left h0 (by linarith : 1 - v n ≤ 1 - a / 2) n
        linarith only [h₁, h₂]
      _ = avg w (fun z => 8 / 65 * (H n 0 (I z) + H n 0 (J z))) := by
        rw [← hm.minusBase, ← hm.plusBase]
        unfold avg
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ ≤ _ := avg_mono hw (fun z => (acceptance_bounds hn (hi z) (hj z)).1)
  · calc
      _ ≤ avg w (fun _ => 16 / 31) := avg_mono hw (fun z =>
        (acceptance_bounds hn (hi z) (hj z)).2.trans exp_cap)
      _ = _ := avg_const hw' _

/-- Under the nonzero promise the two shifted moments exchange the
unshifted ones. The factor of 256 is exact before division. -/
theorem gap_identity (hm : Moments n w I J b a) (h : a - b = v n) :
    avg w (accept n I J) = 256 * avg w (signal n I J) := by
  rw [mean_accept hm, mean_signal hm,
    show 1 - b / 2 - v n / 2 = 1 - a / 2 by linarith,
    show 1 - a / 2 + v n / 2 = 1 - b / 2 by linarith]
  ring

/-- Endpoints refer to the unconditional score gap x = a - b.
All sign probabilities condition on the success of the whole round. -/
structure RoundLaw (n : ℕ) (w : Ω → ℝ) (i j : Ω → ℕ) (x : ℝ) : Prop where
  floor : 1 / 5 < 16 / 65 * (1 - v n)^n
  lower : 16 / 65 * (1 - v n)^n ≤ avg w (accept n i j)
  upper : avg w (accept n i j) ≤ 16 / 31
  atZero : x = 0 → avg w (signal n i j) = 0 ∧
    SignLaw w (accept n i j) (coin n i j) (-1 / 512)
  atV : x = v n → avg w (signal n i j) / avg w (accept n i j) = 1 / 256 ∧
    SignLaw w (accept n i j) (coin n i j) (1 / 512)

theorem race_of_moments (hn : 0 < n) (hw : ∀ z, 0 ≤ w z) (hw' : ∑ z, w z = 1)
    (hi : ∀ z, I z ≤ n) (hj : ∀ z, J z ≤ n)
    (hb : b ≤ 2 * v n) (ha : a ≤ 2 * v n) (hm : Moments n w I J b a) :
    RoundLaw n w I J (a - b) := by
  obtain ⟨hf, hl, hu⟩ := success_bounds hn hw hw' hi hj hb ha hm
  have he : 0 < avg w (accept n I J) := lt_trans (by norm_num) (hf.trans_le hl)
  have heach : ∀ z, 0 < accept n I J z :=
    fun z => (acceptance_strict hn (hi z) (hj z)).1
  have hs := accepted_sign w (accept n I J) (signal n I J) heach he
  refine ⟨hf, hl, hu, ?_, ?_⟩
  · intro h
    have hd : avg w (signal n I J) = 0 := by
      rw [mean_signal hm, sub_eq_zero.mp h, sub_self, zero_div]
    rw [hd, zero_div, show (0 : ℝ) - 1 / 512 = -1 / 512 by ring] at hs
    exact ⟨hd, hs⟩
  · intro h
    have hr : avg w (signal n I J) / avg w (accept n I J) = 1 / 256 := by
      rw [div_eq_iff he.ne', gap_identity hm h]
      ring
    rw [hr, show (1 : ℝ) / 256 - 1 / 512 = 1 / 512 by norm_num] at hs
    exact ⟨hr, hs⟩

end FiniteLaw

section IndependentDraws

variable {α : Type*} [Fintype α]

/-- Probability of a word under independent draws from p. -/
def weight (n : ℕ) (p : α → ℝ) (z : Fin n → α) : ℝ := ∏ k, p (z k)

lemma weight_nonneg {p : α → ℝ} (hp : ∀ y, 0 ≤ p y) (z : Fin n → α) :
    0 ≤ weight n p z :=
  Finset.prod_nonneg fun k _ => hp (z k)

lemma weight_sum (n : ℕ) (p : α → ℝ) :
    ∑ z, weight n p z = (∑ y, p y)^n := by
  simpa only [weight, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (κ := fun _ : Fin n => α) (fun _ y => p y)).symm

variable [DecidableEq α]

def count (y : α) (z : Fin n → α) : ℕ := (univ.filter (fun k => z k = y)).card

lemma count_le (y : α) (z : Fin n → α) : count y z ≤ n := by
  simpa only [count, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le univ (fun k => z k = y)

/-- A counted statistic equals the product of single-draw factors. -/
lemma H_product (t : ℝ) (y : α) (z : Fin n → α) :
    H n t (count y z) = ∏ k, if z k = y then 1 / 2 + t else 1 + t := by
  have h := Finset.sum_filter_add_sum_filter_not univ (fun k => z k = y)
    (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
  have hc : n - count y z = (univ.filter (fun k => ¬ z k = y)).card := by
    unfold count
    omega
  rw [H, hc, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
  rfl

/-- All shifts and all finite alphabets. The expected product only
needs the marginal probability of the letter being counted. -/
theorem iid_moment (n : ℕ) {p : α → ℝ} (hp : ∑ y, p y = 1) (t : ℝ) (y : α) :
    avg (weight n p) (fun z => H n t (count y z)) = (1 - p y / 2 + t)^n := by
  let f := fun u => if u = y then (1 : ℝ) / 2 + t else 1 + t
  have hs : ∑ u, p u * f u = 1 - p y / 2 + t := by
    have he (u : α) :
        p u * f u = p u * (1 + t) - (if u = y then p u / 2 else 0) := by
      by_cases hu : u = y <;> simp only [f, hu, if_true, if_false] <;> ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp, Finset.sum_ite_eq', if_pos (mem_univ y)]
    ring
  calc
    _ = ∑ z, weight n (fun u => p u * f u) z := by
      apply Finset.sum_congr rfl
      intro z _
      dsimp only
      rw [H_product]
      unfold weight
      rw [Finset.prod_mul_distrib]
    _ = _ := by rw [weight_sum, hs]

theorem iid_moments (n : ℕ) {p : α → ℝ} (hp : ∑ y, p y = 1) (m l : α) :
    Moments n (weight n p) (count m) (count l) (p m) (p l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [add_zero] using iid_moment n hp 0 m
  · simpa only [sub_eq_add_neg] using iid_moment n hp (-(v n / 2)) m
  · simpa only [add_zero] using iid_moment n hp 0 l
  · exact iid_moment n hp _ l

theorem iid_race (hn : 0 < n) {p : α → ℝ} (hp : ∀ y, 0 ≤ p y)
    (hs : ∑ y, p y = 1) (m l : α) (hm : p m ≤ 2 * v n) (hl : p l ≤ 2 * v n) :
    RoundLaw n (weight n p) (count m) (count l) (p l - p m) :=
  race_of_moments hn (weight_nonneg hp) (by rw [weight_sum, hs, one_pow])
    (count_le m) (count_le l) hm hl (iid_moments n hs m l)

end IndependentDraws

/-- Scores 0, -1 and +1 are encoded by none, some false and some true. -/
def score (q x : ℝ) : Option Bool → ℝ
  | none => 1 - q
  | some false => (q - x) / 2
  | some true => (q + x) / 2

lemma score_sum (q x : ℝ) : ∑ y, score q x y = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [score]
  ring

variable {q x : ℝ}

lemma score_nonneg (hn : 0 < n) (hq : v n ≤ q ∧ q ≤ 2 * v n)
    (hx : 0 ≤ x ∧ x ≤ v n) : ∀ y, 0 ≤ score q x y := by
  obtain ⟨hv, hv'⟩ := scale_range hn
  rintro (_ | (_ | _)) <;> simp only [score] <;> linarith

/-- The actual batch distribution is normalized. The acceptance bounds hold
on the entire indicated interval of x. Sign exactness is asserted only
at the two promised endpoints, via RoundLaw.atZero and RoundLaw.atV. -/
theorem score_race (hn : 0 < n) (hq : v n ≤ q ∧ q ≤ 2 * v n)
    (hx : 0 ≤ x ∧ x ≤ v n) :
    (∀ z, 0 ≤ weight n (score q x) z) ∧
    (∑ z, weight n (score q x) z) = 1 ∧
    RoundLaw n (weight n (score q x)) (count (some false)) (count (some true)) x := by
  have hp := score_nonneg hn hq hx
  have hs := score_sum q x
  refine ⟨weight_nonneg hp, by rw [weight_sum, hs, one_pow], ?_⟩
  have h := iid_race hn hp hs (some false) (some true)
    (by simp only [score]; linarith) (by simp only [score]; linarith)
  rw [show score q x (some true) - score q x (some false) = x by
    simp only [score]; ring] at h
  exact h

/-- Both endpoint laws, without moment or positivity assumptions on the
batch or the acceptance weights. Only n and the nuisance range are inputs. -/
theorem endpoints (hn : 0 < n) (hq : v n ≤ q ∧ q ≤ 2 * v n) :
    let m : (Fin n → Option Bool) → ℕ := count (some false)
    let l : (Fin n → Option Bool) → ℕ := count (some true)
    SignLaw (weight n (score q 0)) (accept n m l) (coin n m l) (-1 / 512) ∧
    SignLaw (weight n (score q (v n))) (accept n m l) (coin n m l) (1 / 512) := by
  have hv := (scale_range hn).1.le
  have hz := (score_race hn hq ⟨le_rfl, hv⟩).2.2
  have hs := (score_race hn hq ⟨hv, le_rfl⟩).2.2
  exact ⟨(hz.atZero rfl).2, (hs.atV rfl).2⟩

/-- At q=x=v and n=2 the minus letter has zero probability. This
expands the actual word law before grouping by the number of pluses. -/
lemma two_draws (f : ℕ → ℕ → ℝ) :
    avg (weight 2 (score (v 2) (v 2)))
        (fun z => f (count (some false) z) (count (some true) z)) =
      (63/64)^2 * f 0 0 + 2 * (63/64) * (1/64) * f 0 1 + (1/64)^2 * f 0 2 := by
  unfold avg
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Option Bool)).symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, Fintype.sum_bool, weight, Fin.prod_univ_two, count,
    Finset.card_filter, Fin.sum_univ_two, finTwoArrowEquiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, score]
  norm_num [v]
  ring

/-- Forgetting the acceptance weights fails already on a promised input.
The correct ratio of means and the incorrect mean of ratios differ. -/
theorem unweighted_counterexample :
    let w := weight 2 (score (v 2) (v 2))
    let m : (Fin 2 → Option Bool) → ℕ := count (some false)
    let l : (Fin 2 → Option Bool) → ℕ := count (some true)
    avg w (signal 2 m l) / avg w (accept 2 m l) = 1 / 256 ∧
    avg w (fun z => signal 2 m l z / accept 2 m l z) = 73 / 16384 ∧
    (1 : ℝ) / 256 < 73 / 16384 := by
  have hn : 0 < (2 : ℕ) := by norm_num
  have hv := (scale_range hn).1.le
  have hr := (score_race hn ⟨le_rfl, by linarith⟩ ⟨hv, le_rfl⟩).2.2
  refine ⟨(hr.atV rfl).1, ?_, by norm_num⟩
  dsimp only [signal, accept]
  rw [two_draws (fun i j => D 2 i j / A 2 i j)]
  norm_num [D, A, H, v]

#print axioms relative_bounds
#print axioms acceptance_bounds
#print axioms ratio_bound
#print axioms coin_bounds
#print axioms branches
#print axioms reweight
#print axioms success_bounds
#print axioms gap_identity
#print axioms race_of_moments
#print axioms iid_moment
#print axioms iid_race
#print axioms score_race
#print axioms endpoints
#print axioms unweighted_counterexample

end FiniteNuisance.Race
