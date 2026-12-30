import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Two separators on a finite promise

A weight is a signed atomic measure on the promise `X`. Events are finite
subsets, so cylinders with identical traces are interchangeable. The
separators are inputs. The positive and negative parts are computed here.
-/

noncomputable section
namespace OuterPair

open Finset

section General

variable {X : Type*} [Fintype X]

def mass (w : X → ℝ) (T : Finset X) : ℝ := ∑ x ∈ T, w x

def l1 (w : X → ℝ) : ℝ := ∑ x, |w x|

def posPart (w : X → ℝ) (x : X) : ℝ := max (w x) 0
def negPart (w : X → ℝ) (x : X) : ℝ := max (-w x) 0

def p (w : X → ℝ) : ℝ := mass (posPart w) univ
def n (w : X → ℝ) : ℝ := mass (negPart w) univ

/-- The polar condition is on the original signed weight. -/
structure Separates (cheap : Finset X → Prop) (side : Finset X) (w : X → ℝ) : Prop where
  unit : l1 w = 1
  gap : 9 / 20 < mass w side
  polar : ∀ T, cheap T → mass w T ≤ 0

variable {cheap : Finset X → Prop} {side : Finset X} {w : X → ℝ}

theorem parts_sub (w : X → ℝ) (T : Finset X) :
    mass (posPart w) T - mass (negPart w) T = mass w T := by
  unfold mass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rcases le_total 0 (w x) with h | h
  · simp [posPart, negPart, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [posPart, negPart, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

theorem parts_add (w : X → ℝ) : p w + n w = l1 w := by
  unfold p n mass l1
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => max_zero_add_max_neg_zero_eq_abs_self (w x)

theorem pos_mass (w : X → ℝ) (T : Finset X) : 0 ≤ mass (posPart w) T :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem neg_mass (w : X → ℝ) (T : Finset X) : 0 ≤ mass (negPart w) T :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem Separates.p_gt (h : Separates cheap side w) : 9 / 20 < p w := by
  have hsub : mass (posPart w) side ≤ p w :=
    sum_le_sum_of_subset_of_nonneg (subset_univ side) fun _ _ _ => le_max_right _ _
  linarith only [hsub, h.gap, parts_sub w side, neg_mass w side]

theorem Separates.n_eq (h : Separates cheap side w) : n w = 1 - p w := by
  linarith only [parts_add w, h.unit]

/-- This is the sole use of the empty conjunction. -/
theorem Separates.p_le (h : Separates cheap side w) (hu : cheap univ) : p w ≤ 1 / 2 := by
  have hp : p w - n w = mass w univ := parts_sub w univ
  linarith only [hp, h.polar univ hu, h.n_eq]

def s (w : X → ℝ) : ℝ := 3 * p w - 1

def sigma (w : X → ℝ) (x : X) : ℝ := (2 * posPart w x - negPart w x) / s w

/-- The one-sided νᵢ, before averaging. -/
def rho (w : X → ℝ) (x : X) : ℝ := (negPart w x + posPart w x / 10) / s w

theorem Separates.s_pos (h : Separates cheap side w) : 0 < s w := by
  unfold s
  linarith only [h.p_gt]

theorem mass_sigma (w : X → ℝ) (T : Finset X) :
    mass (sigma w) T = (2 * mass (posPart w) T - mass (negPart w) T) / s w := by
  unfold mass sigma
  rw [← sum_div, sum_sub_distrib, ← mul_sum]

theorem mass_rho (w : X → ℝ) (T : Finset X) :
    mass (rho w) T = (mass (negPart w) T + mass (posPart w) T / 10) / s w := by
  unfold mass rho
  rw [← sum_div, sum_add_distrib, ← sum_div]

theorem Separates.sigma_total (h : Separates cheap side w) : mass (sigma w) univ = 1 := by
  rw [mass_sigma]
  change (2 * p w - n w) / s w = 1
  have heq : 2 * p w - n w = s w := by
    unfold s
    linarith only [h.n_eq]
  rw [heq, div_self h.s_pos.ne']

theorem Separates.rho_nonneg (h : Separates cheap side w) (x : X) : 0 ≤ rho w x :=
  div_nonneg (add_nonneg (le_max_right _ _)
    (div_nonneg (le_max_right _ _) (by norm_num))) h.s_pos.le

theorem l1_eq_mass (hw : ∀ x, 0 ≤ w x) : l1 w = mass w univ :=
  sum_congr rfl fun x _ => abs_of_nonneg (hw x)

theorem Separates.l1_rho (h : Separates cheap side w) :
    l1 (rho w) = (n w + p w / 10) / s w := by
  rw [l1_eq_mass h.rho_nonneg, mass_rho]
  rfl

theorem Separates.rho_pos (h : Separates cheap side w) : 0 < l1 (rho w) := by
  rw [h.l1_rho]
  apply div_pos _ h.s_pos
  have hn : 0 ≤ n w := neg_mass w univ
  linarith only [hn, h.p_gt]

theorem Separates.sigma_cheap (h : Separates cheap side w) {T : Finset X} (ht : cheap T) :
    |mass (sigma w) T| ≤ mass (rho w) T := by
  rw [mass_sigma, mass_rho, abs_div, abs_of_pos h.s_pos]
  apply div_le_div_of_nonneg_right _ h.s_pos.le
  apply abs_le.mpr
  constructor <;> linarith only [pos_mass w T, parts_sub w T, h.polar T ht]

theorem Separates.sigma_any (h : Separates cheap side w) (T : Finset X) :
    |mass (sigma w) T| ≤ 20 * mass (rho w) T := by
  rw [mass_sigma, mass_rho, abs_div, abs_of_pos h.s_pos, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ h.s_pos.le
  apply abs_le.mpr
  constructor <;> linarith only [pos_mass w T, neg_mass w T]

/-- The parts have disjoint supports, so there is no loss in this norm identity. -/
theorem Separates.l1_sigma (h : Separates cheap side w) :
    l1 (sigma w) = (2 * p w + n w) / s w := by
  unfold l1 sigma p n mass
  rw [mul_sum, ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro x _
  rw [abs_div, abs_of_pos h.s_pos]
  rcases le_total 0 (w x) with hx | hx
  · simp [posPart, negPart, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx),
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hx)]
  · simp [posPart, negPart, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx),
      abs_of_nonpos hx]

theorem Separates.sigma_norm (h : Separates cheap side w) (hu : cheap univ) :
    l1 (sigma w) ≤ 30 / 11 * l1 (rho w) := by
  rw [h.l1_sigma, h.l1_rho, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ h.s_pos.le
  linarith only [h.p_le hu, h.n_eq]

/-- Keep the intermediate numerator in the book and the strict input gap. -/
theorem Separates.sigma_gap (h : Separates cheap side w) (hu : cheap univ) :
    13 / 11 * l1 (rho w) ≤ (9 / 10 - s w / 2) / s w ∧
    (9 / 10 - s w / 2) / s w < mass (sigma w) side - 1 / 2 := by
  constructor
  · rw [h.l1_rho, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ h.s_pos.le
    unfold s
    linarith only [h.p_le hu, h.n_eq]
  · rw [sub_div, div_right_comm (s w) 2 (s w), div_self h.s_pos.ne', mass_sigma,
        sub_lt_sub_iff_right]
    apply div_lt_div_of_pos_right _ h.s_pos
    linarith only [parts_sub w side, neg_mass w side, h.gap]

theorem Separates.book (h : Separates cheap side w) (hu : cheap univ) :
    l1 (sigma w) ≤ 3 * l1 (rho w) ∧
    13 / 11 * l1 (rho w) ≤ mass (sigma w) side - 1 / 2 := by
  obtain ⟨lo, hi⟩ := h.sigma_gap hu
  exact ⟨by linarith only [h.sigma_norm hu, h.rho_pos], lo.trans hi.le⟩

/-! ## Pairing complementary sides -/

def eta (w₁ w₀ : X → ℝ) (x : X) : ℝ := (sigma w₁ x - sigma w₀ x) / 2

def nu (w₁ w₀ : X → ℝ) (x : X) : ℝ := (rho w₁ x + rho w₀ x) / 2

theorem mass_eta (w₁ w₀ : X → ℝ) (T : Finset X) :
    mass (eta w₁ w₀) T = (mass (sigma w₁) T - mass (sigma w₀) T) / 2 := by
  unfold eta mass
  rw [← sum_div, sum_sub_distrib]

theorem mass_nu (w₁ w₀ : X → ℝ) (T : Finset X) :
    mass (nu w₁ w₀) T = (mass (rho w₁) T + mass (rho w₀) T) / 2 := by
  unfold nu mass
  rw [← sum_div, sum_add_distrib]

theorem l1_eta (w₁ w₀ : X → ℝ) :
    l1 (eta w₁ w₀) ≤ (l1 (sigma w₁) + l1 (sigma w₀)) / 2 := by
  unfold l1 eta
  rw [← sum_add_distrib, sum_div]
  apply sum_le_sum
  intro x _
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)

/-- The same triangle inequality works at either price. -/
theorem pair_domination {w₁ w₀ : X → ℝ} {T : Finset X} {k : ℝ}
    (h₁ : |mass (sigma w₁) T| ≤ k * mass (rho w₁) T)
    (h₀ : |mass (sigma w₀) T| ≤ k * mass (rho w₀) T) :
    |mass (eta w₁ w₀) T| ≤ k * mass (nu w₁ w₀) T := by
  rw [mass_eta, mass_nu, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← mul_div_assoc, mul_add]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₁ h₀)) (by norm_num)

/-- Scale-independent conclusions. Here `side` is the side labelled one. -/
structure PairBounds (cheap : Finset X → Prop) (side : Finset X) (a b : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ b x
  positive : 0 < l1 b
  zero : mass a univ = 0
  gap : 13 / 11 * l1 b < mass a side
  variation : l1 a ≤ 30 / 11 * l1 b
  small : ∀ T, cheap T → |mass a T| ≤ mass b T
  any : ∀ T, |mass a T| ≤ 20 * mass b T

variable {a b : X → ℝ}

theorem PairBounds.book (h : PairBounds cheap side a b) :
    13 / 11 * l1 b ≤ mass a side ∧ l1 a ≤ 3 * l1 b := by
  exact ⟨h.gap.le, by linarith only [h.variation, h.positive]⟩

variable [DecidableEq X] {w₁ w₀ : X → ℝ}

/-- Both inputs use the same family of cheap traces, including the full promise. -/
theorem pair (hu : cheap univ) (h₁ : Separates cheap side w₁)
    (h₀ : Separates cheap sideᶜ w₀) :
    PairBounds cheap side (eta w₁ w₀) (nu w₁ w₀) := by
  have hn : ∀ x, 0 ≤ nu w₁ w₀ x := fun x =>
    div_nonneg (add_nonneg (h₁.rho_nonneg x) (h₀.rho_nonneg x)) (by norm_num)
  have hm : l1 (nu w₁ w₀) = (l1 (rho w₁) + l1 (rho w₀)) / 2 := by
    rw [l1_eq_mass hn, mass_nu, l1_eq_mass h₁.rho_nonneg, l1_eq_mass h₀.rho_nonneg]
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm]
    exact div_pos (add_pos h₁.rho_pos h₀.rho_pos) (by norm_num)
  · rw [mass_eta, h₁.sigma_total, h₀.sigma_total, sub_self, zero_div]
  · have hc : mass (sigma w₀) side + mass (sigma w₀) sideᶜ = mass (sigma w₀) univ :=
      sum_add_sum_compl side (sigma w₀)
    have g₁ := (h₁.sigma_gap hu).1.trans_lt (h₁.sigma_gap hu).2
    have g₀ := (h₀.sigma_gap hu).1.trans_lt (h₀.sigma_gap hu).2
    rw [mass_eta, hm]
    linarith only [g₁, g₀, hc, h₀.sigma_total]
  · rw [hm]
    linarith only [l1_eta w₁ w₀, h₁.sigma_norm hu, h₀.sigma_norm hu]
  · intro T ht
    rw [← one_mul (mass (nu w₁ w₀) T)]
    apply pair_domination
    · simpa only [one_mul] using h₁.sigma_cheap ht
    · simpa only [one_mul] using h₀.sigma_cheap ht
  · exact fun T => pair_domination (h₁.sigma_any T) (h₀.sigma_any T)

/-! ## Common normalization -/

def divide (w : X → ℝ) (z : ℝ) (x : X) : ℝ := w x / z

theorem mass_divide (w : X → ℝ) (z : ℝ) (T : Finset X) :
    mass (divide w z) T = mass w T / z := (sum_div _ _ _).symm

theorem l1_divide (w : X → ℝ) {z : ℝ} (hz : 0 < z) :
    l1 (divide w z) = l1 w / z := by
  unfold l1 divide
  simp only [sum_div, abs_div, abs_of_pos hz]

theorem PairBounds.divide_by (h : PairBounds cheap side a b) {z : ℝ} (hz : 0 < z) :
    PairBounds cheap side (divide a z) (divide b z) := by
  constructor
  · exact fun x => div_nonneg (h.nonneg x) hz.le
  · rw [l1_divide b hz]
    exact div_pos h.positive hz
  · rw [mass_divide, h.zero, zero_div]
  · rw [mass_divide, l1_divide b hz, ← mul_div_assoc]
    exact div_lt_div_of_pos_right h.gap hz
  · rw [l1_divide a hz, l1_divide b hz, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.variation hz.le
  · intro T ht
    rw [mass_divide, mass_divide, abs_div, abs_of_pos hz]
    exact div_le_div_of_nonneg_right (h.small T ht) hz.le
  · intro T
    rw [mass_divide, mass_divide, abs_div, abs_of_pos hz, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.any T) hz.le

/-- Divide both measures by the same strictly positive mass. -/
theorem normalized_pair (hu : cheap univ) (h₁ : Separates cheap side w₁)
    (h₀ : Separates cheap sideᶜ w₀) :
    let z := l1 (nu w₁ w₀)
    let A := divide (eta w₁ w₀) z
    let B := divide (nu w₁ w₀) z
    PairBounds cheap side A B ∧ mass B univ = 1 ∧ l1 B = 1 ∧
      13 / 11 < mass A side ∧ l1 A ≤ 3 := by
  dsimp only
  have h := pair hu h₁ h₀
  have h' := h.divide_by h.positive
  have hb : l1 (divide (nu w₁ w₀) (l1 (nu w₁ w₀))) = 1 := by
    rw [l1_divide _ h.positive, div_self h.positive.ne']
  refine ⟨h', (l1_eq_mass h'.nonneg).symm.trans hb, hb, ?_, ?_⟩
  · simpa only [hb, mul_one] using h'.gap
  · simpa only [hb, mul_one] using h'.book.2

end General

/-! ## Sharpness for this transformation

On two bits take the target to be the first bit. Only the full promise
is cheap. The singleton (true, false) is a cylinder fixing both bits.
-/

namespace Sharp

def cheapOnly (T : Finset (Bool × Bool)) : Prop := T = univ

def fiber (i : Bool) : Finset (Bool × Bool) := univ.filter fun x => x.1 = i

def atom : Finset (Bool × Bool) := {(true, false)}

/-- In the order (i,1), (i,0), (¬i,1), (¬i,0), the weights are
    t, 0, -1/2, 1/2 - t. -/
def weights (t : ℝ) (i : Bool) (x : Bool × Bool) : ℝ :=
  if x.1 = i then (if x.2 then t else 0)
  else (if x.2 then -(1 / 2) else 1 / 2 - t)

def A (t : ℝ) := eta (weights t true) (weights t false)
def B (t : ℝ) := nu (weights t true) (weights t false)

theorem fibers : (fiber true)ᶜ = fiber false := by
  ext ⟨i, j⟩
  cases i <;> simp [fiber]

variable {t : ℝ}

theorem valid (ht : 9 / 20 < t) (hu : t < 1 / 2) (i : Bool) :
    Separates cheapOnly (fiber i) (weights t i) := by
  have hp : 0 < t := by linarith
  have hq : 0 < 1 / 2 - t := sub_pos.mpr hu
  constructor
  · cases i <;>
      norm_num [l1, Fintype.sum_prod_type, Fintype.sum_bool, weights, abs_of_pos hp,
        abs_of_pos hq, abs_div] <;> linarith
  · cases i <;>
      simpa [mass, fiber, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, weights] using ht
  · rintro T (rfl : T = univ)
    cases i <;>
      norm_num [mass, Fintype.sum_prod_type, Fintype.sum_bool, weights] <;> linarith

theorem scale (ht : 9 / 20 < t) (hu : t < 1 / 2) (i : Bool) :
    s (weights t i) = 1 / 2 := by
  have hp : 0 ≤ t := by linarith
  have hq : 0 ≤ 1 / 2 - t := (sub_pos.mpr hu).le
  cases i <;>
    norm_num [s, p, mass, Fintype.sum_prod_type, Fintype.sum_bool, posPart, weights,
      max_eq_left hp, max_eq_left hq, max_eq_right (show -(1 / 2 : ℝ) ≤ 0 by norm_num)]

theorem values (ht : 9 / 20 < t) (hu : t < 1 / 2) :
    mass (A t) (fiber true) = 4 * t - 1 / 2 ∧ l1 (A t) = 3 ∧ l1 (B t) = 11 / 10 ∧
    mass (B t) atom = (1 / 2 - t) / 10 ∧ |mass (A t) atom| = 1 - 2 * t := by
  have hp : 0 ≤ t := by linarith
  have hq : 0 ≤ 1 / 2 - t := (sub_pos.mpr hu).le
  have hh : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have ha : A t (true, true) = 2 * t + 1 / 2 ∧ A t (true, false) = 2 * t - 1 ∧
      A t (false, true) = -(2 * t + 1 / 2) ∧ A t (false, false) = -(2 * t - 1) := by
    unfold A eta sigma
    rw [scale ht hu, scale ht hu]
    norm_num [posPart, negPart, weights, max_eq_left hp, max_eq_left hq, max_eq_left hh,
      max_eq_right (neg_nonpos.mpr hp), max_eq_right (sub_nonpos.mpr hu.le),
      max_eq_right (neg_nonpos.mpr hh)]
    exact ⟨by linarith only, by linarith only, by linarith only, by linarith only⟩
  obtain ⟨htt, htf, hft, hff⟩ := ha
  have hb : mass (B t) atom = (1 / 2 - t) / 10 := by
    simp only [B, mass, atom, sum_singleton, nu, rho, scale ht hu]
    norm_num [posPart, negPart, weights, max_eq_left hq, max_eq_right (sub_nonpos.mpr hu.le)]
    linarith only
  have hm (i : Bool) : mass (rho (weights t i)) univ = 11 / 10 := by
    have h := valid ht hu i
    have he := scale ht hu i
    rw [← l1_eq_mass h.rho_nonneg, h.l1_rho, he, h.n_eq]
    unfold s at he
    linarith only [he]
  have ht' : 2 * t - 1 ≤ 0 := by linarith
  refine ⟨?_, ?_, ?_, hb, ?_⟩
  · norm_num [mass, fiber, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, htt, htf]
    linarith only
  · simp only [l1, abs_neg, Fintype.sum_prod_type, Fintype.sum_bool, htt, htf, hft, hff,
      abs_of_nonneg (show 0 ≤ 2 * t + 1 / 2 by linarith), abs_of_nonpos ht']
    linarith only
  · have h₀ := valid ht hu false
    rw [← fibers] at h₀
    have h := pair (show cheapOnly univ from rfl) (valid ht hu true) h₀
    unfold B
    rw [l1_eq_mass h.nonneg, mass_nu, hm, hm]
    norm_num
  · rw [atom, mass, sum_singleton, htf, abs_of_nonpos ht']
    linarith

/-- Every proposed improvement of 13/11 fails for some admissible pair.
The same pair attains 30/11 in variation and 20 on an actual singleton. -/
theorem tight {c : ℝ} (hc : 13 / 11 < c) :
    ∃ t : ℝ, Separates cheapOnly (fiber true) (weights t true) ∧
      Separates cheapOnly (fiber true)ᶜ (weights t false) ∧
      mass (A t) (fiber true) < c * l1 (B t) ∧
      l1 (A t) = 30 / 11 * l1 (B t) ∧ 0 < mass (B t) atom ∧
      |mass (A t) atom| = 20 * mass (B t) atom := by
  have h : 9 / 20 < min (1 / 2 : ℝ) ((c * (11 / 10) + 1 / 2) / 4) :=
    lt_min (by norm_num) (by linarith)
  obtain ⟨t, ht, hb⟩ := exists_between h
  obtain ⟨hu, hc'⟩ := lt_min_iff.mp hb
  obtain ⟨hm, ha, hn, hq, he⟩ := values ht hu
  rw [fibers]
  refine ⟨t, valid ht hu true, valid ht hu false, ?_, ?_, ?_, ?_⟩
  · rw [hm, hn]
    linarith only [hc']
  · rw [ha, hn]
    norm_num
  · rw [hq]
    linarith only [hu]
  · rw [he, hq]
    linarith only

end Sharp

#print axioms Separates.book
#print axioms Separates.sigma_cheap
#print axioms Separates.sigma_any
#print axioms pair
#print axioms PairBounds.book
#print axioms normalized_pair
#print axioms Sharp.tight

end OuterPair
end
