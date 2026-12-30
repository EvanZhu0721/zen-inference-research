import Mathlib.Data.Real.Basic
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The scalar erasure bound and its sharp schedule

Equation numbers refer to §6 of *When is the last answer enough?*
The domain of a shape is the nonnegative half-line. Its values on negative
inputs are immaterial. The scalar argument is independent of the tail model.
-/

noncomputable section
namespace LastBound

open Finset

/-- Normalization, support, and the quotient assertion of (15). -/
structure Profile (f : ℝ → ℝ) : Prop where
  origin : f 0 = 1
  cutoff : ∀ {x : ℝ}, 1 ≤ x → f x = 0
  quotient : ∀ {x y : ℝ}, 0 < x → x ≤ y → y ≤ 1 →
    (1 - f x) / x ≤ (1 - f y) / y

/-- The power upper bound in (15), kept separate from the other inputs. -/
def Ceiling (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄, 0 ≤ x → x ≤ 1 → f x ≤ 1 - x ^ d

/-- The coefficient of f(x) on the right of (19). -/
def coeff (d : ℕ) (t : ℝ) : ℝ := (1 - t ^ (d + 1)) / (1 - t ^ d)

variable {d : ℕ} {f : ℝ → ℝ} {x t : ℝ}

theorem Profile.lower (F : Profile f) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    1 - x ≤ f x := by
  rcases hx.eq_or_lt with e | hp
  · rw [← e, F.origin, sub_zero]
  have h := F.quotient hp h1 le_rfl
  rw [F.cutoff le_rfl, sub_zero, div_one, div_le_iff hp] at h
  linarith

theorem Profile.nonneg (F : Profile f) (hx : 0 ≤ x) : 0 ≤ f x := by
  rcases le_total x 1 with h | h
  · exact (sub_nonneg.mpr h).trans (F.lower hx h)
  · exact (F.cutoff h).ge

theorem Profile.scale (F : Profile f) (ht : 0 < t) (ht1 : t ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - t + t * f x ≤ f (t * x) := by
  rcases hx.eq_or_lt with e | hp
  · rw [← e, mul_zero, F.origin]
    linarith
  have h := F.quotient (mul_pos ht hp) (mul_le_of_le_one_left hx ht1) hx1
  rw [div_le_div_iff (mul_pos ht hp) hp, ← mul_assoc] at h
  linarith [le_of_mul_le_mul_right h hp]

theorem power_gap_pos (hd : 1 ≤ d) (ht : 0 < t) (ht1 : t < 1) :
    0 < 1 - t ^ d := by
  apply sub_pos.mpr
  simpa only [one_pow] using pow_lt_pow_left ht1 ht.le (Nat.one_le_iff_ne_zero.mp hd)

theorem coeff_split (hd : 1 ≤ d) (ht : 0 < t) (ht1 : t < 1) :
    coeff d t = t + (1 - t) / (1 - t ^ d) := by
  unfold coeff
  rw [pow_succ, div_eq_iff (power_gap_pos hd ht ht1).ne', add_mul,
    div_mul_cancel₀ _ (power_gap_pos hd ht ht1).ne']
  ring

private theorem cancel_sum (hd : 1 ≤ d) (ht : 0 < t) (ht1 : t < 1) :
    (1 - t) / (1 - t ^ d) * (∑ i ∈ range d, t ^ i) = 1 := by
  rw [div_mul_eq_mul_div, mul_comm, geom_sum_mul_neg, div_self (power_gap_pos hd ht ht1).ne']

/-- The geometric comparison is strict below t as soon as term i = 1 is present. -/
theorem strict_geometric (hd : 1 < d) (hx : 0 ≤ x) (hxt : x < t) (ht1 : t < 1) :
    1 - x ^ d < (∑ i ∈ range d, t ^ i) * (1 - x) := by
  rw [← geom_sum_mul_neg x d]
  apply mul_lt_mul_of_pos_right _ (sub_pos.mpr (hxt.trans ht1))
  exact sum_lt_sum (fun i _ => pow_le_pow_left hx hxt.le i)
    ⟨1, mem_range.mpr hd, by simpa only [pow_one] using hxt⟩


section Scalar

variable (F : Profile f) (U : Ceiling d f) (hd : 1 ≤ d) (ht : 0 < t) (ht1 : t < 1)

theorem below_strict (hd' : 1 < d) (hx : 0 ≤ x) (hxt : x < t) :
    coeff d t * f x < f (t * x) + t * f (x / t) := by
  have hx1 := (hxt.trans ht1).le
  have hsmall := F.lower (div_nonneg hx ht.le) ((div_le_one ht).mpr hxt.le)
  have hlarge := mul_le_mul_of_nonneg_left hsmall ht.le
  rw [mul_sub, mul_div_cancel₀ _ ht.ne'] at hlarge
  have hgap := div_pos (sub_pos.mpr ht1) (power_gap_pos hd'.le ht ht1)
  have h := mul_lt_mul_of_pos_left ((U hx hx1).trans_lt (strict_geometric hd' hx hxt ht1)) hgap
  rw [← mul_assoc, cancel_sum hd'.le ht ht1, one_mul] at h
  rw [coeff_split hd'.le ht ht1, add_mul]
  linarith only [h, hlarge, F.scale ht ht1.le hx hx1]

theorem linear_value (U₁ : Ceiling 1 f) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    f x = 1 - x := by
  exact le_antisymm (by simpa only [pow_one] using U₁ hx hx1) (F.lower hx hx1)

theorem linear_eq (U₁ : Ceiling 1 f) (hx : 0 ≤ x) (hxt : x ≤ t) :
    coeff 1 t * f x = f (t * x) + t * f (x / t) := by
  have hx1 := hxt.trans ht1.le
  rw [coeff_split le_rfl ht ht1, pow_one, div_self (sub_pos.mpr ht1).ne',
    linear_value F U₁ hx hx1,
    linear_value F U₁ (mul_nonneg ht.le hx) ((mul_le_of_le_one_left hx ht1.le).trans hx1),
    linear_value F U₁ (div_nonneg hx ht.le) ((div_le_one ht).mpr hxt),
    mul_sub t 1 (x / t), mul_div_cancel₀ _ ht.ne']
  ring

theorem above_strict (htx : t < x) (hx1 : x ≤ 1) :
    coeff d t * f x < f (t * x) + t * f (x / t) := by
  have hx := (ht.trans htx).le
  have hpow := pow_lt_pow_left htx ht.le (Nat.one_le_iff_ne_zero.mp hd)
  have hu := (U hx hx1).trans_lt (sub_lt_sub_left hpow 1)
  have h := mul_lt_mul_of_pos_left hu (div_pos (sub_pos.mpr ht1) (power_gap_pos hd ht ht1))
  rw [div_mul_cancel₀ _ (power_gap_pos hd ht ht1).ne'] at h
  rw [coeff_split hd ht ht1, add_mul, F.cutoff ((one_le_div ht).mpr htx.le)]
  linarith only [h, F.scale ht ht1.le hx hx1]

theorem at_pivot :
    coeff d t * f t ≤ f (t * t) + t * f (t / t) := by
  have h := mul_le_mul_of_nonneg_left (U ht.le ht1.le)
    (div_pos (sub_pos.mpr ht1) (power_gap_pos hd ht ht1)).le
  rw [div_mul_cancel₀ _ (power_gap_pos hd ht ht1).ne'] at h
  rw [coeff_split hd ht ht1, add_mul, div_self ht.ne', F.cutoff le_rfl]
  linarith only [h, F.scale ht ht1.le ht.le ht1.le]

theorem pivot_eq_iff :
    coeff d t * f t = f (t * t) + t * f (t / t) ↔
      f t = 1 - t ^ d ∧ f (t ^ 2) = 1 - t ^ (d + 1) := by
  rw [div_self ht.ne', F.cutoff le_rfl, mul_zero, add_zero, ← sq]
  have hc : coeff d t * (1 - t ^ d) = 1 - t ^ (d + 1) :=
    div_mul_cancel₀ _ (power_gap_pos hd ht ht1).ne'
  refine ⟨fun e => ?_, fun h => by rw [h.1, h.2, hc]⟩
  have eq : f t = 1 - t ^ d := by
    apply le_antisymm (U ht.le ht1.le)
    apply le_of_mul_le_mul_left _ (div_pos (sub_pos.mpr ht1) (power_gap_pos hd ht ht1))
    rw [div_mul_cancel₀ _ (power_gap_pos hd ht ht1).ne']
    rw [coeff_split hd ht ht1, add_mul, sq] at e
    linarith only [e, F.scale ht ht1.le ht.le ht1.le]
  exact ⟨eq, by rw [← e, eq, hc]⟩

/-- Equation (19) on the entire nonnegative half-line. -/
theorem bound19 (hx : 0 ≤ x) :
    coeff d t * f x ≤ f (t * x) + t * f (x / t) := by
  rcases le_total x 1 with hx1 | hx1
  · rcases lt_trichotomy x t with h | rfl | h
    · rcases hd.eq_or_lt with e | h'
      · subst d
        exact (linear_eq F ht ht1 U hx h.le).le
      · exact (below_strict F U ht ht1 h' hx h).le
    · exact at_pivot F U hd ht ht1
    · exact (above_strict F U hd ht ht1 h hx1).le
  · rw [F.cutoff hx1, mul_zero, F.cutoff ((one_le_div ht).mpr (ht1.le.trans hx1)),
      mul_zero, add_zero]
    exact F.nonneg (mul_nonneg ht.le hx)

/-- All equality cases, including the support boundary and d = 1. -/
theorem bound19_eq_iff (hx : 0 ≤ x) :
    coeff d t * f x = f (t * x) + t * f (x / t) ↔
      (d = 1 ∧ x < t) ∨
      (x = t ∧ f t = 1 - t ^ d ∧ f (t ^ 2) = 1 - t ^ (d + 1)) ∨
      1 ≤ t * x := by
  rcases le_total x 1 with hx1 | hx1
  · have htx := (mul_le_of_le_one_right ht.le hx1).trans_lt ht1
    rw [or_iff_left (not_le_of_gt htx)]
    rcases lt_trichotomy x t with h | rfl | h
    · rw [and_iff_left h, or_iff_left (fun a => h.ne a.1)]
      rcases hd.eq_or_lt with e | h'
      · subst d
        exact iff_of_true (linear_eq F ht ht1 U hx h.le) rfl
      · exact iff_of_false (below_strict F U ht ht1 h' hx h).ne h'.ne'
    · simpa using pivot_eq_iff F U hd ht ht1
    · exact iff_of_false (above_strict F U hd ht ht1 h hx1).ne
        (fun a => a.elim (fun b => (not_le_of_gt h) b.2.le) (fun b => h.ne' b.1))
  · have h := ht1.trans_le hx1
    rw [or_iff_right (fun a => (not_le_of_gt h) a.2.le), or_iff_right (fun a => h.ne' a.1),
      F.cutoff hx1, mul_zero, F.cutoff ((one_le_div ht).mpr h.le), mul_zero, add_zero]
    refine ⟨fun e => ?_, fun h' => (F.cutoff h').symm⟩
    by_contra hn
    have hlt := lt_of_not_ge hn
    exact (not_le_of_gt (sub_pos.mpr hlt)) ((F.lower (mul_nonneg ht.le hx) hlt.le).trans e.ge)

end Scalar


/-! ## The probabilities in Theorem 2 -/

def odds (p : ℝ) : ℝ := p / (1 - p)

def invOdds (p : ℝ) : ℝ := (1 - p) / p

def B (p : ℝ) (n : ℕ) : ℝ :=
  p + (2 * p - 1) / (odds p ^ (2 ^ n : ℕ) - 1)

variable {p : ℝ}

theorem invOdds_range (hp : 1 / 2 < p) (hp1 : p < 1) :
    0 < invOdds p ∧ invOdds p < 1 := by
  have h : 0 < p := by linarith
  exact ⟨div_pos (sub_pos.mpr hp1) h, (div_lt_one h).mpr (by linarith)⟩

theorem odds_power (hp : 1 / 2 < p) (hp1 : p < 1) (hd : 1 ≤ d) :
    1 < odds p ^ d ∧ odds p ^ d = (invOdds p ^ d)⁻¹ := by
  have h : 1 < odds p := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  refine ⟨one_lt_pow h (Nat.one_le_iff_ne_zero.mp hd), ?_⟩
  rw [← inv_pow, invOdds, inv_div, odds]

theorem coeff_odds (hp : 1 / 2 < p) (hp1 : p < 1) (hd : 1 ≤ d) :
    p * coeff d (invOdds p) = p + (2 * p - 1) / (odds p ^ d - 1) := by
  obtain ⟨ht, ht1⟩ := invOdds_range hp hp1
  have hpow := (power_gap_pos hd ht ht1).ne'
  have hpos := (pow_pos ht d).ne'
  have hpt : p * invOdds p = 1 - p := mul_div_cancel₀ _ (by linarith : p ≠ 0)
  have hden := (sub_pos.mpr (odds_power hp hp1 hd).1).ne'
  have hfrac : (2 * p - 1) / (odds p ^ d - 1) =
      (2 * p - 1) * invOdds p ^ d / (1 - invOdds p ^ d) := by
    rw [div_eq_div_iff hden hpow, (odds_power hp hp1 hd).2, mul_sub _ _ 1,
      mul_one, mul_sub, mul_one, mul_assoc (2 * p - 1), mul_inv_cancel hpos]
    ring
  rw [hfrac, coeff, pow_succ', ← mul_div_assoc, mul_sub p 1, mul_one, ← mul_assoc,
    hpt, div_eq_iff hpow, add_mul, div_mul_cancel₀ _ hpow]
  ring

theorem coeff_B (hp : 1 / 2 < p) (hp1 : p < 1) (n : ℕ) :
    p * coeff (2 ^ n) (invOdds p) = B p n :=
  coeff_odds hp hp1 (Nat.one_le_iff_ne_zero.mpr (by positivity))

/-! ## A literal implementation of (8)

A letter consists of the probability P in the first column and a Boolean
(true for 1). The second column has probability 1 - P of 1.
-/

abbrev Word := List (ℝ × Bool)

def Valid (z : Word) : Prop :=
  ∀ l ∈ z, 1 / 2 ≤ l.1 ∧ l.1 ≤ 1

def R : Word → ℝ → ℝ → ℝ
  | [], a, b => if a ≤ b then 0 else a - b
  | (P, bit) :: z, a, b =>
    if a ≤ b then 0 else
    if bit then R z (a * P) (b * (1 - P)) - R z (b * P) (a * (1 - P))
    else R z (a * (1 - P)) (b * P)

variable {a b : ℝ} {z : Word}

theorem R_zero (z : Word) (hab : a ≤ b) : R z a b = 0 := by
  cases z with
  | nil => simp only [R, if_pos hab]
  | cons l z => cases l; simp only [R, if_pos hab]

/-- Probability of 1 with prescribed inverse odds. -/
def prob (t : ℝ) : ℝ := 1 / (1 + t)

theorem prob_pos (ht : 0 < t) : 0 < prob t := by
  unfold prob
  positivity

theorem prob_complement (ht : 0 < t) : 1 - prob t = prob t * t := by
  unfold prob
  field_simp

theorem prob_odds (ht : 0 < t) : odds (prob t) = t⁻¹ := by
  rw [odds, prob_complement ht, ← div_div, div_self (prob_pos ht).ne', one_div]

def stair : ℝ → ℕ → Word
  | _, 0 => []
  | t, n + 1 => (prob t, true) :: stair (t ^ 2) n

def amplitude : ℝ → ℕ → ℝ
  | _, 0 => 1
  | t, n + 1 => prob t * amplitude (t ^ 2) n

theorem stair_length (t : ℝ) (n : ℕ) : (stair t n).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [stair, List.length_cons, ih]

theorem stair_odds (ht : 0 < t) (n i : ℕ) (hi : i < n) :
    ((stair t n)[i]'(by rw [stair_length]; exact hi)).2 = true ∧
    odds ((stair t n)[i]'(by rw [stair_length]; exact hi)).1 = (t⁻¹) ^ (2 ^ i : ℕ) := by
  induction n generalizing t i with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    cases i with
    | zero => simp [stair, prob_odds ht]
    | succ i =>
      rw [pow_succ' (2 : ℕ) i, pow_mul, inv_pow]
      simpa only [stair, List.getElem_cons_succ] using
        ih (pow_pos ht 2) i (Nat.lt_of_succ_lt_succ hi)

theorem amplitude_pos (ht : 0 < t) (n : ℕ) : 0 < amplitude t n := by
  induction n generalizing t with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos (prob_pos ht) (ih (pow_pos ht 2))


theorem stair_valid (ht : 0 < t) (ht1 : t < 1) (n : ℕ) : Valid (stair t n) := by
  induction n generalizing t with
  | zero => simp [Valid, stair]
  | succ n ih =>
    intro l hl
    rw [stair, List.mem_cons] at hl
    rcases hl with rfl | hl
    · change 1 / 2 ≤ prob t ∧ prob t ≤ 1
      have hden : 0 < 1 + t := by linarith
      exact ⟨(div_le_div_iff (by norm_num : (0:ℝ) < 2) hden).mpr (by linarith),
        (div_le_one hden).mpr (by linarith)⟩
    · exact ih (pow_pos ht 2) (by simpa using pow_lt_pow_left ht1 ht.le (by decide : 2 ≠ 0)) l hl

private theorem slope_step (t : ℝ) (n : ℕ) :
    (t ^ 2) ^ (2 ^ n - 1 : ℕ) * t = t ^ (2 ^ (n + 1) - 1 : ℕ) := by
  rw [← pow_mul, ← pow_succ, pow_succ (2 : ℕ) n]
  have h : 0 < (2 : ℕ) ^ n := by positivity
  congr 1
  omega

/-- All subtractions in the 1-branch of (8) vanish on this cone. -/
theorem stair_affine (ht : 0 < t) (ht1 : t < 1) (n : ℕ)
    (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a * t) :
    R (stair t n) a b = amplitude t n * (a - t ^ (2 ^ n - 1 : ℕ) * b) := by
  have hlt := hba.trans_lt (mul_lt_of_lt_one_right ha ht1)
  induction n generalizing a b t with
  | zero => simp [stair, amplitude, R, not_le_of_gt hlt]
  | succ n ih =>
    have hp := prob_pos ht
    have hsub : b * prob t ≤ a * (1 - prob t) := by
      rw [prob_complement ht, mul_comm (prob t), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hba hp.le
    have hnext : b * (1 - prob t) ≤ a * prob t * t ^ 2 := by
      rw [prob_complement ht]
      apply (mul_le_mul_of_nonneg_right hba (mul_pos hp ht).le).trans
      exact le_of_eq (by ring)
    have ht2 : t ^ 2 < 1 := by simpa using pow_lt_pow_left ht1 ht.le (by decide : 2 ≠ 0)
    have ha' := mul_pos ha hp
    have hb' : 0 ≤ b * (1 - prob t) := by
      rw [prob_complement ht]
      exact mul_nonneg hb (mul_pos hp ht).le
    rw [stair, amplitude, R, if_neg (not_le_of_gt hlt), if_pos rfl, R_zero _ hsub, sub_zero,
      ih (pow_pos ht 2) ht2 ha' hb' hnext (hnext.trans_lt (mul_lt_of_lt_one_right ha' ht2)),
      prob_complement ht, ← slope_step t n]
    ring

theorem stair_unit (ht : 0 < t) (ht1 : t < 1) (n : ℕ) (hx : 0 ≤ x) (hxt : x ≤ t) :
    R (stair t n) 1 x / amplitude t n = 1 - t ^ (2 ^ n - 1 : ℕ) * x := by
  rw [stair_affine ht ht1 n zero_lt_one hx (by simpa using hxt),
    mul_div_cancel_left₀ _ (amplitude_pos ht n).ne']

private theorem slope_pivot (t : ℝ) (n : ℕ) :
    t ^ (2 ^ n - 1 : ℕ) * t = t ^ (2 ^ n : ℕ) := by
  rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]

/-- The four terms of (12) at b = a t, with t = (1-p)/p. -/
theorem stair_demands (hp : 1 / 2 < p) (hp1 : p < 1) (n : ℕ)
    (ha : 0 < a) (hba : b = a * invOdds p) :
    let t := invOdds p
    let z := stair t n
    let A := amplitude t n
    R z a b = a * A * (1 - t ^ (2 ^ n : ℕ)) ∧
    R z (a*p) (b*(1-p)) = a * p * A * (1 - t ^ (2 ^ n + 1 : ℕ)) ∧
    R z (a*(1-p)) (b*p) = 0 ∧ R z (b*p) (a*(1-p)) = 0 := by
  dsimp only
  obtain ⟨ht, ht1⟩ := invOdds_range hp hp1
  have hp0 : 0 < p := by linarith
  have hq : 1 - p = p * invOdds p := (mul_div_cancel₀ _ hp0.ne').symm
  have he : b * p = a * (1 - p) := by rw [hba, hq]; ring
  refine ⟨?_, ?_, R_zero _ he.ge, R_zero _ he.le⟩
  · rw [stair_affine ht ht1 n ha (by rw [hba]; exact (mul_pos ha ht).le) hba.le, hba,
      ← slope_pivot (invOdds p) n]
    ring
  · have hratio : b * (1 - p) = a * p * invOdds p * invOdds p := by rw [hba, hq]; ring
    have hpos := mul_pos (mul_pos ha hp0) ht
    rw [hratio, stair_affine ht ht1 n (mul_pos ha hp0) (mul_pos hpos ht).le
      (mul_le_of_le_one_right hpos.le ht1.le), pow_succ (invOdds p) (2 ^ n),
      ← slope_pivot (invOdds p) n]
    ring

/-- For the actual first bit (p, 1-p), (13) is exactly (2) when e < 1.
The scalar c can in particular be e/(1-e). -/
theorem sharp_iff (hp : 1 / 2 < p) (hp1 : p < 1) (n : ℕ) (c : ℝ) :
    let q := 1 - p
    let z := stair (invOdds p) n
    c * R z p q ≤ R z (p*p) (q*q) + R z (p*q) (q*p) + R z (q*p) (p*q) ↔
      c ≤ B p n := by
  dsimp only
  have hp0 : 0 < p := by linarith
  obtain ⟨ht, ht1⟩ := invOdds_range hp hp1
  obtain ⟨hD, hH, hL, hV⟩ := stair_demands hp hp1 n hp0
    (show 1 - p = p * invOdds p from (mul_div_cancel₀ _ hp0.ne').symm)
  have hd : 1 ≤ (2 : ℕ) ^ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hg := power_gap_pos hd ht ht1
  have hm := mul_pos hp0 (amplitude_pos ht n)
  rw [hD, hH, hL, hV, add_zero, add_zero, ← coeff_B hp hp1, coeff,
    ← mul_div_assoc, le_div_iff hg]
  convert mul_le_mul_iff_of_pos_left hm using 1
  ring_nf


/-! ## An algebraic route to the power bound in (15)

A test consists of ordered, nonoverlapping intervals [a,b] with a > 0.
A single interval charges f(a) - (a/b) f(b). Concatenation discounts
all later charges by the product of earlier endpoint ratios. The indices
record the left endpoint, right endpoint, total discount and charge
functional. No integral or probability law occurs in this argument.
-/

def Decreasing (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → f y ≤ f x

abbrev Charge := (ℝ → ℝ) → ℝ

inductive Test : ℝ → ℝ → ℝ → Charge → Prop
  | single {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      Test a b (a / b) (fun f => f a - (a / b) * f b)
  | join {a b c e r s : ℝ} {G H : Charge} (left : Test a b r G)
      (right : Test c e s H) (gap : b ≤ c) :
      Test a e (r * s) (fun f => G f + r * H f)

def Controlled (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃a b r : ℝ⦄ ⦃G : Charge⦄, Test a b r G → G f ≤ 1 - r ^ d

structure Geometry (a b r : ℝ) : Prop where
  start : 0 < a
  ordered : a ≤ b
  pos : 0 < r
  small : r ≤ 1
  span : a ≤ b * r

variable {c e r s : ℝ} {G H : Charge}

theorem Test.geometry (T : Test a b r G) : Geometry a b r := by
  induction T with
  | @single a b ha hab =>
    have hb := ha.trans_le hab
    exact ⟨ha, hab, div_pos ha hb, (div_le_one hb).mpr hab, (mul_div_cancel₀ _ hb.ne').ge⟩
  | @join a b c e r s _ _ _ _ gap l h =>
    refine ⟨l.start, l.ordered.trans (gap.trans h.ordered), mul_pos l.pos h.pos,
      (mul_le_of_le_one_right l.pos.le h.small).trans l.small, ?_⟩
    rw [mul_comm r s, ← mul_assoc]
    exact l.span.trans (mul_le_mul_of_nonneg_right (gap.trans h.span) l.pos.le)

theorem Test.charges (T : Test a b r G) (F : Profile f) (M : Decreasing f) :
    0 ≤ G f ∧ G f ≤ f a - r * f b := by
  induction T with
  | @single a b ha hab =>
    have hb := ha.trans_le hab
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left (F.nonneg hb.le)
      ((div_le_one hb).mpr hab)).trans (M ha.le hab)), le_rfl⟩
  | @join a b c e r s G H L _ gap l h =>
    have g := L.geometry
    have hm := M (g.start.le.trans g.ordered) gap
    refine ⟨add_nonneg l.1 (mul_nonneg g.pos.le h.1), ?_⟩
    change G f + r * H f ≤ _
    linarith only [l.2, mul_le_mul_of_nonneg_left (h.2.trans (sub_le_sub_right hm _)) g.pos.le]

/-- Clipping at the support boundary can only increase the discount and
the charge. This lets reflected intervals extend beyond the support. -/
theorem Test.clip (T : Test a b r G) (F : Profile f) (M : Decreasing f) :
    ∃ s H, Test (min a 1) (min b 1) s H ∧ r ≤ s ∧ G f ≤ H f := by
  induction T with
  | @single a b ha hab =>
    refine ⟨_, _, Test.single (lt_min ha zero_lt_one) (min_le_min_right 1 hab), ?_, ?_⟩
    · rcases le_total b 1 with h | h
      · rw [min_eq_left h, min_eq_left (hab.trans h)]
      · rw [min_eq_right h, div_one]
        exact le_min (div_le_self ha.le h) ((div_le_one (ha.trans_le hab)).mpr hab)
    · dsimp only
      rcases le_total b 1 with h | h
      · rw [min_eq_left h, min_eq_left (hab.trans h)]
      · rw [min_eq_right h, F.cutoff h, F.cutoff le_rfl, mul_zero, mul_zero, sub_zero, sub_zero]
        exact M (lt_min ha zero_lt_one).le (min_le_left _ _)
  | @join a b c e r s G H _ R gap l h =>
    obtain ⟨r', G', L', hr, hg⟩ := l
    obtain ⟨s', H', R', hs, hh⟩ := h
    exact ⟨_, _, Test.join L' R' (min_le_min_right 1 gap),
      mul_le_mul hr hs R.geometry.pos.le L'.geometry.pos.le,
      add_le_add hg (mul_le_mul hr hh (R.charges F M).1 L'.geometry.pos.le)⟩

theorem Controlled.ceiling (C : Controlled d f) (F : Profile f) (hd : 1 ≤ d) :
    Ceiling d f := by
  intro x hx hx1
  rcases hx.eq_or_lt with e | hp
  · rw [← e, F.origin, zero_pow (Nat.one_le_iff_ne_zero.mp hd), sub_zero]
  · simpa only [div_one, F.cutoff le_rfl, mul_zero, sub_zero] using C (Test.single hp hx1)

theorem Controlled.weaken (C : Controlled d f) :
    Controlled (d * 2) f := by
  intro a b r G T
  apply (C T).trans
  rw [pow_mul, sq]
  have g := T.geometry
  have h : r ^ d ≤ 1 := by simpa using pow_le_pow_left g.pos.le g.small d
  exact sub_le_sub_left (mul_le_of_le_one_right (pow_pos g.pos d).le h) 1

/-- Shape of the empty suffix. -/
def initial (x : ℝ) : ℝ := if 1 ≤ x then 0 else 1 - x

theorem initial_profile : Profile initial := by
  refine ⟨by simp [initial], fun h => if_pos h, ?_⟩
  intro x y hx hxy hy
  have val : ∀ {u : ℝ}, u ≤ 1 → initial u = 1 - u := by
    intro u hu
    rcases hu.eq_or_lt with rfl | h
    · simp [initial]
    · exact if_neg (not_le_of_gt h)
  rw [val (hxy.trans hy), val hy, sub_sub_cancel, sub_sub_cancel, div_self hx.ne',
    div_self (hx.trans_le hxy).ne']

theorem initial_decreasing : Decreasing initial := by
  intro x y hx hxy
  rcases lt_or_ge y 1 with h | h
  · simp only [initial, if_neg (not_le_of_gt h), if_neg (not_le_of_gt (hxy.trans_lt h))]
    exact sub_le_sub_left hxy 1
  · rw [initial_profile.cutoff h]
    exact initial_profile.nonneg hx

theorem initial_controlled (hd : 1 ≤ d) : Controlled d initial := by
  intro a b r G T
  have h1 : G initial ≤ 1 - r := by
    induction T with
    | @single a b ha hab =>
      have hb := ha.trans_le hab
      change initial a - a / b * initial b ≤ 1 - a / b
      rcases lt_or_ge a 1 with h | h
      · rw [show initial a = 1 - a from if_neg (not_le_of_gt h)]
        rcases lt_or_ge b 1 with h' | h'
        · rw [show initial b = 1 - b from if_neg (not_le_of_gt h'), mul_sub, mul_one,
            div_mul_cancel₀ _ hb.ne']
          linarith
        · rw [initial_profile.cutoff h', mul_zero, sub_zero]
          exact sub_le_sub_left (div_le_self ha.le h') _
      · rw [initial_profile.cutoff h, initial_profile.cutoff (h.trans hab), mul_zero, sub_zero]
        exact sub_nonneg.mpr ((div_le_one hb).mpr hab)
    | @join a b _ _ r s G H L _ _ l h =>
      change G initial + r * H initial ≤ _
      linarith only [l, mul_le_mul_of_nonneg_left h L.geometry.pos.le]
  exact h1.trans (sub_le_sub_left (pow_le_of_le_one T.geometry.pos.le T.geometry.small
    (Nat.one_le_iff_ne_zero.mp hd)) 1)


/-- Equation (16), including both endpoints. At x = 0 the multiplier
annuls the entire second term. -/
def folded (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 1 ≤ x then 0 else f (t * x) - x * f (t / x)

theorem folded_on (t : ℝ) (f : ℝ → ℝ) (hx : x ≤ 1) :
    folded t f x = f (t * x) - x * f (t / x) := by
  rcases hx.eq_or_lt with rfl | h
  · simp [folded]
  · exact if_neg (not_le_of_gt h)

theorem folded_profile (F : Profile f) (M : Decreasing f) (ht : 0 < t) (ht1 : t ≤ 1) :
    Profile (folded t f) := by
  refine ⟨by simp [folded, F.origin], fun h => if_pos h, ?_⟩
  intro x y hx hxy hy
  have hy0 := hx.trans_le hxy
  have h : ∀ {u : ℝ}, 0 < u → u ≤ 1 →
      (1 - folded t f u) / u = t * ((1 - f (t*u)) / (t*u)) + f (t/u) := by
    intro u hu hu1
    rw [folded_on t f hu1]
    field_simp
    ring
  rw [h hx (hxy.trans hy), h hy0 hy]
  exact add_le_add (mul_le_mul_of_nonneg_left (F.quotient (mul_pos ht hx)
    (mul_le_mul_of_nonneg_left hxy ht.le) ((mul_le_of_le_one_right ht.le hy).trans ht1)) ht.le)
    (M (div_pos ht hy0).le (div_le_div_of_nonneg_left ht.le hx hxy))

theorem folded_decreasing (F : Profile f) (M : Decreasing f) (ht : 0 < t) (ht1 : t ≤ 1) :
    Decreasing (folded t f) := by
  intro x y hx hxy
  have P := folded_profile F M ht ht1
  rcases lt_or_ge y 1 with h | h
  · rw [folded_on t f h.le, folded_on t f (hxy.trans h.le)]
    apply sub_le_sub (M (mul_nonneg ht.le hx) (mul_le_mul_of_nonneg_left hxy ht.le))
    rcases hx.eq_or_lt with e | hp
    · rw [← e, zero_mul]
      exact mul_nonneg (hx.trans hxy) (F.nonneg (div_nonneg ht.le (hx.trans hxy)))
    · exact mul_le_mul hxy (M (div_pos ht (hp.trans_le hxy)).le
        (div_le_div_of_nonneg_left ht.le hp hxy)) (F.nonneg (div_pos ht hp).le) (hx.trans hxy)
  · rw [P.cutoff h]
    exact P.nonneg hx

/-- Correcting the charge at its final endpoint makes the reflected
errors superadditive. This is the only estimate needed at a join. -/
private theorem corrected_join {u v X Y : ℝ} (hs : s ≤ 1) (h : X ≤ v - r * u) :
    (X - (1 - r) * u) + (Y - (1 - s) * v) ≤
      Y + s * X - (1 - r*s) * u := by
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs)]

/-- A test below one pulls back to its scaled copy and its reversed
reciprocal copy. The endpoint correction compensates for the factor x
in (16). Keeping the factor b here is essential at a join. -/
theorem Test.pull (T : Test a b r G) (F : Profile f) (M : Decreasing f)
    (ht : 0 < t) (hb : b ≤ 1) :
    ∃ L R, Test (t*a) (t*b) r L ∧ Test (t/b) (t/a) r R ∧
      0 ≤ R f - (1-r) * f (t/a) ∧
      G (folded t f) ≤ L f + (b*r) * (R f - (1-r) * f (t/a)) := by
  induction T with
  | @single a b ha hab =>
    have hb0 := ha.trans_le hab
    have rev := div_le_div_of_nonneg_left ht.le ha hab
    have l := Test.single (mul_pos ht ha) (mul_le_mul_of_nonneg_left hab ht.le)
    have h := Test.single (div_pos ht hb0) rev
    rw [mul_div_mul_left _ _ ht.ne'] at l
    rw [show t/b / (t/a) = a/b by field_simp; ring] at h
    refine ⟨_, _, l, h, ?_, ?_⟩
    · dsimp only
      linarith only [M (div_pos ht hb0).le rev]
    · dsimp only
      rw [folded_on t f (hab.trans hb), folded_on t f hb, mul_div_cancel₀ _ hb0.ne',
        mul_sub (a/b), ← mul_assoc (a/b) b, div_mul_cancel₀ _ hb0.ne']
      exact le_of_eq (by ring)
  | @join a b c e r s G H U V gap left right =>
    have u := U.geometry
    have v := V.geometry
    have hb0 := u.start.trans_le u.ordered
    obtain ⟨L, R, Tl, Tr, nr, gl⟩ := left (gap.trans (v.ordered.trans hb))
    obtain ⟨P, Q, Tp, Tq, nq, gh⟩ := right hb
    have shift := mul_le_mul_of_nonneg_left gap ht.le
    have flip := div_le_div_of_nonneg_left ht.le hb0 gap
    have corr := corrected_join (Y := Q f) v.small
      ((Tr.charges F M).2.trans (sub_le_sub_right (M (div_pos ht v.start).le flip) _))
    have disc : b * r ≤ e * (r*s) := by
      rw [mul_comm r s, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (gap.trans v.span) u.pos.le
    have rev := Tq.join Tr flip
    rw [mul_comm s r] at rev
    refine ⟨_, _, Tl.join Tp shift, rev, (add_nonneg nr nq).trans corr, ?_⟩
    dsimp only
    have he := v.start.trans_le v.ordered
    apply (add_le_add gl (mul_le_mul_of_nonneg_left gh u.pos.le)).trans
    apply le_trans _ (add_le_add_left
      (mul_le_mul_of_nonneg_left corr (mul_pos he (mul_pos u.pos v.pos)).le) _)
    linarith only [mul_le_mul_of_nonneg_right disc nr]

theorem folded_controlled (C : Controlled d f) (F : Profile f) (M : Decreasing f)
    (ht : 0 < t) (ht1 : t ≤ 1) : Controlled (d * 2) (folded t f) := by
  intro a b r G T
  obtain ⟨s, H, S, hrs, hG⟩ := T.clip (folded_profile F M ht ht1) (folded_decreasing F M ht ht1)
  have hb := min_le_right b (1 : ℝ)
  obtain ⟨L, R, Tl, Tr, hn, hH⟩ := S.pull F M ht hb
  have hp := S.geometry.start.trans_le S.geometry.ordered
  have hgap : t * min b 1 ≤ t / min b 1 :=
    (mul_le_of_le_one_right ht.le hb).trans (le_div_self ht.le hp hb)
  have h := C (Tl.join Tr hgap)
  rw [← sq, ← pow_mul, Nat.mul_comm 2 d] at h
  apply hG.trans
  apply hH.trans
  apply le_trans _ (h.trans (sub_le_sub_left (pow_le_pow_left T.geometry.pos.le hrs _) 1))
  apply add_le_add_left
  have g := S.geometry
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left g.pos.le hb) hn).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _
      (mul_nonneg (sub_nonneg.mpr g.small) (F.nonneg (div_pos ht g.start).le))) g.pos.le)


/-! ## Normalization of arbitrary binary tails

The representation is a two-mass statement. No homogeneity of R or
normalization of a word is assumed in the final theorems.
-/

def Represents (z : Word) (A h : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, 0 < a → 0 ≤ b → R z a b = a * A * f (b / (a*h))

variable {A h : ℝ}

theorem empty_rep : Represents [] 1 1 initial := by
  intro a b ha _
  simp only [R, mul_one, initial, one_le_div ha]
  split
  · rw [mul_zero]
  · rw [mul_sub, mul_one, mul_div_cancel₀ _ ha.ne']

theorem Represents.low (W : Represents z A h f) (F : Profile f)
    (hh : 0 < h) (hh1 : h ≤ 1) (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    Represents ((p, false) :: z) ((1-p)*A) (invOdds p * h) f := by
  intro a b ha hb
  have hp0 : 0 < p := by linarith
  have hq := sub_pos.mpr hp1
  have hinv : 0 < invOdds p := div_pos hq hp0
  have hinv1 : invOdds p ≤ 1 := (div_le_one hp0).mpr (by linarith)
  rw [R]
  split
  · next hab =>
      have hc : 1 ≤ b / (a * (invOdds p * h)) :=
        (one_le_div (mul_pos ha (mul_pos hinv hh))).mpr
          ((mul_le_of_le_one_right ha.le
            ((mul_le_of_le_one_right hinv.le hh1).trans hinv1)).trans hab)
      rw [F.cutoff hc, mul_zero]
  · rw [if_false, W (mul_pos ha hq) (mul_nonneg hb hp0.le)]
    have hi : b * p / (a * (1-p) * h) = b / (a * (invOdds p * h)) := by
      unfold invOdds
      rw [div_mul_eq_mul_div, ← mul_div_assoc, div_div_eq_mul_div, ← mul_assoc]
    rw [hi, mul_assoc a (1-p)]

theorem perfect_low (z : Word) : Represents ((1, false) :: z) 0 1 initial := by
  intro a b _ hb
  simp only [R, Bool.false_eq_true, if_false, sub_self, mul_zero, mul_one, zero_mul,
    R_zero z hb, ite_self]

/-- Before rescaling, every high letter is a fold, even at s = 0 or s ≥ 1. -/
theorem Represents.high (W : Represents z A h f) (hh : 0 < h)
    (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    Represents ((p, true) :: z) (p*A) 1 (folded ((1-p)/(p*h)) f) := by
  intro a b ha hb
  have hp0 : 0 < p := by linarith
  have hq := sub_nonneg.mpr hp1
  simp only [R, mul_one, folded, one_le_div ha, if_true]
  split
  · rw [mul_zero]
  · rw [W (mul_pos ha hp0) (mul_nonneg hb hq)]
    have hi : b * (1-p) / (a*p*h) = (1-p)/(p*h) * (b/a) := by
      field_simp
      ring
    rw [hi]
    rcases hb.eq_or_lt with e | hb0
    · rw [← e, zero_mul, R_zero z (mul_nonneg ha.le hq), zero_div, zero_mul,
        sub_zero, sub_zero, mul_assoc a p]
    · have hj : a * (1-p) / (b*p*h) = (1-p)/(p*h) / (b/a) := by
        field_simp
        ring
      rw [W (mul_pos hb0 hp0) (mul_nonneg ha.le hq), hj, mul_sub, ← mul_assoc _ (b/a),
        mul_right_comm a (p*A) (b/a), mul_div_cancel₀ _ ha.ne', mul_assoc a p, mul_assoc b p]

theorem folded_reset (F : Profile f) : folded 0 f = initial := by
  funext x
  simp [folded, initial, F.origin]

theorem folded_rescale (F : Profile f) (ht : 1 ≤ t) (hx : 0 ≤ x) :
    folded t f x = f (t*x) := by
  rcases lt_or_ge x 1 with h | h
  · rw [folded_on t f h.le]
    rcases hx.eq_or_lt with e | hp
    · rw [← e, zero_mul, sub_zero]
    · rw [F.cutoff ((one_le_div hp).mpr (h.le.trans ht)), mul_zero, sub_zero]
  · rw [folded, if_pos h, F.cutoff (ht.trans (le_mul_of_one_le_right (zero_le_one.trans ht) h))]

theorem Represents.rescale (W : Represents z A 1 (folded t f)) (F : Profile f)
    (ht : 1 ≤ t) : Represents z A t⁻¹ f := by
  intro a b ha hb
  rw [W ha hb, mul_one, folded_rescale F ht (div_nonneg hb ha.le),
    div_mul_eq_div_div, div_inv_eq_mul, mul_comm (b/a)]

/-- The zero function is represented by A = 0. The shape itself stays
normalized, so no division by a zero amplitude is needed. -/
theorem normalize (V : Valid z) :
    ∃ A h f, 0 ≤ A ∧ 0 < h ∧ h ≤ 1 ∧ Represents z A h f ∧
      Profile f ∧ Decreasing f ∧ Controlled (2 ^ z.length) f := by
  induction z with
  | nil =>
    exact ⟨1, 1, initial, zero_le_one, zero_lt_one, le_rfl, empty_rep, initial_profile,
      initial_decreasing, initial_controlled le_rfl⟩
  | cons l z ih =>
    obtain ⟨p, bit⟩ := l
    obtain ⟨hp, hp1⟩ := V (p, bit) (List.mem_cons_self ..)
    change 1 / 2 ≤ p at hp
    change p ≤ 1 at hp1
    have hp0 : 0 < p := by linarith
    obtain ⟨A, h, f, hA, hh, hh1, W, F, M, C⟩ := ih
      (fun u hu => V u (List.mem_cons_of_mem _ hu))
    rw [List.length_cons, pow_succ]
    have hd : 1 ≤ (2 : ℕ) ^ z.length * 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    cases bit with
    | false =>
      rcases hp1.eq_or_lt with rfl | hp'
      · exact ⟨0, 1, initial, le_rfl, zero_lt_one, le_rfl, perfect_low z,
          initial_profile, initial_decreasing, initial_controlled hd⟩
      · have hi : 0 < invOdds p := div_pos (sub_pos.mpr hp') hp0
        have hi1 : invOdds p ≤ 1 := (div_le_one hp0).mpr (by linarith)
        exact ⟨_, _, _, mul_nonneg (sub_nonneg.mpr hp1) hA, mul_pos hi hh,
          (mul_le_of_le_one_right hi.le hh1).trans hi1, W.low F hh hh1 hp hp', F, M, C.weaken⟩
    | true =>
      have wh := W.high hh hp hp1
      have hA' := mul_nonneg hp0.le hA
      have hs := div_nonneg (sub_nonneg.mpr hp1) (mul_pos hp0 hh).le
      rcases hs.eq_or_lt with h0 | hs'
      · rw [← h0, folded_reset F] at wh
        exact ⟨_, 1, initial, hA', zero_lt_one, le_rfl, wh,
          initial_profile, initial_decreasing, initial_controlled hd⟩
      rcases le_total ((1-p)/(p*h)) 1 with h1 | h1
      · exact ⟨_, 1, _, hA', zero_lt_one, le_rfl, wh, folded_profile F M hs' h1,
          folded_decreasing F M hs' h1, folded_controlled C F M hs' h1⟩
      · exact ⟨_, _, _, hA', inv_pos.mpr hs', by rw [← one_div, div_le_one hs']; exact h1,
          wh.rescale F h1, F, M, C.weaken⟩

/-- Both assertions of (15) and the normalization that connects them to (8). -/
theorem shape15 (V : Valid z) :
    ∃ A h f, 0 ≤ A ∧ 0 < h ∧ h ≤ 1 ∧ Represents z A h f ∧
      Profile f ∧ Decreasing f ∧ Ceiling (2 ^ z.length) f ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 - x ≤ f x := by
  obtain ⟨A, h, f, hA, hh, hh1, W, F, M, C⟩ := normalize V
  exact ⟨A, h, f, hA, hh, hh1, W, F, M, C.ceiling F
    (Nat.one_le_iff_ne_zero.mpr (by positivity)), fun _ => F.lower⟩


/-! ## From the scalar inequality back to (12)–(14) -/

theorem R_nonneg (V : Valid z) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ R z a b := by
  rcases ha.eq_or_lt with e | hp
  · rw [← e, R_zero _ hb]
  obtain ⟨A, h, f, hA, hh, _, W, F, _⟩ := shape15 V
  rw [W hp hb]
  exact mul_nonneg (mul_nonneg ha hA) (F.nonneg (div_nonneg hb (mul_pos hp hh).le))

/-- Undo the common factor apA. This proof also covers A = 0 and D = 0. -/
theorem Represents.transfer (W : Represents z A h f) (F : Profile f)
    (U : Ceiling d f) (hd : 1 ≤ d) (hA : 0 ≤ A) (hh : 0 < h)
    (hp : 1 / 2 < p) (hp1 : p < 1) (ha : 0 < a) (hb : 0 ≤ b) :
    p * coeff d (invOdds p) * R z a b ≤
      R z (a*p) (b*(1-p)) + R z (a*(1-p)) (b*p) := by
  obtain ⟨ht, ht1⟩ := invOdds_range hp hp1
  have hp0 : 0 < p := by linarith
  have hq := sub_pos.mpr hp1
  have hx := div_nonneg hb (mul_pos ha hh).le
  have hi : b * (1-p) / (a*p*h) = invOdds p * (b / (a*h)) := by
    unfold invOdds
    rw [div_mul_div_comm, mul_comm (1-p), mul_comm p, mul_right_comm a p]
  have hj : b * p / (a*(1-p)*h) = b / (a*h) / invOdds p := by
    rw [invOdds, div_div_eq_mul_div, div_mul_eq_mul_div, div_div, mul_right_comm a (1-p)]
  have hq' : a * (1-p) * A = a * p * A * invOdds p := by
    rw [mul_right_comm _ A, mul_assoc a p, invOdds, mul_div_cancel₀ _ hp0.ne']
  rw [W ha hb, W (mul_pos ha hp0) (mul_nonneg hb hq.le),
    W (mul_pos ha hq) (mul_nonneg hb hp0.le), hi, hj, hq']
  have H := mul_le_mul_of_nonneg_left (bound19 F U hd ht ht1 hx)
    (mul_nonneg (mul_pos ha hp0).le hA)
  linarith only [H]

/-- Equation (14), with the exact B from (2), for any legal tail.
The two starting masses need not be normalized or ordered. -/
theorem bound14 (V : Valid z) (hp : 1 / 2 < p) (hp1 : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    B p z.length * R z a b ≤ R z (a*p) (b*(1-p)) + R z (a*(1-p)) (b*p) := by
  rcases ha.eq_or_lt with e | hpos
  · have hp0 : 0 ≤ p := by linarith
    rw [← e, R_zero z hb, mul_zero, zero_mul, zero_mul,
      R_zero z (mul_nonneg hb (sub_pos.mpr hp1).le), R_zero z (mul_nonneg hb hp0), add_zero]
  obtain ⟨A, h, f, hA, hh, _, W, F, _, U, _⟩ := shape15 V
  rw [← coeff_B hp hp1]
  exact W.transfer F U (Nat.one_le_iff_ne_zero.mpr (by positivity)) hA hh hp hp1 hpos hb

/-- The numerical condition (13) at a word. No coupling is part of this definition. -/
def demand (p c a b : ℝ) (z : Word) : Prop :=
  c * R z a b ≤ R z (a*p) (b*(1-p)) + R z (a*(1-p)) (b*p) + R z (b*p) (a*(1-p))

theorem bound13 (V : Valid z) (hp : 1 / 2 < p) (hp1 : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ B p z.length) : demand p c a b z := by
  have hp0 : 0 ≤ p := by linarith
  exact ((mul_le_mul_of_nonneg_right hc (R_nonneg V ha hb)).trans (bound14 V hp hp1 ha hb)).trans
    (le_add_of_nonneg_right (R_nonneg V (mul_nonneg hb hp0) (mul_nonneg ha (sub_pos.mpr hp1).le)))

/-- Sharp threshold for the family of scalar demands, restricted to
the complementary first bits of the paper. -/
theorem demand_iff (hp : 1 / 2 < p) (hp1 : p < 1) (n : ℕ) (c : ℝ) :
    (∀ a b : ℝ, 0 ≤ b → b ≤ a → a + b = 1 → ∀ z : Word, Valid z → z.length = n →
      demand p c a b z) ↔ c ≤ B p n := by
  constructor
  · intro all
    obtain ⟨ht, ht1⟩ := invOdds_range hp hp1
    apply (sharp_iff hp hp1 n c).mp
    exact all p (1-p) (sub_pos.mpr hp1).le (by linarith) (by ring)
      (stair (invOdds p) n) (stair_valid ht ht1 n) (stair_length _ _)
  · intro hc a b hb hba _ z V hn
    exact bound13 V hp hp1 (hb.trans hba) hb (by rw [hn]; exact hc)


/-- Keep the cutoff exactly one on the attaining path. -/
theorem stair_shape (ht : 0 < t) (ht1 : t < 1) (n : ℕ) :
    ∃ f, Represents (stair t n) (amplitude t n) 1 f ∧ Profile f ∧
      Decreasing f ∧ Controlled (2 ^ n) f := by
  induction n generalizing t with
  | zero =>
    exact ⟨initial, empty_rep, initial_profile, initial_decreasing, initial_controlled le_rfl⟩
  | succ n ih =>
    have ht2 : t ^ 2 < 1 := by simpa using pow_lt_pow_left ht1 ht.le (by decide : 2 ≠ 0)
    obtain ⟨f, W, F, M, C⟩ := ih (pow_pos ht 2) ht2
    obtain ⟨hp, hp1⟩ := stair_valid ht ht1 (n+1) (prob t, true) (by simp [stair])
    have wh := W.high (p := prob t) zero_lt_one hp hp1
    rw [mul_one, prob_complement ht, mul_div_cancel_left₀ _ (prob_pos ht).ne'] at wh
    rw [stair, amplitude, pow_succ]
    exact ⟨_, wh, folded_profile F M ht ht1.le, folded_decreasing F M ht ht1.le,
      folded_controlled C F M ht ht1.le⟩

/-- Equality in (19) is attained by the actual recurrence with h = 1. -/
theorem stair_attains (ht : 0 < t) (ht1 : t < 1) (n : ℕ) :
    ∃ f, Represents (stair t n) (amplitude t n) 1 f ∧ Profile f ∧ Ceiling (2 ^ n) f ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ t → f x = 1 - t ^ (2 ^ n - 1 : ℕ) * x) ∧
      f t = 1 - t ^ (2 ^ n : ℕ) ∧ f (t ^ 2) = 1 - t ^ (2 ^ n + 1 : ℕ) ∧
      coeff (2 ^ n) t * f t = f (t * t) + t * f (t / t) := by
  obtain ⟨f, W, F, _, C⟩ := stair_shape ht ht1 n
  have hd : 1 ≤ (2 : ℕ) ^ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have U := C.ceiling F hd
  have val : ∀ x : ℝ, 0 ≤ x → x ≤ t → f x = 1 - t ^ (2 ^ n - 1 : ℕ) * x := by
    intro x hx hxt
    have e := stair_unit ht ht1 n hx hxt
    rw [W zero_lt_one hx, one_mul, one_mul, div_one,
      mul_div_cancel_left₀ _ (amplitude_pos ht n).ne'] at e
    exact e
  have h₁ := val t ht.le le_rfl
  rw [slope_pivot] at h₁
  have h₂ := val (t ^ 2) (pow_pos ht 2).le (by rw [sq]; exact mul_le_of_le_one_left ht.le ht1.le)
  rw [sq t, ← mul_assoc, slope_pivot, ← pow_succ, ← sq] at h₂
  exact ⟨f, W, F, U, val, h₁, h₂, (pivot_eq_iff F U hd ht ht1).mpr ⟨h₁, h₂⟩⟩

theorem actual_odds (hp : 1 / 2 < p) (hp1 : p < 1) (n i : ℕ) (hi : i < n) :
    let z := stair (invOdds p) n
    (z[i]'(by rw [stair_length]; exact hi)).2 = true ∧
    odds (z[i]'(by rw [stair_length]; exact hi)).1 = odds p ^ (2 ^ i : ℕ) := by
  have h := stair_odds (invOdds_range hp hp1).1 n i hi
  rw [show (invOdds p)⁻¹ = odds p by rw [invOdds, inv_div, odds]] at h
  exact h

/-- The all-ones word has positive D and attains (14), with L = V = 0. -/
theorem stair_equality (hp : 1 / 2 < p) (hp1 : p < 1) (n : ℕ) :
    let q := 1 - p
    let z := stair (invOdds p) n
    0 < R z p q ∧ B p n * R z p q = R z (p*p) (q*q) + R z (p*q) (q*p) ∧
      R z (p*q) (q*p) = 0 ∧ R z (q*p) (p*q) = 0 := by
  dsimp only
  obtain ⟨ht, ht1⟩ := invOdds_range hp hp1
  have hp0 : 0 < p := by linarith
  obtain ⟨hD, hH, hL, hV⟩ := stair_demands hp hp1 n hp0
    (show 1-p = p * invOdds p from (mul_div_cancel₀ _ hp0.ne').symm)
  have hd : 1 ≤ (2 : ℕ) ^ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpos : 0 < R (stair (invOdds p) n) p (1-p) := by
    rw [hD]
    exact mul_pos (mul_pos hp0 (amplitude_pos ht n)) (power_gap_pos hd ht ht1)
  refine ⟨hpos, ?_, hL, hV⟩
  rw [hD, hH, hL, add_zero, ← coeff_B hp hp1, coeff,
    mul_mul_mul_comm p _ (p * amplitude _ n), div_mul_cancel₀ _ (power_gap_pos hd ht ht1).ne']
  ring

/-- The denominator-free comparison at an erasure probability e.
At e = 1 the right hand side vanishes on every word. -/
def unscaled (p e a b : ℝ) (z : Word) : Prop :=
  e * R z a b ≤ (1-e) * (R z (a*p) (b*(1-p)) + R z (a*(1-p)) (b*p) + R z (b*p) (a*(1-p)))

theorem unscaled_iff (p a b : ℝ) (z : Word) (he : e < 1) :
    unscaled p e a b z ↔ demand p (e/(1-e)) a b z := by
  rw [unscaled, demand, div_mul_eq_mul_div, div_le_iff (sub_pos.mpr he), mul_comm (1-e)]

theorem unscaled_threshold (hp : 1 / 2 < p) (hp1 : p < 1) (n : ℕ) (he : e ≤ 1) :
    (∀ a b : ℝ, 0 ≤ b → b ≤ a → a + b = 1 → ∀ z : Word, Valid z → z.length = n →
      unscaled p e a b z) ↔ e < 1 ∧ e / (1-e) ≤ B p n := by
  rcases he.eq_or_lt with rfl | he'
  · obtain ⟨ht, ht1⟩ := invOdds_range hp hp1
    have hpos := (stair_equality hp hp1 n).1
    apply iff_of_false _ (fun h => lt_irrefl _ h.1)
    intro h
    have h' := h p (1-p) (sub_pos.mpr hp1).le (by linarith) (by ring)
      (stair (invOdds p) n) (stair_valid ht ht1 n) (stair_length _ _)
    rw [unscaled, one_mul, sub_self, zero_mul] at h'
    exact (not_le_of_gt hpos) h'
  · simp only [unscaled_iff _ _ _ _ he', and_iff_right he']
    exact demand_iff hp hp1 n _


/-! ## Sharpness for the scalar hypotheses alone

For general d there need not be a word of length log₂ d. The following
profiles witness optimality under the abstract hypotheses of (19) only.
-/

/-- Use a constant quotient up to u, then the power envelope. -/
def cappedPower (d : ℕ) (u x : ℝ) : ℝ :=
  if 1 ≤ x then 0 else 1 - (max u x) ^ (d-1) * x

theorem capped_value {u : ℝ} (hu : u ≤ 1) (hx : x ≤ 1) :
    cappedPower d u x = 1 - (max u x) ^ (d-1) * x := by
  rcases hx.eq_or_lt with rfl | h
  · simp [cappedPower, max_eq_right hu]
  · exact if_neg (not_le_of_gt h)

theorem capped_profile {u : ℝ} (hu : u ≤ 1) : Profile (cappedPower d u) := by
  refine ⟨by simp [cappedPower], fun h => if_pos h, ?_⟩
  intro x y hx hxy hy
  rw [capped_value hu (hxy.trans hy), capped_value hu hy, sub_sub_cancel, sub_sub_cancel,
    mul_div_cancel_right₀ _ hx.ne', mul_div_cancel_right₀ _ (hx.trans_le hxy).ne']
  exact pow_le_pow_left (hx.le.trans (le_max_right _ _)) (max_le_max le_rfl hxy) _

theorem capped_ceiling (hd : 1 ≤ d) {u : ℝ} (hu : u ≤ 1) : Ceiling d (cappedPower d u) := by
  intro x hx hx1
  rw [capped_value hu hx1]
  apply sub_le_sub_left
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left hx (le_max_right u x) (d-1)) hx
  rw [← pow_succ, Nat.sub_add_cancel hd] at h
  exact h

/-- The best uniform coefficient under the scalar hypotheses, for every d ≥ 1. -/
theorem best_coeff (hd : 1 ≤ d) (ht : 0 < t) (ht1 : t < 1) (c : ℝ) :
    (∀ f : ℝ → ℝ, Profile f → Ceiling d f → ∀ x : ℝ, 0 ≤ x →
      c * f x ≤ f (t*x) + t * f (x/t)) ↔ c ≤ coeff d t := by
  constructor
  · intro all
    have P := capped_profile (d := d) ht1.le
    have U := capped_ceiling hd ht1.le
    have h : cappedPower d t t = 1 - t ^ d := by
      rw [capped_value ht1.le ht1.le, max_self, ← pow_succ, Nat.sub_add_cancel hd]
    have hsq : t ^ 2 ≤ t := by rw [sq]; exact mul_le_of_le_one_left ht.le ht1.le
    have k : cappedPower d t (t ^ 2) = 1 - t ^ (d+1) := by
      rw [capped_value ht1.le (hsq.trans ht1.le), max_eq_left hsq, sq, ← mul_assoc,
        ← pow_succ, Nat.sub_add_cancel hd, ← pow_succ]
    have hh := all _ P U t ht.le
    rw [← (pivot_eq_iff P U hd ht ht1).mpr ⟨h,k⟩, h] at hh
    exact le_of_mul_le_mul_right hh (power_gap_pos hd ht ht1)
  · intro hc f P U x hx
    exact (mul_le_mul_of_nonneg_right hc (P.nonneg hx)).trans (bound19 P U hd ht ht1 hx)

/-- A counterexample to replacing the two pivot conditions by the first.
The quadratic envelope itself saturates at t but is strictly above the
required value at t². This is a statement about profiles, not realizability. -/
theorem pivot_counterexample (ht : 0 < t) (ht1 : t < 1) :
    ∃ f, Profile f ∧ Ceiling 2 f ∧ f t = 1 - t ^ 2 ∧
      coeff 2 t * f t < f (t * t) + t * f (t / t) := by
  have P := capped_profile (d := 2) (zero_le_one : (0:ℝ) ≤ 1)
  have U := capped_ceiling (by decide : 1 ≤ 2) (zero_le_one : (0:ℝ) ≤ 1)
  have val : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → cappedPower 2 0 x = 1 - x ^ 2 := by
    intro x hx hx1
    rw [capped_value zero_le_one hx1, max_eq_right hx]
    norm_num [sq]
  refine ⟨_, P, U, val t ht.le ht1.le, (at_pivot P U (by decide) ht ht1).lt_of_ne ?_⟩
  intro h
  have e := ((pivot_eq_iff P U (by decide) ht ht1).mp h).2
  have hsq : t ^ 2 ≤ t := by rw [sq]; exact mul_le_of_le_one_left ht.le ht1.le
  rw [val _ (pow_pos ht 2).le (hsq.trans ht1.le)] at e
  have hlt := mul_lt_of_lt_one_right (pow_pos ht 3) ht1
  rw [← pow_mul] at e
  rw [← pow_succ] at hlt
  exact (sub_lt_sub_left hlt 1).ne e.symm

#print axioms LastBound.bound19
#print axioms LastBound.bound19_eq_iff
#print axioms LastBound.best_coeff
#print axioms LastBound.pivot_counterexample
#print axioms LastBound.coeff_B
#print axioms LastBound.folded_controlled
#print axioms LastBound.shape15
#print axioms LastBound.bound14
#print axioms LastBound.bound13
#print axioms LastBound.actual_odds
#print axioms LastBound.stair_affine
#print axioms LastBound.stair_attains
#print axioms LastBound.stair_demands
#print axioms LastBound.stair_equality
#print axioms LastBound.sharp_iff
#print axioms LastBound.demand_iff
#print axioms LastBound.unscaled_threshold

end LastBound
end
