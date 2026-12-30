import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar estimates for the reversal bound

The cost counts the lengths of the shortest distinct binary strings, including
the empty string. All division in the price and charge estimates is real.
-/

namespace RevScalar

open Finset

def C (n : ℕ) : ℕ := ∑ i in range n, Nat.log 2 (i + 1)

noncomputable section

def K (n : ℕ) : ℝ := (C n : ℝ) / n

def theta (n : ℕ) : ℝ := 1 - 1 / (2 * (n : ℝ))

def delta (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) ^ 2)

theorem C_succ (n : ℕ) : C (n + 1) = C n + Nat.log 2 (n + 1) :=
  sum_range_succ _ _

/-- A change of level can occur only at the next power of two. -/
theorem log_step (n : ℕ) :
    Nat.log 2 (n + 1) = Nat.log 2 n ∨
    (n + 1 = 2 ^ (Nat.log 2 n + 1) ∧ Nat.log 2 (n + 1) = Nat.log 2 n + 1) := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  rcases (Nat.succ_le_of_lt h).eq_or_lt with hpow | hlt
  · right
    exact ⟨hpow, (congrArg (Nat.log 2) hpow).trans (Nat.log_pow (by decide : 1 < 2) _)⟩
  · left
    have h₁ := Nat.log_lt_of_lt_pow (by omega : n + 1 ≠ 0) hlt
    have h₂ := Nat.log_mono_right (b := 2) (Nat.le_succ n)
    exact le_antisymm (Nat.le_of_lt_succ h₁) h₂

/-- Integer closed form, stated without truncated subtraction. -/
theorem C_closed (n : ℕ) :
    C n + 2 ^ (Nat.log 2 n + 1) = (n + 1) * Nat.log 2 n + 2 := by
  induction n with
  | zero => simp [C]
  | succ n ih =>
    rw [C_succ]
    rcases log_step n with h | ⟨hp, h⟩
    · rw [h, Nat.add_mul (n + 1) 1, one_mul]
      omega
    · rw [h, pow_succ 2 (Nat.log 2 n + 1), Nat.mul_add, mul_one,
          Nat.add_mul (n + 1) 1, one_mul]
      omega

/-- Use the level of the *next* word, even if that word begins a level. -/
theorem C_before (j : ℕ) :
    C j + 2 ^ (Nat.log 2 (j + 1) + 1) = (j + 1) * Nat.log 2 (j + 1) + 2 := by
  have h := C_closed (j + 1)
  rw [C_succ, Nat.add_mul (j + 1) 1, one_mul] at h
  omega

theorem C_before_real (j : ℕ) :
    let l := Nat.log 2 (j + 1)
    (C j : ℝ) = (j + 1 : ℝ) * l + 2 - 2 ^ (l + 1) := by
  dsimp only
  apply eq_sub_of_add_eq
  exact_mod_cast C_before j

/-! ## The cut in Lemma 2 -/

/-- Left side of (2). -/
def cutValue (n t : ℕ) : ℝ :=
  (1 - 2 * (t : ℝ) / (n : ℝ) ^ 2) * C (t + 1) / t

theorem cut_split (n : ℕ) {t : ℕ} (ht : 0 < t) :
    cutValue n t = (C (t + 1) : ℝ) / t - 2 * C (t + 1) / (n : ℝ) ^ 2 := by
  have ht' : (t : ℝ) ≠ 0 := by positivity
  unfold cutValue
  rw [sub_mul, sub_div, one_mul, div_mul_eq_mul_div, div_right_comm]
  rw [mul_right_comm 2 (t : ℝ), mul_div_cancel_right₀ _ ht']

theorem cut_diff (n : ℕ) {t : ℕ} (ht : 0 < t) :
    let l := Nat.log 2 (t + 2)
    cutValue n (t + 1) - cutValue n t =
      ((2 : ℝ) ^ (l + 1) - 2 - 2 * l) / (t * ((t : ℝ) + 1)) -
      2 * l / (n : ℝ) ^ 2 := by
  dsimp only
  have ht' : (t : ℝ) ≠ 0 := by positivity
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  rw [cut_split n (Nat.succ_pos t), cut_split n ht, sub_sub_sub_comm,
    C_succ (t + 1), Nat.cast_add (C (t + 1)), Nat.cast_succ,
    div_sub_div _ _ ht1 ht', mul_comm ((t : ℝ) + 1), ← sub_div]
  rw [C_before_real (t + 1)]
  push_cast
  congr 2 <;> ring

theorem pow_bound {l : ℕ} (hl : 3 ≤ l) : 4 * l + 2 ≤ 2 ^ (l + 1) := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ 2 (l + 1)]; omega

/-- Clear the two positive denominators in the forward difference.
At level two the largest possible product is 5 · 6. -/
theorem cut_cross {n t : ℕ} (hn : 8 ≤ n) (ht : 2 ≤ t) (h : t + 2 ≤ n) :
    let l := Nat.log 2 (t + 2)
    2 * l * (t * (t + 1)) < (2 ^ (l + 1) - 2 - 2 * l) * n ^ 2 := by
  dsimp only
  have hl : 2 ≤ Nat.log 2 (t + 2) :=
    Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  rcases hl.eq_or_lt with he | hgt
  · have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t + 2)
    rw [← he] at hu ⊢
    norm_num at hu ⊢
    have a := Nat.mul_le_mul (by omega : t ≤ 5) (by omega : t + 1 ≤ 6)
    have b : 8 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    omega
  · have hp := pow_bound hgt
    have ha : 2 * Nat.log 2 (t + 2) ≤ 2 ^ (Nat.log 2 (t + 2) + 1) - 2 -
        2 * Nat.log 2 (t + 2) := by omega
    have hb : t * (t + 1) < n ^ 2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left (by omega : t + 1 < n) (by omega : 0 < t)
        |>.trans_le (Nat.mul_le_mul_right n (by omega : t ≤ n))
    exact (Nat.mul_lt_mul_of_pos_left hb (by omega : 0 < 2 * Nat.log 2 (t + 2))).trans_le
      (Nat.mul_le_mul_right _ ha)

theorem cut_step {n t : ℕ} (hn : 8 ≤ n) (ht : 2 ≤ t) (h : t + 2 ≤ n) :
    cutValue n t < cutValue n (t + 1) := by
  have ht0 : 0 < t := by omega
  rw [← sub_pos, cut_diff n ht0, sub_pos,
    div_lt_div_iff (by positivity) (by positivity)]
  have hc := cut_cross hn ht h
  have hpos : 0 < 2 ^ (Nat.log 2 (t + 2) + 1) - 2 - 2 * Nat.log 2 (t + 2) :=
    Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) hc)
  have h₁ : 2 ≤ 2 ^ (Nat.log 2 (t + 2) + 1) := by omega
  have h₂ : 2 * Nat.log 2 (t + 2) ≤ 2 ^ (Nat.log 2 (t + 2) + 1) - 2 := by omega
  have hc' := (Nat.cast_lt (α := ℝ)).mpr hc
  push_cast [h₁, h₂] at hc'
  exact hc'

theorem cut_strictMono {n t u : ℕ} (hn : 8 ≤ n) (ht : 2 ≤ t)
    (htu : t < u) (hu : u < n) : cutValue n t < cutValue n u := by
  induction u, htu using Nat.le_induction with
  | base => exact cut_step hn ht hu
  | succ u htu ih =>
    exact (ih (by omega)).trans (cut_step hn (by omega) (by omega))

/-- Exact slack at the right endpoint, before multiplying by C(n)/(n−1). -/
theorem endpoint_gap {n : ℕ} (hn : 0 < n) :
    (1 - 1 / (n : ℝ)) * theta n - (1 - 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2) =
      ((n : ℝ) - 3) / (2 * (n : ℝ) ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold theta
  field_simp
  ring

theorem endpoint_coeff {n : ℕ} (hn : 3 ≤ n) :
    1 - 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 ≤ (1 - 1 / (n : ℝ)) * theta n := by
  rw [← sub_nonneg, endpoint_gap (by omega)]
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (by positivity)

theorem cut_endpoint {n : ℕ} (hn : 3 ≤ n) :
    cutValue n (n - 1) ≤ theta n * K n := by
  have hn1 : 1 ≤ n := by omega
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hp : 0 < (n : ℝ) - 1 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  unfold cutValue K
  rw [Nat.sub_add_cancel hn1, Nat.cast_sub hn1, Nat.cast_one]
  calc
    _ ≤ (1 - 1 / (n : ℝ)) * theta n * C n / ((n : ℝ) - 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (endpoint_coeff hn)
        (Nat.cast_nonneg _)) hp.le
    _ = _ := by
      field_simp
      ring

/-- Equation (2) of the manuscript. No partition assumptions are needed. -/
theorem equation_two {n t : ℕ} (hn : 8 ≤ n) (ht : 2 ≤ t) (h : t < n) :
    (1 - 2 * (t : ℝ) / (n : ℝ) ^ 2) * C (t + 1) / t ≤ theta n * K n := by
  change cutValue n t ≤ _
  apply le_trans _ (cut_endpoint (n := n) (by omega))
  rcases (show t ≤ n - 1 by omega).eq_or_lt with he | hlt
  · exact le_of_eq (congrArg (cutValue n) he)
  · exact (cut_strictMono hn ht hlt (by omega)).le

/-- The monotonicity argument would fail at seven. -/
theorem cut_drop_seven : cutValue 7 6 < cutValue 7 5 := by
  rw [← sub_neg, cut_diff 7 (by decide : 0 < 5)]
  have hl : Nat.log 2 (5 + 2) = 2 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  rw [hl]
  norm_num

/-! ## Uniform means -/

theorem C_le_log (n : ℕ) : C n ≤ n * Nat.log 2 n := by
  induction n with
  | zero => simp [C]
  | succ n ih =>
    rw [C_succ, Nat.add_mul, one_mul]
    exact Nat.add_le_add_right
      (ih.trans (Nat.mul_le_mul_left n (Nat.log_mono_right (Nat.le_succ n)))) _

theorem K_nonneg (n : ℕ) : 0 ≤ K n := by unfold K; positivity

theorem K_le_half (n : ℕ) : K n ≤ (n : ℝ) / 2 := by
  by_cases hn : n = 0
  · simp [hn, K]
  have hlog : 2 * Nat.log 2 n ≤ n := by
    have hp := Nat.pow_log_le_self 2 hn
    have aux (l : ℕ) : 2 * l ≤ 2 ^ l := by
      induction l with
      | zero => decide
      | succ l ih =>
        rw [pow_succ]
        by_cases h : l = 0
        · subst l; decide
        · omega
    exact (aux _).trans hp
  have hn' : 0 < (n : ℝ) := by positivity
  rw [K, div_le_div_iff hn' (by norm_num)]
  exact_mod_cast (show C n * 2 ≤ n * n by
    calc
      _ ≤ n * Nat.log 2 n * 2 := Nat.mul_le_mul_right _ (C_le_log n)
      _ = n * (2 * Nat.log 2 n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left n hlog)

theorem K_diff {j : ℕ} (hj : 0 < j) :
    let l := Nat.log 2 (j + 1)
    K (j + 1) - K j = ((2 : ℝ) ^ (l + 1) - 2 - l) / (j * ((j : ℝ) + 1)) := by
  dsimp only [K]
  have hj' : (j : ℝ) ≠ 0 := by positivity
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [C_succ, Nat.cast_add (C j), Nat.cast_add j, Nat.cast_one,
    div_sub_div _ _ hj1 hj', C_before_real j]
  congr 1 <;> ring

/-- Growth on each step of [8,n]. -/
theorem K_step {j n : ℕ} (hj : 8 ≤ j) (hjn : j < n) :
    1 / (2 * (n : ℝ)) ≤ K (j + 1) - K j := by
  have hj₀ : 0 < j := by omega
  have hl : 3 ≤ Nat.log 2 (j + 1) :=
    Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hp := pow_bound hl
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j + 1)
  have hnum : (j : ℝ) + 1 ≤ 2 * ((2 : ℝ) ^ (Nat.log 2 (j + 1) + 1) - 2 -
      Nat.log 2 (j + 1)) := by
    have h : j + 1 + 4 + 2 * Nat.log 2 (j + 1) ≤
        2 * 2 ^ (Nat.log 2 (j + 1) + 1) := by omega
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h'
    linarith only [h']
  rw [K_diff hj₀]
  calc
    _ ≤ 1 / (2 * (j : ℝ)) := div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hjn.le)
    _ ≤ _ := by
      rw [div_le_div_iff (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

theorem K_growth {r n : ℕ} (hr : 8 ≤ r) (hrn : r ≤ n) :
    ((n : ℝ) - r) / (2 * (n : ℝ)) ≤ K n - K r := by
  suffices ∀ j : ℕ, r ≤ j → j ≤ n →
      ((j : ℝ) - r) / (2 * (n : ℝ)) ≤ K j - K r from this n hrn le_rfl
  intro j hrj hj
  induction j, hrj using Nat.le_induction with
  | base => simp
  | succ j hrj ih =>
    calc
      _ = ((j : ℝ) - r) / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one, ← add_div]
        ring
      _ ≤ (K j - K r) + (K (j + 1) - K j) :=
        add_le_add (ih (by omega)) (K_step (by omega) hj)
      _ = _ := by ring

theorem K_eight : K 8 = 13 / 8 := by
  have hc := C_closed 8
  have hl : Nat.log 2 8 = 3 := Nat.log_pow (by decide : 1 < 2) 3
  rw [hl] at hc
  norm_num at hc
  norm_num [K, show C 8 = 13 by omega]

theorem K_lower {n : ℕ} (hn : 8 ≤ n) : (13 : ℝ) / 8 ≤ K n := by
  rw [← K_eight, ← sub_nonneg]
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  exact le_trans (div_nonneg (sub_nonneg.mpr (by simpa using hn')) (by positivity))
    (K_growth le_rfl hn)

/-- The increase of the mean pays for the loss in charge at the first mass. -/
theorem uniform_large {r n : ℕ} (hr : 8 ≤ r) (hrn : r ≤ n) :
    K r ≤ K n * (1 - ((n : ℝ) - r) / (3 * (n : ℝ) ^ 2)) := by
  have hn : 0 < n := by omega
  have hd : 0 ≤ (n : ℝ) - r := sub_nonneg.mpr (by exact_mod_cast hrn)
  have hn' : 0 < (n : ℝ) := by positivity
  have hpay :
      K n * (((n : ℝ) - r) / (3 * (n : ℝ) ^ 2)) ≤ K n - K r := by
    calc
      _ ≤ ((n : ℝ) / 2) * (((n : ℝ) - r) / (3 * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (K_le_half n) (by positivity)
      _ = ((n : ℝ) - r) / (6 * (n : ℝ)) := by field_simp; ring
      _ ≤ ((n : ℝ) - r) / (2 * (n : ℝ)) :=
        div_le_div_of_nonneg_left hd (by positivity) (by linarith)
      _ ≤ _ := K_growth hr hrn
  linarith only [hpay]

/-! ## Charges of a smoothed uniform segment -/

/-- The charge from Lemma 1, with the positive part on the last term. -/
def c (x : ℝ) : ℝ := min x (min (x / 3 + 1 / 12) (max (1 / 2 - 2 * x / 3) 0))

theorem c_small {x : ℝ} (h : x ≤ 1 / 8) : c x = x := by
  unfold c
  exact min_eq_left (le_min (by linarith) (le_max_of_le_left (by linarith)))

theorem c_middle {x : ℝ} (ha : 1 / 8 ≤ x) (hb : x ≤ 5 / 12) :
    c x = x / 3 + 1 / 12 := by
  unfold c
  rw [min_eq_left (le_max_of_le_left (by linarith : x / 3 + 1 / 12 ≤ 1 / 2 - 2 * x / 3)),
    min_eq_right (by linarith)]

theorem c_desc {x : ℝ} (ha : 5 / 12 ≤ x) (hb : x ≤ 3 / 4) :
    c x = 1 / 2 - 2 * x / 3 := by
  unfold c
  rw [max_eq_left (by linarith), min_eq_right (by linarith : 1 / 2 - 2 * x / 3 ≤ x / 3 + 1 / 12),
    min_eq_right (by linarith)]

theorem theta_delta {n : ℕ} (hn : 0 < n) : theta n + (n : ℝ) * delta n = 1 := by
  unfold theta delta
  field_simp
  ring

theorem theta_lower {n : ℕ} (hn : 8 ≤ n) : 15 / 16 ≤ theta n := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  unfold theta
  rw [le_sub_comm, div_le_iff (by linarith)]
  linarith

theorem delta_nonneg (n : ℕ) : 0 ≤ delta n := by unfold delta; positivity

/-- Mass of each later positive block, after moving the excess to the first. -/
def tailMass (n r : ℕ) : ℝ := theta n / r + delta n

/-- Mass of the first block after merging all zero-mass blocks into it. -/
def headMass (n r : ℕ) : ℝ := tailMass n r + ((n : ℝ) - r) * delta n

def uniformCharge (n r : ℕ) : ℝ :=
  c (headMass n r) + ((r : ℝ) - 1) * c (tailMass n r)

theorem uniform_total {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    headMass n r + ((r : ℝ) - 1) * tailMass n r = 1 := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  calc
    _ = theta n + (n : ℝ) * delta n := by
      unfold headMass tailMass
      field_simp
      ring
    _ = _ := theta_delta hn

theorem mass_bounds {n r : ℕ} (hn : 8 ≤ n) (hr : 0 < r) (hrn : r ≤ n) :
    (15 / 16 : ℝ) / r ≤ tailMass n r ∧ tailMass n r ≤ headMass n r ∧
    tailMass n r ≤ 1 / (r : ℝ) ∧ headMass n r ≤ 1 / (r : ℝ) + 1 / 16 := by
  have hr' : 0 < (r : ℝ) := by positivity
  have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hd := delta_nonneg n
  have htot := theta_delta (show 0 < n by omega)
  have hθ := theta_lower hn
  have htail : tailMass n r ≤ 1 / (r : ℝ) := by
    unfold tailMass
    rw [← le_sub_iff_add_le, div_le_iff hr', sub_mul, div_mul_cancel₀ _ hr'.ne']
    linarith only [htot, mul_le_mul_of_nonneg_right hrn' hd]
  refine ⟨?_, ?_, htail, ?_⟩
  · exact (div_le_div_of_nonneg_right hθ hr'.le).trans (le_add_of_nonneg_right hd)
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hrn') hd)
  · unfold headMass
    linarith only [htail, htot, hθ, mul_nonneg hr'.le hd]

theorem charge_two {n : ℕ} (hn : 8 ≤ n) : uniformCharge n 2 = 1 / 3 := by
  obtain ⟨ha, hb, _, hd⟩ := mass_bounds hn (by decide : 0 < 2) (by omega)
  have ht := uniform_total (show 0 < n by omega) (show 0 < 2 by decide)
  norm_num at ha hd ht
  unfold uniformCharge
  rw [c_desc (x := headMass n 2) (by linarith) (by linarith),
    c_desc (x := tailMass n 2) (by linarith) (by linarith)]
  push_cast
  linarith

theorem charge_middle {n r : ℕ} (hn : 8 ≤ n) (hr : 3 ≤ r) (hu : r ≤ 7) :
    uniformCharge n r = 1 / 3 + (r : ℝ) / 12 := by
  have hr₀ : 0 < r := by omega
  obtain ⟨ha, hb, _, hd⟩ := mass_bounds hn hr₀ (by omega)
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hu' : (r : ℝ) ≤ 7 := by exact_mod_cast hu
  have hlo : (1 : ℝ) / 8 ≤ (15 / 16 : ℝ) / r := by
    rw [le_div_iff (by positivity)]
    linarith
  have hhi : 1 / (r : ℝ) ≤ 1 / 3 := by
    rw [div_le_iff (by positivity)]
    linarith
  unfold uniformCharge
  rw [c_middle (x := headMass n r) (by linarith) (by linarith),
    c_middle (x := tailMass n r) (by linarith) (by linarith)]
  linarith only [uniform_total (show 0 < n by omega) hr₀]

theorem charge_large {n r : ℕ} (hr : 8 ≤ r) (hrn : r ≤ n) :
    1 - ((n : ℝ) - r) / (3 * (n : ℝ) ^ 2) ≤ uniformCharge n r := by
  have hr₀ : 0 < r := by omega
  obtain ⟨_, _, ht, hh⟩ := mass_bounds (hr.trans hrn) hr₀ hrn
  have hr' : (8 : ℝ) ≤ r := by exact_mod_cast hr
  have hsmall : tailMass n r ≤ 1 / 8 :=
    ht.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr')
  let d := ((n : ℝ) - r) * delta n
  have hd : 0 ≤ d := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hrn)) (delta_nonneg _)
  have hx : headMass n r ≤ 1 / 8 + d := add_le_add hsmall le_rfl
  have hy : headMass n r ≤ 5 / 12 := by
    have : 1 / (r : ℝ) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr'
    linarith
  have hc : headMass n r - 2 * d / 3 ≤ c (headMass n r) := by
    unfold c
    exact le_min (by linarith) (le_min (by linarith) (le_max_of_le_left (by linarith)))
  have he : 2 * d / 3 = ((n : ℝ) - r) / (3 * (n : ℝ) ^ 2) := by
    dsimp only [d, delta]
    ring
  rw [uniformCharge, c_small hsmall, ← he]
  linarith only [hc, uniform_total (show 0 < n by omega) hr₀]

theorem C_two : C 2 = 1 := by
  have h := C_closed 2
  rw [show Nat.log 2 2 = 1 from Nat.log_pow (by decide : 1 < 2) 1] at h
  norm_num at h
  omega

theorem C_middle {r : ℕ} (hr : 3 ≤ r) (hu : r ≤ 7) : C r + 4 = 2 * r := by
  rcases hr.eq_or_lt with he | hlt
  · subst r
    have h := C_before 3
    rw [show Nat.log 2 (3 + 1) = 2 from Nat.log_pow (by decide : 1 < 2) 2] at h
    norm_num at h
    omega
  · have h := C_closed r
    have hl : Nat.log 2 r = 2 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by norm_num; omega) (by norm_num; omega)
    rw [hl] at h
    norm_num at h
    omega

/-- Integrality is relevant here. The quadratic vanishes at five and six. -/
theorem middle_bound {r : ℕ} (hr : 3 ≤ r) (hu : r ≤ 7) :
    K r ≤ 8 / 5 * (1 / 3 + (r : ℝ) / 12) := by
  have hb : 0 ≤ ((r : ℝ) - 5) * ((r : ℝ) - 6) := by
    rcases (show r ≤ 5 ∨ 6 ≤ r by omega) with hl | hh
    · have : (r : ℝ) ≤ 5 := by exact_mod_cast hl
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : (6 : ℝ) ≤ r := by exact_mod_cast hh
      exact mul_nonneg (by linarith) (by linarith)
  have hc : (C r : ℝ) + 4 = 2 * r := by exact_mod_cast C_middle hr hu
  rw [K, div_le_iff (by positivity)]
  linarith only [hb, hc]

theorem uniform_small {n r : ℕ} (hn : 8 ≤ n) (hr : 2 ≤ r) (hu : r ≤ 7) :
    K r ≤ 8 / 5 * uniformCharge n r := by
  rcases hr.eq_or_lt with he | hlt
  · subst r
    rw [charge_two hn]
    norm_num [K, C_two]
  · rw [charge_middle hn hlt hu]
    exact middle_bound hlt hu

/-- Uniform segment of any admissible size, after merging the trailing blocks. -/
theorem uniform {n r : ℕ} (hn : 8 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) :
    K r ≤ K n * uniformCharge n r := by
  by_cases h : 8 ≤ r
  · exact (uniform_large h hrn).trans
      (mul_le_mul_of_nonneg_left (charge_large h hrn) (K_nonneg n))
  · have hs := uniform_small hn hr (by omega : r ≤ 7)
    exact hs.trans (mul_le_mul_of_nonneg_right (by linarith [K_lower hn])
      (by linarith only [hs, K_nonneg r]))

/-- Adding mass d cannot increase the charge by more than d. -/
theorem c_increment (x : ℝ) {d : ℝ} (hd : 0 ≤ d) : c (x + d) ≤ c x + d := by
  unfold c
  rw [← min_add_add_right, ← min_add_add_right, ← max_add_add_right]
  exact min_le_min le_rfl (min_le_min (by linarith) (max_le_max (by linarith) (by linarith)))

theorem delta_small {n : ℕ} (hn : 8 ≤ n) : delta n ≤ 1 / 8 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  linarith only [theta_delta (show 0 < n by omega), theta_lower hn,
    mul_le_mul_of_nonneg_right hn' (delta_nonneg n)]

/-- Same estimate with k blocks, of which k − r originally have zero mass. -/
theorem uniform_with_trailing {n r k : ℕ} (hn : 8 ≤ n) (hr : 2 ≤ r)
    (hrk : r ≤ k) (hkn : k ≤ n) :
    K r ≤ K n * (c (theta n / r + ((n : ℝ) - k + 1) * delta n) +
      ((r : ℝ) - 1) * c (theta n / r + delta n) + ((k : ℝ) - r) * c (delta n)) := by
  apply (uniform hn hr (hrk.trans hkn)).trans
  apply mul_le_mul_of_nonneg_left _ (K_nonneg n)
  have hd : 0 ≤ ((k : ℝ) - r) * delta n :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hrk)) (delta_nonneg n)
  have he : headMass n r = theta n / r + ((n : ℝ) - k + 1) * delta n +
      ((k : ℝ) - r) * delta n := by unfold headMass tailMass; ring
  rw [uniformCharge, he, tailMass, c_small (delta_small hn)]
  linarith only [c_increment (theta n / r + ((n : ℝ) - k + 1) * delta n) hd]

/-! ## The tail at the cut -/

theorem one_tail_ratio {n : ℕ} (hn : 8 ≤ n) : 3 / (2 * theta n) ≤ 8 / 5 := by
  have hθ := theta_lower hn
  rw [div_le_iff (by linarith)]
  linarith

theorem tail_charge_one : c (1 / 4) = 1 / 6 := by
  rw [c_middle (by norm_num) (by norm_num)]
  norm_num

theorem tail_charge_many {t : ℕ} (ht : 2 ≤ t) :
    (t : ℝ) * c (1 / (4 * (t : ℝ))) = 1 / 4 := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hu : 1 / (4 * (t : ℝ)) ≤ 1 / 8 := by
    rw [div_le_iff (by positivity)]
    linarith
  rw [c_small hu]
  field_simp
  ring

/-- Scalar length bound using the upper bound on the original tail mass y. -/
theorem cut_length {n t : ℕ} {y : ℝ} (hn : 8 ≤ n) (ht : 1 ≤ t) (htn : t < n)
    (hy : theta n * y ≤ 1 / 4 - (t : ℝ) * delta n) :
    y * C (t + 1) / t ≤ K n * (t * c (1 / (4 * (t : ℝ)))) := by
  have hθ : 0 < theta n := by linarith [theta_lower hn]
  rcases ht.eq_or_lt with he | ht₂
  · subst t
    norm_num [C_two, tail_charge_one] at hy ⊢
    have hratio : 3 / (2 * theta n) ≤ K n :=
      (one_tail_ratio hn).trans (by linarith [K_lower hn])
    rw [div_le_iff (by positivity)] at hratio
    apply le_of_mul_le_mul_left _ hθ
    linarith only [hy, hratio, delta_nonneg n]
  · rw [tail_charge_many ht₂]
    have hcap : 4 * theta n * y ≤ 1 - 2 * (t : ℝ) / (n : ℝ) ^ 2 := by
      calc
        _ ≤ 4 * (1 / 4 - (t : ℝ) * delta n) := by linarith only [hy]
        _ = _ := by unfold delta; ring
    have hmul := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg (α := ℝ) (C (t + 1))))
      (Nat.cast_nonneg (α := ℝ) t)
    have he : 4 * theta n * (y * C (t + 1) / t) ≤ theta n * K n := by
      rw [← mul_div_assoc, ← mul_assoc]
      exact hmul.trans (equation_two hn ht₂ htn)
    apply le_of_mul_le_mul_left _ hθ
    linarith only [he]

/-- Spreading the unused smoothing atoms equally can cost at most their mass.
This special tail comparison needs only the scalar increment inequality. -/
theorem tail_concentrate {n t k : ℕ} {y : ℝ} (hn : 8 ≤ n)
    (ht : 1 ≤ t) (htk : t < k) (hy : theta n * y = 1 / 4 - ((k : ℝ) - 1) * delta n) :
    (t : ℝ) * c (1 / (4 * (t : ℝ))) ≤
      t * c (theta n * (y / t) + delta n) + ((k : ℝ) - 1 - t) * c (delta n) := by
  have ht₀ : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have htk' : (t : ℝ) + 1 ≤ k := by exact_mod_cast htk
  let d := ((k : ℝ) - 1 - t) * delta n
  have hd : 0 ≤ d := mul_nonneg (by linarith) (delta_nonneg n)
  have he : 1 / (4 * (t : ℝ)) = theta n * (y / t) + delta n + d / t := by
    rw [← mul_div_assoc, hy]
    dsimp only [d]
    field_simp
    ring
  have h := mul_le_mul_of_nonneg_left
    (c_increment (theta n * (y / t) + delta n) (div_nonneg hd ht₀.le)) ht₀.le
  rw [mul_add, ← mul_div_assoc (t : ℝ) d, mul_div_cancel_left₀ _ ht₀.ne'] at h
  rw [he, c_small (delta_small hn)]
  exact h

/-- Cut with k blocks, t equal original tail masses y/t, and k−1−t zeros.
The sole equation on masses says that the smoothed first mass is 3/4. -/
theorem cut_with_trailing {n t k : ℕ} {y : ℝ}
    (hn : 8 ≤ n) (ht : 1 ≤ t) (htk : t < k) (hkn : k ≤ n)
    (hcut : theta n * (1 - y) + ((n : ℝ) - k + 1) * delta n = 3 / 4) :
    y * C (t + 1) / t ≤ K n * (c (3 / 4) + t * c (theta n * (y / t) + delta n) +
      ((k : ℝ) - 1 - t) * c (delta n)) := by
  have hy : theta n * y = 1 / 4 - ((k : ℝ) - 1) * delta n := by
    linarith only [hcut, theta_delta (show 0 < n by omega)]
  have htk' : (t : ℝ) + 1 ≤ k := by exact_mod_cast htk
  have hy' : theta n * y ≤ 1 / 4 - (t : ℝ) * delta n := by
    rw [hy]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith) (delta_nonneg n)) _
  have hc : c (3 / 4) = 0 := by
    rw [c_desc (by norm_num) le_rfl]
    norm_num
  rw [hc, zero_add]
  exact (cut_length hn ht (htk.trans_le hkn) hy').trans
    (mul_le_mul_of_nonneg_left (tail_concentrate hn ht htk hy) (K_nonneg n))

/-! ## Which estimates need the threshold eight? -/

/-- Below eight both costs have the same affine formula. The gap reduces
to a quadratic, even where the forward differences cease to be positive. -/
theorem equation_two_all {n t : ℕ} (ht : 2 ≤ t) (htn : t < n) :
    cutValue n t ≤ theta n * K n := by
  by_cases hn : 8 ≤ n
  · exact equation_two hn ht htn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht₀ : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hc (r : ℕ) (h₁ : 3 ≤ r) (h₂ : r ≤ 7) : (C r : ℝ) = 2 * r - 4 := by
    apply eq_sub_of_add_eq
    exact_mod_cast C_middle h₁ h₂
  have hgap : theta n * K n - cutValue n t =
      (2 * (n : ℝ) ^ 2 - 5 * n * t + 4 * (t : ℝ) ^ 2 - 2 * t) / ((n : ℝ) ^ 2 * t) := by
    unfold theta K cutValue
    rw [hc n (by omega) (by omega), hc (t + 1) (by omega) (by omega)]
    push_cast
    field_simp
    ring
  rw [← sub_nonneg, hgap]
  apply div_nonneg _ (by positivity)
  rcases ht.eq_or_lt with he | h
  · subst t
    have h₃ : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    push_cast
    linarith only [mul_nonneg (by linarith : 0 ≤ (n : ℝ) - 2)
      (by linarith : 0 ≤ (n : ℝ) - 3)]
  · have ht' : (3 : ℝ) ≤ t := by exact_mod_cast h
    linarith only [sq_nonneg (4 * (n : ℝ) - 5 * (t : ℝ)),
      mul_nonneg ht₀.le (by linarith : 0 ≤ 7 * (t : ℝ) - 16)]

theorem K_pos {n : ℕ} (hn : 2 ≤ n) : 0 < K n := by
  have hC : 0 < C n := by
    induction n, hn using Nat.le_induction with
    | base => rw [C_two]; decide
    | succ j _ ih => rw [C_succ]; omega
  exact div_pos (by exact_mod_cast hC) (by exact_mod_cast (by omega : 0 < n))

theorem full_charge {n : ℕ} (hn : 0 < n) :
    uniformCharge n n = n * c (1 / (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have he : headMass n n = tailMass n n := by simp [headMass]
  have htot := uniform_total hn hn
  rw [he] at htot
  have ht : tailMass n n = 1 / (n : ℝ) := by
    rw [eq_div_iff hn']
    linarith only [htot]
  rw [uniformCharge, he, ht]
  ring

/-- For full uniform support, the proposed charge comparison holds exactly
from eight onwards. This tests the comparison, not the price theorem. -/
theorem uniform_threshold {n : ℕ} (hn : 2 ≤ n) :
    K n ≤ K n * uniformCharge n n ↔ 8 ≤ n := by
  refine ⟨?_, fun h => uniform h hn le_rfl⟩
  intro h
  by_contra hlt
  have hn₀ : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have hu : (n : ℝ) < 8 := by exact_mod_cast (lt_of_not_ge hlt)
  have hc : c (1 / (n : ℝ)) ≤ 1 / (n : ℝ) / 3 + 1 / 12 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hs : uniformCharge n n < 1 := by
    rw [full_charge hn₀]
    have hmul : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
    linarith only [hmul, hu, mul_le_mul_of_nonneg_left hc hn'.le]
  exact (not_lt_of_ge h) (by simpa using mul_lt_mul_of_pos_left hs (K_pos hn))

/-! ## Kernel dependency checks -/

#print axioms C_closed
#print axioms C_before
#print axioms cut_diff
#print axioms cut_step
#print axioms cut_strictMono
#print axioms endpoint_gap
#print axioms endpoint_coeff
#print axioms cut_endpoint
#print axioms equation_two
#print axioms K_diff
#print axioms K_step
#print axioms K_growth
#print axioms K_le_half
#print axioms uniform_large
#print axioms uniform_small
#print axioms uniform
#print axioms uniform_with_trailing
#print axioms cut_length
#print axioms cut_with_trailing
#print axioms cut_drop_seven
#print axioms equation_two_all
#print axioms uniform_threshold

end

end RevScalar
