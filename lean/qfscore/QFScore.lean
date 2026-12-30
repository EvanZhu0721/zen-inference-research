import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single score for the finite probe construction

The input of `H` is a likelihood ratio. Exponents are natural numbers, while
all masses, scores and prices are real. The labels in the note are one-based.
The proofs use the same interpolant for all purchases, including the last
interval down to ratio zero.
-/

noncomputable section
open Finset

namespace QFScore

variable {r : ℕ}

def c : ℝ := 1 / 8

def α (r : ℕ) : ℝ := 1 / (128 * (r : ℝ) ^ 2)

def q (r : ℕ) : ℝ := α r / (1 + α r)

def label (i : Fin r) : ℕ := i.val + 1

def a (i : Fin r) : ℕ := 5 * r + label i

def k (j : Fin r) : ℕ := 9 * r - label j

def x (l : ℕ) : ℝ := (1 / 2 : ℝ) ^ l

def top (r : ℕ) : ℝ := 15 * (r : ℝ) + 1 / 2

/-- The extra height at exponent l = 14r + z. The centre stays unmodified. -/
def bonus (r l : ℕ) : ℝ :=
  if 13 * r < l ∧ l < 15 * r ∧ l ≠ 14 * r then
    c + α r * ((l : ℝ) - 7 * r)
  else 0

/-- Prescribed heights, used only for 0 ≤ l < 15r. -/
def knot (r l : ℕ) : ℝ :=
  if l = 0 then 0 else (l : ℝ) + c + bonus r l

theorem label_bounds (i : Fin r) : 1 ≤ label i ∧ label i ≤ r := by
  unfold label
  omega

theorem a_bounds (i : Fin r) : 5 * r + 1 ≤ a i ∧ a i ≤ 6 * r := by
  have := label_bounds i
  unfold a
  omega

theorem k_bounds (j : Fin r) : 8 * r ≤ k j ∧ k j ≤ 9 * r - 1 := by
  have := label_bounds j
  unfold k
  omega

theorem ak_center (i j : Fin r) : a i + k j = 14 * r ↔ i = j := by
  unfold a k label
  omega

theorem ak_bounds (i j : Fin r) :
    13 * r < a i + k j ∧ a i + k j < 15 * r := by
  have := a_bounds i
  have := k_bounds j
  have := label_bounds i
  omega

theorem cast_k (j : Fin r) : (k j : ℝ) = 9 * (r : ℝ) - label j := by
  have := label_bounds j
  unfold k
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl

private theorem real_r (hr : 3 ≤ r) : 3 ≤ (r : ℝ) := by exact_mod_cast hr

private theorem r_pos (hr : 3 ≤ r) : 0 < (r : ℝ) := by linarith [real_r hr]

theorem alpha_pos (hr : 3 ≤ r) : 0 < α r := by
  have := r_pos hr
  unfold α
  positivity

theorem q_bounds (hr : 3 ≤ r) : 0 < q r ∧ q r < 1 := by
  have h := alpha_pos hr
  unfold q
  exact ⟨by positivity, (div_lt_iff (by positivity : 0 < 1 + α r)).2 (by linarith)⟩

theorem q_cancel (hr : 3 ≤ r) : q r = (1 - q r) * α r := by
  have := alpha_pos hr
  unfold q
  field_simp

/-- Budget for the positive linear part of the off-diagonal correction. -/
theorem error_identity (hr : 3 ≤ r) :
    8 * (r : ℝ) * α r = c / (2 * r) := by
  have h := (r_pos hr).ne'
  unfold c α
  field_simp [h]
  ring

theorem linear_error (hr : 3 ≤ r) {l : ℕ} (h₁ : 13 * r < l) (h₂ : l < 15 * r) :
    0 < α r * ((l : ℝ) - 7 * r) ∧
    α r * ((l : ℝ) - 7 * r) < 8 * r * α r := by
  have hl : 13 * (r : ℝ) < l := by exact_mod_cast h₁
  have hu : (l : ℝ) < 15 * r := by exact_mod_cast h₂
  have hp := alpha_pos hr
  constructor
  · exact mul_pos hp (by linarith [r_pos hr])
  · rw [mul_comm (α r)]
    exact mul_lt_mul_of_pos_right (by linarith) hp

theorem bonus_bounds (hr : 3 ≤ r) (l : ℕ) :
    0 ≤ bonus r l ∧ bonus r l < 3 / 20 := by
  unfold bonus
  split
  · next h =>
      obtain ⟨hp, hu⟩ := linear_error hr h.1 h.2.1
      rw [error_identity hr] at hu
      have hsmall : c / (2 * r) < 1 / 40 := by
        rw [div_lt_iff (by linarith [real_r hr] : (0 : ℝ) < 2 * r)]
        unfold c
        linarith [real_r hr]
      unfold c at *
      constructor <;> linarith
  · norm_num

theorem finite_increment (hr : 3 ≤ r) (l : ℕ) (_hl : l + 1 < 15 * r) :
    17 / 20 < knot r (l + 1) - knot r l ∧
    knot r (l + 1) - knot r l < 23 / 20 := by
  by_cases hz : l = 0
  · subst l
    have h : ¬ (13 * r < 1) := by omega
    norm_num [knot, bonus, h, c]
  · simp only [knot, if_false, if_neg hz, Nat.cast_add, Nat.cast_one]
    have h₁ := bonus_bounds hr l
    have h₂ := bonus_bounds hr (l + 1)
    constructor <;> linarith

theorem last_increment (hr : 3 ≤ r) : 6 / 5 < top r - knot r (15 * r - 1) := by
  have hb := (bonus_bounds hr (15 * r - 1)).2
  unfold top knot
  rw [if_neg (by omega), Nat.cast_sub (by omega)]
  push_cast
  unfold c
  linarith

/-! ## Constructing the interpolant

On a segment starting at x l and going towards zero, slope is the
magnitude of the negative slope. Its increases are the coefficients of
positive-part functions. The last segment has the full width x l.
-/

def slope (r l : ℕ) : ℝ :=
  if l + 1 < 15 * r then 2 * (knot r (l + 1) - knot r l) / x l
  else (top r - knot r l) / x l

def weight (r : ℕ) : ℕ → ℝ
  | 0 => slope r 0
  | l + 1 => slope r (l + 1) - slope r l

def H (r : ℕ) (t : ℝ) : ℝ :=
  ∑ l ∈ range (15 * r), weight r l * max (x l - t) 0

@[simp] theorem x_zero : x 0 = 1 := by simp [x]

theorem x_add (l m : ℕ) : x (l + m) = x l * x m := pow_add _ l m

theorem x_succ (l : ℕ) : x (l + 1) = x l / 2 := by
  rw [x_add]
  simp [x, div_eq_mul_inv]

theorem x_pos (l : ℕ) : 0 < x l := by unfold x; positivity

theorem x_strict : StrictAnti x := by
  apply strictAnti_nat_of_succ_lt
  intro l
  rw [x_succ]
  linarith [x_pos l]

theorem weight_pos (hr : 3 ≤ r) (l : ℕ) (hl : l < 15 * r) : 0 < weight r l := by
  cases l with
  | zero =>
    have h : 1 < 15 * r := by omega
    rw [weight, slope, if_pos h]
    apply div_pos _ (x_pos 0)
    linarith [(finite_increment hr 0 h).1]
  | succ n =>
    rw [weight, sub_pos, slope, if_pos hl, slope, x_succ]
    have hu := (finite_increment hr n hl).2
    have hx := x_pos n
    split
    · next h =>
        have hb := (finite_increment hr (n + 1) h).1
        field_simp
        apply div_lt_div_of_pos_right _ hx
        linarith
    · have he : n + 1 = 15 * r - 1 := by omega
      have hb := last_increment hr
      rw [← he] at hb
      field_simp
      apply div_lt_div_of_pos_right _ hx
      linarith

theorem weight_sum (r n : ℕ) :
    ∑ l ∈ range (n + 1), weight r l = slope r n := by
  induction n with
  | zero => simp [weight]
  | succ n ih => rw [sum_range_succ, ih, weight]; ring

theorem H_above (r : ℕ) {t : ℝ} (ht : 1 ≤ t) : H r t = 0 := by
  apply sum_eq_zero
  intro l _
  have hx := x_strict.antitone (Nat.zero_le l)
  rw [x_zero] at hx
  rw [max_eq_right (sub_nonpos.mpr (hx.trans ht)), mul_zero]

theorem H_antitone (hr : 3 ≤ r) : Antitone (H r) := by
  intro t u htu
  apply sum_le_sum
  intro l hl
  exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left htu _) le_rfl)
    (weight_pos hr l (mem_range.mp hl)).le

/-- Affine interpolation on an entire interval, including its endpoints. -/
theorem segment {l : ℕ} {t : ℝ} (hl : l < 15 * r) (htu : t ≤ x l)
    (htl : l + 1 < 15 * r → x (l + 1) ≤ t) :
    H r t - H r (x l) = slope r l * (x l - t) := by
  unfold H
  rw [← sum_sub_distrib, ← weight_sum, sum_mul]
  have hs : range (l + 1) ⊆ range (15 * r) := range_mono hl
  refine (sum_subset hs ?_).symm.trans ?_
  · intro n hn he
    simp only [mem_range] at hn he
    have hx := (x_strict.antitone (show l + 1 ≤ n by omega)).trans (htl (by omega))
    rw [max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr (hx.trans htu))]
    ring
  · apply sum_congr rfl
    intro n hn
    have hx := x_strict.antitone (Nat.le_of_lt_succ (mem_range.mp hn))
    rw [max_eq_left (sub_nonneg.mpr (htu.trans hx)), max_eq_left (sub_nonneg.mpr hx)]
    ring

theorem H_knot {l : ℕ} (hl : l < 15 * r) : H r (x l) = knot r l := by
  induction l with
  | zero => rw [x_zero, H_above r le_rfl]; simp [knot]
  | succ l ih =>
    have h := segment (by omega : l < 15 * r)
      (x_strict.antitone (Nat.le_succ l)) (fun _ => le_rfl)
    rw [ih (by omega), slope, if_pos hl] at h
    have he : 2 * (knot r (l + 1) - knot r l) / x l * (x l - x (l + 1)) =
        knot r (l + 1) - knot r l := by
      rw [x_succ]
      field_simp [(x_pos l).ne']
      ring
    rw [he] at h
    exact sub_left_injective h

theorem H_zero (hr : 3 ≤ r) : H r 0 = top r := by
  let l := 15 * r - 1
  have hl : l < 15 * r := by dsimp [l]; omega
  have he : ¬l + 1 < 15 * r := by dsimp [l]; omega
  have h := segment hl (x_pos l).le (fun h => False.elim (he h))
  rw [H_knot hl, slope, if_neg he, sub_zero, div_mul_cancel₀ _ (x_pos l).ne'] at h
  exact sub_left_injective h

theorem H_upper (hr : 3 ≤ r) {t : ℝ} (ht : 0 ≤ t) : H r t ≤ top r := by
  rw [← H_zero hr]
  exact H_antitone hr ht

/-! ## The offers and their gains on plus -/

def mean (f : Fin r → ℝ) : ℝ := (∑ i, f i) / r

def p (r : ℕ) : ℝ := mean (fun i : Fin r => H r (x (a i)))

def priceJ (j : Fin r) : ℝ :=
  (1 - q r) * ((k j : ℝ) + c + α r * (2 * r - label j - c)) + q r * top r

def gainI (r : ℕ) (t : ℝ) : ℝ :=
  mean (fun i : Fin r => H r (t * x (a i))) - H r t

def gainJ (j : Fin r) (t : ℝ) : ℝ :=
  (1 - q r) * H r (t * x (k j)) + q r * H r (t * 0) - H r t

theorem mean_const (hr : 3 ≤ r) (d : ℝ) : mean (fun _ : Fin r => d) = d := by
  simp only [mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (r_pos hr).ne'

theorem mean_add (f g : Fin r → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by
  rw [mean, sum_add_distrib, add_div]
  rfl

theorem mean_sub (f g : Fin r → ℝ) :
    mean (fun i => f i - g i) = mean f - mean g := by
  rw [mean, sum_sub_distrib, sub_div]
  rfl

theorem mean_mono (f g : Fin r → ℝ) (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

theorem mean_diag (j : Fin r) (d : ℝ) :
    mean (fun i => if i = j then d else 0) = d / r := by
  simp [mean]

theorem H_plain {l : ℕ} (hl : 0 < l) (hu : l ≤ 13 * r) :
    H r (x l) = (l : ℝ) + c := by
  rw [H_knot (by omega), knot, if_neg hl.ne']
  simp [bonus, not_lt.mpr hu]

theorem H_a (i : Fin r) : H r (x (a i)) = (a i : ℝ) + c := by
  have := a_bounds i
  apply H_plain <;> omega

theorem H_k (j : Fin r) : H r (x (k j)) = (k j : ℝ) + c := by
  have := k_bounds j
  have := label_bounds j
  apply H_plain <;> omega

theorem H_aa (i j : Fin r) :
    H r (x (a i) * x (a j)) = H r (x (a i)) + H r (x (a j)) - c := by
  have := a_bounds i
  have := a_bounds j
  rw [← x_add, H_plain (by omega) (by omega), H_a, H_a, Nat.cast_add]
  ring

theorem H_ak (i j : Fin r) :
    H r (x (a i) * x (k j)) = (a i : ℝ) + k j + c + bonus r (a i + k j) := by
  have h := ak_bounds i j
  rw [← x_add, H_knot h.2, knot, if_neg (by omega), Nat.cast_add]

theorem bonus_diag (j : Fin r) : bonus r (a j + k j) = 0 := by
  simp [bonus, (ak_center j j).mpr rfl]

theorem bonus_off {i j : Fin r} (hne : i ≠ j) :
    bonus r (a i + k j) = c + α r * ((a i : ℝ) + k j - 7 * r) := by
  have h := ak_bounds i j
  rw [bonus, if_pos ⟨h.1, h.2, mt (ak_center i j).mp hne⟩, Nat.cast_add]

theorem p_lower (hr : 3 ≤ r) : 5 * (r : ℝ) < p r := by
  have lower (i : Fin r) : 5 * (r : ℝ) + 1 + c ≤ H r (x (a i)) := by
    rw [H_a]
    apply add_le_add_right
    exact_mod_cast (a_bounds i).1
  have h := mean_mono _ _ lower
  rw [mean_const hr] at h
  unfold p
  unfold c at *
  linarith

theorem initial_I (r : ℕ) : gainI r 1 = p r := by
  simp [gainI, p, H_above r le_rfl]

theorem second_I (hr : 3 ≤ r) (i : Fin r) :
    gainI r (x (a i)) = p r - c := by
  simp only [gainI, H_aa, mean_sub, mean_add, mean_const hr, p]
  ring

/-! ## The initial J and the order I then J -/

theorem initial_J_gap (hr : 3 ≤ r) (j : Fin r) :
    priceJ j - gainJ j 1 = (1 - q r) * (α r * (2 * r - label j - c)) := by
  rw [priceJ, gainJ, one_mul, mul_zero, H_zero hr, H_above r le_rfl, H_k]
  ring

theorem initial_J (hr : 3 ≤ r) (j : Fin r) : gainJ j 1 < priceJ j := by
  rw [← sub_pos, initial_J_gap hr]
  have hb : (label j : ℝ) ≤ r := by exact_mod_cast (label_bounds j).2
  apply mul_pos (sub_pos.mpr (q_bounds hr).2)
  apply mul_pos (alpha_pos hr)
  unfold c
  linarith [real_r hr]

theorem priceJ_lower (hr : 3 ≤ r) (j : Fin r) : 8 * (r : ℝ) < priceJ j := by
  apply lt_trans _ (initial_J hr j)
  rw [gainJ, one_mul, mul_zero, H_zero hr, H_above r le_rfl, H_k]
  have hk : 8 * (r : ℝ) ≤ k j := by exact_mod_cast (k_bounds j).1
  have hk' : (k j : ℝ) ≤ 9 * r := by
    exact_mod_cast (show k j ≤ 9 * r from (k_bounds j).2.trans (Nat.sub_le _ _))
  have ht : (k j : ℝ) + c < top r := by unfold c top; linarith [real_r hr]
  have h := mul_pos (q_bounds hr).1 (sub_pos.mpr ht)
  unfold c at *
  linarith

/-- Exact cancellation, before distinguishing the two cases of the bonus. -/
theorem J_after_I_gap (hr : 3 ≤ r) (i j : Fin r) :
    priceJ j - gainJ j (x (a i)) =
      (1 - q r) * (c + α r * ((a i : ℝ) + k j - 7 * r) - bonus r (a i + k j)) := by
  rw [priceJ, gainJ, mul_zero, H_zero hr, H_ak, H_a, cast_k]
  have h := congrArg (fun z => z * ((a i : ℝ) + c)) (q_cancel hr)
  dsimp only at h
  linarith only [h]

theorem J_diagonal_gap (hr : 3 ≤ r) (j : Fin r) :
    priceJ j - gainJ j (x (a j)) = (1 - q r) * (c + α r * (7 * r)) := by
  have he : (a j : ℝ) + k j = 14 * r := by exact_mod_cast (ak_center j j).mpr rfl
  rw [J_after_I_gap hr, bonus_diag, he]
  ring

theorem J_diagonal_strict (hr : 3 ≤ r) (j : Fin r) :
    gainJ j (x (a j)) < priceJ j := by
  rw [← sub_pos, J_diagonal_gap hr]
  apply mul_pos (sub_pos.mpr (q_bounds hr).2)
  have := alpha_pos hr
  unfold c
  positivity

theorem J_after_I_iff (hr : 3 ≤ r) (i j : Fin r) :
    gainJ j (x (a i)) = priceJ j ↔ i ≠ j := by
  constructor
  · rintro he rfl
    exact (J_diagonal_strict hr i).ne he
  · intro hne
    have h := J_after_I_gap hr i j
    rw [bonus_off hne, sub_self, mul_zero] at h
    exact (sub_eq_zero.mp h).symm

theorem J_after_I (hr : 3 ≤ r) (i j : Fin r) :
    gainJ j (x (a i)) ≤ priceJ j := by
  by_cases h : i = j
  · subst i
    exact (J_diagonal_strict hr j).le
  · exact ((J_after_I_iff hr i j).mpr h).le

/-! ## The reverse order

For I following k j the uniform average includes the missing bonus once.
All other terms contribute only their small linear parts above c.
-/

def err (i j : Fin r) : ℝ :=
  if i = j then 0 else α r * ((a i : ℝ) + k j - 7 * r)

theorem err_bounds (hr : 3 ≤ r) (i j : Fin r) :
    0 ≤ err i j ∧ err i j < 8 * r * α r := by
  unfold err
  split
  · have := alpha_pos hr
    have := r_pos hr
    exact ⟨le_rfl, by positivity⟩
  · have h := linear_error hr (ak_bounds i j).1 (ak_bounds i j).2
    rw [Nat.cast_add] at h
    exact ⟨h.1.le, h.2⟩

theorem mean_lt (hr : 3 ≤ r) {f g : Fin r → ℝ}
    (h : ∀ i, f i < g i) : mean f < mean g := by
  let i : Fin r := ⟨0, by omega⟩
  exact div_lt_div_of_pos_right
    (sum_lt_sum (fun j _ => (h j).le) ⟨i, mem_univ i, h i⟩) (r_pos hr)

theorem mean_error (hr : 3 ≤ r) (j : Fin r) :
    0 ≤ mean (fun i => err i j) ∧ mean (fun i => err i j) < 8 * r * α r := by
  have hl := mean_mono _ _ (fun i => (err_bounds hr i j).1)
  have hu := mean_lt hr (fun i => (err_bounds hr i j).2)
  rw [mean_const hr] at hl hu
  exact ⟨hl, hu⟩

theorem I_after_K_term (i j : Fin r) :
    H r (x (k j) * x (a i)) - H r (x (k j)) =
      H r (x (a i)) - (if i = j then c else 0) + err i j := by
  rw [mul_comm, H_ak, H_k, H_a, err]
  by_cases he : i = j
  · subst i
    rw [if_pos rfl, if_pos rfl, bonus_diag]
    ring
  · rw [if_neg he, if_neg he, bonus_off he]
    ring

theorem I_after_K_mean (hr : 3 ≤ r) (j : Fin r) :
    gainI r (x (k j)) = p r - c / r + mean (fun i => err i j) := by
  calc
    _ = mean (fun i : Fin r => H r (x (k j) * x (a i)) - H r (x (k j))) := by
      rw [mean_sub, mean_const hr, gainI]
    _ = _ := by simp only [I_after_K_term, mean_add, mean_sub, mean_diag, p]

theorem I_after_K_margin (hr : 3 ≤ r) (j : Fin r) :
    c / (2 * r) < p r - gainI r (x (k j)) := by
  have hu := (mean_error hr j).2
  rw [error_identity hr] at hu
  rw [I_after_K_mean hr]
  have he : c / (r : ℝ) = 2 * (c / (2 * r)) := by ring
  linarith

theorem I_after_K (hr : 3 ≤ r) (j : Fin r) : gainI r (x (k j)) < p r := by
  have h := I_after_K_margin hr j
  have hp : 0 < c / (2 * r) := by
    have := r_pos hr
    unfold c
    positivity
  linarith

/-! ## Other fresh purchases and the bound after two replies -/

theorem J_cap (hr : 3 ≤ r) (j : Fin r) {t : ℝ} (ht : 0 ≤ t) :
    gainJ j t ≤ top r - H r t := by
  rw [gainJ, mul_zero, H_zero hr]
  have h := mul_le_mul_of_nonneg_left (H_upper hr (mul_nonneg ht (x_pos (k j)).le))
    (sub_nonneg.mpr (q_bounds hr).2.le)
  linarith

theorem I_cap (hr : 3 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    gainI r t ≤ top r - H r t := by
  have h := mean_mono _ _ (fun i : Fin r =>
    H_upper hr (mul_nonneg ht (x_pos (a i)).le))
  rw [mean_const hr] at h
  exact sub_le_sub_right h _

theorem J_after_K_bound (hr : 3 ≤ r) (j m : Fin r) :
    gainJ m (x (k j)) < 8 * r := by
  apply lt_of_le_of_lt (J_cap hr m (x_pos _).le)
  rw [H_k]
  have h : 8 * (r : ℝ) ≤ k j := by exact_mod_cast (k_bounds j).1
  unfold top c
  linarith [real_r hr]

theorem J_after_K (hr : 3 ≤ r) (j m : Fin r) :
    gainJ m (x (k j)) < priceJ m :=
  (J_after_K_bound hr j m).trans (priceJ_lower hr m)

theorem after_omega (hr : 3 ≤ r) :
    gainI r 0 = 0 ∧ ∀ j : Fin r, gainJ j 0 = 0 := by
  constructor
  · simp only [gainI, zero_mul, mean_const hr, sub_self]
  · intro j
    simp only [gainJ, zero_mul]
    ring

/-- The ratios of single fresh replies on plus. -/
inductive Hit (r : ℕ) : ℝ → Prop
  | fromI (i : Fin r) : Hit r (x (a i))
  | fromK (j : Fin r) : Hit r (x (k j))
  | omega : Hit r 0

theorem hit_bounds (hr : 3 ≤ r) {u : ℝ} (hu : Hit r u) :
    0 ≤ u ∧ u ≤ x (5 * r + 1) := by
  cases hu with
  | fromI i => exact ⟨(x_pos _).le, x_strict.antitone (a_bounds i).1⟩
  | fromK j =>
    have := (k_bounds j).1
    exact ⟨(x_pos _).le, x_strict.antitone (by omega)⟩
  | omega => exact ⟨le_rfl, (x_pos _).le⟩

theorem two_ratio (hr : 3 ≤ r) {u v : ℝ} (hu : Hit r u) (hv : Hit r v) :
    u * v ≤ x (10 * r + 2) := by
  rw [show 10 * r + 2 = 5 * r + 1 + (5 * r + 1) by omega, x_add]
  exact mul_le_mul (hit_bounds hr hu).2 (hit_bounds hr hv).2 (hit_bounds hr hv).1
    (x_pos _).le

/-- Also applies to smaller ratios, without assuming a fresh third reply. -/
theorem remaining (hr : 3 ≤ r) {t : ℝ} (ht : t ≤ x (10 * r + 2)) :
    top r - H r t < 5 * r := by
  have h := H_antitone hr ht
  rw [H_plain (by omega) (by omega)] at h
  push_cast at h
  unfold top
  unfold c at h
  linarith

theorem after_two (hr : 3 ≤ r) {u v : ℝ} (hu : Hit r u) (hv : Hit r v) :
    top r - H r (u * v) < 5 * r :=
  remaining hr (two_ratio hr hu hv)

/-! ## The score of Z

Z keeps the sum exponent or the zero-ratio exit. The average below
enumerates paths, evaluating the score only on their returned ratios.
-/

def excluding (i : Fin r) (f : Fin r → ℝ) : ℝ :=
  (∑ j ∈ univ.erase i, f j) / ((r : ℝ) - 1)

theorem excluding_add (hr : 3 ≤ r) (i : Fin r) (d : ℝ) (f : Fin r → ℝ) :
    excluding i (fun j => d + f j) = d + excluding i f := by
  have hu : (1 : ℝ) < r := by linarith [real_r hr]
  unfold excluding
  rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega),
      Nat.cast_one, add_div, mul_div_cancel_left₀ _ (sub_pos.mpr hu).ne']

/-- The marginal of the second index is uniform despite the exclusion. -/
theorem mean_excluding (hr : 3 ≤ r) (f : Fin r → ℝ) :
    mean (fun i => excluding i f) = mean f := by
  have he (i : Fin r) : ∑ j ∈ univ.erase i, f j = (∑ j, f j) - f i :=
    eq_sub_of_add_eq (sum_erase_add _ f (mem_univ i))
  have hu : (1 : ℝ) < r := by linarith [real_r hr]
  simp only [mean, excluding, he]
  rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sub_one_mul, mul_div_cancel_left₀ _ (sub_pos.mpr hu).ne']

def scoreZ (r : ℕ) : ℝ :=
  mean (fun i : Fin r => excluding i (fun j =>
    (1 - q r) * H r (x (a i + k j)) + q r * H r 0))

theorem Z_row (hr : 3 ≤ r) (i : Fin r) :
    excluding i (fun j => (1 - q r) * H r (x (a i + k j)) + q r * H r 0) =
      H r (x (a i)) + excluding i priceJ := by
  rw [← excluding_add hr]
  unfold excluding
  congr 1
  apply sum_congr rfl
  intro j hj
  have h := (J_after_I_iff hr i j).mpr (Ne.symm (mem_erase.mp hj).1)
  rw [gainJ, mul_zero, ← x_add] at h
  dsimp only
  linarith only [h]

theorem scoreZ_eq (hr : 3 ≤ r) :
    scoreZ r = p r + mean (fun j : Fin r => priceJ j) := by
  unfold scoreZ
  simp only [Z_row hr, mean_add, mean_excluding hr, p]

/-! ## Combining reports

Expanding the perspective into the same positive parts avoids division
by zero in the merging argument. A single corner with mass on both sides
already forces a strict loss.
-/

def charge (r : ℕ) (s t : ℝ) : ℝ :=
  ∑ l ∈ range (15 * r), weight r l * max (x l * s - t) 0

theorem charge_zero (r : ℕ) {t : ℝ} (ht : 0 ≤ t) : charge r 0 t = 0 := by
  simp [charge, max_eq_right (neg_nonpos.mpr ht)]

theorem charge_ray (r : ℕ) {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    charge r s (s * u) = s * H r u := by
  rw [charge, H, mul_sum]
  apply sum_congr rfl
  intro l _
  rw [mul_left_comm s, mul_max_of_nonneg _ _ hs, mul_zero, mul_sub, mul_comm s (x l)]

theorem charge_perspective (r : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    charge r s t = s * H r (t / s) := by
  have h := charge_ray r hs.le (t / s)
  rw [mul_div_cancel₀ _ hs.ne'] at h
  exact h

variable {ι : Type*} [Fintype ι]

theorem merge_same (r : ℕ) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) (u : ℝ) :
    charge r (∑ i, s i) (∑ i, s i * u) = ∑ i, charge r (s i) (s i * u) := by
  rw [← sum_mul, charge_ray r (sum_nonneg (fun i _ => hs i)), sum_mul]
  exact sum_congr rfl (fun i _ => (charge_ray r (hs i) u).symm)

private theorem hinge_le (f : ι → ℝ) :
    max (∑ i, f i) 0 ≤ ∑ i, max (f i) 0 :=
  max_le (sum_le_sum (fun _ _ => le_max_left _ _)) (sum_nonneg (fun _ _ => le_max_right _ _))

private theorem hinge_lt (f : ι → ℝ) (i j : ι) (hi : f i < 0) (hj : 0 < f j) :
    max (∑ n, f n) 0 < ∑ n, max (f n) 0 := by
  apply max_lt
  · exact sum_lt_sum (fun _ _ => le_max_left _ _)
      ⟨i, mem_univ _, hi.trans_le (le_max_right _ _)⟩
  · exact sum_pos' (fun _ _ => le_max_right _ _)
      ⟨j, mem_univ _, hj.trans_le (le_max_left _ _)⟩

private theorem charge_sum (r : ℕ) (s t : ι → ℝ) :
    ∑ i, charge r (s i) (t i) = ∑ l ∈ range (15 * r),
      weight r l * ∑ i, max (x l * s i - t i) 0 := by
  simp only [charge, mul_sum]
  rw [sum_comm]

private theorem charge_total (r : ℕ) (s t : ι → ℝ) :
    charge r (∑ i, s i) (∑ i, t i) = ∑ l ∈ range (15 * r),
      weight r l * max (∑ i, (x l * s i - t i)) 0 := by
  simp only [charge, mul_sum, sum_sub_distrib]

theorem merge_le (hr : 3 ≤ r) (s t : ι → ℝ) :
    charge r (∑ i, s i) (∑ i, t i) ≤ ∑ i, charge r (s i) (t i) := by
  rw [charge_sum, charge_total]
  exact sum_le_sum fun l hl =>
    mul_le_mul_of_nonneg_left (hinge_le _) (weight_pos hr l (mem_range.mp hl)).le

theorem merge_lt (hr : 3 ≤ r) (s t : ι → ℝ) {l : ℕ} (hl : l < 15 * r)
    (i j : ι) (hi : x l * s i < t i) (hj : t j < x l * s j) :
    charge r (∑ n, s n) (∑ n, t n) < ∑ n, charge r (s n) (t n) := by
  rw [charge_sum, charge_total]
  apply sum_lt_sum
  · exact fun n hn =>
      mul_le_mul_of_nonneg_left (hinge_le _) (weight_pos hr n (mem_range.mp hn)).le
  · refine ⟨l, mem_range.mpr hl, mul_lt_mul_of_pos_left ?_ (weight_pos hr l hl)⟩
    exact hinge_lt _ i j (sub_neg.mpr hi) (sub_pos.mpr hj)

/-- The label-blind loss of the note. The middle witness is label 2,
with labels 1 and 3 strictly on opposite sides. -/
theorem blind_loss (hr : 3 ≤ r) :
    0 < p r - H r (mean (fun i : Fin r => x (a i))) := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨2, by omega⟩
  have hi : x (5 * r + 2) * 1 < x (a i) := by
    rw [mul_one]
    apply x_strict
    simp [a, label, i]
  have hj : x (a j) < x (5 * r + 2) * 1 := by
    rw [mul_one]
    apply x_strict
    simp [a, label, j]
  have h := merge_lt hr (fun _ : Fin r => (1 : ℝ)) (fun n => x (a n))
    (by omega : 5 * r + 2 < 15 * r) i j hi hj
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  simp only [charge_perspective r (r_pos hr), charge_perspective r zero_lt_one,
    div_one, one_mul] at h
  rw [sub_pos, p, mean, mean, lt_div_iff (r_pos hr), mul_comm]
  exact h

/-! ## A sharp common margin for strict fresh choices

The smallest strict slack over the first two purchases occurs for J
at the initial ratio with the largest label. In particular a positive
fresh margin can be chosen before specifying table or slot counts.
-/

def margin (r : ℕ) : ℝ := (1 - q r) * (α r * ((r : ℝ) - c))

theorem margin_bounds (hr : 3 ≤ r) :
    0 < margin r ∧ margin r < c / (2 * r) ∧ c / (2 * r) < c := by
  have hq := q_bounds hr
  have ha := alpha_pos hr
  have hr' := real_r hr
  have hc : c < (r : ℝ) := by unfold c; linarith
  have hpos := mul_pos ha (sub_pos.mpr hc)
  refine ⟨mul_pos (sub_pos.mpr hq.2) hpos, ?_, ?_⟩
  · rw [← error_identity hr, mul_comm (8 * (r : ℝ))]
    calc
      margin r < α r * ((r : ℝ) - c) := mul_lt_of_lt_one_left hpos (by linarith)
      _ < _ := mul_lt_mul_of_pos_left (by unfold c; linarith) ha
  · rw [div_lt_iff (by linarith : (0 : ℝ) < 2 * r)]
    unfold c
    linarith

theorem initial_margin (hr : 3 ≤ r) (j : Fin r) :
    margin r ≤ priceJ j - gainJ j 1 := by
  rw [initial_J_gap hr]
  have hb : (label j : ℝ) ≤ r := by exact_mod_cast (label_bounds j).2
  apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr (q_bounds hr).2).le
  exact mul_le_mul_of_nonneg_left (by linarith) (alpha_pos hr).le

theorem margin_attained (hr : 3 ≤ r) :
    ∃ j : Fin r, priceJ j - gainJ j 1 = margin r := by
  let j : Fin r := ⟨r - 1, by omega⟩
  have hj : label j = r := by simp only [label, j]; omega
  refine ⟨j, ?_⟩
  rw [initial_J_gap hr, hj, margin]
  ring

theorem diagonal_margin (hr : 3 ≤ r) (j : Fin r) :
    c < priceJ j - gainJ j (x (a j)) := by
  rw [J_diagonal_gap hr]
  have hp := mul_pos (sub_pos.mpr (q_bounds hr).2)
    (mul_pos (alpha_pos hr) (sub_pos.mpr (show c < 7 * (r : ℝ) by unfold c; linarith [real_r hr])))
  unfold c at *
  linarith only [hp, q_cancel hr]

/-- Either the indicated equality holds or the full common margin is paid. -/
theorem fresh_prices (hr : 3 ≤ r) {t : ℝ} (ht : t = 1 ∨ Hit r t) :
    ((t = 1 ∧ gainI r t = p r) ∨ margin r ≤ p r - gainI r t) ∧
    ∀ j : Fin r, ((∃ i, t = x (a i) ∧ i ≠ j) ∧ gainJ j t = priceJ j) ∨
      margin r ≤ priceJ j - gainJ j t := by
  obtain ⟨_, hm, hc⟩ := margin_bounds hr
  have hmc := hm.trans hc
  rcases ht with rfl | ht
  · exact ⟨Or.inl ⟨rfl, initial_I r⟩, fun j => Or.inr (initial_margin hr j)⟩
  cases ht with
  | fromI i =>
    constructor
    · right
      rw [second_I hr]
      linarith
    · intro j
      by_cases h : i = j
      · subst i
        exact Or.inr (hmc.trans (diagonal_margin hr j)).le
      · exact Or.inl ⟨⟨i, rfl, h⟩, (J_after_I_iff hr i j).mpr h⟩
  | fromK k₀ =>
    refine ⟨Or.inr (hm.trans (I_after_K_margin hr k₀)).le, ?_⟩
    intro j
    right
    have hcap := J_cap hr j (x_pos (k k₀)).le
    have hk : 8 * (r : ℝ) ≤ k k₀ := by exact_mod_cast (k_bounds k₀).1
    rw [H_k] at hcap
    unfold top at hcap
    linarith [priceJ_lower hr j, real_r hr]
  | omega =>
    obtain ⟨hi, hj⟩ := after_omega hr
    unfold c at hmc
    constructor
    · right
      linarith [p_lower hr, real_r hr]
    · intro j
      right
      linarith [hj j, priceJ_lower hr j, real_r hr]

theorem fresh_equalities (hr : 3 ≤ r) {t : ℝ} (ht : t = 1 ∨ Hit r t) :
    (gainI r t = p r ↔ t = 1) ∧
    ∀ j : Fin r, gainJ j t = priceJ j ↔ ∃ i, t = x (a i) ∧ i ≠ j := by
  have hm := (margin_bounds hr).1
  obtain ⟨hi, hj⟩ := fresh_prices hr ht
  constructor
  · constructor
    · intro he
      rcases hi with h | h
      · exact h.1
      · linarith
    · rintro rfl
      exact initial_I r
  · intro j
    constructor
    · intro he
      rcases hj j with h | h
      · exact h.1
      · linarith
    · rintro ⟨i, rfl, h⟩
      exact (J_after_I_iff hr i j).mpr h

end QFScore

end

#print axioms QFScore.weight_pos
#print axioms QFScore.segment
#print axioms QFScore.H_knot
#print axioms QFScore.H_zero
#print axioms QFScore.H_antitone
#print axioms QFScore.error_identity
#print axioms QFScore.linear_error
#print axioms QFScore.initial_I
#print axioms QFScore.initial_J_gap
#print axioms QFScore.initial_J
#print axioms QFScore.second_I
#print axioms QFScore.J_after_I_iff
#print axioms QFScore.J_diagonal_gap
#print axioms QFScore.J_diagonal_strict
#print axioms QFScore.mean_error
#print axioms QFScore.I_after_K_mean
#print axioms QFScore.I_after_K_margin
#print axioms QFScore.I_after_K
#print axioms QFScore.J_after_K
#print axioms QFScore.after_omega
#print axioms QFScore.after_two
#print axioms QFScore.scoreZ_eq
#print axioms QFScore.charge_perspective
#print axioms QFScore.charge_zero
#print axioms QFScore.merge_le
#print axioms QFScore.merge_same
#print axioms QFScore.merge_lt
#print axioms QFScore.blind_loss
#print axioms QFScore.margin_bounds
#print axioms QFScore.margin_attained
#print axioms QFScore.fresh_prices
#print axioms QFScore.fresh_equalities
