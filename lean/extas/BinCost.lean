import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binomial extension costs

The index `i` in the sum corresponds to `j = s + i` in the extension argument.
All divisions involving costs are in ℝ. The index `r / 2` is natural division.
-/

namespace Extension.Binomial

open Finset

noncomputable section

variable {r s : ℕ}

/-- Cost per unit of unscaled extension mass originating at size `s`. -/
def K (r s : ℕ) : ℝ :=
  (r.choose s : ℝ) * ∑ i ∈ range (r - s), 1 / ((s + i).choose s : ℝ)

/-- The difference of two successive boundary terms is the next summand
multiplied by `s - 1`. The identity also holds at the empty sum. -/
theorem telescope (hsr : s ≤ r) :
    ((s : ℝ) - 1) * (∑ i ∈ range (r - s), 1 / ((s + i).choose s : ℝ)) =
      (s : ℝ) - r / (r.choose s : ℝ) := by
  induction r, hsr using Nat.le_induction with
  | base => simp
  | succ r h ih =>
    have h₀ : (r.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    have h₁ : ((r + 1).choose s : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le.step h)).ne'
    have step : ((r : ℝ) + 1) / ((r + 1).choose s : ℝ) =
        ((r : ℝ) + 1 - s) / (r.choose s : ℝ) := by
      apply (div_eq_div_iff h₁ h₀).mpr
      have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq r s)
      push_cast [Nat.cast_sub (Nat.le.step h)] at hc
      exact (mul_comm _ _).trans (hc.trans (mul_comm _ _))
    rw [show r + 1 - s = r - s + 1 by omega, sum_range_succ, mul_add, ih,
      Nat.add_sub_of_le h, Nat.cast_add, Nat.cast_one, step]
    ring

/-- The inner sum in the form used in the manuscript's size argument. -/
theorem reciprocal_sum (hs : 2 ≤ s) (hsr : s ≤ r) :
    (∑ i ∈ range (r - s), 1 / ((s + i).choose s : ℝ)) =
      (s : ℝ) / (s - 1 : ℝ) * (1 - 1 / ((r - 1).choose (s - 1) : ℝ)) := by
  have hs' : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have h₀ : (r.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hsr).ne'
  have h₁ : ((r - 1).choose (s - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : s - 1 ≤ r - 1)).ne'
  have h : (r : ℝ) / r.choose s = (s : ℝ) / (r - 1).choose (s - 1) := by
    have hc := Nat.succ_mul_choose_eq (r - 1) (s - 1)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ r),
      Nat.sub_add_cancel (by omega : 1 ≤ s), mul_comm _ s] at hc
    exact (div_eq_div_iff h₀ h₁).mpr (by exact_mod_cast hc)
  apply mul_left_cancel₀ (sub_pos.mpr hs').ne'
  rw [telescope hsr, h, ← mul_assoc, mul_div_cancel₀ _ (sub_pos.mpr hs').ne']
  ring

/-- Clearing the factor `s - 1` is valid even at `s = 1`, where the
resulting identity carries no information about the cost. -/
theorem K_mul (hsr : s ≤ r) :
    ((s : ℝ) - 1) * K r s = (s : ℝ) * r.choose s - r := by
  have h : (r.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hsr).ne'
  unfold K
  rw [mul_left_comm, telescope hsr, mul_sub, mul_div_cancel₀ _ h, mul_comm]

/-- Closed form, including the zero cost when `s = r`. -/
theorem K_closed (hs : 2 ≤ s) (hsr : s ≤ r) :
    K r s = ((s : ℝ) * r.choose s - r) / ((s : ℝ) - 1) := by
  have h : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  exact (eq_div_iff (sub_ne_zero.mpr h.ne')).mpr ((mul_comm _ _).trans (K_mul hsr))

/-- The singular index contributes a harmonic sum. -/
theorem K_one (r : ℕ) :
    K r 1 = (r : ℝ) * ∑ i ∈ range (r - 1), 1 / ((i : ℝ) + 1) := by
  simp [K, Nat.choose_one_right, add_comm]

private theorem harmonic_lt {n : ℕ} (hn : 3 ≤ n) :
    (∑ i ∈ range n, 1 / ((i : ℝ) + 1)) < (n : ℝ) - 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [sum_range_succ]
  | succ n _ ih =>
    have h : 1 / ((n : ℝ) + 1) ≤ 1 := by
      have hn := Nat.cast_nonneg (α := ℝ) n
      rw [div_le_iff (by linarith), one_mul]
      exact le_add_of_nonneg_left hn
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith

private theorem choose_step (hsr : s ≤ r) :
    ((s : ℝ) + 1) * r.choose (s + 1) = (r.choose s : ℝ) * (r - (s : ℝ)) := by
  have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq r s)
  push_cast [Nat.cast_sub hsr] at hc
  exact (mul_comm _ _).trans hc

private theorem choose_two (hr : 1 ≤ r) :
    2 * (r.choose 2 : ℝ) = (r : ℝ) * (r - (1 : ℝ)) := by
  simpa [Nat.choose_one_right, one_add_one_eq_two] using choose_step hr

/-- Compare the harmonic endpoint with the first nonsingular index. -/
theorem K_one_lt_two (hr : 4 ≤ r) : K r 1 < K r 2 := by
  have h := harmonic_lt (n := r - 1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [K_one, K_closed le_rfl (by omega : 2 ≤ r)]
  push_cast
  rw [choose_two (by omega), show (2 : ℝ) - 1 = 1 by norm_num, div_one]
  linarith [mul_lt_mul_of_pos_left h hr']

/-- An interior binomial coefficient strictly exceeds the endpoint value `r`. -/
private theorem choose_interior (hs : 2 ≤ s) (hsr : s + 1 < r) :
    (r : ℝ) < r.choose s := by
  have left (k : ℕ) (hk : 2 ≤ k) : k ≤ r / 2 → r.choose 2 ≤ r.choose k := by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih =>
      intro h
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left h)
  have h : r.choose 2 ≤ r.choose s := by
    by_cases hm : s ≤ r / 2
    · exact left s hs hm
    · rw [← Nat.choose_symm (by omega : s ≤ r)]
      exact left (r - s) (by omega) (by omega)
  have hr : (4 : ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
  apply lt_of_lt_of_le _ (Nat.cast_le.mpr h)
  nlinarith [choose_two (by omega : 1 ≤ r)]

/-- Exact adjacent difference. The sign switches at `r / 2`, including
for odd `r`, where the two middle binomial coefficients are equal. -/
theorem K_step (hsr : s + 1 ≤ r) :
    (s : ℝ) * (s - 1 : ℝ) * (K r (s + 1) - K r s) =
      ((s : ℝ) - 1) * (r - 2 * (s : ℝ) - 1) * r.choose s + r - r.choose s := by
  have h : s ≤ r := by omega
  have hn := K_mul hsr
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, choose_step h] at hn
  calc
    _ = ((s : ℝ) - 1) * (s * K r (s + 1)) - s * (((s : ℝ) - 1) * K r s) := by ring
    _ = _ := by rw [hn, K_mul h]; ring

theorem K_rises (hs : 1 ≤ s) (hlt : s < r / 2) : K r s < K r (s + 1) := by
  by_cases h : s = 1
  · subst s
    exact K_one_lt_two (by omega)
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
  have hr : 2 * (s : ℝ) + 2 ≤ r := by exact_mod_cast (show 2 * s + 2 ≤ r by omega)
  have hprod : 1 ≤ ((s : ℝ) - 1) * (r - 2 * (s : ℝ) - 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  apply sub_pos.mp
  apply lt_of_mul_lt_mul_left _ (mul_nonneg (Nat.cast_nonneg (α := ℝ) s)
    (show 0 ≤ (s : ℝ) - 1 by linarith))
  rw [mul_zero, K_step (by omega)]
  linarith [mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg (α := ℝ) (r.choose s))]

theorem K_falls (hm : r / 2 ≤ s) (hsr : s + 1 < r) : K r (s + 1) < K r s := by
  by_cases h : s = 1
  · subst s
    have hr : r = 3 := by omega
    subst r
    norm_num [K, Nat.choose, sum_range_succ]
  have hs : 2 ≤ s := by omega
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hr : (r : ℝ) ≤ 2 * (s : ℝ) + 1 := by exact_mod_cast (show r ≤ 2 * s + 1 by omega)
  have hprod : ((s : ℝ) - 1) * (r - 2 * (s : ℝ) - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  apply sub_neg.mp
  apply lt_of_mul_lt_mul_left _ (mul_nonneg (Nat.cast_nonneg (α := ℝ) s)
    (show 0 ≤ (s : ℝ) - 1 by linarith))
  rw [mul_zero, K_step hsr.le]
  linarith [choose_interior hs hsr,
    mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg (α := ℝ) (r.choose s))]

/-- The maximizer is unique, even for `r = 2` and `r = 3`. -/
theorem K_lt_middle (hs : 1 ≤ s) (hsr : s < r) (hne : s ≠ r / 2) :
    K r s < K r (r / 2) := by
  rcases lt_or_gt_of_ne hne with h | h
  · suffices ∀ t : ℕ, s + 1 ≤ t → t ≤ r / 2 → K r s < K r t from this _ h le_rfl
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => K_rises hs h
    | succ t _ ih =>
      intro ht
      exact (ih (by omega)).trans (K_rises (by omega) ht)
  · have hm : r / 2 + 1 ≤ s := h
    clear h hne hs
    induction s, hm using Nat.le_induction with
    | base => exact K_falls le_rfl hsr
    | succ s _ ih => exact (K_falls (by omega) hsr).trans (ih (by omega))

/-- The actual maximum over all admissible origins. -/
def maxK (r : ℕ) (hr : 2 ≤ r) : ℝ :=
  (Ico 1 r).sup' (nonempty_Ico.mpr hr) (K r)

theorem maxK_eq (hr : 2 ≤ r) : maxK r hr = K r (r / 2) := by
  apply le_antisymm
  · apply sup'_le
    intro s hs
    obtain ⟨hl, hu⟩ := mem_Ico.mp hs
    by_cases h : s = r / 2
    · exact le_of_eq (congrArg (K r) h)
    · exact (K_lt_middle hl hu h).le
  · exact le_sup' (K r) (mem_Ico.mpr ⟨by omega, by omega⟩)

/-- Middle binomial coefficient, cast to ℝ before any cost arithmetic. -/
def M (r : ℕ) : ℝ := r.choose (r / 2)

/-- Precisely the two cases where the maximizing index is singular. -/
theorem maxK_small : maxK 2 (by omega) = 2 ∧ maxK 3 (by omega) = 9 / 2 := by
  norm_num [maxK_eq, K, Nat.choose, sum_range_succ]

theorem maxK_closed (hr : 4 ≤ r) :
    maxK r (by omega) = M r + (M r - r) / (↑(r / 2) - (1 : ℝ)) := by
  have hm : (1 : ℝ) < ↑(r / 2) := by exact_mod_cast (show 1 < r / 2 by omega)
  rw [maxK_eq, K_closed (by omega) (by omega)]
  unfold M
  field_simp [(sub_pos.mpr hm).ne']
  ring

/-- Normalize the residual after the two terms displayed in the manuscript. -/
def correction (r : ℕ) (hr : 2 ≤ r) : ℝ :=
  (r : ℝ)^2 * (maxK r hr / M r - (1 + 2 / (r : ℝ)))

theorem M_pos (r : ℕ) : 0 < M r :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

theorem maxK_expand (hr : 2 ≤ r) :
    maxK r hr = M r * (1 + 2 / (r : ℝ) + correction r hr / (r : ℝ)^2) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  unfold correction
  rw [mul_comm ((r : ℝ)^2), mul_div_cancel_right₀ _ (pow_ne_zero 2 hr'.ne'),
    add_sub_cancel, mul_div_cancel₀ _ (M_pos r).ne']

/-- The only parity dependence comes from replacing `r / 2` by its floor. -/
theorem correction_mul (hr : 4 ≤ r) :
    let d : ℝ := 2 + ↑(r % 2)
    correction r (by omega) * ((r : ℝ) - d) =
      2 * (d * r - (r : ℝ)^3 / M r) := by
  have hm : (1 : ℝ) < ↑(r / 2) := by exact_mod_cast (show 1 < r / 2 by omega)
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h : (r : ℝ) = 2 * ↑(r / 2) + ↑(r % 2) := by
    exact_mod_cast (show r = 2 * (r / 2) + r % 2 by omega)
  dsimp only
  unfold correction
  rw [maxK_closed hr]
  field_simp [(sub_pos.mpr hm).ne', hr'.ne', (M_pos r).ne']
  rw [h]
  ring

/-- A single comparison to column three suffices to control the error. -/
private theorem cube_lt (hr : 6 ≤ r) : (r : ℝ)^3 < 12 * M r := by
  have h : (6 : ℝ) ≤ r := by exact_mod_cast hr
  have h₃ := choose_step (by omega : 2 ≤ r)
  norm_num at h₃
  have hmid : (r.choose 3 : ℝ) ≤ M r := Nat.cast_le.mpr (Nat.choose_le_middle 3 r)
  have hmul : 6 * (r.choose 3 : ℝ) = (r : ℝ) * (r - (1 : ℝ)) * (r - (2 : ℝ)) := by
    rw [← choose_two (by omega)]
    linarith
  have h₂ : (r : ℝ)^2 < 2 * (r - (1 : ℝ)) * (r - (2 : ℝ)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sub_nonneg.mpr h)]
  linarith [mul_lt_mul_of_pos_left h₂ (show (0 : ℝ) < r by linarith)]

/- Write `q = r³ / M` and `c` for the normalized residual. Once `0 < c < 12`
is known, subtracting `2*d*r` gives `(c - 2*d)*r = c*d - 2*q`. -/
private theorem control {x d q c : ℝ} (hx : 6 ≤ x) (hd : 2 ≤ d) (hd' : d ≤ 3)
    (hq : 0 < q) (hq' : q < 12) (he : c * (x - d) = 2 * (d * x - q)) :
    0 < c ∧ c < 12 ∧ |c - 2 * d| < 36 / x := by
  have hx' : 0 < x := by linarith
  have hden : 0 < x - d := by linarith
  have hc : 0 < c := by
    apply lt_of_mul_lt_mul_right _ hden.le
    linarith [mul_le_mul_of_nonneg_right hd hx'.le]
  have hc' : c < 12 := by
    apply lt_of_mul_lt_mul_right _ hden.le
    linarith [mul_le_mul_of_nonneg_right hd' hx'.le]
  refine ⟨hc, hc', ?_⟩
  have ha : |c - 2 * d| * x = |(c - 2 * d) * x| := by rw [abs_mul, abs_of_pos hx']
  rw [lt_div_iff hx', ha, abs_lt]
  constructor
  · linarith [mul_nonneg hc.le (show 0 ≤ d by linarith)]
  · linarith [mul_le_mul_of_nonneg_left hd' hc.le]

/-- Explicit parity-sensitive second-order estimate, valid from `r = 5`. -/
theorem correction_bounds (hr : 5 ≤ r) :
    let c := correction r (by omega)
    0 < c ∧ c < 12 ∧ |c - (4 + 2 * (↑(r % 2) : ℝ))| < 36 / (r : ℝ) := by
  by_cases h : r = 5
  · subst r
    norm_num [correction, maxK_closed (show 4 ≤ 5 by omega), M, Nat.choose, abs_of_neg]
  have hr₆ : 6 ≤ r := by omega
  have hx : (6 : ℝ) ≤ r := by exact_mod_cast hr₆
  have hp : (↑(r % 2) : ℝ) ≤ 1 := by exact_mod_cast (show r % 2 ≤ 1 by omega)
  have hq : 0 < (r : ℝ)^3 / M r :=
    div_pos (pow_pos (by linarith) 3) (M_pos r)
  have hq' := (div_lt_iff (M_pos r)).mpr (cube_lt hr₆)
  rw [show 4 + 2 * (↑(r % 2) : ℝ) = 2 * (2 + ↑(r % 2)) by ring]
  exact control hx (by linarith [Nat.cast_nonneg (α := ℝ) (r % 2)])
    (by linarith) hq hq' (correction_mul (by omega : 4 ≤ r))

/-- A finite two-sided version of the manuscript's asymptotic estimate. -/
theorem maxK_bounds (hr : 5 ≤ r) :
    M r * (1 + 2 / (r : ℝ)) < maxK r (by omega) ∧
    maxK r (by omega) < M r * (1 + 2 / (r : ℝ) + 12 / (r : ℝ)^2) := by
  obtain ⟨hl, hu, _⟩ := correction_bounds hr
  have hs : 0 < (r : ℝ)^2 :=
    pow_pos (by exact_mod_cast (show 0 < r by omega)) 2
  rw [maxK_expand]
  exact ⟨mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (div_pos hl hs)) (M_pos r),
    mul_lt_mul_of_pos_left (add_lt_add_left (div_lt_div_of_pos_right hu hs) _) (M_pos r)⟩

/-- At four addresses the lower estimate fails in the opposite direction. -/
theorem maxK_four : maxK 4 (by omega) < M 4 * (1 + 2 / (4 : ℝ)) := by
  rw [maxK_closed (by omega)]
  norm_num [M, Nat.choose]

#print axioms reciprocal_sum
#print axioms K_closed
#print axioms K_one
#print axioms K_step
#print axioms K_lt_middle
#print axioms maxK_eq
#print axioms maxK_small
#print axioms maxK_closed
#print axioms maxK_expand
#print axioms correction_bounds
#print axioms maxK_bounds
#print axioms maxK_four

end

end Extension.Binomial
