import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The finite upper bound for the first-read experiment. The increment
of the response curve on each grid cell is its length times a secant.
No differentiability or integration is needed. The last theorem is the
pointwise (one record at a time) maximum inequality for an active chain.
-/
open Finset

namespace ReadCost.Chain

noncomputable def response (g c x : ℝ) := (x - c) / (1 + g*x)

noncomputable def slope (g c l r : ℝ) :=
  ((1 + g*c) / (1 + g*l)) / (1 + g*r)

private theorem den {g l : ℝ} (hg : 0 ≤ g) (hl : 0 ≤ l) : 0 < 1 + g*l :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hg hl)

theorem difference {g c l r : ℝ} (hg : 0 ≤ g) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    response g c r - response g c l = (r-l)*slope g c l r := by
  have pl := (den hg hl).ne'
  have pr := (den hg hr).ne'
  unfold response slope
  field_simp
  ring

theorem decomposition {g c : ℝ} (hg : 0 ≤ g) (x : ℕ → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hstart : x 0 = c) (n : ℕ) :
    (∑ j in range n, (x (j+1) - x j) * slope g c (x j) (x (j+1))) =
      response g c (x n) := by
  have h : (fun j => (x (j+1) - x j) * slope g c (x j) (x (j+1))) =
      (fun j => response g c (x (j+1)) - response g c (x j)) :=
    funext fun j => (difference (c := c) hg (hx j) (hx (j+1))).symm
  change (∑ j in range n, ((fun j => (x (j+1) - x j) * slope g c (x j) (x (j+1))) j)) = _
  rw [h, sum_range_sub (fun j => response g c (x j))]
  simp [hstart, response]

theorem slope_nonneg {g c l r : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    0 ≤ slope g c l r :=
  div_nonneg (div_nonneg (den hg hc).le (den hg hl).le) (den hg hr).le

theorem slope_le_one {g c l r : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hcl : c ≤ l) (hr : 0 ≤ r) : slope g c l r ≤ 1 := by
  have hl := hc.trans hcl
  have h : 0 ≤ (1 + g*c) / (1 + g*l) := div_nonneg (den hg hc).le (den hg hl).le
  exact (div_le_self h (le_add_of_nonneg_right (mul_nonneg hg hr))).trans
    ((div_le_one (den hg hl)).mpr (add_le_add_left (mul_le_mul_of_nonneg_left hcl hg) _))

theorem slope_falls {g g' c c' l r : ℝ} (hg : 0 ≤ g) (hgg : g ≤ g')
    (hc' : 0 ≤ c') (hcc : c' ≤ c) (hcl : c ≤ l) (hr : 0 ≤ r) :
    slope g' c' l r ≤ slope g c l r := by
  have hg' := hg.trans hgg
  have hc := hc'.trans hcc
  have hl := hc.trans hcl
  have h : (1 + g'*c') / (1 + g'*l) ≤ (1 + g*c) / (1 + g*l) := by
    apply (div_le_div_iff (den hg' hl) (den hg hl)).mpr
    calc
      _ ≤ (1 + g'*c) * (1 + g*l) :=
        mul_le_mul_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left hcc hg') _)
          (den hg hl).le
      _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hgg) (sub_nonneg.mpr hcl)]
  unfold slope
  exact (div_le_div_of_nonneg_left (div_nonneg (den hg' hc').le (den hg' hl).le)
      (den hg hr) (add_le_add_left (mul_le_mul_of_nonneg_right hgg hr) _)).trans
        (div_le_div_of_nonneg_right h (den hg hr).le)

theorem chain_weight_falls {g g' c c' l r b b' : ℝ} (hg : 0 ≤ g) (hgg : g ≤ g')
    (hc' : 0 ≤ c') (hcc : c' ≤ c) (hcl : c ≤ l) (hr : 0 ≤ r)
    (hb' : 0 ≤ b') (hbb : b' ≤ b) :
    b' * slope g' c' l r ≤ b * slope g c l r :=
  mul_le_mul hbb (slope_falls hg hgg hc' hcc hcl hr)
    (slope_nonneg (hg.trans hgg) hc' (hc'.trans (hcc.trans hcl)) hr) (hb'.trans hbb)

/-- Invariant after each partial sum. The unsigned slack also pays for a possible
future increase of the likelihood to the running envelope M. -/
theorem reserve (w L : ℕ → ℝ) (M : ℝ) (n : ℕ)
    (hw : ∀ j, j < n → w (j+1) ≤ w j) (hM : ∀ j, j ≤ n → L j ≤ M) :
    (∑ j in range n, w j * (L (j+1) - L j)) + w n * (M - L n) ≤
        w 0 * (M - L 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have prev := ih (fun j hj => hw j (Nat.lt_succ_of_lt hj))
      (fun j hj => hM j (Nat.le_succ_of_le hj))
    have tail := mul_le_mul_of_nonneg_right (hw n (Nat.lt_succ_self n))
      (sub_nonneg.mpr (hM (n+1) (le_refl _)))
    linarith only [prev, tail]

theorem prefix_bound (w L : ℕ → ℝ) (M : ℝ) (n : ℕ)
    (hw : ∀ j, j < n → w (j+1) ≤ w j) (hM : ∀ j, j ≤ n → L j ≤ M)
    (hw0 : w 0 ≤ 1) (hwn : 0 ≤ w n) :
    (∑ j in range n, w j * (L (j+1) - L j)) ≤ M - L 0 := by
  have h := reserve w L M n hw hM
  have tail := mul_nonneg hwn (sub_nonneg.mpr (hM n (le_refl _)))
  have first := mul_le_mul_of_nonneg_right hw0 (sub_nonneg.mpr (hM 0 (Nat.zero_le n)))
  linarith only [h, tail, first]

end ReadCost.Chain

#print axioms ReadCost.Chain.difference
#print axioms ReadCost.Chain.decomposition
#print axioms ReadCost.Chain.slope_nonneg
#print axioms ReadCost.Chain.slope_le_one
#print axioms ReadCost.Chain.slope_falls
#print axioms ReadCost.Chain.chain_weight_falls
#print axioms ReadCost.Chain.reserve
#print axioms ReadCost.Chain.prefix_bound
