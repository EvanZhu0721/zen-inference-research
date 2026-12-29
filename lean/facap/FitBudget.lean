import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A half-unit allocation for a finite set of states

Chapter 5, "What changes if there are just n states?".
The two auxiliary inequalities separate the bound on the total weight
from the tangent estimate for the sum of the required allocations.
-/

open Finset

namespace FixedBudget

/-- If each mass is at most `m` and the unspent mass is at least `m`,
at least one unit of weight is missing in total. -/
theorem weight_sum_le {S : Type*} [Fintype S] (p w : S → ℝ) {m : ℝ}
    (hm : 0 < m) (hp : ∀ s, p s ≤ m) (hw : ∀ s, w s ≤ 1)
    (hrest : m ≤ ∑ s, (p s - w s * p s)) :
    ∑ s, w s ≤ (Fintype.card S : ℝ) - 1 := by
  have h : m * 1 ≤ m * ((Fintype.card S : ℝ) - ∑ s, w s) := calc
    m * 1 = m := mul_one _
    _ ≤ ∑ s, (p s - w s * p s) := hrest
    _ ≤ ∑ s, m * (1 - w s) := by
      refine sum_le_sum fun s _ => ?_
      calc
        p s - w s * p s = p s * (1 - w s) := by rw [mul_sub, mul_one, mul_comm]
        _ ≤ m * (1 - w s) :=
          mul_le_mul_of_nonneg_right (hp s) (sub_nonneg.mpr (hw s))
    _ = _ := by
      rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  linarith only [le_of_mul_le_mul_left h hm]

/-- For total weight at most `k`, linearize `x / (a + x)` at the weighted
mass divided by `k`. Multiplying through avoids division by the actual
total weight, which may vanish. -/
theorem weighted_fraction_bound {S : Type*} [Fintype S] (p w : S → ℝ) {a k : ℝ}
    (hp : ∀ s, 0 ≤ p s) (hw : ∀ s, 0 ≤ w s) (ha : 0 < a) (hk : 0 < k)
    (hweight : ∑ s, w s ≤ k) :
    (a + (∑ s, w s * p s) / k) * (∑ s, w s * p s / (a + p s)) ≤
      ∑ s, w s * p s := by
  let d := ∑ s, w s * p s
  let u := d / k
  have hd : 0 ≤ d := sum_nonneg fun s _ => mul_nonneg (hw s) (hp s)
  have hau : 0 < a + u := add_pos_of_pos_of_nonneg ha (div_nonneg hd hk.le)
  have huk : u * k = d := div_mul_cancel₀ d hk.ne'
  apply le_of_mul_le_mul_left _ hau
  calc
    (a + u) * ((a + u) * ∑ s, w s * p s / (a + p s)) =
        ∑ s, (a + u) ^ 2 * (w s * p s / (a + p s)) := by
      rw [← mul_assoc, ← pow_two, mul_sum]
    _ ≤ ∑ s, (a * (w s * p s) + u ^ 2 * w s) := by
      refine sum_le_sum fun s _ => ?_
      rw [← mul_div_assoc, div_le_iff (add_pos_of_pos_of_nonneg ha (hp s))]
      -- The difference after clearing the denominator is a w(s) (p(s) - u)².
      linarith only [mul_nonneg (mul_nonneg ha.le (hw s)) (sq_nonneg (p s - u))]
    _ = a * d + u ^ 2 * ∑ s, w s := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ a * d + u ^ 2 * k :=
      add_le_add_left (mul_le_mul_of_nonneg_left hweight (sq_nonneg u)) _
    _ = (a + u) * d := by rw [pow_two, mul_assoc u u, huk, add_mul]

/-- The last scalar step in the fixed-state bound. Equality is allowed
both for two states and for the largest admissible value of `d`. -/
theorem coefficient_bound {n d : ℝ} (hn : 2 ≤ n) (hd : 1 / n ≤ 1 - d) :
    2 * d ≤ 2 * (1 - 1 / n) - 1 + d + d / (n - 1) := by
  have hk : 0 < n - 1 := by linarith only [hn]
  have hn0 : 0 < n := by linarith only [hn]
  apply le_of_mul_le_mul_right _ hk
  -- After multiplication by n - 1 the gap is (n - 2) (1 - d - 1/n).
  linarith only [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hd),
    div_mul_cancel₀ (1 : ℝ) hn0.ne', div_mul_cancel₀ d hk.ne']

/-- Allocate mass exactly one half to cover the minimizing action's
shifted, prior-weighted losses `g`. Zero prior entries are allowed. -/
theorem fit {S : Type} [Fintype S] (hn : 2 ≤ Fintype.card S) (p g : S → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hg : ∀ s, g s ∈ Set.Icc (0 : ℝ) (p s))
    (hd : ∀ s, (∑ t, g t) ≤ 1 - p s) :
    ∃ c : S → ℝ, (∀ s, 0 ≤ c s) ∧ (∑ s, c s = 1 / 2) ∧
      ∀ s, g s ≤ (2 * (1 - 1 / (Fintype.card S : ℝ)) - 1 + (∑ t, g t) + p s) * c s := by
  let n : ℝ := Fintype.card S
  let d := ∑ s, g s
  let a := 2 * (1 - 1 / n) - 1 + d
  have hn2 : 2 ≤ n := by
    dsimp only [n]
    exact_mod_cast hn
  have hn0 : 0 < n := by linarith only [hn2]
  have hk : 0 < n - 1 := by linarith only [hn2]
  have hd0 : 0 ≤ d := sum_nonneg fun s _ => (hg s).1
  have hda : d ≤ a := by
    dsimp only [a]
    linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hn2]
  -- Avoid dividing by a + p(s) when both terms may be zero.
  rcases hd0.eq_or_lt with hz | hpos
  · refine ⟨fun s => p s / 2, fun s => div_nonneg (hp s) zero_le_two, ?_, fun s => ?_⟩
    · rw [← sum_div, hp1]
    · have hgd : g s ≤ d := single_le_sum (fun t _ => (hg t).1) (mem_univ s)
      exact (hgd.trans hz.ge).trans
        (mul_nonneg (add_nonneg (hd0.trans hda) (hp s)) (div_nonneg (hp s) zero_le_two))
  have ha : 0 < a := hpos.trans_le hda
  have hap (s : S) : 0 < a + p s := add_pos_of_pos_of_nonneg ha (hp s)
  -- The same upper bound on every prior mass also bounds their mean.
  have hcap (s : S) : p s ≤ 1 - d := by
    linarith only [show d ≤ 1 - p s from hd s]
  have hmean : 1 / n ≤ 1 - d := by
    rw [div_le_iff hn0]
    have h := sum_le_sum (s := univ) fun s _ => hcap s
    rw [hp1, sum_const, card_univ, nsmul_eq_mul, mul_comm] at h
    exact h
  have hm : 0 < 1 - d :=
    lt_of_lt_of_le (one_div_pos.mpr hn0) hmean
  let w (s : S) := g s / p s
  have hw (s : S) : 0 ≤ w s := div_nonneg (hg s).1 (hp s)
  have hw1 (s : S) : w s ≤ 1 := div_le_one_of_le (hg s).2 (hp s)
  have hwg (s : S) : w s * p s = g s := by
    rcases (hp s).eq_or_lt with h | h
    · have hzero : g s = 0 := le_antisymm ((hg s).2.trans h.ge) (hg s).1
      rw [← h, mul_zero, hzero]
    · exact div_mul_cancel₀ _ h.ne'
  have hweight : ∑ s, w s ≤ n - 1 := by
    apply weight_sum_le p w hm hcap hw1
    simp only [hwg, sum_sub_distrib, hp1, d, le_refl]
  let b (s : S) := g s / (a + p s)
  have hsum : ∑ s, b s ≤ 1 / 2 := by
    have h := weighted_fraction_bound p w hp hw ha hk hweight
    simp only [hwg] at h
    change (a + d / (n - 1)) * (∑ s, b s) ≤ d at h
    have hcoef : 2 * d ≤ a + d / (n - 1) := coefficient_bound hn2 hmean
    apply le_of_mul_le_mul_left _ (add_pos ha (div_pos hpos hk))
    exact h.trans (by linarith only [hcoef])
  -- Give each state its minimum, then distribute the slack by the prior.
  let slack := 1 / 2 - ∑ s, b s
  have hslack (s : S) : 0 ≤ slack * p s := mul_nonneg (sub_nonneg.mpr hsum) (hp s)
  refine ⟨fun s => b s + slack * p s, fun s => ?_, ?_, fun s => ?_⟩
  · exact add_nonneg (div_nonneg (hg s).1 (hap s).le) (hslack s)
  · rw [sum_add_distrib, ← mul_sum, hp1, mul_one]
    exact add_sub_cancel _ _
  · have h : b s ≤ b s + slack * p s := le_add_of_nonneg_right (hslack s)
    change g s ≤ (a + p s) * (b s + slack * p s)
    rw [mul_comm]
    exact (div_le_iff (hap s)).mp h

/-- The mean bound on `d` alone does not suffice. With prior (3/4, 1/4)
and equal demands (1/4, 1/4), every allocation meeting the pointwise
inequalities has mass strictly greater than one half. -/
theorem mean_bound_insufficient :
    ∃ p g : Bool → ℝ, (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧
      (∀ s, g s ∈ Set.Icc (0 : ℝ) (p s)) ∧
      ((∑ s, g s) ≤ 1 - 1 / (Fintype.card Bool : ℝ)) ∧
      (∃ s, 1 - p s < ∑ t, g t) ∧
      ∀ c : Bool → ℝ,
        (∀ s, g s ≤ (2 * (1 - 1 / (Fintype.card Bool : ℝ)) - 1 +
          (∑ t, g t) + p s) * c s) → 1 / 2 < ∑ s, c s := by
  refine ⟨fun s => if s then 3 / 4 else 1 / 4, fun _ => 1 / 4,
    ?_, ?_, ?_, ?_, ⟨true, ?_⟩, ?_⟩
  · intro s
    cases s <;> norm_num
  · norm_num [Fintype.sum_bool]
  · intro s
    cases s <;> norm_num [Set.mem_Icc]
  · norm_num [Fintype.sum_bool]
  · norm_num [Fintype.sum_bool]
  · intro c hc
    have ht := hc true
    have hf := hc false
    norm_num [Fintype.sum_bool] at ht hf
    have lower : 8 / 15 ≤ ∑ s, c s := by
      rw [Fintype.sum_bool]
      linarith only [ht, hf]
    exact lt_of_lt_of_le (by norm_num) lower

end FixedBudget

#print axioms FixedBudget.weight_sum_le
#print axioms FixedBudget.weighted_fraction_bound
#print axioms FixedBudget.coefficient_bound
#print axioms FixedBudget.fit
#print axioms FixedBudget.mean_bound_insufficient
