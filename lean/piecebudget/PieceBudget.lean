import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite support budgets for the logarithmic remainder

Recover a set function by pairing subsets with and without a fresh index.
Deleting an index then isolates its exact contribution. No sign hypothesis
on the transformed pieces enters these identities or the upper bounds.
-/

open Finset

namespace Zen.PieceBudget

variable {ι : Type*}

section Inversion

variable {R : Type*} [Ring R]

/-- The Boolean Möbius transform, including the empty subset. -/
def mobius (f : Finset ι → R) (S : Finset ι) : R :=
  ∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) * f T

/-- Adding a fresh index takes one finite difference. -/
theorem mobius_insert [DecidableEq ι] (f : Finset ι → R) {i : ι} {S : Finset ι}
    (hi : i ∉ S) :
    mobius f (insert i S) = mobius (fun T => f (insert i T)) S - mobius f S := by
  rw [mobius, sum_powerset_insert hi, mobius, mobius, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro T hT
  have hsub := mem_powerset.mp hT
  have hiT : i ∉ T := fun h => hi (hsub h)
  rw [card_insert_of_not_mem hi, card_insert_of_not_mem hiT, Nat.add_sub_add_right,
    Nat.add_comm S.card 1, Nat.add_sub_assoc (card_le_card hsub), pow_add, pow_one,
    neg_one_mul, neg_mul, sub_eq_add_neg, add_comm]

/-- Recovery holds on every finite restriction, even for a nonzero constant term. -/
theorem sum_mobius (f : Finset ι → R) (I : Finset ι) :
    ∑ S ∈ I.powerset, mobius f S = f I := by
  classical
  induction I using Finset.induction_on generalizing f with
  | empty => simp [mobius]
  | @insert i I hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib]
    refine Eq.trans (sum_congr rfl ?_) (ih (fun S => f (insert i S)))
    intro S hS
    have hiS : i ∉ S := fun h => hi (mem_powerset.mp hS h)
    rw [mobius_insert f hiS, add_comm, sub_add_cancel]

/-- Conversely, the values of all subset sums determine the coefficients uniquely. -/
theorem mobius_sum (g : Finset ι → R) (I : Finset ι) :
    mobius (fun S => ∑ T ∈ S.powerset, g T) I = g I := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    let f := fun S : Finset ι => ∑ T ∈ S.powerset, g T
    have hI : I ∈ I.powerset := mem_powerset.mpr (Subset.refl I)
    have hrest : ∑ S ∈ I.powerset.erase I, mobius f S = ∑ S ∈ I.powerset.erase I, g S := by
      refine sum_congr rfl ?_
      intro S hS
      obtain ⟨hne, hmem⟩ := mem_erase.mp hS
      have hsub := mem_powerset.mp hmem
      exact ih S ⟨hsub, fun h => hne (Subset.antisymm hsub h)⟩
    have h : ∑ S ∈ I.powerset, mobius f S = ∑ S ∈ I.powerset, g S := sum_mobius f I
    rw [← add_sum_erase _ (mobius f) hI, ← add_sum_erase _ g hI, hrest] at h
    exact add_right_cancel h

variable [DecidableEq ι]

/-- The omitted subsets form exactly the powerset after deletion. -/
theorem sum_containing (f : Finset ι → R) (I : Finset ι) (i : ι) :
    ∑ S ∈ I.powerset.filter (fun S => i ∈ S), mobius f S = f I - f (I.erase i) := by
  have h := sum_filter_add_sum_filter_not I.powerset (fun S => i ∈ S) (mobius f)
  have hno : I.powerset.filter (fun S => i ∉ S) = (I.erase i).powerset := by
    ext S
    simp only [mem_filter, mem_powerset, subset_erase]
  rw [hno, sum_mobius, sum_mobius] at h
  exact eq_sub_iff_add_eq.mpr h

/-- Count every index in the intersection once, including on overlapping supports. -/
theorem sum_card_inter (f : Finset ι → R) (I A : Finset ι) :
    ∑ S ∈ I.powerset, ((S ∩ A).card : R) * mobius f S =
      ∑ i ∈ A, (f I - f (I.erase i)) := by
  simp_rw [← sum_containing f I, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro S _
  rw [← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, nsmul_eq_mul]

end Inversion

noncomputable section

/-- Natural logarithm. The analytic estimates below stay in the domain `t < 1`. -/
def C (t : ℝ) : ℝ := -Real.log (1 - t) - t

/-- A quadratic lower bound for the exponential suffices on the full interval.
The slack in the algebraic comparison is exactly half a square. -/
theorem C_le_quadratic {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1) :
    C d ≤ d ^ 2 / (2 * (1 - d)) := by
  have hp := sub_pos.mpr hd
  let x := d + d ^ 2 / (2 * (1 - d))
  have hx : 0 ≤ x := add_nonneg hd0 (div_nonneg (sq_nonneg d) (mul_pos zero_lt_two hp).le)
  have hsq : 1 / (1 - d) + (x - d) ^ 2 / 2 = 1 + x + x ^ 2 / 2 := by
    dsimp [x]
    field_simp
    ring
  have hexp : 1 / (1 - d) ≤ Real.exp x := by
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg hx)
    rw [← hsq]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) zero_le_two)
  have hlog := (Real.log_le_iff_le_exp (one_div_pos.mpr hp)).mpr hexp
  rw [one_div, Real.log_inv] at hlog
  rw [C, sub_le_iff_le_add, add_comm]
  exact hlog

theorem C_le_sq {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 2) : C d ≤ d ^ 2 := by
  exact (C_le_quadratic hd0 (by linarith)).trans (div_le_self (sq_nonneg d) (by linarith))

/-- Apply `log r ≤ r - 1` to the ratio of the two positive denominators. -/
theorem C_sub_le {d u : ℝ} (hd : d < 1) (hu : 0 ≤ u) :
    C d - C (d - u) ≤ u * d / (1 - d) := by
  have hp := sub_pos.mpr hd
  have hq : 0 < 1 - (d - u) := by linarith
  calc
    C d - C (d - u) = Real.log ((1 - (d - u)) / (1 - d)) - u := by
      rw [C, C, Real.log_div hq.ne' hp.ne']
      ring
    _ ≤ (1 - (d - u)) / (1 - d) - 1 - u :=
      sub_le_sub_right (Real.log_le_sub_one_of_pos (div_pos hq hp)) _
    _ = u * d / (1 - d) := by
      field_simp
      ring

/-- The restriction on the total mass cannot simply be replaced by `d < 1`. -/
theorem square_bound_fails_near_one :
    ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧ d ^ 2 < C d := by
  let d := 1 - Real.exp (-2)
  have hd : d < 1 := sub_lt_self _ (Real.exp_pos _)
  have hd0 : 0 ≤ d := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have heq : C d = 2 - d := by
    rw [C, show 1 - d = Real.exp (-2) from sub_sub_cancel _ _, Real.log_exp, neg_neg]
  have hfail : d ^ 2 < C d := by
    rw [heq, sq]
    exact (mul_lt_one_of_nonneg_of_lt_one_left hd0 hd hd.le).trans (by linarith)
  refine ⟨d, ?_, hd, hfail⟩
  exact lt_of_not_ge (fun h => hfail.not_le (C_le_sq hd0 h))

section Budgets

variable {I A : Finset ι} {b : ι → ℝ} {d : ℝ}

/-- One coefficient per support, formed from all its sub-supports. -/
def weight (b : ι → ℝ) : Finset ι → ℝ :=
  mobius (fun T => C (∑ i ∈ T, b i))

/-- Every logarithm actually used by a coefficient has a positive argument. -/
theorem subset_domain (hb : ∀ i ∈ I, 0 ≤ b i) (hsum : ∑ i ∈ I, b i = d) (hd : d < 1)
    {S T : Finset ι} (hS : S ∈ I.powerset) (hT : T ∈ S.powerset) :
    0 ≤ ∑ i ∈ T, b i ∧ 0 < 1 - ∑ i ∈ T, b i := by
  have hsub : T ⊆ I := (mem_powerset.mp hT).trans (mem_powerset.mp hS)
  have hle : ∑ i ∈ T, b i ≤ d :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hb i hi)).trans_eq hsum
  exact ⟨sum_nonneg (fun i hi => hb i (hsub hi)), sub_pos.mpr (hle.trans_lt hd)⟩

theorem sum_weight (b : ι → ℝ) (I : Finset ι) :
    ∑ S ∈ I.powerset, weight b S = C (∑ i ∈ I, b i) :=
  sum_mobius (fun T => C (∑ i ∈ T, b i)) I

variable [DecidableEq ι]

theorem sum_weight_containing (b : ι → ℝ) {i : ι} (hi : i ∈ I) :
    ∑ S ∈ I.powerset.filter (fun S => i ∈ S), weight b S =
      C (∑ j ∈ I, b j) - C ((∑ j ∈ I, b j) - b i) := by
  rw [weight, sum_containing, sum_erase_eq_sub hi]

/-- Only the counted indices need nonnegative increments for this comparison. -/
theorem sum_weight_inter_le (hA : A ⊆ I) (hb : ∀ i ∈ A, 0 ≤ b i)
    (hsum : ∑ i ∈ I, b i = d) (hd : d < 1) :
    ∑ S ∈ I.powerset, ((S ∩ A).card : ℝ) * weight b S ≤
      (∑ i ∈ A, b i) * d / (1 - d) := by
  rw [weight, sum_card_inter, sum_mul, Finset.sum_div]
  refine sum_le_sum ?_
  intro i hi
  rw [sum_erase_eq_sub (hA hi), hsum]
  exact C_sub_le hd (hb i hi)

/-- All three budgets hold for the same family of coefficients. -/
theorem budgets (hb : ∀ i ∈ I, 0 ≤ b i) (hsum : ∑ i ∈ I, b i = d) (hd : d ≤ 1 / 2) :
    (∑ S ∈ I.powerset, weight b S = C d) ∧ C d ≤ d ^ 2 ∧
    (∀ i ∈ I, (∑ S ∈ I.powerset.filter (fun S => i ∈ S), weight b S =
      C d - C (d - b i)) ∧ C d - C (d - b i) ≤ b i * d / (1 - d)) ∧
    (∀ A ⊆ I, ∑ S ∈ I.powerset, ((S ∩ A).card : ℝ) * weight b S ≤
      (∑ i ∈ A, b i) * d / (1 - d)) := by
  have hd0 : 0 ≤ d := hsum ▸ sum_nonneg hb
  have hd1 : d < 1 := by linarith
  refine ⟨?_, C_le_sq hd0 hd, ?_, ?_⟩
  · rw [sum_weight, hsum]
  · intro i hi
    exact ⟨by rw [sum_weight_containing b hi, hsum], C_sub_le hd1 (hb i hi)⟩
  · intro A hA
    exact sum_weight_inter_le hA (fun i hi => hb i (hA hi)) hsum hd1

/-- The numerical factors in §3 with `b i = d * μ i`. Each of the `n` rows
charges twice its coefficient as a proposed width for the support. -/
theorem row_budgets {μ : ι → ℝ} (hμ : ∀ i ∈ I, 0 ≤ μ i) (hprob : ∑ i ∈ I, μ i = 1)
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / 2) (n : ℕ) (hA : A ⊆ I) :
    (n : ℝ) * C d ≤ n * d ^ 2 ∧
    (∑ S ∈ I.powerset, ((S ∩ A).card : ℝ) * (2 * n * weight (fun i => d * μ i) S) ≤
      2 * (∑ i ∈ A, μ i) * n * d ^ 2 / (1 - d)) ∧
    2 * (∑ i ∈ A, μ i) * n * d ^ 2 / (1 - d) ≤ 4 * (∑ i ∈ A, μ i) * n * d ^ 2 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hm : 0 ≤ ∑ i ∈ A, μ i := sum_nonneg (fun i hi => hμ i (hA hi))
  have hsum : ∑ i ∈ I, d * μ i = d := by rw [← mul_sum, hprob, mul_one]
  have h := sum_weight_inter_le (b := fun i => d * μ i) hA
    (fun i hi => mul_nonneg hd0 (hμ i (hA hi))) hsum (by linarith)
  rw [← mul_sum] at h
  refine ⟨mul_le_mul_of_nonneg_left (C_le_sq hd0 hd) hn, ?_, ?_⟩
  · have hs := mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two hn)
    rw [mul_sum] at hs
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (hs.trans_eq ?_)
    · intro S _
      exact mul_left_comm _ _ _
    · ring
  · rw [div_le_iff (by linarith : 0 < 1 - d)]
    have hs := mul_nonneg (mul_nonneg (mul_nonneg hm hn) (sq_nonneg d)) (sub_nonneg.mpr hd)
    linarith only [hs]

end Budgets

end

#print axioms mobius_insert
#print axioms sum_mobius
#print axioms mobius_sum
#print axioms sum_containing
#print axioms sum_card_inter
#print axioms C_le_quadratic
#print axioms C_le_sq
#print axioms C_sub_le
#print axioms square_bound_fails_near_one
#print axioms subset_domain
#print axioms sum_weight
#print axioms sum_weight_containing
#print axioms sum_weight_inter_le
#print axioms budgets
#print axioms row_budgets

end Zen.PieceBudget
