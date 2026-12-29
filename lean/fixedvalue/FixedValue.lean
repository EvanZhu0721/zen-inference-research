import FixedProbe
import FixedSharp
import FitBudget

/-!
# The dimension-dependent conversion between information and read price

A decision problem is turned into one fixed binary sampling task. The same
task works for every report alphabet and every observation channel.
-/

open Finset
open scoped Classical BigOperators

noncomputable section

namespace Deficiency.FixedSharp

variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]

/-- Subtracting the best loss in each state first allows the unobserved
cost to satisfy a separate constraint at each state, even at a zero of
the prior. This supplies the vector demanded by the binary probe. -/
theorem conversion (hn : 2 ≤ Fintype.card S) (D : Decision S A) :
    ∃ T : Task S A Bool, ∀ {X : Type} [Fintype X] (E : Channel S X),
      T.price E = (Fintype.card S : ℝ) / (4 * ((Fintype.card S : ℝ) - 1)) *
        (risk (blind S) D.b - risk E D.b) := by
  let u := floorVec D.b
  let g : A → S → ℝ := fun i s => D.b i s - u s
  have hg (i : A) (s : S) : g i s ∈ Set.Icc (0 : ℝ) (D.prior s) := by
    have hu : 0 ≤ u s := le_low fun j => (D.bounds j s).1
    exact ⟨sub_nonneg.mpr (low_le (fun j => D.b j s) i),
      (sub_le_self _ hu).trans (D.bounds i s).2⟩
  obtain ⟨a, ha⟩ := low_eq (fun i => ∑ s, g i s)
  have hmin (i : A) : (∑ s, g a s) ≤ ∑ s, g i s :=
    ha.ge.trans (low_le (fun j => ∑ s, g j s) i)
  have hd (s : S) : (∑ t, g a t) ≤ 1 - D.prior s := by
    obtain ⟨i, hi⟩ := low_eq (fun j => D.b j s)
    have hs : g i s = 0 := sub_eq_zero.mpr hi.symm
    apply (hmin i).trans
    have he : 1 - D.prior s = ∑ t ∈ univ.erase s, D.prior t := by
      rw [← D.prob.2, sum_erase_eq_sub (mem_univ s)]
    rw [he, ← add_sum_erase _ (fun t => g i t) (mem_univ s), hs, zero_add]
    exact sum_le_sum fun t _ => (hg i t).2
  obtain ⟨c, hc, hc1, hfit⟩ := FixedBudget.fit hn D.prior (g a) D.prob.1 D.prob.2 (hg a) hd
  obtain ⟨T, hT⟩ := fixedProbe hn D.prior D.prob.1 D.prob.2 g hg a hmin c hc hc1 hfit
  have hB : D.b = fun i s => u s + 1 * g i s := by
    funext i s
    simp [g]
  have shift {X : Type} [Fintype X] (E : Channel S X) :
      risk E D.b = (∑ s, u s) + risk E g := by
    rw [hB, risk_affine E u g zero_le_one, one_mul]
  refine ⟨T, ?_⟩
  intro X _ E
  rw [hT, shift, shift, add_sub_add_left_eq_sub, risk_blind, ha]
  have hn' : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  have hp : (Fintype.card S : ℝ) ≠ 0 := by linarith
  have hq : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith
  rw [show (1 : ℝ) - 1 / (Fintype.card S : ℝ) =
    ((Fintype.card S : ℝ) - 1) / (Fintype.card S : ℝ) by field_simp]
  field_simp
  ring

/-- Sharpness allows the task to have any finite input and output types.
The hardest decision problem is guessing a uniform state. -/
theorem optimal (hn : 2 ≤ Fintype.card S) {α : ℝ}
    (h : ∀ {J : Type} [Fintype J] [Nonempty J] (D : Decision S J),
      ∃ (I B : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype B)
        (T : Task S I B), ∀ {X : Type} [Fintype X] (E : Channel S X),
          T.price E = α * (risk (blind S) D.b - risk E D.b)) :
    α ≤ (Fintype.card S : ℝ) / (4 * ((Fintype.card S : ℝ) - 1)) := by
  letI : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨I, B, iF, iN, bF, T, hT⟩ := h (uniformGuess S)
  exact factor_le hn T (by rw [hT, hT, sub_self, mul_zero, sub_zero])

end Deficiency.FixedSharp
