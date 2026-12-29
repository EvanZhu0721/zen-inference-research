import Deficiency

/-!
# The fixed-state obstruction to converting risk reductions to feedback prices

Chapter 5, "What changes if there are just n states?" Only the upper bound
is proved here. The decision has one action per state. The sampling task
may have completely different input and answer alphabets.
-/

open Finset
open scoped Classical BigOperators
noncomputable section

namespace Deficiency.FixedSharp

variable (S : Type) [Fintype S]

/-- No information. There is only one possible report. -/
def blind : Channel S Unit := deterministic fun _ => ()

/-- The report is the state itself. -/
def perfect : Channel S S := deterministic id

section Risks

variable {S} {A : Type} [Fintype A] [Nonempty A]

/-- With one report the action has to minimize the sum. -/
theorem risk_blind (g : A → S → ℝ) :
    risk (blind S) g = low (fun a => ∑ s, g a s) := by
  simp [risk, envelope, dot, col, blind, deterministic, Pi.single_apply]

/-- With identity reports the action can minimize each term separately. -/
theorem risk_perfect (g : A → S → ℝ) :
    risk (perfect S) g = ∑ s, low (fun a => g a s) := by
  simp [risk, envelope, dot, col, perfect, deterministic, Pi.single_apply]

end Risks

variable [Nonempty S]

/-- Uniform prior and unit loss for a wrong guess. -/
def uniformGuess : Decision S S where
  prior := fun _ => 1 / (Fintype.card S : ℝ)
  prob := by
    have hn : 0 < (Fintype.card S : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := S))
    refine ⟨fun _ => (one_div_pos.mpr hn).le, ?_⟩
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hn.ne']
  loss := fun a s => if a = s then 0 else 1
  unit := by
    intro a s
    by_cases ha : a = s <;> simp [ha]

/-- A fixed guess saves exactly the mass of that state. -/
theorem guess_total (a : S) :
    ∑ s, (uniformGuess S).b a s = 1 - 1 / (Fintype.card S : ℝ) := by
  have h (s : S) : (uniformGuess S).b a s =
      (uniformGuess S).prior s - (if a = s then (uniformGuess S).prior s else 0) := by
    by_cases ha : a = s <;> simp [Decision.b, uniformGuess, ha]
  simp_rw [h]
  rw [sum_sub_distrib, (uniformGuess S).prob.2]
  simp [uniformGuess]

theorem uniform_blind :
    risk (blind S) (uniformGuess S).b = 1 - 1 / (Fintype.card S : ℝ) := by
  rw [risk_blind]
  obtain ⟨a, ha⟩ := low_eq (fun a => ∑ s, (uniformGuess S).b a s)
  exact ha.trans (guess_total S a)

theorem uniform_perfect :
    risk (perfect S) (uniformGuess S).b = 0 := by
  rw [risk_perfect]
  apply sum_eq_zero
  intro s _
  apply le_antisymm
  · exact (low_le (fun a => (uniformGuess S).b a s) s).trans
      (by simp [Decision.b, uniformGuess])
  · exact le_low fun a => ((uniformGuess S).bounds a s).1

theorem uniform_gap :
    risk (blind S) (uniformGuess S).b - risk (perfect S) (uniformGuess S).b =
      1 - 1 / (Fintype.card S : ℝ) := by
  rw [uniform_blind, uniform_perfect, sub_zero]

variable {S} {I B : Type} [Fintype I] [Nonempty I] [Fintype B]

/-- One pair of monitors already bounds the magnitude of the multiplier. -/
theorem abs_factor_le (hn : 2 ≤ Fintype.card S) (T : Task S I B) {α : ℝ}
    (h : T.gain (blind S) (perfect S) = α *
      (risk (blind S) (uniformGuess S).b - risk (perfect S) (uniformGuess S).b)) :
    |α| ≤ (Fintype.card S : ℝ) / (4 * ((Fintype.card S : ℝ) - 1)) := by
  have h₁ : 1 < (Fintype.card S : ℝ) := by
    exact_mod_cast (show 1 < Fintype.card S from hn)
  have h₀ := zero_lt_one.trans h₁
  have hd := sub_pos.mpr h₁
  have hr : 1 - 1 / (Fintype.card S : ℝ) =
      ((Fintype.card S : ℝ) - 1) / (Fintype.card S : ℝ) := by
    rw [sub_div, div_self h₀.ne']
  obtain ⟨hgain, hquarter⟩ := T.abs_gain_quarter (blind S) (perfect S)
  have bound := hgain.trans hquarter
  rw [h, uniform_gap, hr, abs_mul, abs_of_pos (div_pos hd h₀), ← mul_div_assoc] at bound
  apply (le_div_iff (mul_pos (by norm_num) hd)).mpr
  linarith only [(div_le_iff h₀).mp bound]

/-- Fixed-state upper bound, with the two price and risk differences explicit. -/
theorem factor_le (hn : 2 ≤ Fintype.card S) (T : Task S I B) {α : ℝ}
    (h : T.price (perfect S) - T.price (blind S) = α *
      (risk (blind S) (uniformGuess S).b - risk (perfect S) (uniformGuess S).b)) :
    α ≤ (Fintype.card S : ℝ) / (4 * ((Fintype.card S : ℝ) - 1)) :=
  (le_abs_self α).trans (abs_factor_le hn T h)

/-- At one state the same equation holds for every multiplier. -/
theorem singleton_unrestricted (T : Task Unit I B) (α : ℝ) :
    T.price (perfect Unit) - T.price (blind Unit) = α *
      (risk (blind Unit) (uniformGuess Unit).b - risk (perfect Unit) (uniformGuess Unit).b) := by
  have he : perfect Unit = blind Unit := rfl
  rw [uniform_gap, he, sub_self]
  simp

#print axioms uniform_gap
#print axioms abs_factor_le
#print axioms factor_le
#print axioms singleton_unrestricted

end Deficiency.FixedSharp
