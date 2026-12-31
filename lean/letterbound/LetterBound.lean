import Balanced
import LogMeans

/-!
# An explicit reference law for reverse moments

Normalize the common lengths after applying the order-dependent
function f. The denominator is bounded by uniform Jensen. The
order of the quantifiers matters: lengths are chosen once, then
the order, then a row. The reference distribution is independent
of the row but may depend on the order.
-/

open Finset Real LogMeans

noncomputable section
namespace LetterBound

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def total (g : ℝ) (h : J → ℝ) : ℝ := ∑ j, f g (h j)

def reference (g : ℝ) (h : J → ℝ) (j : J) : ℝ := f g (h j) / total g h

def limit (g D : ℝ) (n : ℕ) : ℝ := (f g D / (n * f g (D / n))) ^ (1 + g)

/-- Removing the outer root in the positive-order length transform. -/
theorem power {g x : ℝ} (hg : 0 < g) (hx : 0 < x) :
    (f g x) ^ (1 + g) = (exp x - 1) ^ g * (1 - exp (-g * x)) := by
  have h0 : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have h1 : 0 < 1 - exp (-g * x) := by
    rw [sub_pos, exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hg) hx
  have hs : 0 < (1:ℝ) + g := by linarith
  have ha := mul_pos (Real.rpow_pos_of_pos h0 g) h1
  rw [f, ← Real.rpow_mul ha.le, one_div, inv_mul_cancel hs.ne', Real.rpow_one]

theorem reference_law {g : ℝ} {h : J → ℝ} (hg : 0 < g) (hh : ∀ j, 0 < h j) :
    (∀ j, 0 < reference g h j) ∧ ∑ j, reference g h j = 1 := by
  have hF : 0 < total g h := sum_pos (fun j _ => f_pos hg (hh j)) univ_nonempty
  refine ⟨fun j => div_pos (f_pos hg (hh j)) hF, ?_⟩
  simp only [reference, ← Finset.sum_div]
  exact div_self hF.ne'

/-- A single length vector and the alphabet bound in (13). -/
theorem alphabet (P : I → J → ℝ) (D : ℝ) (hD : 0 < D)
    (pos : ∀ i j, 0 < P i j) (norm : ∀ i, (∑ j, P i j) = 1)
    (diam : ∀ i l j k, (log (P i k) - log (P i j)) -
      (log (P l k) - log (P l j)) ≤ D) :
    ∃ h, Balanced.System D (Balanced.envelope D P) h ∧
      ∀ g : ℝ, 0 < g → (∀ j, 0 < reference g h j) ∧ (∑ j, reference g h j) = 1 ∧
        ∀ i, (∑ j, (reference g h j) ^ (1 + g) * P i j ^ (-g))
          ≤ limit g D (Fintype.card J) := by
  obtain ⟨h, ⟨hs, hm⟩, _⟩ := Balanced.uniform P D hD pos norm diam
  refine ⟨h, hs, ?_⟩
  intro g hg
  obtain ⟨hp, hn⟩ := reference_law hg hs.1
  refine ⟨hp, hn, ?_⟩
  intro i
  have hF : 0 < total g h := sum_pos (fun j _ => f_pos hg (hs.1 j)) univ_nonempty
  have hc : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr := mul_pos hc (f_pos hg (div_pos hD hc))
  have hmin : (Fintype.card J : ℝ) * f g (D / Fintype.card J) ≤ total g h := by
    simpa only [card_univ, total] using
      (jensen_sum hg univ_nonempty (fun j _ => hs.1 j) hs.2.1).1
  calc
    _ = (∑ j, (exp (h j) - 1) ^ g * (1 - exp (-g * h j)) * P i j ^ (-g))
          / (total g h) ^ (1 + g) := by
      rw [Finset.sum_div]
      refine sum_congr rfl ?_
      intro j _
      rw [reference, Real.div_rpow (f_pos hg (hs.1 j)).le hF.le, power hg (hs.1 j)]
      ring
    _ ≤ ((exp D - 1) ^ g * (1 - exp (-g * D))) / (total g h) ^ (1 + g) :=
      div_le_div_of_nonneg_right (hm g hg i) (Real.rpow_nonneg hF.le _)
    _ = (f g D / total g h) ^ (1 + g) := by
      rw [Real.div_rpow (f_pos hg hD).le hF.le, power hg hD]
    _ ≤ _ := Real.rpow_le_rpow (div_pos (f_pos hg hD) hF).le
      (div_le_div_of_nonneg_left (f_pos hg hD).le hr hmin) (by linarith)

end LetterBound
end

#print axioms LetterBound.power
#print axioms LetterBound.reference_law
#print axioms LetterBound.alphabet
