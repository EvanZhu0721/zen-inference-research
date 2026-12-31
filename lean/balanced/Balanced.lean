import BalanceFix
import BalanceStep
import MatchPair

/-!
# A common choice of lengths for all rows and all positive orders

The intervals below are computed from a finite family itself. Their
endpoints need not be nonnegative. The balance system has a unique
positive solution for each choice of endpoints. The same solution
then controls all the indicated reverse moments simultaneously.
-/

open Finset Real

noncomputable section
namespace Balanced

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- The balance equation for specified upper endpoints. -/
def System (D : ℝ) (L : J → J → ℝ) (h : J → ℝ) : Prop :=
  (∀ j, 0 < h j) ∧ (∑ j, h j) = D ∧
    ∃ c : ℝ, ∀ j, (exp (h j) - 1) * exp (∑ k, h k / D * L j k) = c

/-- Equation (10), with no oracle for the response step. -/
theorem unique (D : ℝ) (L : J → J → ℝ) (hD : 0 < D)
    (diag : ∀ j, L j j = 0)
    (pairs : ∀ j k, j ≠ k → L j k + L k j = D) :
    ∃! h, System D L h :=
  BalanceFix.existsUnique_balance BalanceStep.response BalanceStep.monotone_dot
    D L hD diag pairs

/-- The largest of the row log odds in the chosen direction. -/
def edge (P : I → J → ℝ) (j k : J) : ℝ :=
  univ.sup' univ_nonempty (fun i => log (P i k) - log (P i j))

open Classical in
/-- Split slack equally between the two upper endpoints. -/
def envelope (D : ℝ) (P : I → J → ℝ) (j k : J) : ℝ :=
  if j = k then 0 else (edge P j k + D - edge P k j) / 2

theorem diagonal (D : ℝ) (P : I → J → ℝ) (j : J) : envelope D P j j = 0 := by
  simp [envelope]

theorem pair (D : ℝ) (P : I → J → ℝ) (j k : J) (hne : j ≠ k) :
    envelope D P j k + envelope D P k j = D := by
  simp only [envelope, if_neg hne, if_neg (Ne.symm hne)]
  ring

/-- The diameter condition is the only data needed to form the intervals. -/
theorem covers (D : ℝ) (P : I → J → ℝ)
    (diam : ∀ i l j k, (log (P i k) - log (P i j)) -
      (log (P l k) - log (P l j)) ≤ D) (i : I) (j k : J) :
    log (P i k) - log (P i j) ≤ envelope D P j k := by
  by_cases hjk : j = k
  · subst k
    simp [diagonal]
  have h1 : log (P i k) - log (P i j) ≤ edge P j k :=
    le_sup' (fun a => log (P a k) - log (P a j)) (mem_univ i)
  have h2 : edge P k j ≤ D - (log (P i k) - log (P i j)) := by
    refine sup'_le _ _ ?_
    intro l _
    linarith only [diam i l j k]
  rw [envelope, if_neg hjk]
  linarith only [h1, h2]

/-- One list, determined by the family before the order or row is chosen.
This is the unnormalized inequality (12). -/
theorem uniform (P : I → J → ℝ) (D : ℝ) (hD : 0 < D)
    (pos : ∀ i j, 0 < P i j) (norm : ∀ i, (∑ j, P i j) = 1)
    (diam : ∀ i l j k, (log (P i k) - log (P i j)) -
      (log (P l k) - log (P l j)) ≤ D) :
    ∃! h, System D (envelope D P) h ∧ ∀ (β : ℝ), 0 < β → ∀ i,
      (∑ j, (exp (h j) - 1) ^ β * (1 - exp (-β * h j)) * P i j ^ (-β))
        ≤ (exp D - 1) ^ β * (1 - exp (-β * D)) := by
  obtain ⟨h, hs, hu⟩ := unique D _ hD (diagonal D P) (pair D P)
  refine ⟨h, ⟨hs, ?_⟩, fun g hg => hu g hg.1⟩
  intro β hβ i
  obtain ⟨hh, ht, c, hc⟩ := hs
  exact MatchPair.moment_of_balance h (P i) (envelope D P) D c β
    hh hD ht (pos i) (norm i) (covers D P diam i) (diagonal D P)
    (pair D P) hc hβ

end Balanced
end

#print axioms Balanced.unique
#print axioms Balanced.covers
#print axioms Balanced.uniform
