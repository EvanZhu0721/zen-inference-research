import Ratio

/-! Reserving a specified subdistribution of immediate answers.

The potentials are unconditional masses. Thus the cost of reading twice is
measured on the original probability space even after an immediate stop.
-/

noncomputable section
open Finset
namespace Matched
variable {I J Y : Type} [Fintype Y]

def Reserve (P : I → J → Y → ℝ) (a : Y → ℝ) (x : ℝ) : Prop :=
  (∀ y, 0 ≤ a y) ∧
  ∃ (u : Y → I → ℝ) (v : Y → J → ℝ),
    (∀ y i, 0 ≤ u y i) ∧ (∀ y j, 0 ≤ v y j) ∧
    (∀ y i j, u y i + v y j ≤ P i j y - a y) ∧
    ∀ i j, 1 - x ≤ (∑ y, a y) + ∑ y, (u y i + v y j)

def After (P : I → J → Y → ℝ) (a : Y → ℝ) (t : ℝ) : Prop :=
  ∀ x : ℝ, Reserve P a x ↔ t ≤ x

def FloorLaw (P : I → J → Y → ℝ) (g : Y → ℝ) : Prop :=
  (∀ y, 0 ≤ g y) ∧ (∀ i j y, g y ≤ P i j y) ∧ ∀ y, ∃ i j, g y = P i j y

def Frontier (P : I → J → Y → ℝ) (b t : ℝ) : Prop :=
  ∀ x : ℝ, (∃ a : Y → ℝ, (∑ y, a y) = b ∧ Reserve P a x) ↔ t ≤ x

variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Nonempty Y]
variable {P : I → J → Y → ℝ} {a g : Y → ℝ} {t : ℝ}

theorem reserve_zero (hp : ∀ i j y, 0 ≤ P i j y) (hr : ∀ i j, ∑ y, P i j y = 1)
    (x : ℝ) : Reserve P 0 x ↔ Capped P x := by
  rw [access_iff hp hr, show matrix P = fun y => clipped (fun i j => P i j y) from rfl,
    ← common_marginals (fun y i j => P i j y) (fun y i j => hp i j y)]
  simp only [Reserve,Pi.zero_apply,sub_zero,sum_const_zero,zero_add,le_refl,
    implies_true,true_and]

theorem Price.after_zero (hp : ∀ i j y, 0 ≤ P i j y)
    (hr : ∀ i j, ∑ y, P i j y = 1) (ht : Price P t) : After P 0 t :=
  fun x => (reserve_zero hp hr x).trans (ht.1 x)

theorem After.unique {v : ℝ} (ht : After P a t) (hv : After P a v) : t = v :=
  le_antisymm ((ht v).mp ((hv v).mpr le_rfl)) ((hv t).mp ((ht t).mpr le_rfl))

theorem Reserve.le_floor (hg : FloorLaw P g) {x : ℝ} (hx : Reserve P a x) :
    ∀ y, a y ≤ g y := by
  obtain ⟨_,u,v,hu,hv,h,_⟩ := hx
  intro y
  obtain ⟨i,j,he⟩ := hg.2.2 y
  rw [he]
  exact sub_nonneg.mp ((add_nonneg (hu y i) (hv y j)).trans (h y i j))

end Matched
