import ColorDefs

/-!
# Widths of the disjoint three-child construction

All sums are pointwise in the input and the child code. In particular the
three shifts reuse the same child tags. No distribution on codes is needed.
-/

namespace Unread.Color
open Finset

variable {Q : Type} [Fintype Q] {f : Bits Q → Bool}

/-- Splitting the coordinate set into blocks splits both the total number
of coordinates and the number left free. Even inconsistent masks qualify. -/
theorem width_by_block {I : Type} [Fintype I] (M : Mask (I × Q)) :
    width M = ∑ i, width (restrictTo M i) := by
  simp only [width, free, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, restrictTo]

/-- The child masks may be chosen arbitrarily. -/
theorem width_bundle (T : J → Mask Q) :
    width (bundle T) = ∑ i, width (T i) :=
  width_by_block (bundle T)

/-- For fixed child tags the shift acts by two bijections, first
`s ↦ j - s`, then subtraction of the sum of the other tags. -/
private theorem sum_request (j : J) (u : J → J) (g : J → ℝ) :
    (∑ s, g (request s j u)) = ∑ c, g c :=
  ((Equiv.subLeft j).trans (Equiv.subRight (∑ i ∈ univ.erase j, u i))).sum_comp g

/-- Sum over shifts. The two children outside `j` are charged on every
shift. The child at `j` is charged once for each requested color. -/
theorem width_cell_sum (P : Code Q) (x : Bits (J × Q)) (j : J)
    (hv : ∀ i, labels f x i = if i = j then !(gate f x) else gate f x)
    (hp : ∀ s : J, pick s (labels f x) (tags P x) = j) :
    (∑ s : J, width ((join f P s).cell x)) =
      3 * (∑ i ∈ Finset.univ.erase j, width (P.cell (block x i))) +
        auxWidth P f (block x j) := by
  have step (s : J) : width ((join f P s).cell x) =
      (∑ i ∈ univ.erase j, width (P.cell (block x i))) +
        width (P.ext (gate f x) (request s j (tags P x)) (block x j)) := by
    change width (bundle (mainCell f P s x)) = _
    rw [width_bundle, ← sum_erase_add univ _ (mem_univ j)]
    refine congrArg₂ (· + ·) (sum_congr rfl ?_) ?_
    · intro i hi
      simp only [mainCell, hp s, if_neg (mem_erase.mp hi).1]
    · simp only [mainCell, hp s, if_true]
  have hj : (!(f (block x j))) = gate f x := by
    change (!(labels f x j)) = gate f x
    rw [hv j, if_pos rfl, Bool.not_not]
  have size : (Fintype.card J : ℝ) = 3 := by simp [J]
  simp only [step, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, size]
  rw [auxWidth, hj, sum_request j (tags P x) (fun c => width (P.ext (gate f x) c (block x j)))]

/-- An extension uses all three blocks if its designated child has label
`b`. Otherwise the two undesignated blocks are free. -/
private theorem width_extension (P : Code Q) (x : Bits (J × Q)) (b : Bool) (c : J) :
    width (bundle (extension f P b c x)) =
      if labels f x c = b then ∑ i, width (P.cell (block x i))
      else width (P.cell (block x c)) := by
  have hfree : width (full Q) = 0 := by simp [width, free, full]
  rw [width_bundle]
  by_cases hc : labels f x c = b <;> simp [extension, hc, apply_ite width, hfree]

/-- Sum over extension colors at a fixed shift. Only color `j` uses
all three children, so each other child is charged twice. -/
theorem width_ext_sum (P : Code Q) (x : Bits (J × Q)) (j : J)
    (hv : ∀ i, labels f x i = if i = j then !(gate f x) else gate f x)
    (s : J) :
    auxWidth (join f P s) (gate f) x =
      2 * (∑ i ∈ Finset.univ.erase j, width (P.cell (block x i))) +
        width (P.cell (block x j)) := by
  let w : J → ℝ := fun i => width (P.cell (block x i))
  let cost : J → ℝ := fun c => width ((join f P s).ext (!(gate f x)) c x)
  have charge (c : J) : cost c = if c = j then ∑ i, w i else w c := by
    change width (bundle (extension f P (!(gate f x)) c x)) = _
    rw [width_extension, hv c]
    by_cases hc : c = j <;> simp [hc, Bool.eq_not_self, w]
  have rest : (∑ c ∈ univ.erase j, cost c) = ∑ c ∈ univ.erase j, w c := by
    refine sum_congr rfl ?_
    intro c hc
    rw [charge, if_neg (mem_erase.mp hc).1]
  change (∑ c, cost c) = 2 * (∑ i ∈ univ.erase j, w i) + w j
  rw [← sum_erase_add univ cost (mem_univ j), rest, charge j, if_pos rfl,
    ← sum_erase_add univ w (mem_univ j), ← add_assoc, two_mul]

end Unread.Color
