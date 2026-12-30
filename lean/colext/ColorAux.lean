import ColorDefs
import Mathlib.Algebra.BigOperators.Fin

/-!
# Auxiliary partitions for the colored majority construction

In §3 of the disjoint construction, a completion of an extension always
preserves the cell at the requested color. When that child has value
`b`, the extension preserves all three cells.
-/

namespace Unread.Color

variable {Q : Type} {f : Bits Q → Bool} {P : Code Q}

/-- Coverage and stability of each fixed family of auxiliary cells at a gate. -/
theorem ext_regular (h : Regular f P) (s : J)
    (adm : ∀ v u b j, admissible s v u b j ↔ truth3 v = b ∧ pick s v u = j) :
    (∀ b c x, Domain (gate f) (join f P s) b c x → Holds ((join f P s).ext b c x) x) ∧
    ∀ b c x y, Domain (gate f) (join f P s) b c x → Holds ((join f P s).ext b c x) y →
      Domain (gate f) (join f P s) b c y ∧ (join f P s).ext b c y = (join f P s).ext b c x := by
  constructor
  · intro b c x _ p
    change extension f P b c x p.1 p.2 (block x p.1 p.2) = true
    unfold extension
    split
    · exact h.hit (block x p.1) p.2
    · rfl
  · intro b c x y hx hy
    -- Read the guarantees of a child cell only where the mask includes it.
    have fixed (i : J) (hi : i = c ∨ labels f x c = b) :
        labels f y i = labels f x i ∧ tags P y i = tags P x i ∧
          P.cell (block y i) = P.cell (block x i) := by
      apply h.same (block x i) (block y i)
      intro q
      have hq : extension f P b c x i q (block y i q) = true := hy (i, q)
      rwa [extension, if_pos hi] at hq
    have hc := (fixed c (Or.inl rfl)).1
    constructor
    · by_cases hb : labels f x c = b
      · -- Cases 2 and 3. Every child label and tag is preserved.
        have hl : labels f y = labels f x := funext fun i => (fixed i (Or.inr hb)).1
        have ht : tags P y = tags P x := funext fun i => (fixed i (Or.inr hb)).2.1
        change truth3 (labels f y) ≠ b ∨ pick s (labels f y) (tags P y) = c
        rw [hl, ht]
        exact hx
      · -- Case 1. If the new parent has value b, its selected index must be c.
        by_cases hg : gate f y = b
        · right
          have ha := (adm (labels f y) (tags P y) b ((join f P s).tag y)).2 ⟨hg, rfl⟩
          by_contra hne
          exact hb (hc.symm.trans (ha.1 c (Ne.symm hne)))
        · exact Or.inl hg
    · -- The value at c also determines which blocks the new mask includes.
      change bundle (extension f P b c y) = bundle (extension f P b c x)
      apply congrArg bundle
      funext i
      unfold extension
      rw [hc]
      split
      · rename_i hi
        exact (fixed i hi).2.2
      · rfl

private theorem leaf_literal {x y : Bits Unit} (hy : Holds (leaf.cell x) y) : y = x := by
  funext q
  cases q
  simpa [leaf] using hy ()

/-- The leaf has tag zero. Only its color-zero extension allows both bits. -/
theorem leaf_regular : Regular bit leaf where
  hit x := by
    intro q
    cases q
    simp [leaf]
  same x y hy := by
    rw [leaf_literal hy]
    exact ⟨rfl, rfl, rfl⟩
  has b c x _ := by
    intro q
    cases q
    simp [leaf]
  keep b c x y hx hy := by
    by_cases hc : c = 0
    · subst c
      exact ⟨Or.inr rfl, by simp [leaf]⟩
    · have hl : Holds (leaf.cell x) y := by simpa [leaf, hc] using hy
      rw [leaf_literal hl]
      exact ⟨hx, rfl⟩

/-- The main leaf cell fixes its sole coordinate. -/
theorem width_leaf (x : Bits Unit) : width (leaf.cell x) = 1 := by
  cases hx : x () <;> simp [width, free, leaf, hx]

/-- Summing over the three requested colors charges zero, one and one. -/
theorem aux_leaf (x : Bits Unit) : auxWidth leaf bit x = 2 := by
  have zero : width (leaf.ext (!(bit x)) 0 x) = 0 := by
    simp [width, free, leaf]
  have literal (c : J) (hc : c ≠ 0) : width (leaf.ext (!(bit x)) c x) = 1 := by
    simpa [leaf, hc] using width_leaf x
  unfold auxWidth
  rw [Fin.sum_univ_three, zero, literal 1 (by decide), literal 2 (by decide),
    zero_add, one_add_one_eq_two]

-- Case 3 at height two, both shifts zero. The old intersection at x contains
-- x and lies in the main cell of x. The three-child product also admits y,
-- which falls outside that main cell. Equality of individual cells would fail.
private theorem case_three_distinction :
    let child := join bit leaf 0
    let root := join (gate bit) child 0
    let x : Bits (J × J × Unit) := fun p => !(p.1 == 0 && p.2.1 == 0)
    let y : Bits (J × J × Unit) := fun _ => true
    (∀ i, labels (gate bit) x i = true) ∧ root.tag x = 0 ∧
      (∀ p a, root.cell x p a = true →
        (p.1 = 0 → child.cell (block x 0) p.2 a = true) → root.ext true 0 x p a = true) ∧
      Holds (root.cell x) x ∧ Holds (child.cell (block x 0)) (block x 0) ∧
      Holds (root.ext true 0 x) x ∧ Holds (root.ext true 0 x) y ∧
      Holds (child.cell (block x 0)) (block y 0) ∧ ¬ Holds (root.cell x) y := by
  dsimp only [Holds]
  decide

#print axioms ext_regular
#print axioms leaf_regular
#print axioms width_leaf
#print axioms aux_leaf
#print axioms case_three_distinction

end Unread.Color
