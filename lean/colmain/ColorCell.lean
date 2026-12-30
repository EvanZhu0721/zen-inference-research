import ColorDefs

/-!
# Main cells of the ternary construction

The two ordinary blocks determine the requested color. The extension block
can change its label or tag, so we only transport its domain membership and
its extension mask.
-/

namespace Unread.Color

variable {Q : Type} {f : Bits Q → Bool} {P : Code Q}

/-- For a fixed shift, every input belongs to its assigned product cell.
Every completion of that cell has the same gate value, color and mask. -/
theorem cell_regular (h : Regular f P) (s : J)
    (adm : ∀ v u b j, admissible s v u b j ↔ truth3 v = b ∧ pick s v u = j)
    (req : ∀ (j : J) (u w : J → J), (∀ i, i ≠ j → u i = w i) →
      request s j u = request s j w) :
    (∀ x, Holds ((join f P s).cell x) x) ∧
      ∀ x y, Holds ((join f P s).cell x) y →
        gate f y = gate f x ∧ (join f P s).tag y = (join f P s).tag x ∧
          (join f P s).cell y = (join f P s).cell x := by
  have valid (x : Bits (J × Q)) :
      admissible s (labels f x) (tags P x) (gate f x) ((join f P s).tag x) :=
    (adm _ _ _ _).mpr ⟨rfl, rfl⟩
  constructor
  · intro x
    rintro ⟨i, q⟩
    change mainCell f P s x i q (block x i q) = true
    dsimp only [mainCell]
    split
    · subst i
      exact h.has _ _ _ (valid x).2 q
    · exact h.hit _ q
  · intro x y hxy
    let j := pick s (labels f x) (tags P x)
    let b := gate f x
    let c := request s j (tags P x)
    have inside (i : J) : Holds (mainCell f P s x i) (block y i) :=
      fun q => hxy (i, q)
    -- Fix the masks and colors outside j before using the extension.
    have outside (i : J) (hi : i ≠ j) :
        labels f y i = labels f x i ∧ tags P y i = tags P x i ∧
          P.cell (block y i) = P.cell (block x i) := by
      apply h.same
      simpa only [mainCell, if_neg hi] using inside i
    have hc : request s j (tags P y) = c :=
      req j _ _ fun i hi => (outside i hi).2.1
    have at_j : Holds (P.ext b c (block x j)) (block y j) := by
      simpa only [mainCell, if_pos rfl] using inside j
    obtain ⟨hdom, hext⟩ := h.keep b c (block x j) (block y j) (valid x).2 at_j
    -- Recheck the original choice (b, j) on y without assuming it was picked.
    have hy : admissible s (labels f y) (tags P y) b j := by
      refine ⟨fun i hi => (outside i hi).1.trans ((valid x).1 i hi), ?_⟩
      rw [hc]
      exact hdom
    obtain ⟨hb, hj⟩ := (adm _ _ _ _).mp hy
    refine ⟨hb, hj, ?_⟩
    change bundle (mainCell f P s y) = bundle (mainCell f P s x)
    apply congrArg bundle
    funext i
    have hg : gate f y = b := hb
    simp only [mainCell, hj, hg, hc]
    by_cases hi : i = j
    · subst i
      simpa only [if_pos rfl] using hext
    · simpa only [if_neg hi] using (outside i hi).2.2

end Unread.Color
