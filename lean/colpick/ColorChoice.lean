import ColorDefs

/-!
# Choosing the extension block at a ternary majority gate

The two ordinary blocks determine the requested color. A minority child
forces the choice of block. Only a unanimous row needs the color equation.
-/

namespace Unread.Color
open Finset

private theorem positions : ∀ j : J, j = 0 ∨ j = 1 ∨ j = 2 := by decide

private theorem truth_of_pair (v : Bits J) (b : Bool) (j : J)
    (h : ∀ i, i ≠ j → v i = b) : truth3 v = b := by
  unfold truth3
  rcases positions j with rfl | rfl | rfl
  · split
    · exact ‹v 0 = v 1›.trans (h 1 (by decide))
    · exact h 2 (by decide)
  · split
    · exact h 0 (by decide)
    · exact h 2 (by decide)
  · rw [h 0 (by decide), h 1 (by decide), if_pos rfl]

private theorem pick_of_ne (s : J) (v : Bits J) (u : J → J) (j : J)
    (hj : v j ≠ truth3 v) : pick s v u = j := by
  -- Every position preceding a minority child agrees with the majority.
  have earlier : (v 1 ≠ truth3 v → v 0 = truth3 v) ∧
      (v 2 ≠ truth3 v → v 0 = truth3 v ∧ v 1 = truth3 v) := by
    unfold truth3
    cases v 0 <;> cases v 1 <;> cases v 2 <;> decide
  rcases positions j with rfl | rfl | rfl
  · exact if_pos hj
  · simp [pick, earlier.1 hj, hj]
  · obtain ⟨h₀, h₁⟩ := earlier.2 hj
    simp [pick, h₀, h₁, hj]

/-- The color requested from block `j` uses only the other two colors. -/
theorem request_congr (s j : J) (u w : J → J) (h : ∀ i, i ≠ j → u i = w i) :
    request s j u = request s j w := by
  have hs : ∑ i ∈ univ.erase j, u i = ∑ i ∈ univ.erase j, w i :=
    sum_congr rfl fun i hi => h i (mem_erase.mp hi).1
  unfold request
  rw [hs]

private theorem request_iff (s j : J) (u : J → J) :
    u j = request s j u ↔ s + ∑ i, u i = j := by
  rw [request, eq_sub_iff_add_eq, add_sum_erase univ u (mem_univ j), eq_sub_iff_add_eq']

/-- A product qualifies exactly for the majority bit and the selected block. -/
theorem admissible_iff (s : J) (v : Bits J) (u : J → J) (b : Bool) (j : J) :
    admissible s v u b j ↔ truth3 v = b ∧ pick s v u = j := by
  -- Once the two ordinary blocks qualify, only the extension test remains.
  have ext (h : ∀ i, i ≠ j → v i = b) :
      (v j ≠ b ∨ u j = request s j u) ↔ pick s v u = j := by
    have ht := truth_of_pair v b j h
    by_cases hj : v j = b
    · have hall : ∀ i, v i = b := by
        intro i
        by_cases hi : i = j
        · exact hi.symm ▸ hj
        · exact h i hi
      simp [pick, hall, ht, request_iff]
    · have hp := pick_of_ne s v u j (by rw [ht]; exact hj)
      simp [hj, hp]
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨truth_of_pair v b j h, (ext h).mp hc⟩
  · rintro ⟨ht, hp⟩
    have h : ∀ i, i ≠ j → v i = b := by
      intro i hi
      rw [← ht]
      by_contra hne
      exact hi ((pick_of_ne s v u i hne).symm.trans hp)
    exact ⟨h, (ext h).mpr hp⟩

/-- On a hard row the minority position is independent of shift and colors. -/
theorem pick_split (s : J) (v : Bits J) (u : J → J) (j : J)
    (hv : ∀ i, v i = if i = j then !(truth3 v) else truth3 v) :
    pick s v u = j := by
  apply pick_of_ne
  have hj := hv j
  rw [if_pos rfl] at hj
  exact fun h => (Bool.not_eq_self _).mp (hj.symm.trans h)

end Unread.Color
