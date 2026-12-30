import RayIn
import RayOut
import RayRows
import RayGrid

/-!
# Local composition from five rays

The number of inequalities for a gate with n children is at most
4 * 5 ^ n, independent of subtree depth. The correction must
also pass separate concavity and the empty-history equality.
-/

namespace Unread

variable {I : Type} [Fintype I] [DecidableEq I]
  {w : Law I} {D : (I → V) → V} {F G : Price}
  {d e z z' R U A B C E t s : ℝ}

theorem Branch.slice {m l r : I → V} {i : I} (h : Branch m l r i) :
    Slice i m l r 1 1 := by
  refine ⟨zero_le_one, zero_le_one, h.lhs, h.rhs, ?_, h.left, h.right⟩
  funext b
  simpa only [combination, one_mul] using (h.change b).symm

theorem rays_nn {m : V} (hR : 0 ≤ R) (hU : 0 ≤ U) (h : rays R U m) : NN m := by
  intro b
  rcases h with rfl | rfl | rfl | rfl | rfl <;> cases b <;>
    simp [vec, hR, hU]

/-- Four scalar inequalities per tuple suffice for the price test. -/
theorem grid_by_tests (hw : Probability w) (hR : 0 ≤ R) (hU : 0 ≤ U)
    (he : 1 < e) (hz : 0 ≤ z') (hE : 0 ≤ E)
    (h : ∀ m, (∀ i, rays R U (m i)) →
      Tests e z' C E (rowMass w m) (net w F D m)) :
    Grid w D F (hinge e z' C E) (rays R U) := by
  intro m hm
  have hnn := (row_rules hw).row_nn m (fun i => rays_nn hR hU (hm i))
  exact (hinge_tests he hnn hz hE).mpr (h m hm)

/-- The incoming and outgoing hinges need not have the same slopes. -/
theorem hinge_gate (hw : Probability w)
    (hi : ∀ b, D (fun _ _ => 1) b = (Fintype.card I : ℝ)*t - s)
    (hc : ConcaveEach D) (hu : 0 < U) (hr : U < R)
    (hz : z = (R-U)/U) (hb : 0 ≤ B)
    (he : 1 ≤ e) (hz' : 0 ≤ z') (hE : 0 ≤ E) (hC : E ≤ C)
    (grid : Grid w D (hinge d z A B) (hinge e z' C E) (rays R U)) :
    Step w D (hinge d z A B) (hinge e z' C E) t s := by
  subst z
  refine ⟨hw, hi, ?_, ?_⟩
  · intro m l r i h b
    simpa only [one_mul] using hc i m l r 1 1 h.slice b
  · exact extend_grid (row_rules hw) hc (hinge_incoming hu hr hb)
      (hinge_outgoing he hz' hE hC) grid

end Unread

#print axioms Unread.grid_by_tests
#print axioms Unread.hinge_gate
