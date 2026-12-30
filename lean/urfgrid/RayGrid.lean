import RayDefs

/-!
# From ray tests to an arbitrary finite gate

Fix all children except one. Its own price interpolates exactly on the
chosen pair of rays. Each sibling sees a change only in its coefficients.
After subtracting the correction, this gives an upper bound for each
component of the net credit, even when that credit is negative.
-/

namespace Unread

private theorem atGate_of_slice {I : Type} [Fintype I] [DecidableEq I]
    {w : Law I} {D : (I → V) → V} {F G : Price} {S : V → Prop}
    (hw : RowRules w) (hD : ConcaveEach D) (hF : Incoming F S) (hG : Outgoing G)
    {i : I} {m l r : I → V} {a b : ℝ}
    (hm : ∀ k, NN (m k)) (h : Slice i m l r a b)
    (lin : ∀ c, NN c → F c (m i) = a * F c (l i) + b * F c (r i))
    (hl : AtGate w D F G l) (hr : AtGate w D F G r) : AtGate w D F G m := by
  have hnet (t : Bool) :
      net w F D m t ≤ a * net w F D l t + b * net w F D r t := by
    have term (k : I) : F (coef w m t k) (m k) ≤
        a * F (coef w l t k) (l k) + b * F (coef w r t k) (r k) := by
      by_cases hk : k = i
      · subst k
        obtain ⟨el, er⟩ := hw.same i m l r a b h t
        rw [el, er]
        exact (lin _ (hw.coef_nn m hm t i)).le
      · rw [hw.other i m l r a b h t k hk, h.left k hk, h.right k hk]
        exact hF.convex a b _ _ _ h.ha h.hb
          (hw.coef_nn l h.lhs t k) (hw.coef_nn r h.rhs t k) (hm k)
    have total := Finset.sum_le_sum (s := Finset.univ) (fun k _ => term k)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at total
    unfold net
    rw [mul_sub, mul_sub, ← add_sub_add_comm]
    exact sub_le_sub total (hD i m l r a b h t)
  intro c hc
  calc
    inner c (net w F D m) ≤
        inner c (combination a b (net w F D l) (net w F D r)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hnet false) (hc false))
        (mul_le_mul_of_nonneg_left (hnet true) (hc true))
    _ = a * inner c (net w F D l) + b * inner c (net w F D r) := by
      unfold inner combination
      simp only [mul_add]
      ac_rfl
    _ ≤ a * G c (rowMass w l) + b * G c (rowMass w r) :=
      add_le_add (mul_le_mul_of_nonneg_left (hl c hc) h.ha)
        (mul_le_mul_of_nonneg_left (hr c hc) h.hb)
    _ ≤ G c (rowMass w m) := by
      rw [hw.row i m l r a b h]
      exact hG a b _ _ c h.ha h.hb (hw.row_nn l h.lhs) (hw.row_nn r h.rhs) hc

/-- Release the grid constraint one coordinate at a time. Only the coordinates
outside the current finite set must lie in `S`. All coordinates remain nonnegative. -/
theorem extend_grid {I : Type} [Fintype I] [DecidableEq I]
    {w : Law I} {D : (I → V) → V} {F G : Price} {S : V → Prop}
    (hw : RowRules w) (hD : ConcaveEach D) (hF : Incoming F S) (hG : Outgoing G)
    (grid : Grid w D F G S) : ∀ m, (∀ i, NN (m i)) → AtGate w D F G m := by
  suffices release : ∀ s : Finset I, ∀ m : I → V, (∀ j, NN (m j)) →
      (∀ j, j ∉ s → S (m j)) → AtGate w D F G m by
    exact fun m hm => release Finset.univ m hm (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun m _ hs => grid m (fun j => hs j (by simp))
  | @insert i s _ ih =>
    intro m hm hs
    obtain ⟨a, b, y, z, ha, hb, hy, hz, sy, sz, eq, lin⟩ := hF.decompose (m i) (hm i)
    have endpoint (v : V) (hv : NN v) (sv : S v) :
        (∀ j, NN (Function.update m i v j)) ∧ AtGate w D F G (Function.update m i v) := by
      have hn : ∀ j, NN (Function.update m i v j) :=
        (Function.forall_update_iff m (fun _ => NN)).2 ⟨hv, fun j _ => hm j⟩
      refine ⟨hn, ih _ hn ?_⟩
      refine (Function.forall_update_iff m (fun j x => j ∉ s → S x)).2 ⟨fun _ => sv, ?_⟩
      intro j hji hj
      exact hs j (by simp [hji, hj])
    obtain ⟨nl, hl⟩ := endpoint y hy sy
    obtain ⟨nr, hr⟩ := endpoint z hz sz
    have h : Slice i m (Function.update m i y) (Function.update m i z) a b :=
      ⟨ha, hb, nl, nr, by simpa only [Function.update_same] using eq,
        fun _ hji => Function.update_noteq hji _ _,
        fun _ hji => Function.update_noteq hji _ _⟩
    exact atGate_of_slice hw hD hF hG hm h (by simpa only [Function.update_same] using lin) hl hr

#print axioms Unread.extend_grid

end Unread
