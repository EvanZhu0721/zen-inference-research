import Promise

/-!
Necessary bounds for a recomputed two-by-two promise (locclip, §§1–2).
The stopping masses below are chosen after restricting the input table.
-/

open Finset

namespace Matched.Promise

section Bounds

variable {I J Y : Type} [Fintype Y] [Nonempty Y] {P : I → J → Y → ℝ} {D : ℝ}

/-- A cap supplies additive stopping masses with at most D mass left in
each cell. Feasibility suffices, even if the cap is slack. -/
theorem capped_residuals [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (h : Capped P D) (hp : ∀ i j y, 0 ≤ P i j y) (hr : ∀ i j, ∑ y, P i j y = 1) :
    ∃ (u : I → Y → ℝ) (v : J → Y → ℝ) (r : I → J → Y → ℝ),
      (∀ i y, 0 ≤ u i y) ∧ (∀ j y, 0 ≤ v j y) ∧ (∀ i j y, 0 ≤ r i j y) ∧
      (∀ i j, (∑ y, r i j y) ≤ D) ∧
      ∀ i j y, P i j y = u i y + v j y + r i j y := by
  have tests := (access_iff hp hr D).mp h
  obtain ⟨u, v, hu, hv, hfit, hmass⟩ :=
    (common_marginals (fun y i j => P i j y) (fun y i j => hp i j y) (1 - D)).mpr tests
  refine ⟨fun i y => u y i, fun j y => v y j, fun i j y => P i j y - (u y i + v y j),
    fun i y => hu y i, fun j y => hv y j, fun i j y => sub_nonneg.mpr (hfit y i j), ?_, ?_⟩
  · intro i j
    rw [sum_sub_distrib, hr]
    linarith only [hmass i j]
  · intro i j y
    exact (add_sub_cancel _ _).symm

private theorem le_sum_pos (f : Y → ℝ) (y : Y) : f y ≤ ∑ z, max (f z) 0 :=
  (le_max_left (f y) 0).trans (single_le_sum (f := fun z => max (f z) 0)
    (fun _ _ => le_max_right _ _) (mem_univ y))

/-- The whole positive-part sum at the chosen corner is bounded by its
residual mass. Permuting the two pairs of indices covers all four corners. -/
theorem Local.corner_sum (h : Local P D) (hp : ∀ i j y, 0 ≤ P i j y)
    (hr : ∀ i j, ∑ y, P i j y = 1) (i i' : I) (j j' : J) :
    (∑ y, max (P i j y - P i j' y - P i' j y) 0) ≤ D := by
  obtain ⟨u, v, r, hu, hv, hn, hm, he⟩ :=
    capped_residuals (h i i' j j') (fun _ _ _ => hp _ _ _) (fun _ _ => hr _ _)
  refine le_trans (sum_le_sum ?_) (hm false false)
  intro y _
  refine max_le ?_ (hn false false y)
  let Q := square P i i' j j'
  change Q false false y - Q false true y - Q true false y ≤ _
  simp only [Q, he]
  linarith only [hu true y, hv true y, hn false true y, hn true false y]

/-- A single answer at a corner, as used with the two minimizing witnesses. -/
theorem Local.corner (h : Local P D) (hp : ∀ i j y, 0 ≤ P i j y)
    (hr : ∀ i j, ∑ y, P i j y = 1) (i i' : I) (j j' : J) (y : Y) :
    P i j y - P i j' y - P i' j y ≤ D :=
  (le_sum_pos (fun z => P i j z - P i j' z - P i' j z) y).trans
    (h.corner_sum hp hr i i' j j')

/-- Row and column terms cancel. Only the two positive diagonal residuals
are needed to pay for the positive part of the alternating sum. -/
theorem Local.diagonal_sum (h : Local P D) (hp : ∀ i j y, 0 ≤ P i j y)
    (hr : ∀ i j, ∑ y, P i j y = 1) (i i' : I) (j j' : J) :
    (∑ y, max (P i j y + P i' j' y - P i j' y - P i' j y) 0) ≤ 2 * D := by
  obtain ⟨u, v, r, _, _, hn, hm, he⟩ :=
    capped_residuals (h i i' j j') (fun _ _ _ => hp _ _ _) (fun _ _ => hr _ _)
  rw [two_mul]
  refine le_trans (b := ∑ y, (r false false y + r true true y)) (sum_le_sum ?_) ?_
  · intro y _
    refine max_le ?_ (add_nonneg (hn false false y) (hn true true y))
    let Q := square P i i' j j'
    change Q false false y + Q true true y - Q false true y - Q true false y ≤ _
    simp only [Q, he]
    linarith only [hn false true y, hn true false y]
  · rw [sum_add_distrib]
    exact add_le_add (hm false false) (hm true true)

/-- Both orientations together bound the full alternating vector in ℓ¹. -/
theorem Local.l1 (h : Local P D) (hp : ∀ i j y, 0 ≤ P i j y)
    (hr : ∀ i j, ∑ y, P i j y = 1) (i i' : I) (j j' : J) :
    (∑ y, |P i j y + P i' j' y - P i j' y - P i' j y|) ≤ 4 * D := by
  have both := add_le_add (h.diagonal_sum hp hr i i' j j') (h.diagonal_sum hp hr i i' j' j)
  rw [← sum_add_distrib, show 2 * D + 2 * D = 4 * D by ring] at both
  refine le_trans (sum_le_sum ?_) both
  intro y _
  rw [← max_zero_add_max_neg_zero_eq_abs_self,
    show -(P i j y + P i' j' y - P i j' y - P i' j y) =
      P i j' y + P i' j y - P i j y - P i' j' y by ring]

/-- For a single answer, the crossed pair can exceed the original pair by
at most twice the cap. This uses just the reversed orientation. -/
theorem Local.mixed (h : Local P D) (hp : ∀ i j y, 0 ≤ P i j y)
    (hr : ∀ i j, ∑ y, P i j y = 1) (i i' : I) (j j' : J) (y : Y) :
    P i j' y + P i' j y ≤ 2 * D + P i j y + P i' j' y := by
  have bound := (le_sum_pos (fun z => P i j' z + P i' j z - P i j z - P i' j' z) y).trans
    (h.diagonal_sum hp hr i i' j' j)
  linarith only [bound]

end Bounds

/-- All three bounds can be equalities on one table, even for arbitrarily
small positive D. The common answer has mass 1 - D. The remaining mass D
reports the parity of the two addresses. -/
theorem sharp_local_bounds {D : ℝ} (h0 : 0 ≤ D) (h1 : D ≤ 1) :
    ∃ P : Bool → Bool → Option Bool → ℝ,
      (∀ i j y, 0 ≤ P i j y) ∧ (∀ i j, ∑ y, P i j y = 1) ∧
      Local P D ∧ (∀ d, Local P d → D ≤ d) ∧
      P false false (some false) - P false true (some false) - P true false (some false) = D ∧
      (∑ y, |P false false y + P true true y - P false true y - P true false y|) = 4 * D ∧
      P false true (some true) + P true false (some true) =
        2 * D + P false false (some true) + P true true (some true) := by
  let base : Option Bool → ℝ := fun y => if y = none then 1 - D else 0
  let P := fun (i j : Bool) (y : Option Bool) =>
    base y + if y = some (Bool.xor i j) then D else 0
  have hb : ∀ y, 0 ≤ base y := by
    intro y
    cases y <;> simp [base, h1]
  have hle : ∀ i j y, base y ≤ P i j y := by
    intro i j y
    apply le_add_of_nonneg_right
    split
    · exact h0
    · exact le_rfl
  have hp : ∀ i j y, 0 ≤ P i j y := fun i j y => (hb y).trans (hle i j y)
  have hr : ∀ i j, ∑ y, P i j y = 1 := by
    intro i j
    cases e : Bool.xor i j <;> simp [P, base, Fintype.sum_option, Fintype.sum_bool, e]
  have cap : Local P D := by
    intro i i' j j'
    let Q := square P i i' j j'
    have hq : ∀ b c y, 0 ≤ Q b c y := fun _ _ _ => hp _ _ _
    apply (access_iff hq (fun _ _ => hr _ _) D).mpr
    apply (common_marginals (fun y b c => Q b c y) (fun y b c => hq b c y) (1 - D)).mp
    refine ⟨fun y _ => base y, fun _ _ => 0, fun y _ => hb y, fun _ _ => le_rfl, ?_, ?_⟩
    · intro y b c
      rw [add_zero]
      exact hle _ _ y
    · intro b c
      simp [base, Fintype.sum_option]
  have hc : P false false (some false) - P false true (some false) -
      P true false (some false) = D := by simp [P, base, Bool.xor]
  refine ⟨P, hp, hr, cap, ?_, hc, ?_, ?_⟩
  · intro d hd
    exact hc.symm.le.trans (hd.corner hp hr false true false true (some false))
  · simp [Fintype.sum_option, Fintype.sum_bool, P, base, Bool.xor]
    rw [abs_of_nonpos (by linarith only [h0] : -D - D ≤ 0), abs_of_nonneg (add_nonneg h0 h0)]
    ring
  · simp [P, base, Bool.xor, two_mul]

#print axioms capped_residuals
#print axioms Local.corner_sum
#print axioms Local.corner
#print axioms Local.diagonal_sum
#print axioms Local.l1
#print axioms Local.mixed
#print axioms sharp_local_bounds

end Matched.Promise
