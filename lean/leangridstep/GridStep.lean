import Grid

/-! Preservation of the endpoint lattice when a single grid report is appended. -/

noncomputable section
open Finset

namespace Switch.Cut

variable {I Z : Type} [Fintype I] [Fintype Z]

private theorem gridStep_total (p : EndLaw I) (h : I → ℕ) :
    gridTail p.A h 0 = 1 := by
  simp [gridTail, p.prob.total]

/-- Work in one column before multiplying the envelope by the old endpoint mass.
At level zero we bound the scaled first tail by the second row's mass. At every
positive level we can compare consecutive tails within the column itself. -/
private theorem gridStep_column {t : ℝ} (ht : 1 < t) (p : EndLaw I) (h : I → ℕ)
    (tail : ∀ j, t * gridTail p.A h (j+1) ≤ gridTail p.A h j)
    (e : Device Z) (he : OnGrid t e) (z : Z) :
    ∃ g : I → ℕ,
      (∀ i, 0 < e.a z → max (t ^ h i * e.b z) (e.a z) = t ^ g i * e.a z) ∧
      t * gridTail p.A g 1 * e.a z ≤ e.b z ∧
      ∀ j, t * gridTail p.A g (j+2) ≤ gridTail p.A g (j+1) := by
  have first : t * gridTail p.A h 1 ≤ 1 := by
    simpa only [gridStep_total] using tail 0
  have top (n : ℕ) : max (t ^ n * e.a z) (e.a z) = t ^ n * e.a z :=
    max_eq_left (le_mul_of_one_le_left (e.ha.nn z) (one_le_pow_of_one_le ht.le n))
  rcases he z with ha | hb | heq | hup | hdown
  · -- A singular column carries no endpoint mass.
    refine ⟨fun _ => 0, ?_⟩
    simp [ha, gridTail, e.hb.nn z]
  · -- The old envelope is multiplied by zero.
    refine ⟨fun _ => 0, ?_⟩
    simp [hb, gridTail, max_eq_right (e.ha.nn z)]
  · refine ⟨h, ?_, ?_, fun j => tail (j+1)⟩
    · intro i _
      rw [← heq, top]
    · rw [← heq]
      exact mul_le_of_le_one_left (e.ha.nn z) first
  · have up (j : ℕ) :
        gridTail p.A (fun i => h i + 1) (j+1) = gridTail p.A h j := by
      simp [gridTail]
    refine ⟨fun i => h i + 1, ?_, ?_, ?_⟩
    · intro i _
      rw [hup, ← mul_assoc, ← pow_succ, top]
    · rw [up 0, gridStep_total, mul_one, hup]
    · intro j
      rw [up (j+1), up j]
      exact tail j
  · -- Truncated subtraction reflects the empty suffix at height zero.
    have down (j : ℕ) :
        gridTail p.A (fun i => h i - 1) (j+1) = gridTail p.A h (j+2) := by
      unfold gridTail
      refine sum_congr rfl fun i _ => ?_
      dsimp only
      cases h i <;> simp
    refine ⟨fun i => h i - 1, ?_, ?_, ?_⟩
    · intro i _
      dsimp only
      cases h i with
      | zero =>
        have le : e.b z ≤ e.a z := by
          rw [hdown]
          exact le_mul_of_one_le_left (e.hb.nn z) ht.le
        simp [max_eq_right le]
      | succ k =>
        rw [Nat.succ_sub_one, pow_succ, mul_assoc, ← hdown, top]
    · rw [down 0]
      calc
        _ ≤ gridTail p.A h 1 * e.a z := mul_le_mul_of_nonneg_right (tail 1) (e.ha.nn z)
        _ = t * gridTail p.A h 1 * e.b z := by rw [hdown, mul_assoc, mul_left_comm]
        _ ≤ e.b z := mul_le_of_le_one_left (e.hb.nn z) first
    · intro j
      rw [down (j+1), down j]
      exact tail (j+2)

/-- Appending a grid report preserves the powers on the endpoint support and
the geometric bound on successive height tails. -/
theorem step_lattice {t : ℝ} (ht : 1 < t) (p : EndLaw I) (e : Device Z)
    (hp : Lattice t p) (he : OnGrid t e) : Lattice t (step p e) := by
  obtain ⟨h, envelope, tail⟩ := hp
  obtain ⟨g, spec⟩ := Classical.skolem.mp (gridStep_column ht p h tail e he)
  let height : I × Z → ℕ := fun x => g x.2 x.1
  refine ⟨height, ?_, ?_⟩
  · rintro ⟨i, z⟩ hx
    change 0 < p.A i * e.a z at hx
    have hi := pos_of_mul_pos_left hx (e.ha.nn z)
    have hz := pos_of_mul_pos_right hx (p.prob.nn i)
    change max (p.M i * e.b z) (p.A i * e.a z) = t ^ g z i * (p.A i * e.a z)
    rw [envelope i hi, mul_comm (t ^ h i), mul_assoc,
      ← mul_max_of_nonneg _ _ (p.prob.nn i), (spec z).1 i hz, mul_left_comm]
  · have split (j : ℕ) :
        gridTail (step p e).A height j = ∑ z, gridTail p.A (g z) j * e.a z := by
      unfold gridTail
      rw [Fintype.sum_prod_type_right]
      simp only [height, step, sum_mul, ite_mul, zero_mul]
    intro j
    rw [split, mul_sum]
    cases j with
    | zero =>
      rw [gridStep_total, ← e.hb.total]
      refine sum_le_sum fun z _ => ?_
      simpa only [mul_assoc] using (spec z).2.1
    | succ j =>
      rw [split]
      refine sum_le_sum fun z _ => ?_
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right ((spec z).2.2 j) (e.ha.nn z)

#print axioms step_lattice

end Switch.Cut
