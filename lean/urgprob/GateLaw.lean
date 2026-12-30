import GateModels
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic

/-!
# Normalization and label recovery for the two gate laws

The masses are conditional on the parent label. Support is a separate
pointwise property, preserved by lifting even for signed weights.
-/

namespace Unread

private theorem atom_total {I : Type} [Fintype I] [DecidableEq I] (z : Bits I) :
    ∑ y, atom z y = 1 := by
  rw [Finset.sum_eq_single z]
  · simp [atom]
  · intro y _ h
    exact if_neg h
  · simp

theorem w3_prob : Probability w3 where
  nn := by
    intro b y
    unfold w3 atom
    positivity
  total := by
    intro b
    simp only [w3, ← Finset.sum_div, Finset.sum_add_distrib, atom_total]
    norm_num

theorem w4_prob : Probability w4 where
  nn := by
    intro b y
    unfold w4 atom
    positivity
  total := by
    intro b
    simp only [w4, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, atom_total]
    norm_num

/- To exclude a wrong label it suffices to check the gate on each atom. -/
private theorem atom_zero_of_wrong_label {I : Type} {f : Bits I → Bool}
    {y : Bits I} {b : Bool} (h : f y ≠ b) (z : Bits I) (hz : f z = b) :
    atom z y = 0 := by
  exact if_neg (fun hy => h ((congrArg f hy).trans hz))

theorem support3 (b : Bool) (y : Bits (Fin 3)) (h : w3 b y ≠ 0) : truth3 y = b := by
  by_contra hbad
  apply h
  simp (disch := simp [truth3]) only
    [w3, atom_zero_of_wrong_label hbad, add_zero, zero_div]

theorem support4 (b : Bool) (y : Bits (Fin 4)) (h : w4 b y ≠ 0) : truth4 y = b := by
  by_contra hbad
  apply h
  simp (disch := simp [truth4]) only
    [w4, atom_zero_of_wrong_label hbad, add_zero, mul_zero, zero_div]

/-- A nonzero summand reveals a row. Each nonzero block factor forces its
entry to be the value of the child gate on that block. -/
theorem support_lift {I Q : Type} [Fintype I] [DecidableEq I]
    {w : Law I} {μ : Law Q} {f : Bits I → Bool} {g : Bits Q → Bool}
    (hw : ∀ b y, w b y ≠ 0 → f y = b) (hp : ∀ b x, μ b x ≠ 0 → g x = b)
    (b : Bool) (x : Bits (I × Q)) (h : liftLaw w μ b x ≠ 0) :
    f (fun i => g (fun q => x (i,q))) = b := by
  unfold liftLaw at h
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have row : (fun i => g (fun q => x (i,q))) = y := by
    funext i
    exact hp _ _ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hy) i (Finset.mem_univ i))
  rw [row]
  exact hw b y (left_ne_zero_of_mul hy)

/- Check the interpretation of the Boolean gates and distinguish the two
four-child distributions used in the manuscripts. -/
theorem truth3_threshold (y : Bits (Fin 3)) :
    truth3 y = true ↔ 2 ≤ (y 0).toNat + (y 1).toNat + (y 2).toNat := by
  unfold truth3
  cases y 0 <;> cases y 1 <;> cases y 2 <;> decide

theorem truth4_threshold (y : Bits (Fin 4)) :
    truth4 y = true ↔
      3 ≤ 2 * (y 0).toNat + (y 1).toNat + (y 2).toNat + (y 3).toNat := by
  unfold truth4
  cases y 0 <;> cases y 1 <;> cases y 2 <;> cases y 3 <;> decide

/-- The older four-child law gives this row mass 161/452. -/
theorem w4_at_1000 :
    w4 false ![true, false, false, false] = 295 / 826 ∧
    w4 false ![true, false, false, false] ≠ 161 / 452 := by
  have other (z : Bits (Fin 4)) (hz : z 0 = false) :
      atom z ![true, false, false, false] = 0 :=
    atom_zero_of_wrong_label (f := fun z => z 0) (by decide) z hz
  simp (disch := simp) only [w4, other]
  norm_num [atom]

end Unread

#print axioms Unread.w3_prob
#print axioms Unread.w4_prob
#print axioms Unread.support3
#print axioms Unread.support4
#print axioms Unread.support_lift
#print axioms Unread.truth3_threshold
#print axioms Unread.truth4_threshold
#print axioms Unread.w4_at_1000
