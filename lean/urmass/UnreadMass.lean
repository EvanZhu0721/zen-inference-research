import Unread

/-!
# Cylinder masses for an arbitrary finite gate

The gate may correlate the child labels. Conditional on one label vector,
the child assignments have product weights. All identities below precede
normalization and positivity, except where a probability law is requested.
-/

namespace Unread
open Finset

variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  {w : Law I} {μ : Law Q}

private theorem whole_sum (μ : Law Q) (b : Bool) :
    mass μ (full Q) b = ∑ x, μ b x := by
  simp [mass, M3Paid.mass, inside, full]

theorem full_mass (hμ : Probability μ) : mass μ (full Q) = fun _ => 1 := by
  funext b
  exact (whole_sum μ b).trans (hμ.total b)

theorem mask_mass_nn (hμ : Probability μ) (M : Mask Q) : NN (mass μ M) := by
  intro b
  unfold mass M3Paid.mass
  apply sum_nonneg
  intro x _
  split
  · exact hμ.nn b x
  · exact le_rfl

/-- A pin intersects the old cylinder with the requested bit value. -/
private theorem inside_pin_iff (M : Mask Q) (q : Q) (a : Bool) (x : Bits Q) :
    inside (pin M q a) x = true ↔ inside M x = true ∧ x q = a := by
  simp only [inside, decide_eq_true_eq]
  constructor
  · intro h
    have hq : M q (x q) = true ∧ x q = a := by simpa [pin] using h q
    refine ⟨fun j => ?_, hq.2⟩
    by_cases hj : j = q
    · subst j
      exact hq.1
    · simpa [pin, hj] using h j
  · rintro ⟨h, ha⟩ j
    by_cases hj : j = q
    · subst j
      simpa [pin, ha] using h q
    · simpa [pin, hj] using h j

/-- This also covers a repeated request and an already empty cylinder. -/
theorem split_mass (μ : Law Q) (M : Mask Q) (q : Q) (b : Bool) :
    mass μ (pin M q false) b + mass μ (pin M q true) b = mass μ M b := by
  unfold mass M3Paid.mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases hx : x q <;> simp [inside_pin_iff, hx]

theorem free_lift (M : Mask (I × Q)) : free M = ∑ i, free (restrictTo M i) := by
  rw [free, Fintype.sum_prod_type]
  rfl

/-- Reindex the flat cube by rows before applying the rectangle identity. -/
private theorem block_mass (ρ : I → Bits Q → ℝ) (M : Mask (I × Q)) :
    M3Paid.mass (fun x : Bits (I × Q) => ∏ i, ρ i (fun q => x (i,q))) (inside M) =
      ∏ i, M3Paid.mass (ρ i) (inside (restrictTo M i)) := by
  let e := Equiv.curry I Q Bool
  let P := fun z : I → Bits Q => inside M (e.symm z)
  calc
    _ = M3Paid.mass (M3Paid.product ρ) P := by
      unfold M3Paid.mass
      apply Fintype.sum_equiv e
      intro x
      simp only [P, Equiv.symm_apply_apply]
      rfl
    _ = _ := by
      apply M3Paid.mass_product ρ P (fun i => inside (restrictTo M i))
      intro z
      simp only [P, inside, decide_eq_true_eq, Prod.forall]
      rfl

/-- Sum over the latent label vector after factoring each product law. -/
theorem mass_lift (w : Law I) (μ : Law Q) (M : Mask (I × Q)) :
    mass (liftLaw w μ) M = rowMass w (parts μ M) := by
  funext b
  calc
    _ = ∑ y, w b y * M3Paid.mass
        (fun x : Bits (I × Q) => ∏ i, μ (y i) (fun q => x (i,q))) (inside M) := by
      simp only [mass, liftLaw, M3Paid.mass, mul_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro x _
      by_cases hx : inside M x = true <;> simp [hx]
    _ = _ := by
      apply sum_congr rfl
      intro y _
      rw [block_mass (fun i => μ (y i)) M]
      rfl

theorem prob_lift (hw : Probability w) (hμ : Probability μ) :
    Probability (liftLaw w μ) := by
  constructor
  · intro b x
    unfold liftLaw
    exact sum_nonneg fun y _ =>
      mul_nonneg (hw.nn b y) (prod_nonneg fun i _ => hμ.nn (y i) _)
  · intro b
    have hparts : parts μ (full (I × Q)) = fun _ _ => 1 := by
      funext _
      exact full_mass hμ
    rw [← whole_sum, mass_lift, hparts]
    simpa [rowMass] using hw.total b

#print axioms prob_lift
#print axioms mass_lift
#print axioms free_lift
#print axioms full_mass
#print axioms mask_mass_nn
#print axioms split_mass

end Unread
