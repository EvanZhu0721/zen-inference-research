import UnreadMass
import UnreadStep
import UnreadSplit
import UnreadTree
import UnreadProtocol

/-!
# Composition of prices for finite gates

A local inequality for nonnegative likelihood pairs gives a global
decision-tree bound. The gate and the two row laws may both be asymmetric. The two labels stay distinct even when they assign
the same mass to a cylinder.
-/

noncomputable section
namespace Unread

open Finset M3Coins

variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  {w : Law I} {μ : Law Q} {K : Mask Q → V} {D : (I → V) → V}
  {F G : Price} {t s p : ℝ}

theorem bit_prob : Probability bitLaw := by
  constructor
  · intro b x
    unfold bitLaw
    split <;> norm_num
  · intro b
    have he (x : Bits Unit) : x () = b ↔ x = (fun _ => b) := by
      constructor
      · intro e
        exact funext fun i => by cases i; exact e
      · rintro rfl
        rfl
    simp [bitLaw, he]

/-- The two price conditions at a physical bit only concern a completely
free bit and a mask on which no bit remains free. -/
theorem bit_certificate (zero : ∀ m c, NN m → NN c → 0 ≤ F c m)
    (unit : ∀ c, NN c → c false + c true ≤ F c (fun _ => 1)) :
    Certificate bitLaw (zeroK Unit) F 1 := by
  refine ⟨bit_prob, ?_, ?_, ?_⟩
  · intro _
    simp [zeroK]
  · intro _ _ _
    simp [zeroK]
  · intro M c hc
    by_cases h : (M () false && M () true) = true
    · obtain ⟨h0,h1⟩ := Bool.and_eq_true _ _ |>.mp h
      have he : M = full Unit := by
        funext i b
        cases i
        cases b
        · exact h0
        · exact h1
      rw [he]
      unfold credit inner
      rw [full_mass bit_prob]
      simpa [free, full, zeroK] using unit c hc
    · have hf : free M = 0 := by simp [free, h]
      unfold inner credit
      simpa only [hf, zero_mul, zeroK, sub_zero, mul_zero, add_zero] using
        zero _ _ (mask_mass_nn bit_prob M) hc

/-- The induction step. It accepts distinct input and output prices. -/
theorem Certificate.lift (hc : Certificate μ K F t) (hs : Step w D F G t s) :
    Certificate (liftLaw w μ) (liftK w μ K D) G s := by
  refine ⟨prob_lift hs.prob hc.prob, ?_, lift_decreases hs.prob hc.prob hc.split hs.split, ?_⟩
  · intro b
    have hfull : parts μ (full (I × Q)) = fun _ _ => 1 :=
      funext fun _ => full_mass hc.prob
    have hsub (i : I) : restrictTo (full (I × Q)) i = full Q := rfl
    have hK : K (full Q) = fun _ => (Fintype.card Q : ℝ) - t := funext hc.initial
    unfold liftK
    rw [hfull, Fintype.card_prod, Nat.cast_mul]
    simp only [hsub, hK]
    exact initial_net hs (Fintype.card Q) b
  · intro M
    unfold credit
    rw [mass_lift, free_lift]
    exact net_bound hs (parts μ M) (fun i => K (restrictTo M i))
      (fun i => free (restrictTo M i)) (fun _ => mask_mass_nn hc.prob _)
      (fun _ => hc.fits _)

/-- The same induction has a stronger invariant when the correction is
separately linear. In that case fractional partitions can be charged. -/
theorem Certificate.lift_exact (hc : Certificate μ K F t) (hs : Step w D F G t s)
    (hK : Additive K) (hD : LinearStep D) :
    Certificate (liftLaw w μ) (liftK w μ K D) G s ∧ Additive (liftK w μ K D) :=
  ⟨hc.lift hs, lift_additive hs.prob hc.prob hK hD⟩

theorem Certificate.tree (hc : Certificate μ K F t) (hp : Visible F t p) :
    AvgTV μ t p := tree_bound hc hp

theorem Certificate.protocol {R Y : Type} [Fintype R] [Fintype Y]
    (hc : Certificate μ K F t) (hp : Visible F t p) (A : Protocol R Q Y) :
    t * JointCost.tv (output (μ false) (A.channel id)) (output (μ true) (A.channel id)) ≤
      (1-p) * A.average (μ false) id + p * A.average (μ true) id :=
  protocol_bound hc.prob hp.1 hp.2.1 hp.2.2.1 (hc.tree hp) A

end Unread

#print axioms Unread.bit_certificate
#print axioms Unread.Certificate.lift
#print axioms Unread.Certificate.lift_exact
#print axioms Unread.Certificate.protocol
