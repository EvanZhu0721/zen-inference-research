import SevenField
import SevenTree
import SevenCoins
import Coins

/-!
# Recursive majority of three, from the seven-term table to private coins

The sampler and the desired output law are the only inputs to exact_sampling.
There is no assumption about the existence of an interpolant or a price.
Both numerical certificates use the same external protocol structure.
-/

noncomputable section
namespace SevenLower

open M3Paid M3Paid.Ternary SevenCoins

theorem invariant (h : ℕ) (b : Bool) :
    Paid ((2629/1000)^h) SevenTerms.H (law h b) (law h (!b)) (probe h) :=
  SevenTree.paid SevenField.exists_field h b

variable {R Y Q : Type} [Fintype R] [Fintype Y] {h : ℕ}

/-- Keep every tape, tree and readout. -/
def repack (A : M3Coins.Protocol R Q Y) : Protocol R Q Y :=
  ⟨A.weight, A.nonneg, A.total, A.tree, A.emit, A.emit_nonneg, A.emit_total⟩

theorem exact_sampling (A : M3Coins.Protocol R (Address h) Y) (K : Input h → Y → ℝ)
    (exact_law : ∀ x, A.channel (probe h) x = K x) (b : Bool) :
    (2629/1000 : ℝ)^h * ∑ y, SevenTerms.H (M3Coins.output (law h b) K y)
      (M3Coins.output (law h (!b)) K y) ≤ M3Coins.sideCost A b := by
  rw [← funext exact_law]
  exact ternary_channel (repack A) b (invariant h b)

variable (A : M3Coins.Protocol R (Address h) Bool) {ε : ℝ}

/-- The cost and the error share the same balanced input law. -/
theorem average
    (ok : ∑ x, blend (law h) x * A.channel (probe h) x (!(value h x)) ≤ ε) :
    (2629/1000 : ℝ)^h * prefactor ε ≤ A.average (blend (law h)) (probe h) := by
  apply average_bound (invariant h) (repack A)
  unfold Protocol.error
  simp_rw [Protocol.wrong]
  exact ok

/-- A witness on the support of the hard distribution. -/
theorem pointwise
    (ok : ∀ x, A.channel (probe h) x (!(value h x)) ≤ ε) :
    ∃ x, 0 < blend (law h) x ∧
      (2629/1000 : ℝ)^h * prefactor ε ≤ A.expected (probe h x) := by
  apply supported_input (invariant h) (repack A)
  apply Protocol.error_le _ _ _ (blend_nonneg (law_nonneg h)) (blend_total (law_total h))
  intro x _
  rw [Protocol.wrong]
  exact ok x

theorem zero_error
    (ok : ∀ x, A.channel (probe h) x (!(value h x)) = 0) :
    ∃ x, 0 < blend (law h) x ∧ (2629/1000 : ℝ)^h ≤ A.expected (probe h x) := by
  simpa only [prefactor_zero, mul_one] using
    (pointwise (ε := 0) A (fun x => (ok x).le))

end SevenLower

#print axioms SevenLower.invariant
#print axioms SevenLower.exact_sampling
#print axioms SevenLower.average
#print axioms SevenLower.pointwise
#print axioms SevenLower.zero_error
