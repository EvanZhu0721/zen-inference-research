import JointKnots
import JointCone
import JointFreeze
import JointAttach
import JointCorrection
import JointOutput

/-!
# Two costs for the same partial record

All the local certificates are proved below the import boundary. The
conclusions require only the protocol and its sampling or error condition.
In particular the caller need not supply a grid, table or witness function.
-/

noncomputable section
namespace JointCost

open M3Paid M3Paid.Ternary M3Coins

abbrev rate : ℝ := (29 + Real.sqrt 1177) / 24

abbrev coefficient : ℝ := (35 - Real.sqrt 1177) / 6

theorem witness (h : ℕ) : Witness coefficient rate h := by
  have hv := valid_of_grid _ _ rates_sqrt grid_sqrt
  induction h with
  | zero => exact witness_zero _ _ rates_sqrt
  | succ h ih =>
    exact witness_succ _ _ _ rates_sqrt (attached _ _ _ rates_sqrt hv)
      (charge_of_witness _ _ _ rates_sqrt ih) (correction _ _ _ rates_sqrt)

variable {h : ℕ} {R Y : Type} [Fintype R] [Fintype Y]

/-- A sampler may return any finite symbol. The price only uses the two
class-averaged output distributions. -/
theorem exact_sampling (A : Protocol R (Address h) Y) (K : Input h → Y → ℝ)
    (realizes : ∀ x, A.channel (probe h) x = K x)
    (p : ℝ) (lo : 1/3 ≤ p) (hi : p ≤ 2/3) :
    rate^h * tv (output (law h false) K) (output (law h true) K) ≤
      (1-p) * sideCost A false + p * sideCost A true :=
  channel_of_inputs rates_sqrt (witness h) A K realizes p lo hi

theorem balanced (A : Protocol R (Address h) Bool) (ε : ℝ)
    (ok : (error A false + error A true) / 2 ≤ ε) :
    (1 - 2*ε) * rate^h ≤ (sideCost A false + sideCost A true) / 2 :=
  average_bound rates_sqrt (witness h) A ε ok

theorem pointwise (A : Protocol R (Address h) Bool) (ε : ℝ)
    (ok : ∀ x, A.channel (probe h) x (!(value h x)) ≤ ε) :
    ∃ x, law h (value h x) x ≠ 0 ∧ (1 - 2*ε) * rate^h ≤ A.expected (probe h x) :=
  pointwise_bound rates_sqrt (witness h) A ε ok

theorem zero_error (A : Protocol R (Address h) Bool)
    (ok : ∀ x, A.channel (probe h) x (!(value h x)) = 0) :
    ∃ x, law h (value h x) x ≠ 0 ∧ rate^h ≤ A.expected (probe h x) := by
  simpa only [mul_zero, sub_zero, one_mul] using pointwise A 0 (fun x => (ok x).le)

end JointCost

#print axioms JointCost.witness
#print axioms JointCost.exact_sampling
#print axioms JointCost.balanced
#print axioms JointCost.pointwise
#print axioms JointCost.zero_error
