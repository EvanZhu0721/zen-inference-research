import Surface
import Chain
import Coins

/-!
# Query prices for recursive majority of three

One entry point from the 35 integers to a finite randomized sampler.
The hypotheses below concern only the requested channel or an error budget.
A protocol may have a different tree on every tape. Each terminal can draw
from an arbitrary output distribution. The tape law is independent of x.
-/

noncomputable section
namespace TernaryLower

open M3Paid M3Paid.Ternary M3Coins

/-- Each one-sided score is bounded by the corresponding one-sided cost. -/
theorem invariant (h : ℕ) : Invariant h :=
  M3Chain.m3chain_of_exists M3Surface.exists_majorant h

variable {h : ℕ} {R Y : Type} [Fintype R] [Fintype Y]

/-- Any specified finite-output kernel on physical inputs. -/
theorem exact_sampling (A : Protocol R (Address h) Y) (K : Input h → Y → ℝ)
    (exact_law : ∀ x, A.channel (probe h) x = K x) (a : Bool) :
    (131/50 : ℝ)^h * divergence (output (law h a) K) (output (law h (!a)) K)
      ≤ sideCost A a :=
  M3Coins.prescribed_channel (invariant h) A K exact_law a

/-- A fair mixture of the two classes suffices for this error guarantee. -/
theorem average (A : Protocol R (Address h) Bool) (ε : ℝ)
    (ok : (error A false + error A true) / 2 ≤ ε) :
    (3/5 * (1-2*ε) + 2/5 * max (1-7*ε/3) 0) * (131/50 : ℝ)^h
      ≤ (sideCost A false + sideCost A true) / 2 :=
  M3Coins.average_bound (invariant h) A ε ok

/-- A hard input of each value, possibly different for each protocol. -/
theorem pointwise (A : Protocol R (Address h) Bool) (ε : ℝ)
    (ok : ∀ x, A.channel (probe h) x (!(value h x)) ≤ ε) (a : Bool) :
    ∃ x, value h x = a ∧
      (3/5 * (1-2*ε) + 2/5 * max (1-7*ε/3) 0) * (131/50 : ℝ)^h
        ≤ A.expected (probe h x) :=
  M3Coins.pointwise_bound (invariant h) A ε ok a

theorem zero_error (A : Protocol R (Address h) Bool)
    (ok : ∀ x, A.channel (probe h) x (!(value h x)) = 0) (a : Bool) :
    ∃ x, value h x = a ∧ (131/50 : ℝ)^h ≤ A.expected (probe h x) := by
  obtain ⟨x,hx,hc⟩ := pointwise A 0 (fun z => (ok z).le) a
  refine ⟨x,hx,?_⟩
  norm_num at hc ⊢
  exact hc

end TernaryLower

#print axioms TernaryLower.invariant
#print axioms TernaryLower.exact_sampling
#print axioms TernaryLower.average
#print axioms TernaryLower.pointwise
#print axioms TernaryLower.zero_error
