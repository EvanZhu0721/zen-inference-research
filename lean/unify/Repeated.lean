import Routing

/-!
# One pair of rows, used independently at each report

The rows are functions, so that analytic arguments may work on an
interval before restricting the parameters to probabilities.
-/

open Finset
noncomputable section

namespace Switch.Repeat

variable {Z : Type} [Fintype Z]

structure Prob (a : Z → ℝ) : Prop where
  nn : ∀ z, 0 ≤ a z
  total : ∑ z, a z = 1

def tv (a b : Z → ℝ) : ℝ := ∑ z, max (a z - b z) 0

def iid (a : Z → ℝ) (n : ℕ) (z : Fin n → Z) := ∏ j, a (z j)

def v (a b : Z → ℝ) (n : ℕ) := tv (iid a n) (iid b n)

def law (a b : Z → ℝ) (n k : ℕ) (z : Fin n → Z) :=
  ∏ j, if j.val < k then a (z j) else b (z j)

def R (a b : Z → ℝ) (n : ℕ) :=
  ∑ z : Fin n → Z, peak fun k : Fin (n+1) => law a b n k.val z

def bern (p : ℝ) (z : Bool) : ℝ := if z then p else 1-p

def fv (d : ℝ) := v (bern ((1+d)/2)) (bern ((1-d)/2))

def fr (d : ℝ) := R (bern ((1+d)/2)) (bern ((1-d)/2))

def Rec (u r : ℕ → ℝ) : Prop :=
  r 0 = 1 ∧ ∀ n : ℕ, ((n:ℝ)+1)*r (n+1) =
    ∑ k ∈ range (n+1), (1 + u (k+1))*r (n-k)

def Paired (u w : ℕ → ℝ) : Prop :=
  u 1 = w 1 ∧ ∀ j : ℕ, 1 ≤ j →
    u (2*j) ≤ w (2*j) ∧ u (2*j) + u (2*j+1) ≤ w (2*j) + w (2*j+1)

def Refines (a b : Z → ℝ) (d : ℝ) : Prop :=
  ∀ z, |a z - b z| = d * (a z + b z)

def OrderedSupport (a b : Z → ℝ) : Prop :=
  (∀ z, 0 < a z → 0 < b z → a z ≤ b z) ∨
  (∀ z, 0 < a z → 0 < b z → b z ≤ a z)

end Switch.Repeat
