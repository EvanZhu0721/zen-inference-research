import BernoulliThreshold
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Common interfaces for the paired binomial comparison

Use the index s of the actual tie (s ≥ 2) throughout.
The power s - 2 is a natural number. Endpoints of integrals are real.
-/

noncomputable section
open Set
namespace Switch.Repeat.Binomial

def radial (s : ℕ) (x : ℝ) : ℝ := Real.sqrt (1 - x^2) ^ (s - 2)

def normC (s : ℕ) : ℝ := (∫ x in (0:ℝ)..1, radial s x)⁻¹

def center (s : ℕ) (u : ℝ) : ℝ :=
  normC s * ∫ x in (0:ℝ)..u, radial s x

def reference (s : ℕ) (u : ℝ) : ℝ :=
  normC (s+2) / ((s:ℝ)+1) * radial (s+2) u

/-- b is the lower endpoint of the tied interval, indexed by its length. -/
structure Arc (s j : ℕ) (b : ℝ → ℝ) : Prop where
  hj : 0 < j
  hjs : j < s
  cont : ContinuousOn b (Icc 0 1)
  diff : DifferentiableOn ℝ b (Ioo 0 1)
  start : b 0 = (j:ℝ)/(s:ℝ)
  finish : b 1 = 0
  inside : ∀ u ∈ Ioo (0:ℝ) 1,
    0 < b u ∧ b u < (j:ℝ)/(s:ℝ) ∧ (j:ℝ)/(s:ℝ) < b u + u ∧ b u + u < 1
  tie : ∀ u ∈ Icc (0:ℝ) 1, word (b u + u) s j = word (b u) s j

def height (s j : ℕ) (b : ℝ → ℝ) (u : ℝ) : ℝ := mass (b u) s j

def Tie (s : ℕ) (a b : ℝ) : Prop :=
  ∃ j, 0 < j ∧ j < s ∧ word a s j = word b s j

def Test (s : ℕ) (a b : ℝ) := v (bern a) (bern b) s

def Objective (s : ℕ) (pair : Bool) (a b : ℝ) :=
  Test s a b + if pair then Test (s+1) a b else 0

end Switch.Repeat.Binomial
