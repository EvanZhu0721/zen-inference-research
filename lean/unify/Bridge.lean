import Join

/-!
# A common domain for the finite multiplier

Index j denotes the report at depth j+1. Its two adjacent switch
laws have indices j and j+1. A leaf y has exactly T.n y reports.
All inputs, leaves and alphabets are finite. No linear order on the
leaves or positivity of the report rows is imposed.
-/

open Finset
noncomputable section

namespace Switch.Global

variable {I Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]

/-- A family normalized by the actual private read probability.
At every leaf the residual has a zero, possibly at a different input. -/
structure Residual (I Y : Type) [Fintype Y] where
  B : Base Y
  q : ℝ
  pos : 0 < q
  small : q < 1
  E : I → Y → ℝ
  nn : ∀ i y, 0 ≤ E i y
  total : ∀ i, ∑ y, E i y = 1
  hit : ∀ y, ∃ i, E i y = 0

variable (r : Residual I Y)

def Residual.p (i : I) (y : Y) := (1 - r.q) * r.B.p y + r.q * r.E i y

variable {T : Tree Y} (W : Laws T Z)

/-- Every vertex carrying a real report has at least two children. -/
def Reduced (T : Tree Y) : Prop :=
  ∀ y j, j < T.n y → ∃ x ∈ T.cell y (j+1), x ∉ T.cell y (j+2)

/-- Excess likelihood for the union of both endpoints of every listed step. -/
def chain (y : Y) (A : Finset ℕ) : ℝ :=
  if h : A.Nonempty then
    (∑ z, A.sup' h fun j => max (W.L y j z) (W.L y (j+1) z)) - 1
  else 0

def splits (T : Tree Y) (m : I → Y) (a : Y → ℕ) (y : Y) : Finset ℕ := by
  classical
  exact (range (T.n y)).filter fun j => a y ≤ j ∧
    (∃ i, m i ∈ T.cell y (j+1)) ∧ ∃ i, m i ∉ T.cell y (j+1)

def score (m : I → Y) (a : Y → ℕ) : ℝ :=
  ∑ y, chain W y (splits T m a y)

def scores (I : Type) (W : Laws T Z) : Set ℝ :=
  {v | ∃ m : I → Y, Spread m ∧ ∃ a, Valid T a ∧ v = score W m a}

def e (T : Tree Y) (y : Y) (j : ℕ) (i : I) := mass (r.E i) (T.cell y (j+1))

def active (T : Tree Y) (a : Y → ℕ) (y : Y) (t : ℝ) : Finset ℕ := by
  classical
  exact (range (T.n y)).filter fun j => a y ≤ j ∧
    (∃ i, e r T y j i < t) ∧ ∃ i, t ≤ e r T y j i

def R (T : Tree Y) (y : Y) (j : ℕ) := (1 - r.q) * mass r.B.p (T.cell y (j+1))

def shareFactor (T : Tree Y) (y : Y) (j : ℕ) := share r.B (T.cell y (j+1)) y

def picked (a : Y → ℕ) (y : Y) (j : ℕ) : ℝ := if a y ≤ j then 1 else 0

def Damped (T : Tree Y) (θ : Y → Z → ℕ → ℝ) : Prop :=
  ∀ y z j, j < T.n y → (0 ≤ θ y z j ∧ θ y z j ≤ 1) ∧
    ∀ k, j ≤ k → k < T.n y → θ y z k ≤ θ y z j

variable [Fintype I] [Nonempty I]

def floorMass (T : Tree Y) (y : Y) (j : ℕ) :=
  univ.inf' univ_nonempty (e r T y j)

def factor (T : Tree Y) (y : Y) (j : ℕ) (i : I) :=
  (e r T y j i - floorMass r T y j) / (1 + (r.q / R r T y j) * e r T y j i)

def term (θ : Y → Z → ℕ → ℝ) (y : Y) (z : Z) (i : I) (j : ℕ) :=
  θ y z j * factor r T y j i * (W.L y (j+1) z - W.L y j z)

/-- In the maximum the index i is fixed for an entire prefix. -/
def chargeAt (θ : Y → Z → ℕ → ℝ) (d : Y → ℕ → ℝ) (y : Y) (z : Z) :=
  peak fun i : I =>
    (range (T.n y + 1)).sup' (by exact ⟨0, mem_range.mpr (Nat.succ_pos _)⟩)
      fun k => ∑ j ∈ range k, d y j * term r W θ y z i j

def charged (θ : Y → Z → ℕ → ℝ) (d : Y → ℕ → ℝ) :=
  ∑ y, ∑ z, chargeAt r W θ d y z

end Switch.Global
