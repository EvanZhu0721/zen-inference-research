import Price

/-! A two by two promise changes what the sampler can infer. Every
restriction below is a fresh query problem on a table with Boolean indices.
Repeated rows and columns are allowed. -/

noncomputable section
open Finset

namespace Matched.Promise

variable {I J Y X : Type}

def square (P : I → J → Y → ℝ) (i i' : I) (j j' : J) (b c : Bool) (y : Y) : ℝ :=
  P (if b then i' else i) (if c then j' else j) y

def Local [Fintype Y] (P : I → J → Y → ℝ) (D : ℝ) : Prop :=
  ∀ i i' j j', Capped (square P i i' j j') D

def cross (W : X → X → ℝ) (a b c d : X) : ℝ :=
  W a c + W b d - W a d - W b c

def average [Fintype X] (p : X → ℝ) (W : X → X → ℝ) : ℝ :=
  ∑ a, p a * ∑ b, p b * W a b

def variation [Fintype X] (p : X → ℝ) (W : X → X → ℝ) : ℝ :=
  ∑ a, p a * ∑ b, p b * ∑ c, p c * ∑ d, p d * |cross W a b c d|

/-- A direct edge has zero diagonal. A split edge has positive diagonal
and shares a pair of tight marginal caps with every other split edge. -/
structure EdgeLaw [Fintype X] (p : X → ℝ) (W : X → X → ℝ) (D : ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ p a
  mass : ∑ a, p a = 1
  residual : ∀ a b, 0 ≤ W a b
  split : ∀ a b, 0 < p a → 0 < p b → 0 < W a a → 0 < W b b → W a b ≤ D
  mixed : ∀ a b, W a b + W b a ≤ 2*D + W a a + W b b

def weights (π : Y → I → J → ℝ) (y : Y) (a : I × J) : ℝ := π y a.1 a.2
def kernel (R : Y → I → J → ℝ) (y : Y) (a b : I × J) : ℝ := R y a.1 b.2

structure Witness [Fintype I] [Fintype J] [Fintype Y]
    (π R : Y → I → J → ℝ) (t D : ℝ) : Prop where
  common : Common π
  total : ∀ i j, (∑ y, R y i j) = t
  perColor : ∀ y, EdgeLaw (weights π y) (kernel R y) D
  alternation : ∀ a b c d, (∑ y, |cross (kernel R y) a b c d|) ≤ 4*D

end Matched.Promise
