import Reserve

/-! A unit signed additive array with compensating probabilities.
The last four constraints single out a two by two optimal raw test.
-/

noncomputable section
open Finset

namespace Matched
variable {Y : Type} [Fintype Y]

structure Frame (v B : Option Y → Y → ℝ) (D : Option Y → Option Y → Y → ℝ)
    (a : Y) : Prop where
  vsum : ∀ i, ∑ y, v i y = 0
  bpos : ∀ i y, 0 ≤ B i y
  bsum : ∀ i, ∑ y, B i y = 1
  dpos : ∀ i j y, 0 ≤ D i j y
  dsum : ∀ i j, ∑ y, D i j y = 1
  debit : ∀ i y, -1 ≤ v i y
  repair : ∀ i j y, 0 ≤ 1 + v i y + v j y + D i j y
  origin : ∀ y, v none y = 0
  debt : ∀ y, v (some y) y = -1
  row : ∀ y, B (some y) y = 0
  left : ∀ y, D none (some y) y = 0
  right : ∀ y, D (some y) none y = 0
  top : ∀ y, y ≠ a → D none none y = 0
  bottom : ∀ y, y ≠ a → D (some a) (some a) y = 0

def arranged (v B : Option Y → Y → ℝ) (D : Option Y → Option Y → Y → ℝ)
    (h t u : ℝ) (i j : Option Y) (y : Y) : ℝ :=
  h / Fintype.card Y + (1 - h - u) * B i y +
  ((u-t)/Fintype.card Y) * (1 + v i y + v j y) + t * D i j y

end Matched
