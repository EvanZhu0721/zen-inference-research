import JointDefs

/-!
# Intermediate assertions in joint accounting

The three separate questions are whether the proposed discounts can be
attached consistently, whether they compensate the work inside children,
and how much of the remaining correction can accumulate over a tree.
-/

noncomputable section
namespace JointCost

open M3Paid M3Paid.Ternary

def row {h : ℕ} (T : M3Paid.Tree (J × Address h)) (t : T.Leaf) (j : J) : Pair :=
  (localMass (law h false) (probe h) T t j, localMass (law h true) (probe h) T t j)

def atSide (b : Bool) (x : Pair) : Pair := if b then x.swap else x

def apply3 {h : ℕ} (f : Pair → Pair → Pair → ℝ) (b : Bool)
    (T : M3Paid.Tree (J × Address h)) (t : T.Leaf) : ℝ :=
  f (atSide b (row T t 0)) (atSide b (row T t 1)) (atSide b (row T t 2))

def Attached (u r : ℝ) (h : ℕ) : Prop :=
  ∃ g : (Input (h+1) → Bool) → Pair, Allowed u (h+1) g ∧
    ∀ (T : M3Paid.Tree (J × Address h)) (t : T.Leaf) (b : Bool),
      3*r * pick b (g (cut (h := h+1) T t)) = apply3 (N u) b T t

def Charge (u r : ℝ) (h : ℕ) : Prop :=
  ∀ (T : M3Paid.Tree (J × Address h)) (b : Bool),
    r^h * (3 - (∑ t : T.Leaf, apply3 (B u) b T t)/3) ≤
      cost (law (h+1) b) (probe (h+1)) T

def Correction (u r : ℝ) (h : ℕ) : Prop :=
  ∀ (T : M3Paid.Tree (J × Address h)) (b : Bool),
    (∑ t : T.Leaf, apply3 (V u) b T t) ≤ 9 - 3*r

end JointCost
