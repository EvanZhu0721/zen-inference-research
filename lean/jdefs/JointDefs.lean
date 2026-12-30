import Paid
import Mathlib.Tactic.Linarith

/-!
# Joint accounting for a stopped ternary subtree

A pair in this module is ordered by the two possible labels. Neither
component of an allocated discount needs to be positive. The masses to
which the discount is attached are nonnegative.
-/

noncomputable section
namespace JointCost

abbrev Pair := ℝ × ℝ

def NN (x : Pair) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2

def m (x : Pair) : ℝ := min x.1 x.2

def e (x : Pair) : ℝ := min (max (x.1 - x.2) 0) x.2

def F (u c d : ℝ) (x : Pair) : ℝ :=
  (c+d) * m x + u * (max (c-2*d) 0 * e x + max (d-2*c) 0 * e x.swap)

def P (x y z : Pair) : ℝ :=
  x.2 * y.1 * z.1 + x.1 * y.2 * z.1 + x.1 * y.1 * z.2

def parent (x y z : Pair) : Pair := (P x y z, P x.swap y.swap z.swap)

def C (y z : Pair) : ℝ := y.2 * z.1 + y.1 * z.2

def D (y z : Pair) : ℝ := y.1 * z.1

def B (u : ℝ) (x y z : Pair) : ℝ :=
  F u (C y z) (D y z) x + F u (C z x) (D z x) y + F u (C x y) (D x y) z

def V (u : ℝ) (x y z : Pair) : ℝ :=
  (1+u) * x.1 * y.1 * z.1 -
    u/4 * max (2*x.1 - x.2) 0 * max (2*y.1 - y.2) 0 * max (2*z.1 - z.2) 0

def N (u : ℝ) (x y z : Pair) : ℝ := B u x y z - V u x y z

/-- The two inequalities in one orientation. Swapping every input
gives the other two. -/
def Local (u r : ℝ) (x y z : Pair) : Prop :=
  N u x y z ≤ r * (m (parent x y z) + u * e (parent x y z)) ∧
  2*N u x y z + N u x.swap y.swap z.swap ≤
    r * (3*m (parent x y z) + u * e (parent x y z).swap)

def Rates (u r : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ 1 ∧ 0 < r ∧ 12*r = 32-3*u ∧ 12*r*u = 4-3*u

def Valid (u r : ℝ) : Prop :=
  ∀ x y z : Pair, NN x → NN y → NN z → Local u r x y z

def Knots (x : Pair) : Prop :=
  x = (1,0) ∨ x = (2,1) ∨ x = (1,1) ∨ x = (1,2) ∨ x = (0,1)

def Grid (u r : ℝ) : Prop :=
  ∀ x y z : Pair, Knots x → Knots y → Knots z → Local u r x y z

def Fits (u : ℝ) (x s : Pair) : Prop :=
  s.1 ≤ m x + u * e x ∧ 2*s.1+s.2 ≤ 3*m x + u * e x.swap ∧
  s.2 ≤ m x + u * e x.swap ∧ 2*s.2+s.1 ≤ 3*m x + u * e x

open M3Paid M3Paid.Ternary

def Allowed (u : ℝ) (h : ℕ) (g : (Input h → Bool) → Pair) : Prop :=
  ∀ p, Fits u (mass (law h false) p, mass (law h true) p) (g p)

def cut {h : ℕ} (T : M3Paid.Tree (Address h)) (t : T.Leaf) (x : Input h) : Bool :=
  T.accepts (fun q v => probe h x q == v) t

def pick (b : Bool) (s : Pair) : ℝ := if b then s.2 else s.1

def Accounted (r : ℝ) (h : ℕ) (g : (Input h → Bool) → Pair) : Prop :=
  ∀ (T : M3Paid.Tree (Address h)) (b : Bool),
    r^h * (1 - ∑ t : T.Leaf, pick b (g (cut T t))) ≤ cost (law h b) (probe h) T

def Witness (u r : ℝ) (h : ℕ) : Prop :=
  ∃ g : (Input h → Bool) → Pair, Allowed u h g ∧ Accounted r h g

end JointCost
