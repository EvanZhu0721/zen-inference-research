import RayDefs
import Mathlib.Data.Fin.VecNotation

/-!
# Two concrete pairs of row laws

A row describes the truth values at the children. Both gates have
specified values even on rows of zero probability. The arithmetic is
in units of physical probes. No division by a transcript mass occurs.
-/

noncomputable section
namespace Unread

open scoped Classical

def truth3 (y : Bits (Fin 3)) : Bool :=
  if y 0 = y 1 then y 0 else y 2

def truth4 (y : Bits (Fin 4)) : Bool :=
  if y 1 = y 2 ∧ y 2 = y 3 then y 1 else y 0

def atom {I : Type} (z y : Bits I) : ℝ := if y = z then 1 else 0

def w3 : Law (Fin 3) := fun b y =>
  (atom ![!b,b,b] y + atom ![b,!b,b] y + atom ![b,b,!b] y) / 3

def w4 : Law (Fin 4) := fun b y =>
  (295 * atom ![!b,b,b,b] y +
   135 * (atom ![b,b,!b,!b] y + atom ![b,!b,b,!b] y + atom ![b,!b,!b,b] y) +
    42 * (atom ![b,!b,b,b] y + atom ![b,b,!b,b] y + atom ![b,b,b,!b] y)) / 826

def D3 (k A B : ℝ) (m : Fin 3 → V) : V := fun b =>
  ((A+B) * (∏ j, m j b) - k * B * (∏ j, max (2*m j b - m j (!b)) 0)) / 3

def nextA (k A B : ℝ) := (8*A - (1-k)*B) / 3

def nextB (k A B : ℝ) := (A + (5*k-2)*B) / 3

def price3 (A B : ℝ) := hinge 2 1 A B

def ThreeGrid (k A B : ℝ) : Prop :=
  Grid w3 (D3 k A B) (price3 A B) (price3 (nextA k A B) (nextB k A B)) (rays 2 1)

def near (x : V) : ℝ := min (x false) (x true)

def mixed (x y : V) : ℝ := x false*y true + x true*y false

def term4 (x y z : V) : ℝ :=
  near x * mixed y z - near y * near z * (x false + x true)

def tail4 (x y z : V) : ℝ :=
  2 * near x * near y * near z + term4 x y z + term4 y z x + term4 z x y

def D4 (m : Fin 4 → V) : V := fun b =>
  (295 * ((1-5/48) * m 0 b + (5/48) * m 0 (!b)) * m 1 b * m 2 b * m 3 b +
   177 * m 0 b * tail4 (m 1) (m 2) (m 3)) / 826

def price4 (a : ℝ) := hinge (7/2) (2/3) a (a*(5/48))

def FourGrid : Prop :=
  Grid w4 D4 (price4 1) (price4 (45/14)) (rays 5 3)

end Unread
