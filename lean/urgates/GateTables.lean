import GateModels

/-!
# Arithmetic statements for the two finite grids

Orient each likelihood pair so that the requested side comes first.
All numbers here are unnormalized. The common denominator is 3 at the
ternary gate and 826 at the four-input gate.
-/

noncomputable section
namespace Unread.Table

def flip (x : V) : V := fun b => x (!b)

def p3 (x y z : V) : ℝ :=
  x true*y false*z false + x false*y true*z false + x false*y false*z true

def pay3 (A B : ℝ) (x y z : V) : ℝ :=
  price3 A B (vec (mixed y z) (y false*z false)) x

def s3 (x : V) : ℝ := max (2*x false-x true) 0

def n3 (k A B : ℝ) (x y z : V) : ℝ :=
  pay3 A B x y z + pay3 A B y z x + pay3 A B z x y -
    ((A+B)*x false*y false*z false - k*B*s3 x*s3 y*s3 z)

def test (d z A B P Q N M : ℝ) : Prop :=
  N ≤ A * min P Q + B * excess z P Q ∧
  d*N + M ≤ (d+1)*A * min P Q

def table3 (k A B : ℝ) : Prop :=
  ∀ x y z, rays 2 1 x → rays 2 1 y → rays 2 1 z →
    test 2 1 (nextA k A B) (nextB k A B)
      (p3 x y z) (p3 (flip x) (flip y) (flip z))
      (n3 k A B x y z) (n3 k A B (flip x) (flip y) (flip z))

def yes (x y z : V) : ℝ := 135*p3 (flip x) (flip y) (flip z) + 42*p3 x y z

def no (x y z : V) : ℝ := 295*x false*y false*z false

def p4 (h x y z : V) : ℝ := h false * yes x y z + h true * no x y z

def pay4 (h x y z : V) : ℝ :=
  price4 1 (vec
    (295*h true*y false*z false + h false*(135*y true*z true + 42*mixed y z))
    (h false*(135*mixed y z + 42*y false*z false))) x

def n4 (h x y z : V) : ℝ :=
  price4 1 (vec (yes x y z) (no x y z)) h +
    pay4 h x y z + pay4 h y z x + pay4 h z x y -
    (295*((1-5/48)*h false + (5/48)*h true)*x false*y false*z false +
    177*h false*tail4 x y z)

def table4 : Prop :=
  ∀ h x y z, rays 5 3 h → rays 5 3 x → rays 5 3 y → rays 5 3 z →
    test (7/2) (2/3) (45/14) ((45/14)*(5/48))
      (p4 h x y z) (p4 (flip h) (flip x) (flip y) (flip z))
      (n4 h x y z) (n4 (flip h) (flip x) (flip y) (flip z))

end Unread.Table
