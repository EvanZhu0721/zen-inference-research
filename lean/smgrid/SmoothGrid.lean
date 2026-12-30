/-!
Integer endpoint inequalities for the perturbed law on recursive majority.
At the child take A = n, B = 1. The mixing probability is k/32.
The parent masses and slacks and both output prices are scaled by 96.
The facets therefore have common positive scale 96^2 (with slacks
also scaled by n relative to A = 1). The middle Bernstein coefficient
is checked at twice this scale. No native evaluation is used.
-/

namespace SmoothGrid

structure V where
  a : Int
  b : Int
  u : Int
  v : Int

def flip (x : V) : V := ⟨x.b, x.a, x.v, x.u⟩

def rays (n : Int) : List V :=
  [⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨1,1,-n,-n⟩, ⟨2,1,-n-1,-n+2⟩, ⟨1,2,-n+2,-n-1⟩]

def price (n k : Int) : Int := 32 * (8*n - 1) - 9*n*k

def side (n k : Int) : Int := 32 * (n - 2) - 9*k

def mass (k : Int) (x y z : V) : Int :=
  (32-k)*(x.b*y.a*z.a + x.a*y.b*z.a + x.a*y.a*z.b) + 3*k*x.a*y.a*z.a

def split (x y z : V) : Int :=
  x.v*y.a*z.a + x.u*(y.a*z.b + y.b*z.a)

def slack (n k : Int) (x y z : V) : Int :=
  (32-k)*(split x y z + split y x z + split z x y)
    + 3*k*(x.u*y.a*z.a + x.a*y.u*z.a + x.a*y.a*z.u)
    + (288*n - price n k)*x.a*y.a*z.a

structure Tests where
  f : Int
  g : Int
  h : Int
  i : Int
  j : Int

def facets (n k : Int) (x y z : V) : Tests :=
  let p := mass k x y z
  let q := mass k (flip x) (flip y) (flip z)
  let u := 96 * slack n k x y z
  let v := 96 * slack n k (flip x) (flip y) (flip z)
  let c := price n k
  let d := side n k
  ⟨u + c*p, u + d*p + (c-d)*q, u + (c+d)*q, 2*u + v + 3*c*p, 2*u + v + 3*c*q⟩

def coefficients (a b c : Int) : Bool :=
  decide (0 ≤ a) && decide (a+c ≤ 4*b) && decide (0 ≤ c)

def checked (n : Int) (x y z : V) : Bool :=
  let a := facets n 0 x y z
  let b := facets n 1 x y z
  let c := facets n 2 x y z
  coefficients a.f b.f c.f && coefficients a.g b.g c.g &&
    coefficients a.h b.h c.h && coefficients a.i b.i c.i && coefficients a.j b.j c.j

def allTriples (n : Int) : Bool :=
  (rays n).all fun x => (rays n).all fun y => (rays n).all fun z => checked n x y z

set_option maxHeartbeats 6000000 in
theorem tenth : allTriples 10 = true := by decide

set_option maxHeartbeats 6000000 in
theorem ninth : allTriples 9 = true := by decide

#print axioms tenth
#print axioms ninth

end SmoothGrid
