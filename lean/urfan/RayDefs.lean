import Unread

/-!
# A finite-ray criterion for an arbitrary arity gate

The four operations needed below are linear splitting of row masses,
convexity in outside coefficients, exact interpolation of a price on
the two selected rays, and concavity in the output masses. None of the
likelihood pairs needs to be normalized.
-/

noncomputable section
namespace Unread

def combination (a b : ℝ) (x y : V) : V := fun j => a * x j + b * y j

structure Incoming (F : Price) (S : V → Prop) : Prop where
  decompose : ∀ x, NN x → ∃ a b y z, 0 ≤ a ∧ 0 ≤ b ∧ NN y ∧ NN z ∧
    S y ∧ S z ∧ x = combination a b y z ∧
    ∀ c, NN c → F c x = a * F c y + b * F c z
  convex : ∀ a b y z x, 0 ≤ a → 0 ≤ b → NN y → NN z → NN x →
    F (combination a b y z) x ≤ a * F y x + b * F z x

def Outgoing (G : Price) : Prop :=
  ∀ a b y z c, 0 ≤ a → 0 ≤ b → NN y → NN z → NN c →
    a * G c y + b * G c z ≤ G c (combination a b y z)

variable {I : Type}

structure Slice (i : I) (m l r : I → V) (a b : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  lhs : ∀ j, NN (l j)
  rhs : ∀ j, NN (r j)
  change : m i = combination a b (l i) (r i)
  left : ∀ j, j ≠ i → l j = m j
  right : ∀ j, j ≠ i → r j = m j

def ConcaveEach (D : (I → V) → V) : Prop :=
  ∀ i m l r a b, Slice i m l r a b →
    ∀ j, a * D l j + b * D r j ≤ D m j

variable [Fintype I] [DecidableEq I]

def AtGate (w : Law I) (D : (I → V) → V) (F G : Price) (m : I → V) : Prop :=
  Fits G (rowMass w m) (net w F D m)

def Grid (w : Law I) (D : (I → V) → V) (F G : Price) (S : V → Prop) : Prop :=
  ∀ m, (∀ i, S (m i)) → AtGate w D F G m

structure RowRules (w : Law I) : Prop where
  row_nn : ∀ m, (∀ i, NN (m i)) → NN (rowMass w m)
  coef_nn : ∀ m, (∀ i, NN (m i)) → ∀ b i, NN (coef w m b i)
  row : ∀ i m l r a b, Slice i m l r a b →
    rowMass w m = combination a b (rowMass w l) (rowMass w r)
  same : ∀ i m l r a b, Slice i m l r a b → ∀ j,
    coef w l j i = coef w m j i ∧ coef w r j i = coef w m j i
  other : ∀ i m l r a b, Slice i m l r a b → ∀ j k, k ≠ i →
    coef w m j k = combination a b (coef w l j k) (coef w r j k)

/-- A capped excess and a slope change in the outside weights. -/
def excess (z a b : ℝ) : ℝ := min (max (a-b) 0) (z*b)

def hinge (d z A B : ℝ) : Price := fun c m =>
  A * (c false + c true) * min (m false) (m true) +
    B * (max (c false - d*c true) 0 * excess z (m false) (m true) +
         max (c true - d*c false) 0 * excess z (m true) (m false))

def rays (R U : ℝ) (x : V) : Prop :=
  x = vec 1 0 ∨ x = vec R U ∨ x = vec 1 1 ∨ x = vec U R ∨ x = vec 0 1

def Tests (d z A B : ℝ) (m a : V) : Prop :=
  ∀ j : Bool, a j ≤ A * min (m j) (m (!j)) + B * excess z (m j) (m (!j)) ∧
    d * a j + a (!j) ≤ (d+1) * A * min (m j) (m (!j))

end Unread
