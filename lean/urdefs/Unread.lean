import Coins
import Mathlib.Data.Fintype.Prod

/-!
# A local certificate for the expected number of bits left free

Multipliers are already included in the price function and the correction.
The scale can therefore change from one level to the next. Indexing records
by their allowed bit values retains inconsistent records, including those
created by repeated requests. The two entries always refer to hidden labels.
-/

noncomputable section
namespace Unread
open Finset

abbrev V := Bool → ℝ
abbrev Bits (Q : Type) := Q → Bool
abbrev Mask (Q : Type) := Q → Bool → Bool
abbrev Law (Q : Type) := Bool → Bits Q → ℝ
abbrev Price := V → V → ℝ

def vec (a b : ℝ) : V := fun j => if j then b else a

def inner (v w : V) : ℝ := v false * w false + v true * w true

def NN (x : V) : Prop := ∀ b, 0 ≤ x b

def Fits (F : Price) (m a : V) : Prop :=
  ∀ c : V, NN c → inner c a ≤ F c m

def Visible (F : Price) (t p : ℝ) : Prop :=
  0 ≤ t ∧ 0 ≤ p ∧ p ≤ 1 ∧
    ∀ m : V, NN m → F (vec (1-p) p) m ≤ t * min (m false) (m true)

variable {Q I : Type}

def full (Q : Type) : Mask Q := fun _ _ => true

def restrictTo (M : Mask (I × Q)) (i : I) : Mask Q := fun q => M (i,q)

def Componentwise (K : Mask Q → V) : Prop := ∀ M b, 0 ≤ K M b

def free [Fintype Q] (M : Mask Q) : ℝ :=
  ∑ q, if M q false && M q true then (1 : ℝ) else 0

def width [Fintype Q] (M : Mask Q) : ℝ := (Fintype.card Q : ℝ) - free M

open scoped Classical in
def inside (M : Mask Q) (x : Bits Q) : Bool := decide (∀ q, M q (x q) = true)

def pin [DecidableEq Q] (M : Mask Q) (i : Q) (a : Bool) : Mask Q :=
  fun j b => if j = i then M j b && (b == a) else M j b

def Decreases [DecidableEq Q] (K : Mask Q → V) : Prop :=
  ∀ M i b, K (pin M i false) b + K (pin M i true) b ≤ K M b

def Additive [DecidableEq Q] (K : Mask Q → V) : Prop :=
  ∀ M i b, K (pin M i false) b + K (pin M i true) b = K M b

variable [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

structure Probability (μ : Law Q) : Prop where
  nn : ∀ b x, 0 ≤ μ b x
  total : ∀ b, ∑ x, μ b x = 1

def mass (μ : Law Q) (M : Mask Q) : V :=
  fun b => M3Paid.mass (μ b) (inside M)

def credit (μ : Law Q) (K : Mask Q → V) (M : Mask Q) : V :=
  fun b => free M * mass μ M b - K M b

structure Certificate (μ : Law Q) (K : Mask Q → V) (F : Price) (t : ℝ) : Prop where
  prob : Probability μ
  initial : ∀ b, K (full Q) b = (Fintype.card Q : ℝ) - t
  split : Decreases K
  fits : ∀ M, Fits F (mass μ M) (credit μ K M)

/-- Lift a pair of laws on the row labels through independent blocks. -/
def liftLaw (w : Law I) (μ : Law Q) : Law (I × Q) :=
  fun b x => ∑ y, w b y * ∏ i, μ (y i) (fun q => x (i,q))

def rowMass (w : Law I) (m : I → V) : V :=
  fun b => ∑ y, w b y * ∏ i, m i (y i)

def coef (w : Law I) (m : I → V) (b : Bool) (i : I) : V :=
  fun a => ∑ y, if y i = a then w b y * ∏ j ∈ univ.erase i, m j (y j) else 0

def parts (μ : Law Q) (M : Mask (I × Q)) : I → V :=
  fun i => mass μ (restrictTo M i)

def liftK (w : Law I) (μ : Law Q) (K : Mask Q → V) (D : (I → V) → V)
    (M : Mask (I × Q)) : V := fun b =>
  (∑ i, inner (coef w (parts μ M) b i) (K (restrictTo M i))) + D (parts μ M) b

def net (w : Law I) (F : Price) (D : (I → V) → V) (m : I → V) : V :=
  fun b => (∑ i, F (coef w m b i) (m i)) - D m b

/-- One nonnegative row of likelihoods splits in one coordinate only. -/
structure Branch (m l r : I → V) (i : I) : Prop where
  lhs : ∀ j, NN (l j)
  rhs : ∀ j, NN (r j)
  change : ∀ b, l i b + r i b = m i b
  left : ∀ j, j ≠ i → l j = m j
  right : ∀ j, j ≠ i → r j = m j

def LinearStep (D : (I → V) → V) : Prop :=
  ∀ m l r i, Branch m l r i → ∀ b, D l b + D r b = D m b

structure Step (w : Law I) (D : (I → V) → V) (F G : Price) (t s : ℝ) : Prop where
  prob : Probability w
  initial : ∀ b, D (fun _ _ => 1) b = (Fintype.card I : ℝ)*t - s
  split : ∀ m l r i, Branch m l r i → ∀ b, D l b + D r b ≤ D m b
  fits : ∀ m, (∀ i, NN (m i)) → Fits G (rowMass w m) (net w F D m)

def bitLaw : Law Unit := fun b x => if x () = b then 1 else 0

def zeroK (Q : Type) : Mask Q → V := fun _ _ => 0

end Unread
