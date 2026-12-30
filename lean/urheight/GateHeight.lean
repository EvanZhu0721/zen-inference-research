import ColorDefs
import GateRate

/-!
# The full input cube at any height

The conditional laws and output functions are defined on exactly
the same type. At a successor the first index selects the child.
Uniform mixtures of shifts use one index per level.
-/

noncomputable section
namespace Unread

def Addr (n : ℕ) : ℕ → Type
  | 0 => Unit
  | h+1 => Fin n × Addr n h

instance finiteAddr (n : ℕ) : (h : ℕ) → Fintype (Addr n h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h+1 =>
    letI := finiteAddr n h
    inferInstanceAs (Fintype (Fin n × Addr n h))

instance eqAddr (n : ℕ) : (h : ℕ) → DecidableEq (Addr n h)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | h+1 =>
    letI := eqAddr n h
    inferInstanceAs (DecidableEq (Fin n × Addr n h))

variable {n : ℕ}

def iterLaw (w : Law (Fin n)) : (h : ℕ) → Law (Addr n h)
  | 0 => bitLaw
  | h+1 => liftLaw w (iterLaw w h)

def root (g : Bits (Fin n) → Bool) : (h : ℕ) → Bits (Addr n h) → Bool
  | 0 => fun x => x ()
  | h+1 => fun x => g (fun i => root g h (fun q => x (i,q)))

def K3 (k : ℝ) : (h : ℕ) → Mask (Addr 3 h) → V
  | 0 => zeroK Unit
  | h+1 => liftK w3 (iterLaw w3 h) (K3 k h)
      (D3 k (seq3 k h).1 (seq3 k h).2)

def K4 : (h : ℕ) → Mask (Addr 4 h) → V
  | 0 => zeroK Unit
  | h+1 => liftK w4 (iterLaw w4 h) (K4 h) (fun m b => (45/14)^h * D4 m b)

namespace Color

def good : (h : ℕ) → Bits (Addr 3 h) → Prop
  | 0 => fun _ => True
  | h+1 => Hard (good h) (root truth3 h)

def family : (h : ℕ) → Addr 3 h → Code (Addr 3 h)
  | 0 => fun _ => leaf
  | h+1 => fun a => join (root truth3 h) (family h a.2) a.1

end Color
end Unread
