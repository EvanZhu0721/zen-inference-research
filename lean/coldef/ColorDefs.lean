import GateModels
import Mathlib.Algebra.Group.Fin.Basic

/-!
# A partition by colored cylinders

Cells are represented by masks, indexed by an input that they contain.
Stability under every completion expresses disjointness without enumerating
all cells. Auxiliary partitions only need to be stable on their domains.
-/

noncomputable section
namespace Unread.Color
open Finset

abbrev J := Fin 3

variable {Q : Type}

def Holds (M : Mask Q) (x : Bits Q) : Prop := ∀ q, M q (x q) = true

structure Code (Q : Type) where
  tag : Bits Q → J
  cell : Bits Q → Mask Q
  ext : Bool → J → Bits Q → Mask Q

def Domain (f : Bits Q → Bool) (P : Code Q) (b : Bool) (c : J) (x : Bits Q) : Prop :=
  f x ≠ b ∨ P.tag x = c

structure Regular (f : Bits Q → Bool) (P : Code Q) : Prop where
  hit : ∀ x, Holds (P.cell x) x
  same : ∀ x y, Holds (P.cell x) y → f y = f x ∧ P.tag y = P.tag x ∧ P.cell y = P.cell x
  has : ∀ b c x, Domain f P b c x → Holds (P.ext b c x) x
  keep : ∀ b c x y, Domain f P b c x → Holds (P.ext b c x) y →
    Domain f P b c y ∧ P.ext b c y = P.ext b c x

def leaf : Code Unit where
  tag := fun _ => 0
  cell := fun x _ b => b == x ()
  ext := fun _ c x _ b => if c = 0 then true else b == x ()

def bit (x : Bits Unit) : Bool := x ()

def block (x : Bits (J × Q)) (i : J) : Bits Q := fun q => x (i,q)

def labels (f : Bits Q → Bool) (x : Bits (J × Q)) : Bits J := fun i => f (block x i)

def gate (f : Bits Q → Bool) (x : Bits (J × Q)) : Bool := truth3 (labels f x)

def tags (P : Code Q) (x : Bits (J × Q)) : J → J := fun i => P.tag (block x i)

def pick (s : J) (v : Bits J) (u : J → J) : J :=
  if v 0 ≠ truth3 v then 0 else if v 1 ≠ truth3 v then 1 else
    if v 2 ≠ truth3 v then 2 else s + ∑ i, u i

def request (s j : J) (u : J → J) : J := j - s - ∑ i ∈ univ.erase j, u i

def admissible (s : J) (v : Bits J) (u : J → J) (b : Bool) (j : J) : Prop :=
  (∀ i, i ≠ j → v i = b) ∧ (v j ≠ b ∨ u j = request s j u)

def bundle (T : J → Mask Q) : Mask (J × Q) := fun p => T p.1 p.2

def mainCell (f : Bits Q → Bool) (P : Code Q) (s : J) (x : Bits (J × Q)) (i : J) :
    Mask Q :=
  let j := pick s (labels f x) (tags P x)
  if i = j then P.ext (gate f x) (request s j (tags P x)) (block x i)
  else P.cell (block x i)

def extension (f : Bits Q → Bool) (P : Code Q) (b : Bool) (c : J)
    (x : Bits (J × Q)) (i : J) : Mask Q :=
  if i = c ∨ labels f x c = b then P.cell (block x i) else full Q

def join (f : Bits Q → Bool) (P : Code Q) (s : J) : Code (J × Q) where
  tag := fun x => pick s (labels f x) (tags P x)
  cell := fun x => bundle (mainCell f P s x)
  ext := fun b c x => bundle (extension f P b c x)

def Hard (H : Bits Q → Prop) (f : Bits Q → Bool) (x : Bits (J × Q)) : Prop :=
  (∀ i, H (block x i)) ∧ ∃ j, ∀ i, labels f x i = if i = j then !(gate f x) else gate f x

def auxWidth [Fintype Q] (P : Code Q) (f : Bits Q → Bool) (x : Bits Q) : ℝ :=
  ∑ c, width (P.ext (!(f x)) c x)

end Unread.Color
