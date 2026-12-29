import Charge

/-! Words of devices on unrelated finite alphabets. -/

noncomputable section
open Finset
namespace Switch.Cut

structure Sensor where
  Z : Type
  [fin : Fintype Z]
  dev : Device Z

structure Record where
  I : Type
  [fin : Fintype I]
  law : EndLaw I

attribute [instance] Sensor.fin Record.fin

def sensor {Z : Type} [Fintype Z] (e : Device Z) : Sensor := ⟨Z, e⟩

def nilLaw : Record := ⟨Unit, empty⟩

def grow (p : Record) (s : Sensor) : Record :=
  ⟨p.I × s.Z, step p.law s.dev⟩

def read (p : Record) (w : List Sensor) : Record := w.foldl grow p

def back : List Sensor → Record
  | [] => nilLaw
  | s :: t => grow (back t) (sensor (swap s.dev))

def J (w : List Sensor) : ℝ := excess (read nilLaw w).law
def H (w : List Sensor) : ℝ := energy (read nilLaw w).law
def tally (f : Sensor → ℝ) (w : List Sensor) := (w.map f).sum

@[simp] theorem read_nil (p : Record) : read p [] = p := rfl

@[simp] theorem read_cons (p : Record) (s : Sensor) (t : List Sensor) :
    read p (s :: t) = read (grow p s) t := rfl

theorem read_append (p : Record) (u v : List Sensor) :
    read p (u ++ v) = read (read p u) v := List.foldl_append grow p u v

theorem split (p : Record) (w : List Sensor) :
    excess (read p w).law + 1 = join p.law (back w).law 1 1 := by
  induction w generalizing p with
  | nil => exact (join_empty p.law).symm
  | cons s t ih =>
    rw [read_cons, ih]
    exact join_shift p.law (back t).law s.dev

theorem pivot (u v : List Sensor) (s : Sensor) :
    J (u ++ s :: v) = mid (read nilLaw u).law (back v).law s.dev := by
  unfold J
  rw [read_append, read_cons]
  apply add_right_cancel (b := (1:ℝ))
  rw [split]
  exact join_mid (read nilLaw u).law (back v).law s.dev

@[simp] theorem tally_nil (f : Sensor → ℝ) : tally f [] = 0 := rfl

@[simp] theorem tally_cons (f : Sensor → ℝ) (s : Sensor) (t : List Sensor) :
    tally f (s :: t) = f s + tally f t := by simp [tally]

theorem tally_append (f : Sensor → ℝ) (u v : List Sensor) :
    tally f (u ++ v) = tally f u + tally f v := by simp [tally]

theorem telescope (s : Sensor) (f : Sensor → ℝ)
    (h : ∀ u v : List Sensor, ∀ e : Sensor,
      J (u ++ e :: v) - J (u ++ s :: v) ≤ f e) (u w : List Sensor) :
    J (u ++ w) - J (u ++ List.replicate w.length s) ≤ tally f w := by
  induction w generalizing u with
  | nil => simp
  | cons e t ih =>
    specialize ih (u ++ [s])
    rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at ih
    rw [List.length_cons, List.replicate_succ, tally_cons]
    linarith [h u t e]

end Switch.Cut
