import Repeated
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite likelihood envelopes at a cut. No absolute continuity is required. -/

noncomputable section
open Finset
namespace Switch.Cut
open Repeat

structure EndLaw (I : Type) [Fintype I] where
  A : I → ℝ
  M : I → ℝ
  prob : Prob A
  dom : ∀ i, A i ≤ M i

structure Device (Z : Type) [Fintype Z] where
  a : Z → ℝ
  b : Z → ℝ
  ha : Prob a
  hb : Prob b

variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]

def empty : EndLaw Unit where
  A := fun _ => 1
  M := fun _ => 1
  prob := ⟨fun _ => zero_le_one, by simp⟩
  dom := fun _ => le_rfl

/-- The all-first law and the envelope update, on adding a last report. -/
def step (p : EndLaw I) (e : Device Z) : EndLaw (I × Z) where
  A := fun x => p.A x.1 * e.a x.2
  M := fun x => max (p.M x.1 * e.b x.2) (p.A x.1 * e.a x.2)
  prob := by
    refine ⟨fun x => mul_nonneg (p.prob.nn _) (e.ha.nn _),?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, e.ha.total, mul_one]
    exact p.prob.total
  dom := fun _ => le_max_right _ _

def excess (p : EndLaw I) : ℝ := (∑ i, p.M i) - 1

/-- Overlap at two record laws separated by one output, with b on the left. -/
def overlap (p : EndLaw I) (q : EndLaw J) (a b : ℝ) : ℝ :=
  ∑ i, ∑ j, min (b * p.M i * q.A j) (a * p.A i * q.M j)

def K (p : EndLaw I) (q : EndLaw J) : ℝ := overlap p q 1 1

def energy (p : EndLaw I) : ℝ := excess p - (K p p - 1)/2

def mid (p : EndLaw I) (q : EndLaw J) (e : Device Z) : ℝ :=
  excess p + excess q + 1 - ∑ z, overlap p q (e.a z) (e.b z)

def controlled (p : EndLaw I) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t * (∑ i, if t * p.A i ≤ p.M i then p.A i else 0) ≤ 1

def B (e : Device Z) : ℝ :=
  (∑ z, (e.a z - e.b z)^2 / max (e.a z) (e.b z)) / 2

def mu (e : Device Z) (z : Z) : ℝ := (e.a z + e.b z) / 2
def width (e : Device Z) (z : Z) : ℝ := |e.a z - e.b z| / (e.a z + e.b z)
def variation (e : Device Z) : ℝ := ∑ z, mu e z * width e z
def C (d : ℝ) : ℝ := 2*d^2/(1+d)
def defect (e : Device Z) (d : ℝ) : ℝ :=
  ∑ z, mu e z * (2 * (width e z - d)^2 / ((1+d)^2 * (1 + width e z)))
def deviation (e : Device Z) (d : ℝ) : ℝ := ∑ z, mu e z * |width e z - d|

def flip (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : Device Bool where
  a := bern ((1+d)/2)
  b := bern ((1-d)/2)
  ha := ⟨fun z => by cases z <;> simp only [bern, Bool.false_eq_true, ↓reduceIte] <;> linarith,
    by simp [bern, Fintype.sum_bool]⟩
  hb := ⟨fun z => by cases z <;> simp only [bern, Bool.false_eq_true, ↓reduceIte] <;> linarith,
    by simp [bern, Fintype.sum_bool]⟩

end Switch.Cut
