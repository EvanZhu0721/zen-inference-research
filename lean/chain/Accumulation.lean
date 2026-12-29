import PathWord
import KernelSquare
import KernelWidth
import KernelControl

/-! Site charges and the gap above the optimal slope. -/

noncomputable section
open Finset
namespace Switch.Cut

variable {I Z : Type} [Fintype I] [Fintype Z]

theorem charge (p : EndLaw I) (e : Device Z) :
    energy p + B e ≤ energy (step p e) := by
  have h := sum_le_sum (s := univ) (fun z _ =>
    square p (step p e) (e.ha.nn z) (e.hb.nn z))
  rw [← difference] at h
  unfold B
  linarith

theorem controlled_read (w : List Sensor) (p : Record) (hp : controlled p.law) :
    controlled (read p w).law := by
  induction w generalizing p with
  | nil => exact hp
  | cons s _ ih => exact ih (grow p s) (step_controlled hp s.dev)

theorem controlled_back (w : List Sensor) : controlled (back w).law := by
  induction w with
  | nil => exact empty_controlled
  | cons s _ ih => exact step_controlled ih (swap s.dev)

def cost (s : Sensor) := B s.dev
def tv (s : Sensor) := variation s.dev
def D (w : List Sensor) (d : ℝ) := tally (fun s => defect s.dev d) w
def A (w : List Sensor) (d : ℝ) := tally (fun s => deviation s.dev d) w
def Mean (w : List Sensor) (d : ℝ) := tally tv w = w.length * d

theorem energy_accumulated (w : List Sensor) (p : Record) :
    energy p.law + tally cost w ≤ energy (read p w).law := by
  induction w generalizing p with
  | nil => simp
  | cons s t ih =>
    rw [read_cons, tally_cons, ← add_assoc]
    exact le_trans (add_le_add_right (charge p.law s.dev) _) (ih (grow p s))

theorem path_charge (w : List Sensor) :
    tally cost w ≤ H w ∧ H w ≤ J w := by
  refine ⟨?_,?_⟩
  · have h := energy_accumulated w nilLaw
    change energy empty + _ ≤ _ at h
    rwa [energy_empty, zero_add] at h
  · unfold H J energy
    linarith [inner_lower (read nilLaw w).law]

theorem tangent (w : List Sensor) {d : ℝ} (hd : 0 ≤ d) :
    tally cost w = w.length * C d +
      (2*d*(2+d)/(1+d)^2) * (tally tv w - w.length*d) + D w d := by
  induction w with
  | nil => simp [D]
  | cons s t ih =>
    unfold D at *
    rw [tally_cons, tally_cons, tally_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    unfold cost tv
    rw [B_decomp s.dev hd]
    ring

theorem lower {w : List Sensor} {d : ℝ} (hd : 0 ≤ d) (hm : Mean w d) :
    w.length * C d + D w d ≤ J w := by
  have h := tangent w hd
  rw [show tally tv w = _ from hm, sub_self, mul_zero, add_zero] at h
  rw [← h]
  exact (path_charge w).1.trans (path_charge w).2

theorem D_nn (w : List Sensor) (d : ℝ) : 0 ≤ D w d := by
  unfold D
  induction w with
  | nil => simp
  | cons s t ih =>
    rw [tally_cons]
    exact add_nonneg (defect_nn s.dev d) ih

theorem D_zero (w : List Sensor) {d : ℝ} (hd : 0 ≤ d) :
    D w d = 0 ↔ ∀ s ∈ w, Repeat.Refines s.dev.a s.dev.b d := by
  unfold D
  induction w with
  | nil => simp
  | cons s t ih =>
    have hh : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y = 0 ↔ x = 0 ∧ y = 0) := by
      intro x y hx hy
      constructor
      · intro h
        constructor <;> linarith
      · rintro ⟨rfl,rfl⟩
        norm_num
    have ht := D_nn t d
    unfold D at ht
    rw [tally_cons, hh _ _ (defect_nn s.dev d) ht,
      defect_zero s.dev hd, ih, List.forall_mem_cons]

end Switch.Cut
