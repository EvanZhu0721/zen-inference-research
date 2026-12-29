import Filling
import Histories
import Slack

/-! Two deadlines from the original table. The erasure flows distinguish
a leaf chosen after a class promise from a leaf chosen on an open path.
The error probability is zero. The cost counts only the final read. -/

noncomputable section
open Finset
namespace Erasure

variable {I Y : Type} [Fintype I] [Nonempty I] [Fintype Y]
variable {Z : Y → Type} [∀ y, Fintype (Z y)] {e r : ℝ}

def classMass (P : I → (y : Y) → Z y → ℝ) (y : Y) : ℝ :=
  univ.inf' univ_nonempty (fun i => ∑ z, P i y z)

def leafMass (P : I → (y : Y) → Z y → ℝ) (y : Y) : ℝ :=
  ∑ z, univ.inf' univ_nonempty (fun i => P i y z)

def bills (P : I → (y : Y) → Z y → ℝ) (e r : ℝ) : Set ℝ :=
  {h | ∃ (a : Y → ℝ) (f g : (y : Y) → Z y → ℝ),
      (∑ y, a y) = r ∧
      (∀ y, 0 ≤ a y) ∧
      (∀ y z, 0 ≤ f y z ∧ 0 ≤ g y z) ∧
      (∀ y, ∑ z, f y z ≤ e * a y) ∧
      (∑ y, e * a y) + (∑ y, ∑ z, g y z) ≤ e ∧
      (∀ i y, a y + (∑ z, g y z) ≤ ∑ z, P i y z) ∧
      (∀ i y z, f y z + g y z ≤ P i y z) ∧
      h = e - (∑ y, ∑ z, (f y z + g y z))}

theorem two_deadlines (P : I → (y : Y) → Z y → ℝ)
    (hP : ∀ i y z, 0 ≤ P i y z) (hrow : ∀ i, (∑ y, ∑ z, P i y z) = 1)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hr : 0 ≤ r) (hrm : r ≤ ∑ y, classMass P y) :
    IsLeast (bills P e r) (frontier e r (classMass P) (leafMass P)) := by
  have hb : (∀ y, 0 ≤ leafMass P y ∧ leafMass P y ≤ classMass P y) ∧
      (∑ y, classMass P y) ≤ 1 := history_bounds P hP (fun i => (hrow i).le)
  have hc := fun y => (hb.1 y).1
  have hs := sharp_price he he1 hc (fun y => (hb.1 y).2) hb.2 hr hrm
  constructor
  · obtain ⟨a,ha,har,ha'⟩ := hs.1
    obtain ⟨t,ht,htb,hv⟩ := (sharp_fill he he1 hc ha hb.2).1
    obtain ⟨f,g,h0,h1,h2,h3,h4,h5,h6⟩ :=
      (history_iff P he hP a t).mpr ⟨ha,ht,htb⟩
    refine ⟨a,f,g,har,h0,h1,h2,h3,h4,h5,?_⟩
    change _ = e - ∑ y, (∑ z, (f y z + g y z))
    simp_rw [← h6]
    exact ha'.trans hv
  · rintro h ⟨a,f,g,har,h0,h1,h2,h3,h4,h5,h6⟩
    let t : Y → ℝ := fun y => ∑ z, (f y z + g y z)
    obtain ⟨ha, ht, htb⟩ :=
      (history_iff P he hP a t).mp ⟨f,g,h0,h1,h2,h3,h4,h5,fun _ => rfl⟩
    exact le_trans (b := price e (classMass P) (leafMass P) a) (hs.2 ⟨a,ha,har,rfl⟩) ((sharp_fill he he1 hc ha hb.2).2 ⟨t,ht,htb,h6⟩)

theorem range_bound (P : I → (y : Y) → Z y → ℝ) (hP : ∀ i y z, 0 ≤ P i y z)
    (he : 0 ≤ e) (h : (bills P e r).Nonempty) : 0 ≤ r ∧ r ≤ ∑ y, classMass P y := by
  obtain ⟨_,a,f,g,har,h0,h1,h2,h3,h4,h5,_⟩ := h
  have ha := ((history_iff P he hP a (fun y => ∑ z, (f y z + g y z))).mp
    ⟨f,g,h0,h1,h2,h3,h4,h5,fun _ => rfl⟩).1
  rw [← har]
  exact ⟨sum_nonneg fun i _ => (ha i).1, sum_le_sum fun i _ => (ha i).2⟩

end Erasure
