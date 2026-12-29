import Accounting

/-! Shared interface for the sharp comparison. The ratio lattice includes
singular columns. We constrain envelope ratios only on the support of the
all-first mass. -/

noncomputable section
open Finset
namespace Switch.Cut

variable {I Z : Type} [Fintype I] [Fintype Z]

def base (d : ℝ) : ℝ := (1+d)/(1-d)

def OnGrid (t : ℝ) (e : Device Z) : Prop :=
  ∀ z, e.a z = 0 ∨ e.b z = 0 ∨ e.a z = e.b z ∨
    e.b z = t * e.a z ∨ e.a z = t * e.b z

def gridTail (a : I → ℝ) (h : I → ℕ) (j : ℕ) : ℝ :=
  ∑ i, if j ≤ h i then a i else 0

def Lattice (t : ℝ) (p : EndLaw I) : Prop :=
  ∃ h : I → ℕ, (∀ i, 0 < p.A i → p.M i = t ^ h i * p.A i) ∧
    ∀ j, t * gridTail p.A h (j+1) ≤ gridTail p.A h j

theorem base_gt {d : ℝ} (hd : 0 < d) (h1 : d < 1) : 1 < base d := by
  unfold base
  rw [lt_div_iff (by linarith : 0 < 1-d)]
  linarith

theorem swap_grid {e : Device Z} {t : ℝ} (h : OnGrid t e) : OnGrid t (swap e) := by
  intro z
  rcases h z with h|h|h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inl h.symm))
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inr (.inr (.inl h)))

theorem flip_grid {d : ℝ} (hd : 0 < d) (h1 : d < 1) :
    OnGrid (base d) (flip d hd.le h1.le) := by
  intro z
  have he : 1-d ≠ 0 := by linarith
  refine Or.inr (Or.inr (Or.inr ?_))
  cases z
  · left
    simp [base, flip, Repeat.bern]
    field_simp [he]
    ring
  · right
    simp [base, flip, Repeat.bern]
    field_simp [he]

theorem empty_lattice (t : ℝ) : Lattice t empty := by
  refine ⟨fun _ => 0, fun _ _ => by simp [empty], ?_⟩
  intro j
  cases j <;> simp [gridTail,empty]

end Switch.Cut
