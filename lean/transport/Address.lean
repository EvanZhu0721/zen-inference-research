import Common
import SquareFlow

/-! A statement about actual decisions. Feasibility of a uniform bound on
the probability of reading twice is equivalent to all coupling tests.
The sampler is a finite lottery over private decision trees. -/

noncomputable section
open Finset SquareFlow
namespace Matched

variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]
variable [Nonempty I] [Nonempty J] [Nonempty Y]

def Returns (P : I → J → Y → ℝ) (d : Draw (Tree I J Y)) : Prop :=
  ∀ i j y, d.mean (fun t => delivered y (t.run i j)) = P i j y

def twice (d : Draw (Tree I J Y)) (i : I) (j : J) : ℝ :=
  d.mean (fun t => readAgain (t.run i j))

def Capped (P : I → J → Y → ℝ) (x : ℝ) : Prop :=
  ∃ d : Draw (Tree I J Y), Returns P d ∧ ∀ i j, twice d i j ≤ x

def matrix (P : I → J → Y → ℝ) (y : Y) : I → J → ℝ :=
  clipped (fun i j => P i j y)

variable {P : I → J → Y → ℝ} {d : Draw (Tree I J Y)}

theorem realize_sums (hr : ∀ i j, ∑ y, P i j y = 1)
    (u : Y → I → ℝ) (v : Y → J → ℝ)
    (hu : ∀ y i, 0 ≤ u y i) (hv : ∀ y j, 0 ≤ v y j)
    (hc : ∀ y i j, u y i + v y j ≤ P i j y) :
    ∃ d : Draw (Tree I J Y), Returns P d ∧
      ∀ i j, twice d i j = 1 - ∑ y, (u y i + v y j) := by
  let p := fun i j y => u y i + v y j
  have hb : Bounds P p :=
    ⟨fun i j y => add_nonneg (hu _ i) (hv _ j),fun i j y => hc y i j,hr⟩
  have he : Rectangles p := by
    intro i k j l y
    dsimp [p]
    ring
  obtain ⟨D,hd⟩ := (private_tape_iff P p).mpr ⟨hb,he⟩
  exact ⟨D,hd.1,fun i j => hd.price_eq i j⟩

theorem access_iff (hp : ∀ i j y, 0 ≤ P i j y) (hr : ∀ i j, ∑ y, P i j y = 1)
    (x : ℝ) : Capped P x ↔ Tests (matrix P) (1-x) := by
  let p (y : Y) (i : I) (j : J) := P i j y
  rw [show matrix P = fun y => clipped (p y) from rfl,
      ← common_marginals p (fun y i j => hp i j y)]
  constructor
  · rintro ⟨D,hD,hc⟩
    let a := fun i j y => D.mean (fun t => stopped y (t.run i j))
    have ht : TapeRealizes D P a := ⟨hD,fun _ _ _ => rfl⟩
    obtain ⟨hb,he⟩ := (private_tape_iff P a).mp ⟨D,ht⟩
    refine ⟨fun y i => rowMin a i y,fun y j => remainder a j y,
      fun y i => rowMin_nonneg hb i y, fun y j => remainder_nonneg a j y,?_,?_⟩
    · intro y i j
      rw [← decompose he]
      exact hb.dominated i j y
    · intro i j
      simp_rw [← decompose he]
      have ht' : twice D i j = 1 - ∑ y, a i j y := ht.price_eq i j
      linarith only [ht',hc i j]
  · rintro ⟨u,v,hu,hv,h,hs⟩
    obtain ⟨D,hD,hc⟩ := realize_sums hr u v hu hv h
    refine ⟨D,hD,fun i j => ?_⟩
    linarith only [hc i j,hs i j]

theorem constant_cost (hp : ∀ i j y, 0 ≤ P i j y) (hr : ∀ i j, ∑ y, P i j y = 1)
    {x : ℝ} (hx : x ≤ 1) (h : Capped P x) :
    ∃ D : Draw (Tree I J Y), Returns P D ∧ ∀ i j, twice D i j = x := by
  have hs := (access_iff hp hr x).mp h
  obtain ⟨u,v,_,_,hu,hv,hb,_,_,_,_,_,he⟩ :=
    (equal_cost (fun y i j => P i j y) (fun y i j => hp i j y) _ (sub_nonneg.mpr hx)).mp hs
  obtain ⟨D,hD,hc⟩ := realize_sums hr u v hu hv hb
  refine ⟨D,hD,fun i j => ?_⟩
  rw [hc,he,sub_sub_cancel]

end Matched
