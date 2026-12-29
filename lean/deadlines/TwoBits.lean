import Square
import SquareFlow

/-! Chapter 4, Theorem 3 expressed entirely in terms of observable leaves
and the event of reading both bits. The strategy is a distribution over
finite decision trees. Every constraint is imposed at a fixed input. -/

noncomputable section
namespace SquareRead
open SquareFlow

variable {Y : Type} [Fintype Y]
variable {P : Bool → Bool → Y → ℝ} {h : Bool → Bool → ℝ}

def HasStrategy (P : Bool → Bool → Y → ℝ) (h : Bool → Bool → ℝ) : Prop :=
  ∃ d : Draw (Tree Bool Bool Y),
    (∀ i j y, d.mean (fun t => delivered y (t.run i j)) = P i j y) ∧
    (∀ i j, d.mean (fun t => readAgain (t.run i j)) = h i j)

theorem strategy_iff (hp : SquareRead.Law P) : HasStrategy P h ↔ Feasible P h := by
  constructor
  · rintro ⟨d,hd,hh⟩
    let p := fun i j y => d.mean (fun t => stopped y (t.run i j))
    have ht : TapeRealizes d P p := ⟨hd,fun _ _ _ => rfl⟩
    obtain ⟨hn,hb,_,he⟩ := (square_tape_iff P p).mp ⟨d,ht⟩
    refine ⟨p,⟨hn,hb,he⟩,?_⟩
    funext i j
    rw [residual_mass hp, ← ht.price_eq, hh]
  · rintro ⟨p,hp',rfl⟩
    obtain ⟨d,hd⟩ := (square_tape_iff P p).mpr
      ⟨hp'.nonneg,hp'.bounded,hp.normalized,hp'.diagonal⟩
    exact ⟨d,hd.1, fun i j => (hd.price_eq i j).trans (residual_mass hp p i j).symm⟩

theorem decision_minimax (hp : SquareRead.Law P) :
    IsLeast {w : ℝ | ∃ h, HasStrategy P h ∧ worst h = w}
      (max (D P / 2) (worst (L P))) := by
  simp only [strategy_iff hp]
  exact minimax hp

theorem decision_frontier (hp : SquareRead.Law P) :
    (HasStrategy P h ∧ ¬∃ g, HasStrategy P g ∧ Dominates g h) ↔
      h false false + h true true = D P ∧ h false true + h true false = D P ∧
        ∀ i j, L P i j ≤ h i j := by
  simp only [strategy_iff hp]
  exact pareto_iff hp

end SquareRead
