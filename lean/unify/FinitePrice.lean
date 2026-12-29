import Bounds
import LeafOffset
import SuffixLayer
import Policy

/-!
# Global price of an exact conditional sample

Equation (10) for arbitrary finite, possibly unbalanced, reduced trees.
The upper bound uses a single feasible clipping policy. The lower bound
uses the derivative of the *optimum*, not that policy.
-/

noncomputable section
open Finset
namespace Switch.Global

variable {I Y S : Type} [Fintype I] [Nonempty I] [Fintype Y] [DecidableEq Y]
  [Fintype S] [DecidableEq S] (T : Tree Y) (C : Join.Channel Y S)

/-- A positive family admits a single legal marking that pays for
all records and all leaves. This direction works also with unary reports. -/
theorem charge_to_marks (r : Residual I Y) :
    ∃ w ∈ scores I (Join.experiment T C), Join.stopOpt T C r.p ≤ r.q * (1+w) := by
  letI := Unroll.has_leaf r.B
  let W := Join.experiment T C
  obtain ⟨θ,hθ,first⟩ := Unroll.stop_le_charged r T C
  obtain ⟨a,ha,choice⟩ := SuffixChoice.charged_pick r W θ
  have layers := SuffixLayer.deterministic_suffix r W θ hθ a ha
  obtain ⟨m,hm,last⟩ := Offset.exists_marking r W a ha
  refine ⟨score W m a, ⟨m,hm,a,ha,rfl⟩, first.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (choice.trans (layers.trans last)) 1) r.pos.le

open Game.Policy in
/-- Interpret the optimum using real finite kernels on the padded tree.
In particular an infimum in the stopped formulation is an actual minimum
for the corresponding finite machine. -/
theorem machine_minimum (r : Residual I Y) :
    let G := Unroll.fixed r T C
    IsLeast {c | ∃ M, Exact G 0 (Join.height T+1) (Join.root Y) M start ∧
        reads G (Join.height T+1) (Join.root Y) M start = c} (Join.stopOpt T C r.p) := by
  letI := Unroll.has_leaf r.B
  let G := Unroll.fixed r T C
  let x := Classical.arbitrary Y
  have hl := Unroll.root_live r T C
  have hn : ∀ i, G.law (Join.height T + 1) (Join.root Y) i 0 = 1 := by
    intro i
    rw [← Join.root_eq T x]
    exact (Join.game_mass T C r.B (fun _ _ => 0) (fun _ => r.p) (r.p i) _ _ x).trans
      (by rw [T.root]; exact Unroll.normalized r i)
  have eq : G.optimum (Join.height T+1) (Join.root Y) 0 = Join.stopOpt T C r.p :=
    Join.opt_eq_stop T C r.B (fun _ _ => 0) (fun _ => r.p) (t := 0) hl
  obtain ⟨_,M,_,hm,_,_,he,minimal⟩ := optimal (of_live hl) hn
  exact ⟨⟨M,hm,he.trans eq⟩, by
    rintro _ ⟨N,hN,rfl⟩
    exact (he.trans eq).symm.trans_le (minimal N hN)⟩

variable [Nontrivial Y] [Nontrivial I]

theorem finite_upper (hr : Reduced T) :
    1 + sSup (routed I (Join.experiment T C)) ∈ upperBounds (finiteRates T C I) := by
  rintro _ ⟨p,hp,hn,hq,rfl⟩
  rw [private_exact T C p hp hn] at hq ⊢
  obtain ⟨r,eq,price⟩ := normalize p hp hn hq
  obtain ⟨w,hw,h⟩ := charge_to_marks T C r
  rw [eq,price] at h
  refine (div_le_iff hq).mpr (h.trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (add_le_add_left ((maximum_chain T C hr).2 hw) 1) hq.le

/-- The optimizations over local coefficients and finite ratios have
the same least upper bound. The chain score attains its maximum. -/
theorem theorem_three (hr : Reduced T) :
    ∃ M : ℝ, IsGreatest (scores I (Join.experiment T C)) M ∧
      IsGreatest (routed I (Join.experiment T C)) M ∧
      IsLUB (Join.stopRates T C I) (1+M) ∧
      IsLUB (finiteRates T C I) (1+M) ∧
      sSup (finiteRates T C I) = 1 + sSup (scores I (Join.experiment T C)) := by
  let M := sSup (routed I (Join.experiment T C))
  have best := maximum_chain (I := I) T C hr
  have localBound := Join.theorem_eight_stopped (I := I) T C
  have lub : IsLUB (finiteRates T C I) (1+M) := by
    refine ⟨finite_upper T C hr, ?_⟩
    intro u hu
    by_contra! h
    obtain ⟨v,hv,lt⟩ := finite_witness (I := I) T C h
    exact (not_le_of_gt lt) (hu hv)
  obtain ⟨v,hv,_⟩ := finite_witness (I := I) T C (sub_lt_self (1+M) zero_lt_one)
  exact ⟨M,best,localBound.2.1,localBound.2.2.1,lub,by
    rw [lub.csSup_eq ⟨v,hv⟩, best.isLUB.csSup_eq ⟨M,best.1⟩]⟩

end Switch.Global

#print axioms Switch.Global.charge_to_marks
#print axioms Switch.Global.machine_minimum
#print axioms Switch.Global.finite_upper
#print axioms Switch.Global.theorem_three
