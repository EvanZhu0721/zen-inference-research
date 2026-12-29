import Promise
import CriticalGraph

/-!
# Residuals for recomputed two-by-two promises

The plan is optimal for the clipped table. The residual is computed from the
original table. Keeping both quantities in their original units also covers
zero price. See `monograph/review/locclip/proof.md`, sections 1 and 2.
-/

noncomputable section
open Finset

namespace Matched.Promise

variable {I J Y : Type} {P : I → J → Y → ℝ} {t D : ℝ}

/-- Unspent mass of one answer at a cell, before any normalization. -/
def residual (P : I → J → Y → ℝ) (u : Y → I → ℝ) (v : Y → J → ℝ)
    (y : Y) (i : I) (j : J) : ℝ :=
  P i j y - (u y i + v y j)

/-- Subtracting any row and column terms preserves the whole alternating vector. -/
theorem residual_cross (u : Y → I → ℝ) (v : Y → J → ℝ)
    (y : Y) (a b c d : I × J) :
    cross (kernel (residual P u v) y) a b c d =
      P a.1 c.2 y + P b.1 d.2 y - P a.1 d.2 y - P b.1 c.2 y := by
  unfold cross kernel residual
  ring

variable [Fintype I] [Fintype J] [Fintype Y]
variable [Nonempty I] [Nonempty J] [Nonempty Y]

/-- Keep the signs of both stopping terms when passing to the clipped table. -/
theorem nonneg_potentials (hp : ∀ i j y, 0 ≤ P i j y) (ht : t ≤ 1)
    (tests : Tests (matrix P) (1 - t)) :
    ∃ T : CriticalGraph.Potentials (matrix P) t,
      (∀ y i, 0 ≤ T.row y i) ∧ (∀ y j, 0 ≤ T.col y j) := by
  obtain ⟨u, v, _, _, hu, hv, feas, _, _, _, _, _, total⟩ :=
    (equal_cost (fun y i j => P i j y) (fun y i j => hp i j y)
      (1 - t) (sub_nonneg.mpr ht)).mp tests
  refine ⟨⟨u, v, ?_, total⟩, hu, hv⟩
  intro y i j
  refine le_min (feas y i j) (add_le_add ?_ ?_)
  · exact le_inf' _ _ fun k _ => (le_add_of_nonneg_right (hv y k)).trans (feas y i k)
  · exact le_inf' _ _ fun l _ => (le_add_of_nonneg_left (hu y l)).trans (feas y l j)

/-- Complementary slackness for any cost array. Common marginals give
equality of total costs, and each summand is bounded in the same direction. -/
theorem support_eq {c π : Y → I → J → ℝ} (T : CriticalGraph.Potentials c t)
    (hπ : Common π) (opt : CriticalGraph.cost π c = 1 - t)
    (y : Y) (i : I) (j : J) (pos : 0 < π y i j) :
    T.row y i + T.col y j = c y i j := by
  have eq :
      (∑ a : Y × I × J, π a.1 a.2.1 a.2.2 * (T.row a.1 a.2.1 + T.col a.1 a.2.2)) =
       ∑ a : Y × I × J, π a.1 a.2.1 a.2.2 * c a.1 a.2.1 a.2.2 := by
    simp only [Fintype.sum_prod_type]
    exact (T.additive_cost hπ).trans opt.symm
  apply mul_left_cancel₀ pos.ne'
  exact (sum_eq_sum_iff_of_le (fun a _ =>
    mul_le_mul_of_nonneg_left (T.feasible a.1 a.2.1 a.2.2)
      (hπ.1 a.1 a.2.1 a.2.2))).mp eq (y, i, j) (mem_univ _)

/-- A tight clipped cost strictly below the entry forces equality at
both endpoint minima. This is a statement about one color only. -/
theorem split_tight {p : I → J → ℝ} {i : I} {j : J} {u v : ℝ}
    (hu : ∀ k, u ≤ p i k) (hv : ∀ l, v ≤ p l j)
    (tight : u + v = clipped p i j) (gap : u + v < p i j) :
    u = univ.inf' univ_nonempty (p i) ∧
    v = univ.inf' univ_nonempty (fun l => p l j) := by
  have hm := le_inf' univ_nonempty (p i) (fun k _ => hu k)
  have hn := le_inf' univ_nonempty (fun l => p l j) (fun l _ => hv l)
  unfold clipped at tight
  rcases min_choice (p i j) (univ.inf' univ_nonempty (p i) +
      univ.inf' univ_nonempty (fun l => p l j)) with h | h
  · exact (gap.ne (tight.trans h)).elim
  · have eq := tight.trans h
    exact ⟨by linarith only [eq, hm, hn], by linarith only [eq, hm, hn]⟩

/-- For any optimal plan and any nonnegative optimal stopping terms,
the three local inequalities pass to the residual in the form needed by
`Witness`. In particular, the corner test takes its row minimum
from the first edge and its column minimum from the second. -/
theorem witness_of_optimal {π : Y → I → J → ℝ}
    (hr : ∀ i j, ∑ y, P i j y = 1)
    (hπ : Common π) (opt : CriticalGraph.cost π (matrix P) = 1 - t)
    (T : CriticalGraph.Potentials (matrix P) t)
    (hu : ∀ y i, 0 ≤ T.row y i) (hv : ∀ y j, 0 ≤ T.col y j)
    (l1 : ∀ (i i' : I) (j j' : J),
      (∑ y, |P i j y + P i' j' y - P i j' y - P i' j y|) ≤ 4*D)
    (corner : ∀ (i i' : I) (j j' : J) y, P i j y - P i j' y - P i' j y ≤ D)
    (mixed : ∀ (i i' : I) (j j' : J) y,
      P i j' y + P i' j y ≤ 2*D + P i j y + P i' j' y) :
    Witness π (residual P T.row T.col) t D := by
  have feas (y i j) : T.row y i + T.col y j ≤ P i j y :=
    (T.feasible y i j).trans (min_le_left _ _)
  have endpoints (y i j) (pos : 0 < π y i j)
      (gap : 0 < residual P T.row T.col y i j) :
      (∃ k, T.row y i = P i k y) ∧ (∃ l, T.col y j = P l j y) := by
    obtain ⟨hm, hn⟩ := split_tight (p := fun i j => P i j y) (i := i) (j := j)
      (u := T.row y i) (v := T.col y j)
      (fun k => (le_add_of_nonneg_right (hv y k)).trans (feas y i k))
      (fun l => (le_add_of_nonneg_left (hu y l)).trans (feas y l j))
      (support_eq T hπ opt y i j pos) (sub_pos.mp gap)
    obtain ⟨k, _, hk⟩ := exists_mem_eq_inf' univ_nonempty (fun k => P i k y)
    obtain ⟨l, _, hl⟩ := exists_mem_eq_inf' univ_nonempty (fun l => P l j y)
    exact ⟨⟨k, hm.trans hk⟩, ⟨l, hn.trans hl⟩⟩
  refine ⟨hπ, ?_, ?_, ?_⟩
  · intro i j
    unfold residual
    rw [sum_sub_distrib, hr, T.constant, sub_sub_cancel]
  · intro y
    refine ⟨fun a => hπ.1 y a.1 a.2, ?_, fun a b => sub_nonneg.mpr (feas y a.1 b.2),
      ?_, ?_⟩
    · rw [Fintype.sum_prod_type]
      exact hπ.2.1 y
    · intro a b pa pb ga gb
      obtain ⟨k, hk⟩ := (endpoints y a.1 a.2 pa ga).1
      obtain ⟨l, hl⟩ := (endpoints y b.1 b.2 pb gb).2
      unfold kernel residual
      rw [hk, hl, ← sub_sub]
      exact corner a.1 l b.2 k y
    · intro a b
      unfold kernel residual
      linarith only [mixed a.1 b.1 a.2 b.2 y]
  · intro a b c d
    simp_rw [residual_cross]
    exact l1 a.1 b.1 c.2 d.2

/-- Extract the witness from the full price and the local square estimates.
The explicit estimates supply all uses of `Local` in this step. -/
theorem witness_of_price (hp : ∀ i j y, 0 ≤ P i j y) (hr : ∀ i j, ∑ y, P i j y = 1)
    (price : Price P t) (_local : Local P D)
    (l1 : ∀ (i i' : I) (j j' : J),
      (∑ y, |P i j y + P i' j' y - P i j' y - P i' j y|) ≤ 4*D)
    (corner : ∀ (i i' : I) (j j' : J) y, P i j y - P i j' y - P i' j y ≤ D)
    (mixed : ∀ (i i' : I) (j j' : J) y,
      P i j' y + P i' j y ≤ 2*D + P i j y + P i' j' y) :
    ∃ π R : Y → I → J → ℝ, Witness π R t D := by
  obtain ⟨s, π, _, hs, ps, extreme, tests, opt⟩ := two_addresses hp hr
  have eq := ps.unique price
  subst s
  obtain ⟨T, hu, hv⟩ := nonneg_potentials hp hs tests
  exact ⟨π, _, witness_of_optimal hr extreme.1 opt T hu hv l1 corner mixed⟩

/-- At price zero the entire residual vanishes, even off the support of the plans. -/
theorem Witness.residual_eq_zero_of_zero_price {π R : Y → I → J → ℝ}
    (w : Witness π R 0 D) (y : Y) (i : I) (j : J) : R y i j = 0 := by
  have nn (z : Y) : 0 ≤ R z i j := (w.perColor z).residual (i, j) (i, j)
  exact (sum_eq_zero_iff_of_nonneg (fun z _ => nn z)).mp (w.total i j) y (mem_univ y)

end Matched.Promise

#print axioms Matched.Promise.residual_cross
#print axioms Matched.Promise.nonneg_potentials
#print axioms Matched.Promise.support_eq
#print axioms Matched.Promise.split_tight
#print axioms Matched.Promise.witness_of_optimal
#print axioms Matched.Promise.witness_of_price
#print axioms Matched.Promise.Witness.residual_eq_zero_of_zero_price
