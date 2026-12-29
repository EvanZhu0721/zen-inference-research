import Bridge

/-!
# Preferred suffixes in Chapter 3, equation (13)

Reveal a weighted ordering of the leaves one leaf at a time. The first
leaf of each cell determines its preferred descendant. A single ordering
works for all cells, including cells on different paths.

The distribution is constructed before any input, record, or prefix is
maximized over. Only the final deterministic choice uses the objective.
-/

open Finset

namespace Switch.Global.SuffixChoice

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Complete a consistent choice. Cells inside s retain their conditional
shares in expectation. Each other cell keeps its chosen leaf. -/
theorem complete (B : Base Y) (s : Finset Y) (d : Choice Y) (hd : Consistent s d) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (D : Ω → Choice Y),
      (∀ ω, 0 < p ω) ∧ (∑ ω, p ω) = 1 ∧ (∀ ω, Consistent ∅ (D ω)) ∧
      ∀ (C : Finset Y) (y : Y), y ∈ C →
        partialShare B s d C y = ∑ ω, p ω * atom (D ω C) y := by
  induction s using Finset.strongInductionOn generalizing d with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | hs
    · subst s
      refine ⟨Unit, inferInstance, fun _ => 1, fun _ => d, fun _ => one_pos,
        by simp, fun _ => hd, ?_⟩
      intro C y hy
      have hc : ¬ C ⊆ ∅ := fun he => not_mem_empty y (he hy)
      simp [partialShare, hc]
    · -- A sample is the next leaf and a completion for the remaining leaves.
      choose Ω inst p D hp htotal hD hmean using fun x : s =>
        ih _ (erase_ssubset x.property) _ (promote_ok hd x.val)
      letI : ∀ x, Fintype (Ω x) := inst
      refine ⟨Sigma Ω, inferInstance, fun v => share B s v.1.val * p v.1 v.2,
        fun v => D v.1 v.2, ?_, ?_, fun v => hD v.1 v.2, ?_⟩
      · intro v
        exact mul_pos (div_pos (B.pos _) (mass_pos B hs)) (hp v.1 v.2)
      · rw [← univ_sigma_univ, sum_sigma, ← draw_total B hs, ← sum_coe_sort s]
        refine sum_congr rfl fun x _ => ?_
        change (∑ v : Ω x, share B s x.val * p x v) = share B s x.val
        rw [← mul_sum, htotal, mul_one]
      · intro C y hy
        rw [promote_mix B hs d C y hy, ← sum_coe_sort, ← univ_sigma_univ, sum_sigma]
        refine sum_congr rfl fun x _ => ?_
        rw [hmean x C y hy, mul_sum]
        exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- One probability law on valid start vectors gives the required marginal
for every leaf and depth simultaneously. It depends only on B and T. -/
theorem suffix_mixture (B : Base Y) (T : Tree Y) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (a : Ω → Y → ℕ),
      (∀ ω, 0 < p ω) ∧ (∑ ω, p ω) = 1 ∧ (∀ ω, Valid T (a ω)) ∧
      ∀ y j, share B (T.cell y (j+1)) y = ∑ ω, p ω * picked (a ω) y j := by
  obtain ⟨y₀, _, _⟩ := exists_ne_zero_of_sum_ne_zero (B.total.trans_ne one_ne_zero)
  obtain ⟨Ω, inst, p, D, hp, htotal, hD, hmean⟩ :=
    complete B univ (fun _ => y₀) (fun C h => False.elim (h (subset_univ C)))
  choose a ha hit using fun ω => choice_start (hD ω) T
  refine ⟨Ω, inst, p, a, hp, htotal, ha, ?_⟩
  intro y j
  simpa only [partialShare, if_pos (subset_univ _), picked, hit, atom] using
    hmean (T.cell y (j+1)) y (T.own y _)

variable {I : Type} (r : Residual I Y)

/-- At index T.n y the cell is the singleton leaf. The common scaling
of its mass and the mass of the earlier cell cancels. -/
theorem shareFactor_eq_ratio (T : Tree Y) (y : Y) (j : ℕ) :
    shareFactor r T y j = R r T y (T.n y) / R r T y j := by
  unfold shareFactor share R
  rw [T.leaf, mul_div_mul_left _ _ (sub_pos.mpr r.small).ne']
  simp [mass]

open scoped Classical in
/-- The ratio in (13) is the probability of following preferred edges
for the whole suffix. All these events live on the same sample space. -/
theorem routing_marginals (T : Tree Y) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (F : Ω → Routing T),
      (∀ ω, 0 < p ω) ∧ (∑ ω, p ω) = 1 ∧
      ∀ y j, R r T y (T.n y) / R r T y j =
        ∑ ω, if Follows (F ω) y j then p ω else 0 := by
  obtain ⟨Ω, inst, p, a, hp, htotal, ha, hmean⟩ := suffix_mixture r.B T
  choose F hit using fun ω => start_routing (ha ω)
  refine ⟨Ω, inst, p, F, hp, htotal, ?_⟩
  intro y j
  rw [← shareFactor_eq_ratio, shareFactor, hmean]
  simp only [picked, hit, mul_ite, mul_one, mul_zero]

variable {T : Tree Y}

/-- A pointwise comparison of coefficients would fail on any cell with
two distinct leaves. Validity allows only one preferred descendant. -/
theorem no_pointwise_bound {a : Y → ℕ} (ha : Valid T a) {x y : Y} {j : ℕ}
    (hx : x ∈ T.cell y (j+1)) (hne : x ≠ y) :
    ¬ ∀ v ∈ T.cell y (j+1), shareFactor r T v j ≤ picked a v j := by
  intro h
  have selected (v : Y) (hv : v ∈ T.cell y (j+1)) : a v ≤ j := by
    have hp : 0 < shareFactor r T v j :=
      div_pos (r.B.pos v) (mass_pos r.B ⟨v, T.own v _⟩)
    by_contra hn
    have hpos := hp.trans_le (h v hv)
    rw [picked, if_neg hn] at hpos
    exact lt_irrefl _ hpos
  exact hne ((ha.2 y j).unique ⟨hx, selected x hx⟩ ⟨T.own y _, selected y (T.own y _)⟩)

variable {Z : Type} [Fintype I] [Nonempty I] [Fintype Z]
variable (W : Laws T Z) (θ : Y → Z → ℕ → ℝ)

/-- Move the average outside both maxima. The same input i applies to
the entire prefix of length k, even for signed summands. -/
theorem charged_le_mean {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (d : Y → ℕ → ℝ) (D : Ω → Y → ℕ → ℝ)
    (hm : ∀ y j, d y j = ∑ ω, p ω * D ω y j) :
    charged r W θ d ≤ ∑ ω, p ω * charged r W θ (D ω) := by
  unfold charged
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset Ω))]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm (s := (univ : Finset Ω))]
  refine sum_le_sum fun z _ => peak_le fun i => sup'_le _ _ fun k hk => ?_
  calc
    _ = ∑ ω, p ω * (∑ j ∈ range k, D ω y j * term r W θ y z i j) := by
      simp only [hm, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    _ ≤ _ := by
      refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
      unfold chargeAt
      refine le_trans ?_ (below _ i)
      exact le_sup' (fun n => ∑ j ∈ range n, D ω y j * term r W θ y z i j) hk

/-- One valid set of preferred edges suffices for the whole charge in
(13), with no monotonicity or sign restriction on θ. -/
theorem charged_pick :
    ∃ a : Y → ℕ, Valid T a ∧
      charged r W θ (shareFactor r T) ≤ charged r W θ (picked a) := by
  obtain ⟨Ω, inst, p, a, hp, htotal, ha, hmean⟩ := suffix_mixture r.B T
  obtain ⟨ω₀, _, _⟩ := exists_ne_zero_of_sum_ne_zero (htotal.trans_ne one_ne_zero)
  let f := fun ω => charged r W θ (picked (a ω))
  obtain ⟨ω, _, hω⟩ := exists_max_image univ f ⟨ω₀, mem_univ _⟩
  refine ⟨a ω, ha ω, ?_⟩
  calc
    _ ≤ ∑ v, p v * f v :=
      charged_le_mean r W θ p (fun v => (hp v).le) _ (fun v => picked (a v)) hmean
    _ ≤ ∑ v, p v * f ω :=
      sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hω v hv) (hp v).le
    _ = _ := by rw [← sum_mul, htotal, one_mul]

#print axioms complete
#print axioms suffix_mixture
#print axioms shareFactor_eq_ratio
#print axioms routing_marginals
#print axioms no_pointwise_bound
#print axioms charged_le_mean
#print axioms charged_pick

end Switch.Global.SuffixChoice
