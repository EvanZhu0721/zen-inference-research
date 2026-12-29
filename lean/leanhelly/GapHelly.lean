import Mathlib.Analysis.Convex.Radon
import Mathlib.Data.Real.Basic

/-!
# Finite gap obstructions in the affine hull

Geometric step of Proposition 3 in §5 of `report-bundling.md`.
A member of the family is the full feasible set for one gap, even if that
gap imposes many inequalities. The family under test is a finite selection.
-/

open Set FiniteDimensional

namespace Zen.GapHelly

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]
variable {K : Set E} {C : ι → Set E} {s : Finset ι}

/-- The direction space removes the offset of the affine hull. -/
noncomputable def affDim (K : Set E) : ℕ :=
  finrank ℝ (affineSpan ℝ K).direction

/-- The same point must witness all selected constraints, and must belong
to the domain even if the selection is empty. -/
def Feasible (K : Set E) (C : ι → Set E) (s : Finset ι) : Prop :=
  ∃ x ∈ K, ∀ i ∈ s, x ∈ C i

theorem Feasible.restrict {t : Finset ι} (h : Feasible K C s) (ht : t ⊆ s) :
    Feasible K C t := by
  obtain ⟨x, hx, hC⟩ := h
  exact ⟨x, hx, fun i hi => hC i (ht hi)⟩

variable [FiniteDimensional ℝ E]

/-- Only convexity of the constrained sets inside the domain is needed.
The ambient dimension and the number of inequalities play no role. -/
theorem small_conflict (hK : K.Nonempty) (hc : ∀ i ∈ s, Convex ℝ (K ∩ C i))
    (h : ¬ Feasible K C s) :
    ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ 1 + affDim K ∧ ¬ Feasible K C t := by
  obtain ⟨p, hp⟩ := hK
  have nonempty {t : Finset ι} (bad : ¬ Feasible K C t) : t.Nonempty := by
    by_contra he
    exact bad ⟨p, hp, fun i hi => (he ⟨i, hi⟩).elim⟩
  -- Use coordinates relative to p. Every x in K is represented by x - p.
  let V := (affineSpan ℝ K).direction
  let F : ι → Set V := fun i => {v | (v : E) + p ∈ K ∩ C i}
  have hF : ∀ i ∈ s, Convex ℝ (F i) := fun i hi =>
    ((hc i hi).translate_preimage_left p).linear_preimage V.subtype
  by_contra noConflict
  apply h
  have hall : (⋂ i ∈ s, F i).Nonempty := by
    apply Convex.helly_theorem' hF
    intro t hts hcard
    have ht : Feasible K C t := by
      by_contra bad
      exact noConflict ⟨t, hts, nonempty bad, by rw [add_comm]; exact hcard, bad⟩
    obtain ⟨x, hx, hxt⟩ := ht
    have hv : x - p ∈ V :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hx) (subset_affineSpan ℝ K hp)
    refine ⟨⟨x - p, hv⟩, mem_iInter₂.mpr fun i hi => ?_⟩
    change x - p + p ∈ K ∩ C i
    rw [sub_add_cancel]
    exact ⟨hx, hxt i hi⟩
  obtain ⟨v, hv⟩ := hall
  obtain ⟨j, hj⟩ := nonempty h
  have hv' := mem_iInter₂.mp hv
  exact ⟨(v : E) + p, (hv' j hj).1, fun i hi => (hv' i hi).2⟩

/-- Each gap i activates a block indexed by H i. The blocks may have
different sizes, and an empty block imposes no restriction. -/
theorem small_linear_conflict {H : ι → Type*} (L : ∀ i, H i → E →ₗ[ℝ] ℝ)
    (b : ∀ i, H i → ℝ) (hK : K.Nonempty) (hc : Convex ℝ K)
    (h : ¬ ∃ x ∈ K, ∀ i ∈ s, ∀ a : H i, L i a x ≤ b i a) :
    ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ 1 + affDim K ∧
      ¬ ∃ x ∈ K, ∀ i ∈ t, ∀ a : H i, L i a x ≤ b i a := by
  let C : ι → Set E := fun i => ⋂ a : H i, L i a ⁻¹' Iic (b i a)
  have hC : ∀ i ∈ s, Convex ℝ (K ∩ C i) := fun i _ =>
    hc.inter (convex_iInter fun a => (convex_Iic _).linear_preimage (L i a))
  have hs : ¬ Feasible K C s := by
    simpa only [Feasible, C, mem_iInter, mem_preimage, mem_Iic] using h
  simpa only [Feasible, C, mem_iInter, mem_preimage, mem_Iic] using small_conflict hK hC hs

/-- Proposition 3 after the gradient criterion. Each allowed prefix has
a linear functional on gradients, tested against zero. -/
theorem small_gap_conflict {H : ι → Type*} (L : ∀ i, H i → E →ₗ[ℝ] ℝ)
    (hK : K.Nonempty) (hc : Convex ℝ K)
    (h : ¬ ∃ g ∈ K, ∀ i ∈ s, ∀ a : H i, L i a g ≤ 0) :
    ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ 1 + affDim K ∧
      ¬ ∃ g ∈ K, ∀ i ∈ t, ∀ a : H i, L i a g ≤ 0 :=
  small_linear_conflict L (fun _ _ => 0) hK hc h

/-! ## Zero and one affine dimension -/

/-- Nonemptiness is essential for this characterization. -/
theorem affDim_zero_iff (hK : K.Nonempty) :
    affDim K = 0 ↔ ∃ p, K = {p} := by
  rw [affDim, direction_affineSpan, Submodule.finrank_eq_zero]
  constructor
  · intro hz
    obtain ⟨p, hp⟩ := hK
    refine ⟨p, Set.Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.mpr hp)⟩
    have hx' : x - p ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hx hp
    rw [hz, Submodule.mem_bot] at hx'
    exact sub_eq_zero.mp hx'
  · rintro ⟨p, rfl⟩
    exact vectorSpan_singleton ℝ p

/-- With a unique possible witness, single-gap tests are complete
even for nonconvex constraints. -/
theorem zero_conflict_iff (hK : K.Nonempty) (hd : affDim K = 0) :
    ¬ Feasible K C s ↔ ∃ i ∈ s, ¬ Feasible K C {i} := by
  obtain ⟨p, rfl⟩ := (affDim_zero_iff hK).mp hd
  simp [Feasible]

/-- On a line, once every single gap passes, any failure requires
and is witnessed by a pair of distinct selected gaps. -/
theorem one_conflict_iff [DecidableEq ι] (hK : K.Nonempty) (hd : affDim K = 1)
    (hc : ∀ i ∈ s, Convex ℝ (K ∩ C i)) (solo : ∀ i ∈ s, Feasible K C {i}) :
    ¬ Feasible K C s ↔ ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ¬ Feasible K C {i, j} := by
  constructor
  · intro bad
    obtain ⟨t, ht, hne, hcard, hbad⟩ := small_conflict hK hc bad
    have hpos := Finset.card_pos.mpr hne
    have hcases : t.card = 1 ∨ t.card = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      exact (hbad (solo i (ht (by simp)))).elim
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
      exact ⟨i, ht (by simp), j, ht (by simp), hij, hbad⟩
  · rintro ⟨i, hi, j, hj, _, bad⟩ hall
    exact bad (hall.restrict (by simp [Finset.insert_subset_iff, hi, hj]))

/-! ## Sharpness for homogeneous coordinate constraints -/

/-- The probability simplex on d+1 coordinates has affine dimension d. -/
theorem simplex_affDim (d : ℕ) :
    affDim (stdSimplex ℝ (Fin (d + 1))) = d := by
  rw [affDim, ← convexHull_basis_eq_stdSimplex, affineSpan_convexHull,
    direction_affineSpan]
  refine AffineIndependent.finrank_vectorSpan ?_ (Fintype.card_fin _)
  rw [affineIndependent_iff]
  intro t w _ hw i hi
  -- The i-th coordinate of the zero combination is w i.
  have hcoord := congrFun hw i
  simpa [Finset.sum_apply, hi] using hcoord

/-- Each gap i imposes just the linear coordinate inequality g i ≤ 0.
Precisely the full selection has no witness, in every dimension d. -/
theorem simplex_conflict_iff (d : ℕ) (s : Finset (Fin (d + 1))) :
    (¬ ∃ g ∈ stdSimplex ℝ (Fin (d + 1)), ∀ i ∈ s, g i ≤ 0) ↔
      s = Finset.univ := by
  constructor
  · intro bad
    apply Finset.eq_univ_of_forall
    intro j
    by_contra hj
    refine bad ⟨_, ite_eq_mem_stdSimplex ℝ j, fun i hi => ?_⟩
    have hji : j ≠ i := by rintro rfl; exact hj hi
    simp [hji]
  · rintro rfl ⟨g, hg, hall⟩
    have hsum : ∑ i, g i ≤ 0 := Finset.sum_nonpos hall
    rw [hg.2] at hsum
    exact not_le_of_gt zero_lt_one hsum

/-- The geometric bound cannot decrease even with one homogeneous
linear inequality per gap and a simplex as the domain. -/
theorem sharp_gap_bound (d : ℕ) :
    ∃ (K : Set (Fin (d + 1) → ℝ)) (L : Fin (d + 1) → (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ),
      K.Nonempty ∧ Convex ℝ K ∧ affDim K = d ∧
      ∀ s : Finset (Fin (d + 1)), (¬ ∃ g ∈ K, ∀ i ∈ s, L i g ≤ 0) ↔
        s.card = 1 + affDim K := by
  refine ⟨stdSimplex ℝ _, fun i => LinearMap.proj i,
    ⟨_, single_mem_stdSimplex ℝ 0⟩, convex_stdSimplex ℝ _, simplex_affDim d, ?_⟩
  intro s
  rw [simplex_affDim, add_comm 1 d]
  exact (simplex_conflict_iff d s).trans (by
    rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin])

/-! ## Why the selection is finite -/

/-- Closed constraints on a compact domain give the same finite bound
for an arbitrary index type. Index by the chosen gaps. -/
theorem compact_conflict [TopologicalSpace E] (hK : K.Nonempty) (hk : IsCompact K)
    (hc : ∀ i, Convex ℝ (K ∩ C i)) (hclosed : ∀ i, IsClosed (C i))
    (bad : ¬ ∃ x ∈ K, ∀ i, x ∈ C i) :
    ∃ t : Finset ι, t.Nonempty ∧ t.card ≤ 1 + affDim K ∧ ¬ Feasible K C t := by
  have he : (K ∩ ⋂ i, C i) = ∅ :=
    Set.eq_empty_of_forall_not_mem fun x hx => bad ⟨x, hx.1, mem_iInter.mp hx.2⟩
  obtain ⟨s, hs⟩ := hk.elim_finite_subfamily_closed C hclosed he
  have h : ¬ Feasible K C s := by
    rintro ⟨x, hx, hall⟩
    have hx' : x ∈ K ∩ ⋂ i ∈ s, C i := ⟨hx, mem_iInter₂.mpr hall⟩
    rw [hs] at hx'
    exact hx'
  obtain ⟨t, _, ht⟩ := small_conflict hK (fun i _ => hc i) h
  exact ⟨t, ht⟩

/-- On the affine line y = 1, the signs r y - x ≤ 0 for r ∈ ℝ have
no joint witness, but every finite selection does. -/
theorem infinite_counterexample :
    ∃ (K : Set (ℝ × ℝ)) (L : ℝ → (ℝ × ℝ) →ₗ[ℝ] ℝ),
      K.Nonempty ∧ Convex ℝ K ∧ affDim K = 1 ∧
      (¬ ∃ g ∈ K, ∀ r, L r g ≤ 0) ∧
      ∀ s : Finset ℝ, ∃ g ∈ K, ∀ r ∈ s, L r g ≤ 0 := by
  let A := affineSpan ℝ ({(1, 1), (0, 1)} : Set (ℝ × ℝ))
  have hp : ((0, 1) : ℝ × ℝ) ∈ A := right_mem_affineSpan_pair ℝ _ _
  have line_eq (g : ℝ × ℝ) : g ∈ A ↔ g.2 = 1 := by
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp]
    dsimp only [A]
    rw [direction_affineSpan, mem_vectorSpan_pair]
    simp [vsub_eq_sub, Prod.ext_iff]
    rw [eq_comm, sub_eq_zero]
  let L := fun r : ℝ => r • LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ
  have test (g : ℝ × ℝ) (hg : g ∈ A) (r : ℝ) : L r g ≤ 0 ↔ r ≤ g.1 := by
    change r * g.2 - g.1 ≤ 0 ↔ _
    rw [(line_eq g).mp hg, mul_one, sub_nonpos]
  refine ⟨A, L, ⟨_, hp⟩, A.convex, ?_, ?_, ?_⟩
  · rw [affDim, AffineSubspace.affineSpan_coe]
    dsimp only [A]
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (by simp [vsub_eq_sub, Prod.ext_iff])
  · rintro ⟨g, hg, hall⟩
    exact (lt_add_one g.1).not_le ((test g hg _).mp (hall (g.1 + 1)))
  · intro s
    obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ r ∈ s, r ≤ m := by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨0, by simp⟩
      obtain ⟨m, _, hmax⟩ := s.exists_max_image id hs
      exact ⟨m, hmax⟩
    have hmA : (m, (1 : ℝ)) ∈ A := (line_eq _).mpr rfl
    exact ⟨_, hmA, fun r hr => (test _ hmA r).mpr (hm r hr)⟩

/-! ## Kernel dependency checks -/

#print axioms Feasible.restrict
#print axioms small_conflict
#print axioms small_linear_conflict
#print axioms small_gap_conflict
#print axioms affDim_zero_iff
#print axioms zero_conflict_iff
#print axioms one_conflict_iff
#print axioms simplex_affDim
#print axioms simplex_conflict_iff
#print axioms sharp_gap_bound
#print axioms compact_conflict
#print axioms infinite_counterexample

end Zen.GapHelly
