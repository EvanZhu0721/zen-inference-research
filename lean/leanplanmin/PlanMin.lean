import Common
import Mathlib.Topology.Instances.Real
import Mathlib.Analysis.Convex.Extreme

/-!
# Attainment for common-marginal transport tests

All sums are over finite alphabets. The objective allows arbitrary real costs.
The feasible set and lower-bound predicate are exactly `Matched.Common` and
`Matched.Tests` from `Common`. We also select an optimal vertex and prove
uniqueness on its support, both jointly and for fixed marginals in one slice.
-/

noncomputable section
open Finset
open scoped Classical

namespace Matched

variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]

private theorem continuous_entry (y : Y) (i : I) (j : J) :
    Continuous (fun w : Y → I → J → ℝ => w y i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply y))

/-- The constraints are closed in the product topology. -/
theorem isClosed_common : IsClosed {w : Y → I → J → ℝ | Common w} := by
  simp only [Common, Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · refine isClosed_iInter fun y => isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_le continuous_const (continuous_entry y i j)
  · refine isClosed_iInter fun y => isClosed_eq ?_ continuous_const
    exact continuous_finset_sum _ fun i _ =>
      continuous_finset_sum _ fun j _ => continuous_entry y i j
  · refine isClosed_iInter fun y => isClosed_iInter fun z => isClosed_iInter fun i => ?_
    exact isClosed_eq (continuous_finset_sum _ fun j _ => continuous_entry y i j)
      (continuous_finset_sum _ fun j _ => continuous_entry z i j)
  · refine isClosed_iInter fun y => isClosed_iInter fun z => isClosed_iInter fun j => ?_
    exact isClosed_eq (continuous_finset_sum _ fun i _ => continuous_entry y i j)
      (continuous_finset_sum _ fun i _ => continuous_entry z i j)

/-- Each coordinate is bounded by the unit mass of its own plan. -/
theorem isCompact_common : IsCompact {w : Y → I → J → ℝ | Common w} := by
  refine (isCompact_Icc (a := 0) (b := 1)).of_isClosed_subset isClosed_common ?_
  intro w hw
  change Common w at hw
  refine ⟨hw.1, ?_⟩
  intro y i j
  change w y i j ≤ 1
  calc
    w y i j ≤ ∑ k, w y i k := single_le_sum (fun k _ => hw.1 y i k) (mem_univ j)
    _ ≤ ∑ r, ∑ k, w y r k :=
      single_le_sum (fun r _ => sum_nonneg fun k _ => hw.1 y r k) (mem_univ i)
    _ = 1 := hw.2.1 y

section Attainment
variable [Nonempty I] [Nonempty J]

/-- Repeating a single point mass for all answers supplies a feasible family. -/
theorem common_nonempty : {w : Y → I → J → ℝ | Common w}.Nonempty := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty I)
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  refine ⟨fun _ i j => if i = i₀ then (if j = j₀ then 1 else 0) else 0,
    ?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro _ i j
    dsimp only
    split_ifs <;> simp
  · intro _
    simp [sum_ite_irrel]

/-- The greatest test threshold is the cost of a feasible family, for every cost table. -/
theorem plan_min [Nonempty Y] (c : Y → I → J → ℝ) :
    ∃ w : Y → I → J → ℝ, Common w ∧ Tests c (∑ y, ∑ i, ∑ j, w y i j * c y i j) := by
  have h : Continuous (fun w : Y → I → J → ℝ => ∑ y, ∑ i, ∑ j, w y i j * c y i j) :=
    continuous_finset_sum _ fun y _ => continuous_finset_sum _ fun i _ =>
      continuous_finset_sum _ fun j _ => (continuous_entry y i j).mul continuous_const
  obtain ⟨w, hw, hmin⟩ := isCompact_common.exists_isMinOn common_nonempty h.continuousOn
  exact ⟨w, hw, fun _ hv => hmin hv⟩

end Attainment

/-- Each positive cell carries its answer label. Supports from different plans
are never merged, even when both address values coincide. -/
def planSupport (w : Y → I → J → ℝ) : Finset (Y × I × J) :=
  univ.filter fun p => 0 < w p.1 p.2.1 p.2.2

@[simp] theorem mem_planSupport {w : Y → I → J → ℝ} {y : Y} {i : I} {j : J} :
    (y, i, j) ∈ planSupport w ↔ 0 < w y i j := by
  simp [planSupport]

variable {w v u : Y → I → J → ℝ}

/-- Distinct families of unit-mass plans cannot be ordered coordinatewise. -/
private theorem exists_larger_entry (hw : Common w) (hv : Common v) (hne : v ≠ w) :
    ∃ y i j, w y i j < v y i j := by
  by_contra h
  have hle (y : Y) (i : I) (j : J) : v y i j ≤ w y i j :=
    le_of_not_gt fun hlt => h ⟨y, i, j, hlt⟩
  apply hne
  funext y i j
  have hr : ∑ j, v y i j = ∑ j, w y i j :=
    (sum_eq_sum_iff_of_le (fun i _ => sum_le_sum fun j _ => hle y i j)).mp
      ((hv.2.1 y).trans (hw.2.1 y).symm) i (mem_univ i)
  exact (sum_eq_sum_iff_of_le (fun j _ => hle y i j)).mp hr j (mem_univ j)

/-- Extrapolate from `v` through `w` until the first positive entry vanishes.
The step is determined by the minimum of `w / v` on the positive support of `v`. -/
theorem Common.extrapolate (hw : Common w) (hv : Common v)
    (hsub : planSupport v ⊆ planSupport w) (hne : v ≠ w) :
    ∃ u, Common u ∧ planSupport u ⊂ planSupport w ∧ w ∈ openSegment ℝ v u := by
  obtain ⟨y₀, i₀, j₀, hlt⟩ := exists_larger_entry hw hv hne
  have h₀ := (hw.1 y₀ i₀ j₀).trans_lt hlt
  let ratio (p : Y × I × J) := w p.1 p.2.1 p.2.2 / v p.1 p.2.1 p.2.2
  obtain ⟨⟨z, r, s⟩, hm, hmin⟩ := (planSupport v).exists_min_image ratio
    ⟨(y₀, i₀, j₀), mem_planSupport.mpr h₀⟩
  have hvp := mem_planSupport.mp hm
  have hwp := mem_planSupport.mp (hsub hm)
  let t := w z r s / v z r s
  have ht : 0 < t := div_pos hwp hvp
  have ht1 : t < 1 :=
    lt_of_le_of_lt (hmin (y₀, i₀, j₀) (mem_planSupport.mpr h₀)) ((div_lt_one h₀).mpr hlt)
  have hd := sub_pos.mpr ht1
  have hbound (y : Y) (i : I) (j : J) : t * v y i j ≤ w y i j := by
    rcases (hv.1 y i j).eq_or_lt with he | hp
    · rw [← he, mul_zero]
      exact hw.1 y i j
    · exact (le_div_iff hp).mp (hmin (y, i, j) (mem_planSupport.mpr hp))
  let u (y : Y) (i : I) (j : J) := (w y i j - t * v y i j) / (1 - t)
  have hu : Common u := by
    refine ⟨fun y i j => div_nonneg (sub_nonneg.mpr (hbound y i j)) hd.le, ?_, ?_, ?_⟩
    · intro y
      simp only [u, ← sum_div, sum_sub_distrib, ← mul_sum, hw.2.1, hv.2.1, mul_one,
        div_self hd.ne']
    · intro y x i
      simp only [u, ← sum_div, sum_sub_distrib, ← mul_sum]
      rw [hw.2.2.1 y x i, hv.2.2.1 y x i]
    · intro y x j
      simp only [u, ← sum_div, sum_sub_distrib, ← mul_sum]
      rw [hw.2.2.2 y x j, hv.2.2.2 y x j]
  refine ⟨u, hu, ⟨?_, ?_⟩, t, 1 - t, ht, hd, add_sub_cancel _ _, ?_⟩
  · rintro ⟨y, i, j⟩ hp
    have hpos := mem_planSupport.mp hp
    dsimp only [u] at hpos
    rw [lt_div_iff hd, zero_mul, sub_pos] at hpos
    exact mem_planSupport.mpr ((mul_nonneg ht.le (hv.1 y i j)).trans_lt hpos)
  · intro hrev
    have hp := mem_planSupport.mp (hrev (hsub hm))
    simp only [u, t, div_mul_cancel₀ _ hvp.ne', sub_self, zero_div, lt_self_iff_false] at hp
  · funext y i j
    change t * v y i j + (1 - t) * u y i j = w y i j
    dsimp only [u]
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

/-- The left endpoint of an open segment of feasible families can only use
cells already positive at the interior point. -/
private theorem support_left (hu : Common u) (h : w ∈ openSegment ℝ v u) :
    planSupport v ⊆ planSupport w := by
  obtain ⟨a, b, ha, hb, _, rfl⟩ := h
  rintro ⟨y, i, j⟩ hp
  apply mem_planSupport.mpr
  exact add_pos_of_pos_of_nonneg (mul_pos ha (mem_planSupport.mp hp))
    (mul_nonneg hb.le (hu.1 y i j))

/-- For the entire feasible set, extremality is equivalent to uniqueness under
coordinate restrictions to the point's positive support. -/
theorem common_extreme_iff (w : Y → I → J → ℝ) :
    w ∈ {x | Common x}.extremePoints ℝ ↔
      Common w ∧ ∀ v, Common v → planSupport v ⊆ planSupport w → v = w := by
  rw [mem_extremePoints]
  constructor
  · rintro ⟨hw, hex⟩
    refine ⟨hw, ?_⟩
    intro v hv hsub
    by_contra hne
    obtain ⟨u, hu, _, hseg⟩ := Common.extrapolate hw hv hsub hne
    exact hne (hex v hv u hu hseg).1
  · rintro ⟨hw, huniq⟩
    refine ⟨hw, ?_⟩
    intro v hv u hu hseg
    have hrev : w ∈ openSegment ℝ u v := by rwa [openSegment_symm]
    exact ⟨huniq v hv (support_left hu hseg), huniq u hu (support_left hv hrev)⟩

/-- If an interior point of a segment gives a test bound and the left endpoint
is feasible, the right endpoint gives a test bound too. -/
private theorem tests_endpoint {c : Y → I → J → ℝ} (hv : Common v)
    (hmin : Tests c (∑ y, ∑ i, ∑ j, w y i j * c y i j))
    (hseg : w ∈ openSegment ℝ v u) :
    Tests c (∑ y, ∑ i, ∑ j, u y i j * c y i j) := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
  let f (x : Y → I → J → ℝ) := ∑ y, ∑ i, ∑ j, x y i j * c y i j
  have hf : f w = a * f v + b * f u := by
    rw [← he]
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      sum_add_distrib, mul_sum]
  have hle : f w ≤ f v := hmin v hv
  have hu : f u ≤ f w := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [hf, mul_le_mul_of_nonneg_left hle ha.le, congrArg (· * f w) hab]
  exact fun x hx => hu.trans (hmin x hx)

/-- Inclusion minimality among optimal supports forces uniqueness among
*all* feasible families supported there. The competing `v` need not be optimal. -/
theorem Common.unique_of_minimal {c : Y → I → J → ℝ} (hw : Common w)
    (hmin : Tests c (∑ y, ∑ i, ∑ j, w y i j * c y i j))
    (hsmall : ∀ u, Common u → Tests c (∑ y, ∑ i, ∑ j, u y i j * c y i j) →
      ¬ planSupport u ⊂ planSupport w)
    (hv : Common v) (hsub : planSupport v ⊆ planSupport w) : v = w := by
  by_contra hne
  obtain ⟨u, hu, hlt, hseg⟩ := hw.extrapolate hv hsub hne
  exact hsmall u hu (tests_endpoint hv hmin hseg) hlt

section OptimalSupport
variable [Nonempty I] [Nonempty J] [Nonempty Y]

/-- Among optimal families choose one with the least number of positive triples.
Strict inclusion would decrease this natural number. -/
theorem plan_min_support (c : Y → I → J → ℝ) :
    ∃ w : Y → I → J → ℝ, Common w ∧ Tests c (∑ y, ∑ i, ∑ j, w y i j * c y i j) ∧
      ∀ v, Common v → Tests c (∑ y, ∑ i, ∑ j, v y i j * c y i j) →
        ¬ planSupport v ⊂ planSupport w := by
  let P (n : ℕ) := ∃ w : Y → I → J → ℝ, Common w ∧
    Tests c (∑ y, ∑ i, ∑ j, w y i j * c y i j) ∧ (planSupport w).card = n
  have hex : ∃ n, P n := by
    obtain ⟨w, hw, hmin⟩ := plan_min c
    exact ⟨_, w, hw, hmin, rfl⟩
  obtain ⟨w, hw, hmin, hc⟩ := Nat.find_spec hex
  refine ⟨w, hw, hmin, ?_⟩
  intro v hv hvmin hlt
  have hle : Nat.find hex ≤ (planSupport v).card :=
    Nat.find_min' hex ⟨v, hv, hvmin, rfl⟩
  rw [← hc] at hle
  exact (not_lt_of_ge hle) (card_lt_card hlt)

/-- A cost minimizer can be chosen to be the only feasible point on its support. -/
theorem plan_min_unique (c : Y → I → J → ℝ) :
    ∃ w : Y → I → J → ℝ, Common w ∧ Tests c (∑ y, ∑ i, ∑ j, w y i j * c y i j) ∧
      ∀ v, Common v → planSupport v ⊆ planSupport w → v = w := by
  obtain ⟨w, hw, hmin, hsmall⟩ := plan_min_support c
  exact ⟨w, hw, hmin, fun _ hv hsub => hw.unique_of_minimal hmin hsmall hv hsub⟩

/-- The attained optimum can be realized at a vertex of the full feasible set. -/
theorem plan_min_extreme (c : Y → I → J → ℝ) :
    ∃ w : Y → I → J → ℝ, w ∈ {x | Common x}.extremePoints ℝ ∧
      Tests c (∑ y, ∑ i, ∑ j, w y i j * c y i j) := by
  obtain ⟨w, hw, hmin, huniq⟩ := plan_min_unique c
  exact ⟨w, (common_extreme_iff w).mpr ⟨hw, huniq⟩, hmin⟩

end OptimalSupport

/-! ### Fixing the two marginals of one answer -/

/-- Replace just one plan. All row and column totals of its replacement are
specified, so its mass and consistency with every other plan follow. -/
theorem Common.replace_plan (hw : Common w) (y : Y) (q : I → J → ℝ)
    (hn : ∀ i j, 0 ≤ q i j)
    (hr : ∀ i, ∑ j, q i j = ∑ j, w y i j)
    (hc : ∀ j, ∑ i, q i j = ∑ i, w y i j) :
    ∃ v, Common v ∧ v y = q ∧ ∀ z, z ≠ y → v z = w z := by
  let v (z : Y) := if z = y then q else w z
  have h (z : Y) : (∀ i j, 0 ≤ v z i j) ∧
      (∀ i, ∑ j, v z i j = ∑ j, w y i j) ∧ (∀ j, ∑ i, v z i j = ∑ i, w y i j) := by
    by_cases hz : z = y
    · simp only [v, if_pos hz]
      exact ⟨hn, hr, hc⟩
    · simp only [v, if_neg hz]
      exact ⟨hw.1 z, hw.2.2.1 z y, hw.2.2.2 z y⟩
  refine ⟨v, ⟨fun z => (h z).1, ?_, ?_, ?_⟩, if_pos rfl, fun _ hz => if_neg hz⟩
  · intro z
    simp_rw [(h z).2.1]
    exact hw.2.1 y
  · exact fun z x i => ((h z).2.1 i).trans ((h x).2.1 i).symm
  · exact fun z x j => ((h z).2.2 j).trans ((h x).2.2 j).symm

/-- Each summand of the joint minimum attains its own transport minimum for
the marginals of the selected family. -/
theorem Common.min_slice {c : Y → I → J → ℝ} (hw : Common w)
    (hmin : Tests c (∑ y, ∑ i, ∑ j, w y i j * c y i j))
    (y : Y) (q : I → J → ℝ) (hn : ∀ i j, 0 ≤ q i j)
    (hr : ∀ i, ∑ j, q i j = ∑ j, w y i j)
    (hc : ∀ j, ∑ i, q i j = ∑ i, w y i j) :
    (∑ i, ∑ j, w y i j * c y i j) ≤ ∑ i, ∑ j, q i j * c y i j := by
  obtain ⟨v, hv, hy, hrest⟩ := hw.replace_plan y q hn hr hc
  rw [← hy]
  apply le_of_not_gt
  intro hlt
  apply (not_lt_of_ge (hmin v hv))
  refine sum_lt_sum ?_ ⟨y, mem_univ y, hlt⟩
  intro z _
  by_cases hz : z = y
  · exact hz.symm ▸ hlt.le
  · rw [hrest z hz]

/-- A vertex plan for one answer is uniquely determined by its row sums,
column sums and allowed positive cells, with all other answers held fixed. -/
theorem unique_slice_of_extreme (hex : w ∈ {x | Common x}.extremePoints ℝ)
    (y : Y) (q : I → J → ℝ) (hn : ∀ i j, 0 ≤ q i j)
    (hr : ∀ i, ∑ j, q i j = ∑ j, w y i j)
    (hc : ∀ j, ∑ i, q i j = ∑ i, w y i j)
    (hs : ∀ i j, 0 < q i j → 0 < w y i j) : q = w y := by
  obtain ⟨hw, huniq⟩ := (common_extreme_iff w).mp hex
  obtain ⟨v, hv, hy, hrest⟩ := hw.replace_plan y q hn hr hc
  have hsub : planSupport v ⊆ planSupport w := by
    rintro ⟨z, i, j⟩ hp
    rw [mem_planSupport] at hp ⊢
    by_cases hz : z = y
    · subst z
      rw [hy] at hp
      exact hs i j hp
    · rwa [hrest z hz] at hp
  rw [← hy, huniq v hv hsub]

/-! ### A boundary case for the uniqueness statement -/

/-- With one answer and constant unit costs, two distinct optimizers can even
have the same full support. Hence uniqueness cannot hold for every optimizer. -/
theorem optima_can_share_support :
    let c : Unit → Bool → Unit → ℝ := fun _ _ _ => 1
    ∃ w v : Unit → Bool → Unit → ℝ, Common w ∧ Common v ∧
      Tests c (∑ y, ∑ i, ∑ j, w y i j * c y i j) ∧
      Tests c (∑ y, ∑ i, ∑ j, v y i j * c y i j) ∧
      planSupport v = planSupport w ∧ v ≠ w := by
  intro c
  let w : Unit → Bool → Unit → ℝ := fun _ _ _ => 1 / 2
  let v : Unit → Bool → Unit → ℝ := fun _ i _ => if i then 1 / 4 else 3 / 4
  have hw : Common w := by
    refine ⟨?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · intros
      norm_num [w]
    · intro _
      norm_num [w, Fintype.sum_bool]
  have hv : Common v := by
    refine ⟨?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · intro _ i _
      cases i <;> norm_num [v]
    · intro _
      norm_num [v, Fintype.sum_bool]
  have optimal (x : Unit → Bool → Unit → ℝ) (hx : Common x) :
      Tests c (∑ y, ∑ i, ∑ j, x y i j * c y i j) := by
    intro z hz
    simp only [c, mul_one, hx.2.1, hz.2.1, le_refl]
  refine ⟨w, v, hw, hv, optimal w hw, optimal v hv, ?_, ?_⟩
  · ext ⟨y, i, j⟩
    cases i <;> norm_num [mem_planSupport, v, w]
  · intro he
    have h := congrArg (fun x : Unit → Bool → Unit → ℝ => x () true ()) he
    norm_num [w, v] at h

#check @plan_min
#print axioms isClosed_common
#print axioms isCompact_common
#print axioms common_nonempty
#print axioms plan_min
#print axioms mem_planSupport
#print axioms Common.extrapolate
#print axioms common_extreme_iff
#print axioms Common.unique_of_minimal
#print axioms plan_min_support
#print axioms plan_min_unique
#print axioms plan_min_extreme
#print axioms Common.replace_plan
#print axioms Common.min_slice
#print axioms unique_slice_of_extreme
#print axioms optima_can_share_support

end Matched
end
