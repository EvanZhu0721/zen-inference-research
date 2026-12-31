import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.Lattice

/-!
# Common mass, a tied column, and simulation of an observation

Chapters 5 (6a)–(7b) and 15, Theorem 1. A joint table has type
`I → Y × T → ℝ`, so the output of a simulator really is a pair.
The simulator in `Simulates` may replace the answer. The one in
`Factors` uses the original answer. No normalization of the input
table is needed for the equivalence.
-/

open Finset
noncomputable section
namespace TieTime

variable {I X Z Y T : Type*}

/-- A Markov kernel, with one probability row for each input message. -/
def Stochastic [Fintype Z] (K : X → Z → ℝ) : Prop :=
  (∀ x z, 0 ≤ K x z) ∧ ∀ x, ∑ z, K x z = 1

/-- Postprocess one experiment by a single kernel, independent of the state. -/
def push [Fintype X] (W : I → X → ℝ) (K : X → Z → ℝ) (i : I) (z : Z) : ℝ :=
  ∑ x, W i x * K x z

def Simulates [Fintype X] [Fintype Z] (W : I → X → ℝ) (V : I → Z → ℝ) : Prop :=
  ∃ K : X → Z → ℝ, Stochastic K ∧ push W K = V

def marginal [Fintype T] (J : I → Y × T → ℝ) (i : I) (y : Y) : ℝ :=
  ∑ t, J i (y, t)

def Factors [Fintype T] (J : I → Y × T → ℝ) : Prop :=
  ∃ k : Y → T → ℝ, Stochastic k ∧ ∀ i y t, J i (y, t) = marginal J i y * k y t

section Kernels

variable [Fintype Y] [Fintype T] (J : I → Y × T → ℝ)

/-- The answer table is a probability experiment whenever the joint table is. -/
theorem marginal_stochastic (h : Stochastic J) : Stochastic (marginal J) := by
  refine ⟨fun i y => sum_nonneg fun t _ => h.1 i (y, t), ?_⟩
  intro i
  exact Fintype.sum_prod_type.symm.trans (h.2 i)

/-- Deterministically forget the observation. -/
theorem drop_time : Simulates J (marginal J) := by
  classical
  refine ⟨fun p y => if p.1 = y then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro p y
    dsimp only
    split
    · exact zero_le_one
    · exact le_rfl
  · intro p
    exact Fintype.sum_ite_eq p.1 (fun _ => (1 : ℝ))
  · funext i y
    unfold push marginal
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']

/-- Embed a conditional rule into the full class of kernels. Only the
diagonal blocks (input answer = output answer) can be nonzero. -/
theorem simulate_of_factors (h : Factors J) : Simulates (marginal J) J := by
  classical
  obtain ⟨k, hk, hJ⟩ := h
  refine ⟨fun y p => if y = p.1 then k y p.2 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro y p
    dsimp only
    split
    · exact hk.1 y p.2
    · exact le_rfl
  · intro y
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [Fintype.sum_ite_eq, hk.2]
  · funext i p
    rcases p with ⟨y, t⟩
    unfold push
    simp only [mul_ite, mul_zero, Fintype.sum_ite_eq', hJ i y t]

end Kernels

variable [Fintype I] [Nonempty I]

/-- The smallest weighted entry of a column, over *all* states. -/
def column (u : I → ℝ) (W : I → X → ℝ) (x : X) : ℝ :=
  univ.inf' univ_nonempty (fun i => u i * W i x)

def common [Fintype X] (u : I → ℝ) (W : I → X → ℝ) : ℝ :=
  ∑ x, column u W x

theorem column_le (u : I → ℝ) (W : I → X → ℝ) (x : X) (i : I) :
    column u W x ≤ u i * W i x :=
  inf'_le _ (mem_univ i)

/-- Data processing for (6a). Only the kernel must be stochastic.
The inequality even holds for arbitrary real entries and weights. -/
theorem common_mono [Fintype X] [Fintype Z] {W : I → X → ℝ} {V : I → Z → ℝ}
    (h : Simulates W V) (u : I → ℝ) : common u W ≤ common u V := by
  obtain ⟨K, hK, rfl⟩ := h
  calc
    common u W = ∑ x, ∑ z, column u W x * K x z := by
      apply sum_congr rfl
      intro x _
      rw [← mul_sum, hK.2, mul_one]
    _ = ∑ z, ∑ x, column u W x * K x z := sum_comm
    _ ≤ common u (push W K) := by
      apply sum_le_sum
      intro z _
      apply le_inf'
      intro i _
      rw [push, mul_sum]
      apply sum_le_sum
      intro x _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (column_le u W x i) (hK.1 x z)

section Split

variable [Fintype Y] [Fintype T] (J : I → Y × T → ℝ) (u : I → ℝ)

/-- Splitting cannot increase any answer's contribution separately. -/
theorem split_le (y : Y) :
    ∑ t, column u J (y, t) ≤ column u (marginal J) y := by
  apply le_inf'
  intro i _
  rw [marginal, mul_sum]
  exact sum_le_sum fun t _ => column_le u J (y, t) i

/-- No cancellation of losses between different answers. -/
theorem common_eq_iff_columns :
    common u J = common u (marginal J) ↔
      ∀ y, ∑ t, column u J (y, t) = column u (marginal J) y := by
  unfold common
  rw [Fintype.sum_prod_type, sum_eq_sum_iff_of_le (fun y _ => split_le J u y)]
  simp only [mem_univ, forall_true_left]

theorem common_eq_of_simulate (h : Simulates (marginal J) J) :
    common u J = common u (marginal J) :=
  le_antisymm (common_mono (drop_time J) u) (common_mono h u)

end Split

section Ties

variable [Fintype T] (J : I → Y × T → ℝ)

/-- Only use these weights where the corresponding marginal is positive. -/
def tie (y : Y) (i : I) : ℝ := (marginal J i y)⁻¹

def conditional (y : Y) (i : I) (t : T) : ℝ := tie J y i * J i (y, t)

theorem conditional_sum (y : Y) (i : I) (hp : 0 < marginal J i y) :
    ∑ t, conditional J y i t = 1 := by
  unfold conditional
  rw [← mul_sum]
  exact inv_mul_cancel hp.ne'

/-- A single probability row works for this answer in every state. -/
def CompatibleAt (y : Y) : Prop :=
  ∃ q : T → ℝ, (∀ t, 0 ≤ q t) ∧ (∑ t, q t) = 1 ∧
    ∀ i t, J i (y, t) = marginal J i y * q t

theorem factors_of_compatible (h : ∀ y, CompatibleAt J y) : Factors J := by
  choose k hk using h
  exact ⟨k, ⟨fun y => (hk y).1, fun y => (hk y).2.1⟩, fun i y => (hk y).2.2 i⟩

theorem tied_column (y : Y) (hp : ∀ i, 0 < marginal J i y) :
    column (tie J y) (marginal J) y = 1 := by
  have he (i : I) : tie J y i * marginal J i y = 1 := inv_mul_cancel (hp i).ne'
  obtain ⟨i⟩ := ‹Nonempty I›
  exact le_antisymm ((column_le _ _ _ i).trans_eq (he i))
    (le_inf' _ _ fun j _ => (he j).ge)

/-- Local exhaustion. At a tied column, each normalized row dominates
the minima and has the same sum as they do. Hence every entry is tight. -/
theorem compatible_of_unit (hn : ∀ i p, 0 ≤ J i p) (y : Y)
    (hp : ∀ i, 0 < marginal J i y)
    (hu : ∑ t, column (tie J y) J (y, t) = 1) : CompatibleAt J y := by
  let q := fun t => column (tie J y) J (y, t)
  refine ⟨q, ?_, hu, ?_⟩
  · intro t
    apply le_inf'
    intro i _
    exact mul_nonneg (inv_pos.mpr (hp i)).le (hn i (y, t))
  · intro i t
    have hrow := conditional_sum J y i (hp i)
    have he : q t = tie J y i * J i (y, t) :=
      (sum_eq_sum_iff_of_le (fun s _ => column_le (tie J y) J (y, s) i)).mp
        (hu.trans hrow.symm) t (mem_univ t)
    rw [he]
    exact (mul_inv_cancel_left₀ (hp i).ne' _).symm

variable [Fintype Y]

/-- Equality for every strictly positive weight vector. -/
def AllPositive : Prop :=
  ∀ u : I → ℝ, (∀ i, 0 < u i) → common u J = common u (marginal J)

/-- One global equality per answer. The weights tie the chosen column
and may happen to tie other columns as well. -/
def TieTests : Prop :=
  ∀ y, common (tie J y) J = common (tie J y) (marginal J)

theorem unit_of_tie_test (y : Y) (hp : ∀ i, 0 < marginal J i y)
    (h : common (tie J y) J = common (tie J y) (marginal J)) :
    ∑ t, column (tie J y) J (y, t) = 1 :=
  ((common_eq_iff_columns J _).mp h y).trans (tied_column J y hp)

/-- It even suffices to inspect the selected column alone under each tie. -/
theorem local_ties_iff_factors (hn : ∀ i p, 0 ≤ J i p) (hp : ∀ i y, 0 < marginal J i y) :
    (∀ y, ∑ t, column (tie J y) J (y, t) = 1) ↔ Factors J := by
  constructor
  · exact fun h => factors_of_compatible J fun y =>
      compatible_of_unit J hn y (fun i => hp i y) (h y)
  · intro h y
    exact unit_of_tie_test J y (fun i => hp i y)
      (common_eq_of_simulate J _ (simulate_of_factors J h))

theorem factors_of_tie_tests (hn : ∀ i p, 0 ≤ J i p) (hp : ∀ i y, 0 < marginal J i y)
    (h : TieTests J) : Factors J :=
  (local_ties_iff_factors J hn hp).mp fun y =>
    unit_of_tie_test J y (fun i => hp i y) (h y)

/-- The complete chain. In particular unrestricted simulation implies a
rule conditional on the unchanged answer, even when the simulator given
as input to the proof changes answers. -/
theorem tie_time (hn : ∀ i p, 0 ≤ J i p) (hp : ∀ i y, 0 < marginal J i y) :
    (Simulates (marginal J) J ↔ AllPositive J) ∧
    (AllPositive J ↔ TieTests J) ∧
    (TieTests J ↔ Factors J) := by
  have a : Simulates (marginal J) J → AllPositive J :=
    fun h u _ => common_eq_of_simulate J u h
  have b : AllPositive J → TieTests J :=
    fun h y => h (tie J y) fun i => inv_pos.mpr (hp i y)
  have c := factors_of_tie_tests J hn hp
  have d := simulate_of_factors J
  exact ⟨⟨a, d ∘ c ∘ b⟩, ⟨b, a ∘ d ∘ c⟩, ⟨c, b ∘ a ∘ d⟩⟩

end Ties

section Deficiency

/-! The minimum in (7a) is attained. In particular, using an infimum
does not silently replace exact simulation by an approximation. -/

variable [Fintype Z]

def tv (p q : Z → ℝ) : ℝ := (∑ z, |p z - q z|) / 2

theorem tv_nonneg (p q : Z → ℝ) : 0 ≤ tv p q :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_two

theorem tv_eq_zero_iff (p q : Z → ℝ) : tv p q = 0 ↔ p = q := by
  unfold tv
  rw [div_eq_zero_iff, or_iff_left two_ne_zero,
    sum_eq_zero_iff_of_nonneg (fun z _ => abs_nonneg _)]
  simp only [mem_univ, forall_true_left, abs_eq_zero, sub_eq_zero]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

/-- A row exists even for an input message of probability zero. -/
theorem exists_row (Z : Type*) [Fintype Z] [Nonempty Z] :
    ∃ q : Z → ℝ, (∀ z, 0 ≤ q z) ∧ (∑ z, q z) = 1 := by
  classical
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  refine ⟨fun z => if z₀ = z then 1 else 0, ?_, Fintype.sum_ite_eq z₀ (fun _ => 1)⟩
  intro z
  dsimp only
  split
  · exact zero_le_one
  · exact le_rfl

/-- Closed constraints inside a product of unit intervals. -/
theorem compact_stochastic (X Z : Type*) [Fintype Z] :
    IsCompact {K : X → Z → ℝ | Stochastic K} := by
  have box : IsCompact (Set.Icc (0 : X → Z → ℝ) 1) := isCompact_Icc
  apply box.of_isClosed_subset
  · simp only [Stochastic, Set.setOf_and, Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun z => ?_)
      (isClosed_iInter fun x => ?_)
    · exact isClosed_le continuous_const (continuous_apply_apply x z)
    · exact isClosed_eq (continuous_finset_sum univ fun z _ => continuous_apply_apply x z)
        continuous_const
  · intro K hK
    change Stochastic K at hK
    exact ⟨hK.1, fun x z => (single_le_sum (fun w _ => hK.1 x w) (mem_univ z)).trans_eq
      (hK.2 x)⟩

variable [Fintype X] (W : I → X → ℝ) (V : I → Z → ℝ)

/-- Worst state TV error of this particular kernel. -/
def worst (K : X → Z → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i => tv (push W K i) (V i)

def deficiency : ℝ :=
  sInf (worst W V '' {K | Stochastic K})

theorem continuous_worst : Continuous (worst W V) := by
  apply Continuous.finset_sup'_apply
    (f := fun i K => tv (push W K i) (V i)) univ_nonempty
  intro i _
  apply Continuous.div_const
  apply continuous_finset_sum
  intro z _
  apply Continuous.abs
  apply Continuous.sub _ continuous_const
  apply continuous_finset_sum
  intro x _
  exact continuous_const.mul (continuous_apply_apply x z)

theorem worst_nonneg (K : X → Z → ℝ) : 0 ≤ worst W V K := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (tv_nonneg (push W K i) (V i)).trans
    (le_sup' (fun j => tv (push W K j) (V j)) (mem_univ i))

theorem worst_eq_zero_iff (K : X → Z → ℝ) :
    worst W V K = 0 ↔ push W K = V := by
  constructor
  · intro h
    funext i
    apply (tv_eq_zero_iff _ _).mp
    exact le_antisymm ((le_sup' _ (mem_univ i)).trans_eq h) (tv_nonneg _ _)
  · intro h
    refine le_antisymm (sup'_le _ _ ?_) (worst_nonneg W V K)
    intro i _
    exact ((tv_eq_zero_iff _ _).mpr (congrFun h i)).le

variable [Nonempty Z]

theorem deficiency_attained :
    ∃ K, Stochastic K ∧ deficiency W V = worst W V K ∧
      ∀ L, Stochastic L → worst W V K ≤ worst W V L := by
  obtain ⟨q, hq, hs⟩ := exists_row Z
  have ne : {K : X → Z → ℝ | Stochastic K}.Nonempty :=
    ⟨fun _ => q, fun _ => hq, fun _ => hs⟩
  obtain ⟨K, hK, hm⟩ := (compact_stochastic X Z).exists_isMinOn ne
    (continuous_worst W V).continuousOn
  refine ⟨K, hK, ?_, fun _ hL => hm hL⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨K, hK, rfl⟩, ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  exact hm hL

theorem deficiency_nonneg : 0 ≤ deficiency W V := by
  obtain ⟨K, _, he, _⟩ := deficiency_attained W V
  exact (worst_nonneg W V K).trans_eq he.symm

theorem deficiency_eq_zero_iff : deficiency W V = 0 ↔ Simulates W V := by
  obtain ⟨K, hK, he, hm⟩ := deficiency_attained W V
  rw [he]
  constructor
  · exact fun h => ⟨K, hK, (worst_eq_zero_iff W V K).mp h⟩
  · rintro ⟨L, hL, hl⟩
    exact le_antisymm ((hm L hL).trans_eq ((worst_eq_zero_iff W V L).mpr hl))
      (worst_nonneg W V K)

end Deficiency

section Book

variable [Fintype Y] [Fintype T] [Nonempty Y] [Nonempty T] (J : I → Y × T → ℝ)

theorem drop_deficiency : deficiency J (marginal J) = 0 :=
  (deficiency_eq_zero_iff _ _).mpr (drop_time J)

/-- Chapter 5, (7b), including the finite family of tests in its proof. -/
theorem deficiency_tie_time (hn : ∀ i p, 0 ≤ J i p) (hp : ∀ i y, 0 < marginal J i y) :
    (deficiency (marginal J) J = 0 ↔ Simulates (marginal J) J) ∧
    (Simulates (marginal J) J ↔ AllPositive J) ∧
    (AllPositive J ↔ TieTests J) ∧
    (TieTests J ↔ Factors J) :=
  ⟨deficiency_eq_zero_iff _ _, tie_time J hn hp⟩

end Book

section Supports

/-! When answers may be impossible, restrict the states *before* taking
minima. A zero weight would still participate in the minimum. -/

variable [Fintype T] (J : I → Y × T → ℝ)

abbrev Active (y : Y) := {i : I // 0 < marginal J i y}

/-- All columns are kept. Only the state set is reduced. -/
def restrictRows (y : Y) (i : Active J y) : Y × T → ℝ := J i.val

theorem zero_at_inactive (hn : ∀ i p, 0 ≤ J i p) (i : I) (y : Y)
    (h : ¬ 0 < marginal J i y) :
    marginal J i y = 0 ∧ ∀ t, J i (y, t) = 0 := by
  have hz : marginal J i y = 0 :=
    le_antisymm (le_of_not_gt h) (sum_nonneg fun t _ => hn i (y, t))
  exact ⟨hz, fun t =>
    (sum_eq_zero_iff_of_nonneg (fun s _ => hn i (y, s))).mp hz t (mem_univ t)⟩

variable [Fintype Y]

/-- Test one vector per possible answer on the states where it occurs.
An impossible answer imposes no test. -/
def SupportTests : Prop :=
  ∀ y, ∀ [Nonempty (Active J y)],
    common (tie (restrictRows J y) y) (restrictRows J y) =
      common (tie (restrictRows J y) y) (marginal (restrictRows J y))

theorem support_tests_of_simulate (h : Simulates (marginal J) J) : SupportTests J := by
  obtain ⟨K, hK, he⟩ := h
  intro y _
  apply common_eq_of_simulate
  exact ⟨K, hK, funext fun i => congrFun he i.val⟩

/-- Extend a compatible row from the active states. For a column that
never occurs, any probability row on the observation space works. -/
theorem factors_of_support_tests [Nonempty T] (hn : ∀ i p, 0 ≤ J i p)
    (h : SupportTests J) : Factors J := by
  apply factors_of_compatible
  intro y
  have hr : CompatibleAt (restrictRows J y) y := by
    by_cases hy : Nonempty (Active J y)
    · letI := hy
      have hp : ∀ i, 0 < marginal (restrictRows J y) i y := fun i => i.property
      have hu := unit_of_tie_test (restrictRows J y) y hp (h y)
      exact compatible_of_unit (restrictRows J y) (fun i => hn i.val) y hp hu
    · obtain ⟨q, hq, hs⟩ := exists_row T
      exact ⟨q, hq, hs, fun i => (hy ⟨i⟩).elim⟩
  obtain ⟨q, hq, hs, hqeq⟩ := hr
  refine ⟨q, hq, hs, ?_⟩
  intro i t
  by_cases hi : 0 < marginal J i y
  · exact hqeq ⟨i, hi⟩ t
  · obtain ⟨hz, ht⟩ := zero_at_inactive J hn i y hi
    rw [ht t, hz, zero_mul]

theorem support_tie_time [Nonempty T] (hn : ∀ i p, 0 ≤ J i p) :
    (Simulates (marginal J) J ↔ SupportTests J) ∧
    (SupportTests J ↔ Factors J) := by
  have a := support_tests_of_simulate J
  have b := factors_of_support_tests J hn
  have c := simulate_of_factors J
  exact ⟨⟨a, c ∘ b⟩, ⟨b, a ∘ c⟩⟩

end Supports

section Pair

/-! The local loss for two states is a scaled TV distance. It is not
the optimized deficiency of the experiment. -/

variable [Fintype T]

theorem tv_eq_one_sub_overlap (p q : T → ℝ)
    (hp : ∑ t, p t = 1) (hq : ∑ t, q t = 1) :
    tv p q = 1 - ∑ t, min (p t) (q t) := by
  have habs (a b : ℝ) : |a - b| = (a + b) - (min a b + min a b) := by
    rw [← min_add_max a b, add_sub_add_left_eq_sub, max_sub_min_eq_abs, abs_sub_comm]
  unfold tv
  rw [div_eq_iff two_ne_zero]
  simp only [habs, sum_sub_distrib, sum_add_distrib, hp, hq, mul_two, add_sub_add_comm]

theorem column_bool (u : Bool → ℝ) (W : Bool → X → ℝ) (x : X) :
    column u W x = min (u false * W false x) (u true * W true x) := by
  refine le_antisymm (le_min (column_le u W x false) (column_le u W x true)) ?_
  apply le_inf'
  intro i _
  cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem two_state_loss (J : Bool → Y × T → ℝ) (u : Bool → ℝ) (y : Y)
    (hp : ∀ i, 0 < marginal J i y) {m : ℝ} (hm : 0 ≤ m)
    (ht : ∀ i, u i * marginal J i y = m) :
    column u (marginal J) y - (∑ t, column u J (y, t)) =
      m * tv (conditional J y false) (conditional J y true) := by
  have hs (i : Bool) := conditional_sum J y i (hp i)
  have hw (i : Bool) (t : T) : u i * J i (y, t) = m * conditional J y i t := by
    unfold conditional tie
    rw [← ht i, mul_assoc, mul_inv_cancel_left₀ (hp i).ne']
  rw [tv_eq_one_sub_overlap _ _ (hs false) (hs true), mul_sub, mul_one, mul_sum]
  simp only [column_bool, ht, min_self, hw, mul_min_of_nonneg _ _ hm]

end Pair

section Missing

/-- A row of weight zero is still a participant in the minimum.
Here the zeros are in the table itself. -/
theorem common_eq_zero_of_missing [Fintype X] (W : I → X → ℝ)
    (hn : ∀ i x, 0 ≤ W i x) (hm : ∀ x, ∃ i, W i x = 0)
    (u : I → ℝ) (hu : ∀ i, 0 < u i) : common u W = 0 := by
  apply sum_eq_zero
  intro x _
  obtain ⟨i, hi⟩ := hm x
  refine le_antisymm ((column_le u W x i).trans_eq ?_)
    (le_inf' _ _ fun j _ => mul_nonneg (hu j).le (hn j x))
  rw [hi, mul_zero]

theorem simulate_preserves_equal_rows [Fintype X] [Fintype Z] {W : I → X → ℝ}
    {V : I → Z → ℝ} (h : Simulates W V) {i j : I} (he : W i = W j) : V i = V j := by
  obtain ⟨K, _, rfl⟩ := h
  funext z
  unfold push
  rw [he]

end Missing

namespace MissingAnswer

/-- The two states indexed by `some t` agree on the answer, but have
opposite deterministic times. The third state gives another answer. -/
def trace : Option Bool → Bool × Bool
  | some t => (false, t)
  | none => (true, false)

def joint (i : Option Bool) (p : Bool × Bool) : ℝ := if trace i = p then 1 else 0

/-- Chapter 15's three-record counterexample is an actual stochastic
experiment. Even the whole family of positive weights fails here. -/
theorem blind_test :
    Stochastic joint ∧ AllPositive joint ∧ ¬ Simulates (marginal joint) joint := by
  have hn (i p) : 0 ≤ joint i p := by
    unfold joint
    split
    · exact zero_le_one
    · exact le_rfl
  refine ⟨⟨hn, fun i => Fintype.sum_ite_eq (trace i) (fun _ => 1)⟩, ?_, ?_⟩
  · intro u hu
    have miss (y t : Bool) : ∃ i, joint i (y, t) = 0 := by
      cases y
      · exact ⟨none, by simp [joint, trace]⟩
      · exact ⟨some false, by simp [joint, trace]⟩
    have missA (y : Bool) : ∃ i, marginal joint i y = 0 := by
      cases y
      · exact ⟨none, by simp [marginal, joint, trace]⟩
      · exact ⟨some false, by simp [marginal, joint, trace]⟩
    rw [common_eq_zero_of_missing joint hn (fun p => miss p.1 p.2) u hu,
      common_eq_zero_of_missing (marginal joint)
        (fun i y => sum_nonneg fun t _ => hn i (y, t)) missA u hu]
  · intro h
    have he : marginal joint (some false) = marginal joint (some true) := by
      funext y
      cases y <;> simp [marginal, Fintype.sum_bool, joint, trace]
    have bad := congrFun (simulate_preserves_equal_rows h he) (false, false)
    simp [joint, trace] at bad

end MissingAnswer

namespace Tickets

/-! The 54-ticket table in (6b). False encodes bit 0 or one tick.
The first two tosses form the answer. We condition on the initial fair
bit as in the table and divide counts by 54 to work with probabilities. -/

abbrev Answer := Bool × Bool

def count (i : Bool) (y : Answer) (t : Bool) : ℝ :=
  if y.1 = y.2 then
    if i = y.1 then (if t then 18 else 6) else 3
  else if t then 3 else 9

def joint (i : Bool) (p : Answer × Bool) : ℝ := count i p.1 p.2 / 54

def weights (i : Bool) : ℝ := if i then 4 else 1

def first : Answer := (false, false)

theorem laws : Stochastic joint ∧ ∀ i y, 0 < marginal joint i y := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro i ⟨⟨a, b⟩, t⟩
    cases i <;> cases a <;> cases b <;> cases t <;> norm_num [joint, count]
  · intro i
    cases i <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, joint, count]
  · rintro i ⟨a, b⟩
    cases i <;> cases a <;> cases b <;> norm_num [marginal, Fintype.sum_bool, joint, count]

theorem unit_passes :
    common (fun _ => 1) joint = common (fun _ => 1) (marginal joint) := by
  apply (common_eq_iff_columns _ _).mpr
  rintro ⟨a, b⟩
  cases a <;> cases b <;>
    norm_num [column_bool, marginal, Fintype.sum_bool, joint, count, min_def]

theorem tied_counts :
    (∀ i, weights i * marginal joint i first = 24 / 54) ∧
    (∑ t, column weights joint (first, t)) = 18 / 54 := by
  constructor
  · intro i
    cases i <;> norm_num [weights, marginal, Fintype.sum_bool, first, joint, count]
  · norm_num [column_bool, weights, Fintype.sum_bool, first, joint, count, min_def]

theorem conditional_distance :
    tv (conditional joint first false) (conditional joint first true) = 6 / 24 := by
  norm_num [tv, conditional, tie, marginal, Fintype.sum_bool, first, joint, count, abs_of_neg,
    abs_of_pos]

/-- The unit test passes on the positive table, yet even a simulator
allowed to change the answer has strictly positive minimum error. -/
theorem unit_is_insufficient :
    Stochastic joint ∧ (∀ i y, 0 < marginal joint i y) ∧
    common (fun _ => 1) joint = common (fun _ => 1) (marginal joint) ∧
    0 < deficiency (marginal joint) joint := by
  refine ⟨laws.1, laws.2, unit_passes, lt_of_le_of_ne (deficiency_nonneg _ _) ?_⟩
  intro he
  have h := (deficiency_eq_zero_iff _ _).mp he.symm
  have bad := (common_eq_iff_columns joint weights).mp (common_eq_of_simulate joint weights h) first
  rw [tied_counts.2, column_bool, tied_counts.1, tied_counts.1, min_self] at bad
  norm_num at bad

end Tickets

-- Kernel dependency audit for the results used by the two chapters.
#print axioms marginal_stochastic
#print axioms common_mono
#print axioms local_ties_iff_factors
#print axioms tie_time
#print axioms deficiency_attained
#print axioms deficiency_eq_zero_iff
#print axioms drop_deficiency
#print axioms deficiency_tie_time
#print axioms support_tie_time
#print axioms two_state_loss
#print axioms MissingAnswer.blind_test
#print axioms Tickets.tied_counts
#print axioms Tickets.conditional_distance
#print axioms Tickets.unit_is_insufficient

end TieTime
end
