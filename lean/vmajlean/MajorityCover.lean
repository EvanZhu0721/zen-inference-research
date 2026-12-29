import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# The two cover prices of a strict majority

A point of the cube is the set of its positive coordinates in a finite electorate.
All costs use units of the common coordinate price. The two demands are real
parameters, independent of any choice of noise channel or logarithmic scale.
-/

open Finset

namespace MajorityCover

variable {α : Type*} {P U : Finset α} {t : α → ℝ} {r m : ℕ} {L₀ L₁ : ℝ}

/-- The complete family of size-r subsets of P must each receive at least L. -/
def SubsetCover (P : Finset α) (r : ℕ) (L : ℝ) (t : α → ℝ) : Prop :=
  ∀ A ⊆ P, A.card = r → L ≤ ∑ i ∈ A, t i

/-- If every size-r subset has nonnegative sum, so does the whole set.
Extend the set of all negative entries to size r. If this is impossible,
r negative entries alone would violate the hypothesis. -/
theorem sum_nonneg_of_subsets (hr : 0 < r) (hrP : r ≤ P.card)
    (h : SubsetCover P r 0 t) : 0 ≤ ∑ i ∈ P, t i := by
  let N := P.filter fun i => t i < 0
  have hNP : N ⊆ P := filter_subset _ _
  have hNr : N.card < r := by
    by_contra! hlarge
    obtain ⟨A, hAN, hA⟩ := exists_subset_card_eq hlarge
    have hne : A.Nonempty := card_pos.mp (hA.symm ▸ hr)
    have hneg : (∑ i ∈ A, t i) < ∑ _i ∈ A, (0 : ℝ) :=
      sum_lt_sum_of_nonempty hne fun i hi => (mem_filter.mp (hAN hi)).2
    rw [sum_const_zero] at hneg
    exact (h A (hAN.trans hNP) hA).not_lt hneg
  obtain ⟨A, hNA, hAP, hA⟩ := exists_subsuperset_card_eq hNP hNr.le hrP
  refine (h A hAP hA).trans (sum_le_sum_of_subset_of_nonneg hAP ?_)
  exact fun i hi hiA => le_of_not_gt fun hn => hiA (hNA (mem_filter.mpr ⟨hi, hn⟩))

/-- The sharp lower bound holds even for signed weights and signed demand. -/
theorem subset_lower (hr : 0 < r) (hrP : r ≤ P.card) (h : SubsetCover P r L₀ t) :
    (P.card : ℝ) / r * L₀ ≤ ∑ i ∈ P, t i := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have centered : SubsetCover P r 0 (fun i => t i - L₀ / r) := by
    intro A hAP hA
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hA, mul_div_cancel₀ _ hr']
    exact sub_nonneg.mpr (h A hAP hA)
  have bound := sum_nonneg_of_subsets hr hrP centered
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_nonneg] at bound
  rwa [div_mul_eq_mul_div, mul_div_assoc]

/-- Attainable objective values with nonnegative coordinate weights on S. -/
def costs (S : Finset α) (constraints : (α → ℝ) → Prop) : Set ℝ :=
  {c | ∃ t, (∀ i ∈ S, 0 ≤ t i) ∧ constraints t ∧ ∑ i ∈ S, t i = c}

/-- A constant assignment attains the lower bound for the complete r-uniform family. -/
theorem subset_minimum (hr : 0 < r) (hrP : r ≤ P.card) (h₀ : 0 ≤ L₀) :
    IsLeast (costs P (SubsetCover P r L₀)) ((P.card : ℝ) / r * L₀) := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  constructor
  · refine ⟨fun _ => L₀ / r, fun _ _ => div_nonneg h₀ hr'.le, ?_, ?_⟩
    · intro A _ hA
      rw [sum_const, nsmul_eq_mul, hA, mul_div_cancel₀ _ hr'.ne']
    · rw [sum_const, nsmul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
  · rintro _ ⟨t, _, h, rfl⟩
    exact subset_lower hr hrP h

variable [DecidableEq α]

/-- All changes, including moves that both add and remove positive votes. -/
def changes (P Z : Finset α) : Finset α := (P \ Z) ∪ (Z \ P)

/-- All cube points with at most m positive votes. -/
def BadCover (U P : Finset α) (m : ℕ) (L : ℝ) (t : α → ℝ) : Prop :=
  ∀ Z ⊆ U, Z.card ≤ m → L ≤ ∑ i ∈ changes P Z, t i

/-- All cube points with strictly more positive votes than P. -/
def MoreCover (U P : Finset α) (L : ℝ) (t : α → ℝ) : Prop :=
  ∀ Z ⊆ U, P.card < Z.card → L ≤ ∑ i ∈ changes P Z, t i

private theorem changes_subset {Z : Finset α} (hP : P ⊆ U) (hZ : Z ⊆ U) :
    changes P Z ⊆ U :=
  union_subset (sdiff_subset.trans hP) (sdiff_subset.trans hZ)

/-- Exactly the minimal deletions suffice, even though a bad point may also add votes. -/
theorem bad_iff_subsets (hP : P ⊆ U) (hm : m < P.card) (ht : ∀ i ∈ U, 0 ≤ t i) :
    BadCover U P m L₀ t ↔ SubsetCover P (P.card - m) L₀ t := by
  constructor
  · intro h A hAP hA
    have hbad : (P \ A).card ≤ m := by rw [card_sdiff hAP]; omega
    have eq : changes P (P \ A) = A := by
      rw [changes, Finset.sdiff_sdiff_eq_self hAP, sdiff_eq_empty_iff_subset.mpr sdiff_subset,
        union_empty]
    simpa only [eq] using h (P \ A) (sdiff_subset.trans hP) hbad
  · intro h Z hZ hbad
    have hsize : P.card - m ≤ (P \ Z).card :=
      (Nat.sub_le_sub_left hbad P.card).trans (le_card_sdiff Z P)
    obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq hsize
    have hdiff : A ⊆ changes P Z := hA.trans subset_union_left
    exact (h A (hA.trans sdiff_subset) hcard).trans
      (sum_le_sum_of_subset_of_nonneg hdiff fun i hi _ => ht i (changes_subset hP hZ hi))

/-- Single negative-to-positive flips are necessary. Every larger layer, including
mixed moves, changes at least one such coordinate, so they are also sufficient. -/
theorem more_iff_per_negative (hP : P ⊆ U) (ht : ∀ i ∈ U, 0 ≤ t i) :
    MoreCover U P L₁ t ↔ ∀ i ∈ U \ P, L₁ ≤ t i := by
  constructor
  · intro h i hi
    obtain ⟨hiU, hiP⟩ := mem_sdiff.mp hi
    have hmore : P.card < (insert i P).card := by rw [card_insert_of_not_mem hiP]; omega
    have eq : changes P (insert i P) = {i} := by
      rw [changes, sdiff_eq_empty_iff_subset.mpr (subset_insert _ _), empty_union,
        insert_sdiff_of_not_mem _ hiP, Finset.sdiff_self]
      rfl
    simpa only [eq, sum_singleton] using h (insert i P) (insert_subset hiU hP) hmore
  · intro h Z hZ hmore
    obtain ⟨i, hiZ, hiP⟩ := Finset.not_subset.mp (fun h => hmore.not_le (card_le_card h))
    have hi : i ∈ changes P Z := mem_union.mpr (.inr (mem_sdiff.mpr ⟨hiZ, hiP⟩))
    exact (h i (mem_sdiff.mpr ⟨hZ hiZ, hiP⟩)).trans
      (single_le_sum (fun j hj => ht j (changes_subset hP hZ hj)) hi)

/-- The full cube program, before replacing the larger layers by singletons.
The witness extends a minimum positive cover by L₁ on every negative. -/
theorem two_tier_minimum (hP : P ⊆ U) (hm : m < P.card) (h₀ : 0 ≤ L₀) (h₁ : 0 ≤ L₁) :
    IsLeast (costs U fun t => BadCover U P m L₀ t ∧ MoreCover U P L₁ t)
      ((P.card : ℝ) / ↑(P.card - m) * L₀ + ↑(U.card - P.card) * L₁) := by
  have hr := Nat.sub_pos_of_lt hm
  have hrP := Nat.sub_le P.card m
  have split (w : α → ℝ) :
      (∑ i ∈ U, w i) = (∑ i ∈ P, w i) + ∑ i ∈ U \ P, w i :=
    (sum_sdiff hP).symm.trans (add_comm _ _)
  have negCost : (∑ _i ∈ U \ P, L₁) = ↑(U.card - P.card) * L₁ := by
    rw [sum_const, nsmul_eq_mul, card_sdiff hP]
  constructor
  · obtain ⟨p, hp, hcov, hcost⟩ := (subset_minimum hr hrP h₀).1
    let w := fun i => if i ∈ P then p i else L₁
    have hw : ∀ i ∈ U, 0 ≤ w i := by
      intro i _
      by_cases hi : i ∈ P
      · simpa only [w, if_pos hi] using hp i hi
      · simpa only [w, if_neg hi] using h₁
    have keep (A : Finset α) (hA : A ⊆ P) :
        (∑ i ∈ A, w i) = ∑ i ∈ A, p i := sum_congr rfl fun _ hi => if_pos (hA hi)
    have extend (i : α) (hi : i ∈ U \ P) : w i = L₁ := if_neg (mem_sdiff.mp hi).2
    refine ⟨w, hw, ⟨(bad_iff_subsets hP hm hw).mpr ?_, (more_iff_per_negative hP hw).mpr ?_⟩, ?_⟩
    · intro A hA hcard
      rw [keep A hA]
      exact hcov A hA hcard
    · exact fun i hi => (extend i hi).ge
    · rw [split, keep P (Subset.refl _), hcost, sum_congr rfl extend, negCost]
  · rintro _ ⟨w, hw, ⟨hbad, hmore⟩, rfl⟩
    rw [split, ← negCost]
    exact add_le_add (subset_lower hr hrP ((bad_iff_subsets hP hm hw).mp hbad))
      (sum_le_sum ((more_iff_per_negative hP hw).mp hmore))

/-- At unit demand this is the primary price on the entire cube. -/
theorem primary_minimum (hP : P ⊆ U) (hm : m < P.card) :
    IsLeast (costs U (BadCover U P m 1)) ((P.card : ℝ) / ↑(P.card - m)) := by
  have eq : (costs U fun t => BadCover U P m 1 t ∧ MoreCover U P 0 t) =
      costs U (BadCover U P m 1) := by
    ext c
    constructor
    · rintro ⟨w, hw, ⟨hbad, _⟩, hcost⟩
      exact ⟨w, hw, hbad, hcost⟩
    · rintro ⟨w, hw, hbad, hcost⟩
      refine ⟨w, hw, ⟨hbad, (more_iff_per_negative hP hw).mpr ?_⟩, hcost⟩
      exact fun i hi => hw i (mem_sdiff.mp hi).1
  simpa only [eq, mul_one, mul_zero, add_zero] using
    two_tier_minimum hP hm zero_le_one (le_refl (0 : ℝ))

/-! Compare *actual unit-demand minima* to identify the second family in §2. -/

/-- The first price is defined from all bad-point constraints, before computing it.
Only points with more than m positives enter comparisons. -/
noncomputable def primaryPrice (U P : Finset α) (m : ℕ) : ℝ :=
  sInf (costs U (BadCover U P m 1))

private theorem price_increment (hP : P ⊆ U) (hm : m < P.card) :
    primaryPrice U P m = 1 + (m : ℝ) / ↑(P.card - m) := by
  have hpos : 0 < ((P.card - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm)
  have hsum : (P.card : ℝ) = ↑(P.card - m) + (m : ℝ) := by
    rw [Nat.cast_sub hm.le, sub_add_cancel]
  rw [primaryPrice, (primary_minimum hP hm).csInf_eq]
  calc
    _ = (↑(P.card - m) + (m : ℝ)) / ↑(P.card - m) := congrArg (· / _) hsum
    _ = _ := by rw [add_div, div_self hpos.ne']

variable {Z : Finset α}

/-- For general thresholds, zero is an exception. Then all good points cost one. -/
theorem cheaper_iff (hP : P ⊆ U) (hZ : Z ⊆ U) (hmP : m < P.card) (hmZ : m < Z.card) :
    primaryPrice U Z m < primaryPrice U P m ↔ 0 < m ∧ P.card < Z.card := by
  rw [price_increment hZ hmZ, price_increment hP hmP, add_lt_add_iff_left]
  constructor
  · intro h
    have hm : 0 < m := by
      by_contra! hzero
      have hz : m = 0 := by omega
      simp [hz] at h
    refine ⟨hm, ?_⟩
    by_contra! hle
    exact h.not_le (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmZ)) (Nat.cast_le.mpr (Nat.sub_le_sub_right hle m)))
  · rintro ⟨hm, hlt⟩
    exact div_lt_div_of_pos_left (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmP))
      (Nat.cast_lt.mpr (by omega))

/-- For a strict majority the zero-threshold exception has no larger good layer. -/
theorem majority_cheaper_iff (hP : P ⊆ U) (hZ : Z ⊆ U) (hm : m = U.card / 2)
    (hmP : m < P.card) (hmZ : m < Z.card) :
    primaryPrice U Z m < primaryPrice U P m ↔ P.card < Z.card := by
  rw [cheaper_iff hP hZ hmP hmZ]
  have := card_le_card hZ
  omega

/-- A primary tie fixes the layer, hence also the number of negative votes. -/
theorem majority_tie_iff (hP : P ⊆ U) (hZ : Z ⊆ U) (hm : m = U.card / 2)
    (hmP : m < P.card) (hmZ : m < Z.card) :
    primaryPrice U Z m = primaryPrice U P m ↔ Z.card = P.card := by
  rw [le_antisymm_iff, ← not_lt, ← not_lt, majority_cheaper_iff hZ hP hm hmZ hmP,
    majority_cheaper_iff hP hZ hm hmP hmZ]
  omega

/-- The second family in (2) ranges over good points of lower primary price. -/
def CheaperCover (U P : Finset α) (m : ℕ) (L : ℝ) (t : α → ℝ) : Prop :=
  ∀ Z ⊆ U, m < Z.card → primaryPrice U Z m < primaryPrice U P m →
    L ≤ ∑ i ∈ changes P Z, t i

theorem cheaperCover_iff_moreCover (hP : P ⊆ U) (hm : m = U.card / 2) (hmP : m < P.card) :
    CheaperCover U P m L₁ t ↔ MoreCover U P L₁ t := by
  constructor
  · intro h Z hZ hmore
    have hmZ := hmP.trans hmore
    exact h Z hZ hmZ ((majority_cheaper_iff hP hZ hm hmP hmZ).mpr hmore)
  · intro h Z hZ hmZ hcheap
    exact h Z hZ ((majority_cheaper_iff hP hZ hm hmP hmZ).mp hcheap)

/-- Reduction of the true second family to independent scalar inequalities. -/
theorem cheaperCover_iff_per_negative (hP : P ⊆ U) (hm : m = U.card / 2)
    (hmP : m < P.card) (ht : ∀ i ∈ U, 0 ≤ t i) :
    CheaperCover U P m L₁ t ↔ ∀ i ∈ U \ P, L₁ ≤ t i :=
  (cheaperCover_iff_moreCover hP hm hmP).trans (more_iff_per_negative hP ht)

/-- The local two-term minimum in §5, with the second targets selected by price.
The demands may be any two nonnegative reals, in either order. -/
theorem majority_minimum (hP : P ⊆ U) (hm : m = U.card / 2) (hmP : m < P.card)
    (h₀ : 0 ≤ L₀) (h₁ : 0 ≤ L₁) :
    IsLeast (costs U fun t => BadCover U P m L₀ t ∧ CheaperCover U P m L₁ t)
      ((P.card : ℝ) / ↑(P.card - m) * L₀ + ↑(U.card - P.card) * L₁) := by
  simp only [cheaperCover_iff_moreCover hP hm hmP]
  exact two_tier_minimum hP hmP h₀ h₁

/-- Dropping nonnegativity breaks the reduction even at a strict majority with
all bad constraints still satisfied. Removing the weight -2 and adding two
unit votes increases the count but costs zero. -/
theorem signed_counterexample :
    ∃ U P : Finset ℕ, P ⊆ U ∧ U.card / 2 < P.card ∧
      ∃ w : ℕ → ℝ, BadCover U P (U.card / 2) 1 w ∧
        (∀ i ∈ U \ P, 1 ≤ w i) ∧ ¬ MoreCover U P 1 w := by
  let U := range 11
  let P := range 9
  let Z := U.erase 0
  let w := fun i : ℕ => (1 : ℝ) - (if i = 0 then 3 else 0)
  have mass (S : Finset ℕ) :
      (∑ i ∈ S, w i) = (S.card : ℝ) - (if 0 ∈ S then 3 else 0) := by
    simp [w, sum_sub_distrib, nsmul_eq_mul]
  refine ⟨U, P, by decide, by decide, w, ?_, ?_, ?_⟩
  · intro Q _ hQ
    have size : 4 ≤ (changes P Q).card := by
      calc
        4 ≤ P.card - Q.card := by simp only [U, P, card_range] at hQ ⊢; omega
        _ ≤ (P \ Q).card := le_card_sdiff Q P
        _ ≤ _ := card_le_card subset_union_left
    have four : (4 : ℝ) ≤ (changes P Q).card := by exact_mod_cast size
    rw [mass, le_sub_iff_add_le]
    exact le_trans (by split <;> norm_num) four
  · intro i hi
    have hn : i ≠ 0 := by
      intro he
      exact (mem_sdiff.mp hi).2 (he.symm ▸ (show 0 ∈ P by decide))
    simp [w, hn]
  · intro h
    have claim := h Z (by decide) (by decide)
    rw [mass, show (changes P Z).card = 3 by decide, if_pos (by decide)] at claim
    norm_num at claim

#print axioms sum_nonneg_of_subsets
#print axioms subset_lower
#print axioms subset_minimum
#print axioms bad_iff_subsets
#print axioms more_iff_per_negative
#print axioms two_tier_minimum
#print axioms primary_minimum
#print axioms cheaper_iff
#print axioms majority_cheaper_iff
#print axioms majority_tie_iff
#print axioms cheaperCover_iff_moreCover
#print axioms cheaperCover_iff_per_negative
#print axioms majority_minimum
#print axioms signed_counterexample

end MajorityCover
