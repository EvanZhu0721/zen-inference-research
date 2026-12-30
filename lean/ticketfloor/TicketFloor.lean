import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith

/-!
# Necessary ticket budgets for sparse posteriors

Each row has D tickets. A total function on pairs (row, ticket number)
assigns exactly one name to each ticket. Labels can have any type.
The support bound counts distinct rows. The score sum counts tickets.
-/

open Finset
open scoped Classical

namespace TicketFloor

variable {ι Y : Type*} [Fintype ι] {D p : ℕ}

/-- The tickets assigned a particular name, possibly none. -/
noncomputable def group (name : ι × Fin D → Y) (y : Y) : Finset (ι × Fin D) :=
  univ.filter fun t => name t = y

/-- Rows with positive multiplicity, irrespective of equality of scores. -/
noncomputable def rows (name : ι × Fin D → Y) (y : Y) : Finset ι :=
  (group name y).image Prod.fst

/-- Equation (2). Unused labels have zero cost and empty support. -/
def Valid (p : ℕ) (f : ι → ℝ) (name : ι × Fin D → Y) : Prop :=
  ∀ y, (rows name y).card ≤ p + 1 ∧
    (∑ t ∈ group name y, (f t.1 - 1)) ≤ 0

variable {f : ι → ℝ} {name : ι × Fin D → Y}

/-- Row multiplicity in the notation of equation (2). -/
noncomputable def multiplicity (name : ι × Fin D → Y) (y : Y) (i : ι) : ℕ :=
  (univ.filter fun j : Fin D => name (i, j) = y).card

theorem rows_eq_support (name : ι × Fin D → Y) (y : Y) :
    rows name y = univ.filter fun i => 0 < multiplicity name y i := by
  ext i
  simp only [rows, group, mem_image, mem_filter, mem_univ, true_and, multiplicity, card_pos]
  constructor
  · rintro ⟨⟨j, r⟩, hj, rfl⟩
    exact ⟨r, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  · rintro ⟨r, hr⟩
    exact ⟨(i, r), (mem_filter.mp hr).2, rfl⟩

/-- Summing any row statistic over a name counts each row with its multiplicity. -/
theorem group_sum (name : ι × Fin D → Y) (y : Y) (g : ι → ℝ) :
    (∑ t ∈ group name y, g t.1) = ∑ i, (multiplicity name y i : ℝ) * g i := by
  rw [group, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j : Fin D, if name (i, j) = y then g i else 0) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem valid_iff_multiplicity :
    Valid p f name ↔ ∀ y,
      (univ.filter fun i => 0 < multiplicity name y i).card ≤ p + 1 ∧
      (∑ i, (multiplicity name y i : ℝ) * (f i - 1)) ≤ 0 := by
  simp only [Valid, rows_eq_support, group_sum name _ (fun i => f i - 1)]

theorem mem_own_group (name : ι × Fin D → Y) (t : ι × Fin D) :
    t ∈ group name (name t) :=
  mem_filter.mpr ⟨mem_univ _, rfl⟩

/-- Other rows sharing a name with a given ticket. -/
noncomputable def partners (name : ι × Fin D → Y) (t : ι × Fin D) : Finset ι :=
  (rows name (name t)).erase t.1

theorem Valid.partner_bound (v : Valid p f name) (t : ι × Fin D) :
    (partners name t).card ≤ p := by
  have ht : t.1 ∈ rows name (name t) :=
    mem_image_of_mem Prod.fst (mem_own_group name t)
  rw [partners, card_erase_of_mem ht]
  exact Nat.sub_le_iff_le_add.mpr (v (name t)).1

/-- Remove just one ticket, retaining other copies of its row in the sum. -/
theorem Valid.ticket_balance (v : Valid p f name) (t : ι × Fin D) :
    f t.1 - 1 ≤ ∑ u ∈ (group name (name t)).erase t, (1 - f u.1) := by
  have h := (v (name t)).2
  rw [← sum_erase_add _ _ (mem_own_group name t)] at h
  simp only [← neg_sub (f _) 1, sum_neg_distrib]
  linarith only [h]

/-- Every high ticket shares its name with an actual strictly low ticket.
A row of score exactly one cannot serve as that ticket. -/
theorem Valid.meets_low (v : Valid p f name) (t : ι × Fin D) (ht : 1 < f t.1) :
    ∃ u : ι × Fin D, f u.1 < 1 ∧ name u = name t := by
  by_contra h
  have hn : (∑ u ∈ (group name (name t)).erase t, (1 - f u.1)) ≤ 0 := by
    refine sum_nonpos fun u hu => sub_nonpos.mpr (le_of_not_gt fun hu' => ?_)
    exact h ⟨u, hu', (mem_filter.mp (mem_of_mem_erase hu)).2⟩
  exact (not_le_of_gt (sub_pos.mpr ht)) ((v.ticket_balance t).trans hn)

/-- A low ticket can reach at most p high rows. The union bound allows
multiple low tickets with the same name and overlaps across names. -/
theorem Valid.high_count (v : Valid p f name) (hD : 0 < D) :
    (univ.filter fun i => 1 < f i).card ≤
      p * D * (univ.filter fun i => f i < 1).card := by
  let low := (univ.filter fun i => f i < 1) ×ˢ (univ : Finset (Fin D))
  have cover : (univ.filter fun i => 1 < f i) ⊆ low.biUnion (partners name) := by
    intro i hi
    have hh : 1 < f i := (mem_filter.mp hi).2
    let t : ι × Fin D := (i, ⟨0, hD⟩)
    obtain ⟨u, hu, he⟩ := v.meets_low t hh
    refine mem_biUnion.mpr ⟨u, mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu⟩,
      mem_univ _⟩, mem_erase.mpr ⟨?_, ?_⟩⟩
    · exact fun e => (ne_of_lt (hu.trans hh)) (congrArg f e.symm)
    · rw [he]
      exact mem_image_of_mem Prod.fst (mem_own_group name t)
  calc
    _ ≤ (low.biUnion (partners name)).card := card_le_card cover
    _ ≤ low.card * p := card_biUnion_le_card_mul low _ p fun t _ => v.partner_bound t
    _ = _ := by simp [low, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- The slack available to a high ticket is at most D times the sum of
positive slacks on its other rows. The group's actual multiplicities can
only reduce that supply. -/
theorem Valid.ticket_supply (v : Valid p f name) (t : ι × Fin D) (ht : 1 < f t.1) :
    f t.1 - 1 ≤ (D : ℝ) * ∑ i ∈ partners name t, max (1 - f i) 0 := by
  let slack (i : ι) := max (1 - f i) 0
  let s := rows name (name t)
  have ht' : t.1 ∈ s := mem_image_of_mem Prod.fst (mem_own_group name t)
  have hsub : (group name (name t)).erase t ⊆ s ×ˢ (univ : Finset (Fin D)) := by
    intro u hu
    exact mem_product.mpr
      ⟨mem_image_of_mem Prod.fst (mem_of_mem_erase hu), mem_univ _⟩
  have hs : ∑ i ∈ s, slack i = ∑ i ∈ partners name t, slack i := by
    have hz : slack t.1 = 0 := max_eq_right (sub_nonpos.mpr ht.le)
    rw [← sum_erase_add _ slack ht', hz, add_zero]
    rfl
  calc
    _ ≤ ∑ u ∈ (group name (name t)).erase t, (1 - f u.1) := v.ticket_balance t
    _ ≤ ∑ u ∈ (group name (name t)).erase t, slack u.1 :=
      sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ ∑ u ∈ s ×ˢ (univ : Finset (Fin D)), slack u.1 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_right _ _
    _ = (D : ℝ) * ∑ i ∈ s, slack i := by
      simp [sum_product, nsmul_eq_mul, mul_sum]
    _ = _ := by rw [hs]

/-- A lower bound on the scores of the other rows gives a uniform
necessary price for one high row. -/
theorem Valid.row_supply (v : Valid p f name) (hD : 0 < D) {i : ι} (hi : 1 < f i)
    {a : ℝ} (ha : a ≤ 1) (hfloor : ∀ j, j ≠ i → a ≤ f j) :
    f i - 1 ≤ (↑(p * D) : ℝ) * (1 - a) := by
  let t : ι × Fin D := (i, ⟨0, hD⟩)
  have hc : ((partners name t).card : ℝ) ≤ p := Nat.cast_le.mpr (v.partner_bound t)
  calc
    _ ≤ (D : ℝ) * ∑ j ∈ partners name t, max (1 - f j) 0 := v.ticket_supply t hi
    _ ≤ (D : ℝ) * ∑ _j ∈ partners name t, (1 - a) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (Nat.cast_nonneg _)
      exact max_le (sub_le_sub_left (hfloor j (mem_erase.mp hj).1) 1) (sub_nonneg.mpr ha)
    _ = (D : ℝ) * ((partners name t).card * (1 - a)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (D : ℝ) * (p * (1 - a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr ha))
        (Nat.cast_nonneg _)
    _ = _ := by rw [Nat.cast_mul, ← mul_assoc, mul_comm (D : ℝ)]

/-- Scores in the stated range with mean at most η, clearing the row count.
The universal theorem below considers only nonempty tables. -/
def Admissible (T η : ℝ) (f : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ f i ∧ f i ≤ T) ∧ ∑ i, f i ≤ (Fintype.card ι : ℝ) * η

/-- The name type and assignment may be chosen separately for each table. -/
def Feasible (p D : ℕ) (f : ι → ℝ) : Prop :=
  ∃ (Y : Type) (name : ι × Fin D → Y), Valid p f name

/-- Two blocks of distinct rows with constant scores a and b respectively. -/
def blocks (k n : ℕ) (a b : ℝ) : Fin k ⊕ Fin n → ℝ :=
  Sum.elim (fun _ => a) (fun _ => b)

variable {k n : ℕ} {a b T η : ℝ}

theorem blocks_admissible (ha : 0 ≤ a ∧ a ≤ T) (hb : 0 ≤ b ∧ b ≤ T)
    (hmean : (k : ℝ) * a + n * b ≤ ((k : ℝ) + n) * η) :
    Admissible T η (blocks k n a b) := by
  constructor
  · rintro (_i | _j)
    · exact ha
    · exact hb
  · simpa [Fintype.sum_sum_type, blocks, nsmul_eq_mul] using hmean

/-- In the two-block case the strict high and low counts are exactly n and k. -/
theorem blocks_count (hD : 0 < D) (ha : a < 1) (hb : 1 < b)
    (h : Feasible p D (blocks k n a b)) : n ≤ p * D * k := by
  obtain ⟨Y, name, v⟩ := h
  have hc := v.high_count hD
  rw [card_filter, card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type] at hc
  simpa [blocks, ha, hb, not_lt.mpr ha.le, not_lt.mpr hb.le] using hc

/-- A single expensive row, with k other rows of common score a. -/
theorem blocks_supply (hD : 0 < D) (ha : a ≤ 1) (hb : 1 < b)
    (h : Feasible p D (blocks k 1 a b)) :
    b - 1 ≤ (↑(p * D) : ℝ) * (1 - a) := by
  obtain ⟨Y, name, v⟩ := h
  refine v.row_supply hD (i := Sum.inr 0) hb ha ?_
  rintro (_i | _j) _
  · exact le_rfl
  · exact ha.trans hb.le

/-- The first obstruction at finite length. For k other rows we set their
common score to η - (T - η) / k, making the global mean exactly η. -/
theorem single_counterexample (hD : 0 < D) (hη : 0 < η) (hη1 : η < 1) (hT : 1 < T)
    (hgap : (↑(p * D) : ℝ) * (1 - η) < T - 1) :
    ∃ k : ℕ, 0 < k ∧
      Admissible T η (blocks k 1 (η - (T - η) / k) T) ∧
      ¬ Feasible p D (blocks k 1 (η - (T - η) / k) T) := by
  let M : ℝ := ↑(p * D)
  let gap := T - 1 - M * (1 - η)
  have hpos : 0 < gap := sub_pos.mpr hgap
  have he : 0 < T - η := sub_pos.mpr (hη1.trans hT)
  -- The two cutoffs ensure a nonnegative low score and insufficient slack.
  obtain ⟨k, hk⟩ := exists_nat_gt (max ((T - η) / η) (M * (T - η) / gap))
  obtain ⟨hl, hr⟩ := max_lt_iff.mp hk
  have hk' : 0 < (k : ℝ) := (div_pos he hη).trans hl
  let d := (T - η) / k
  have hd : 0 < d := div_pos he hk'
  have hdη : d < η := by
    rw [div_lt_iff hη, mul_comm] at hl
    exact (div_lt_iff hk').mpr hl
  have hdk : T - η = d * k := (div_eq_iff hk'.ne').mp rfl
  have hsmall : M * d < gap := by
    apply lt_of_mul_lt_mul_right _ hk'.le
    rw [mul_assoc, ← hdk, mul_comm gap]
    exact (div_lt_iff hpos).mp hr
  refine ⟨k, Nat.cast_pos.mp hk', ?_, ?_⟩
  · refine blocks_admissible ⟨sub_nonneg.mpr hdη.le, ?_⟩ ⟨?_, le_rfl⟩ ?_
    · exact (sub_le_self η hd.le).trans (hη1.trans hT).le
    · exact zero_le_one.trans hT.le
    · rw [Nat.cast_one]
      apply le_of_eq
      change (k : ℝ) * (η - d) + 1 * T = (k + 1 : ℝ) * η
      linarith only [hdk]
  · intro h
    have hs := blocks_supply hD ((sub_le_self η hd.le).trans hη1.le) hT h
    change T - 1 ≤ M * (1 - (η - d)) at hs
    dsimp only [gap] at hsmall
    linarith only [hs, hsmall]

/-- The second obstruction. Once k makes the mean at score one strictly
less than η, both the cap and the mean allow a common high score above one. -/
theorem many_counterexample (hD : 0 < D) (hη1 : η < 1) (hT : 1 < T)
    (hgap : (↑(p * D) : ℝ) * (1 - η) < η) :
    ∃ (k : ℕ) (b : ℝ), 0 < k ∧ 1 < b ∧
      Admissible T η (blocks k (p * D * k + 1) 0 b) ∧
      ¬ Feasible p D (blocks k (p * D * k + 1) 0 b) := by
  let M : ℝ := ↑(p * D)
  have hpos : 0 < η - M * (1 - η) := sub_pos.mpr hgap
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 - η) / (η - M * (1 - η)))
  have hk' : 0 < (k : ℝ) := (div_pos (sub_pos.mpr hη1) hpos).trans hk
  rw [div_lt_iff hpos] at hk
  let n := p * D * k + 1
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have he : (n : ℝ) = M * k + 1 := by
    dsimp only [n]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  let total := ((k : ℝ) + n) * η
  have hroom : 1 < total / n := by
    apply (lt_div_iff hn).mpr
    dsimp only [total]
    rw [he]
    linarith only [hk]
  let b := min T (total / n)
  have hb : 1 < b := lt_min hT hroom
  refine ⟨k, b, Nat.cast_pos.mp hk', hb, ?_, ?_⟩
  · refine blocks_admissible ⟨le_rfl, zero_le_one.trans hT.le⟩
      ⟨zero_le_one.trans hb.le, min_le_left _ _⟩ ?_
    rw [mul_zero, zero_add, mul_comm]
    exact (le_div_iff hn).mp (min_le_right T _)
  · intro h
    exact Nat.not_succ_le_self _ (blocks_count hD zero_lt_one hb h)

/-- The necessity direction of Theorem 1. Any width and positive ticket
count serving every nonempty finite table must meet both prices. -/
theorem necessary_budget (hD : 0 < D) (hη : 0 < η) (hη1 : η < 1) (hT : 1 < T)
    (all : ∀ (R : Type) [Fintype R] [Nonempty R] (f : R → ℝ),
      Admissible T η f → Feasible p D f) :
    max (T - 1) η ≤ (↑(p * D) : ℝ) * (1 - η) := by
  apply max_le
  · by_contra! h
    obtain ⟨k, _, ha, hf⟩ := single_counterexample hD hη hη1 hT h
    exact hf (all _ _ ha)
  · by_contra! h
    obtain ⟨k, b, _, _, ha, hf⟩ := many_counterexample hD hη1 hT h
    exact hf (all _ _ ha)

/-- A stress test for the counting unit. With one low row the row bound
is attained, even with global mean strictly below one. Counting all high
tickets in its place would give a false bound whenever D > 1. -/
theorem high_count_sharp (hp : 0 < p) (hD : 1 < D) :
    ∃ f : Option (Fin D × Fin p) → ℝ, Feasible p D f ∧ f none = 0 ∧
      (∀ i, 1 < f (some i)) ∧
      (∑ i, f i) < (Fintype.card (Option (Fin D × Fin p)) : ℝ) ∧
      (univ.filter fun i => f i < 1).card = 1 ∧
      (univ.filter fun i => 1 < f i).card = p * D ∧
      p * D < (univ.filter fun i => 1 < f i).card * D := by
  obtain ⟨ε, he, hsmall⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 from zero_lt_one)
    (↑(p * D) : ℝ)
  rw [Nat.cast_mul] at hsmall
  let f : Option (Fin D × Fin p) → ℝ := fun i => i.elim 0 (fun _ => 1 + ε)
  -- Ticket y of the zero row meets all D copies of each row (y,i).
  let name : Option (Fin D × Fin p) × Fin D → Fin D := fun t => t.1.elim t.2 Prod.fst
  have hh : 1 < 1 + ε := lt_add_of_pos_right _ he
  have hhi : (univ.filter fun i => 1 < f i).card = p * D := by
    rw [card_filter, Fintype.sum_option]
    simp [f, hh, Nat.mul_comm]
  refine ⟨f, ⟨Fin D, name, valid_iff_multiplicity.mpr ?_⟩, rfl,
    fun _ => hh, ?_, ?_, hhi, ?_⟩
  · intro y
    have hnone : multiplicity name y none = 1 := by
      refine card_eq_one.mpr ⟨y, ?_⟩
      ext j
      simp [name]
    have hsome (x : Fin D) (i : Fin p) :
        multiplicity name y (some (x, i)) = if x = y then D else 0 := by
      by_cases hx : x = y <;> simp [multiplicity, name, hx]
    constructor
    · rw [card_filter, Fintype.sum_option, Fintype.sum_prod_type, sum_eq_single y]
      · simp [hnone, hsome, Nat.zero_lt_of_lt hD, Nat.add_comm]
      · intro x _ hx
        simp [hsome, hx]
      · simp
    · rw [Fintype.sum_option, Fintype.sum_prod_type, sum_eq_single y]
      · simp [hnone, hsome, f, nsmul_eq_mul]
        linarith only [hsmall]
      · intro x _ hx
        simp [hsome, hx]
      · simp
  · simp [Fintype.sum_option, f, nsmul_eq_mul]
    linarith only [hsmall]
  · rw [card_filter, Fintype.sum_option]
    simp [f, not_lt.mpr hh.le]
  · rw [hhi]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hp (Nat.zero_lt_of_lt hD)) hD

#print axioms valid_iff_multiplicity
#print axioms Valid.high_count
#print axioms Valid.ticket_supply
#print axioms Valid.row_supply
#print axioms single_counterexample
#print axioms many_counterexample
#print axioms necessary_budget
#print axioms high_count_sharp

end TicketFloor
