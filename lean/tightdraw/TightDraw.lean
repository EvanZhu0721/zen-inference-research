import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight proposal budgets

An occupation proof for Sections 2 and 7 of "The proposal cost of skipping a read".
The common phase may read at the empty set and may request indefinitely at any
set, including the full alphabet. All masses and costs are unconditional.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace TightDraw

variable {I X : Type*} [Fintype I] [Nonempty I] [Fintype X] [DecidableEq X]

structure Law (X : Type*) [Fintype X] where
  q : X → ℝ
  pos : ∀ j, 0 < q j
  norm : ∑ j, q j = 1

structure Table (I X : Type*) [Fintype X] where
  p : I → X → ℝ
  pos : ∀ i j, 0 < p i j
  norm : ∀ i, ∑ j, p i j = 1

namespace Table
variable (P : Table I X)

def m (j : X) := univ.inf' univ_nonempty (fun i => P.p i j)
def M (j : X) := univ.sup' univ_nonempty (fun i => P.p i j)
def S := ∑ j, P.M j
def h := ∑ j, P.m j

theorem m_le (i : I) (j : X) : P.m j ≤ P.p i j :=
  inf'_le (fun k => P.p k j) (mem_univ i)

theorem le_M (i : I) (j : X) : P.p i j ≤ P.M j :=
  le_sup' (fun k => P.p k j) (mem_univ i)

theorem m_pos (j : X) : 0 < P.m j := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (univ_nonempty : (univ : Finset I).Nonempty)
    (fun i => P.p i j)
  unfold m
  rw [hi]
  exact P.pos i j

theorem M_pos (j : X) : 0 < P.M j := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (P.pos i j).trans_le (P.le_M i j)

theorem one_le_S : 1 ≤ P.S := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (P.norm i).symm.le.trans (sum_le_sum fun j _ => P.le_M i j)

theorem S_pos : 0 < P.S := zero_lt_one.trans_le P.one_le_S

def optimal : Law X where
  q j := P.M j / P.S
  pos j := div_pos (P.M_pos j) P.S_pos
  norm := by rw [← sum_div]; exact div_self P.S_pos.ne'

def give (Q : Law X) (j : X) := min (P.m j) (Q.q j)
def threshold := ∑ j, P.give P.optimal j

end Table

/-- Expected requests, unread returns, and reads grouped by the seen set.
The last index of a read is the set of letters eligible after the read. -/
structure Phase (X : Type*) where
  w : Finset X → ℝ
  y : Finset X → X → ℝ
  z : Finset X → Finset X → ℝ

namespace Phase

variable (a : Phase X) (Q : Law X)

def c := ∑ A, a.w A
def f (j : X) := ∑ A, a.y A j
def L (B : Finset X) :=
  ∑ A, ∑ T, if Disjoint T B then 0 else a.z A T
def terminal (A : Finset X) := (∑ j, a.y A j) + ∑ T, a.z A T

/-- Incoming mass written by its source. In state A an unconditional
request mass w A sends mass w A * q j to insert j A, including self-loops. -/
def incoming (B : Finset X) :=
  ∑ A, a.w A * ∑ j, Q.q j * (if insert j A = B then 1 else 0)

/-- Collecting the sources gives the printed right-hand side of (24).
For j in B, exactly B and B.erase j map to B on a request yielding j. -/
theorem incoming_eq (B : Finset X) :
    a.incoming Q B = (∑ j ∈ B, Q.q j) * a.w B +
      ∑ j ∈ B, Q.q j * a.w (B.erase j) := by
  have hf (v : X → ℝ) :
      (∑ j ∈ B, v j) = ∑ j, if j ∈ B then v j else 0 := by simp [← sum_filter]
  unfold incoming
  simp only [mul_sum]
  rw [sum_comm, sum_mul, ← sum_add_distrib, hf]
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ B
  · rw [if_pos hj]
    have hne : B ≠ B.erase j := fun e => (not_mem_erase j B) (e ▸ hj)
    rw [← sum_subset (subset_univ ({B, B.erase j} : Finset (Finset X))) ?_]
    · rw [sum_insert (by simp [hne]), sum_singleton, insert_eq_of_mem hj, insert_erase hj]
      simp only [if_true, mul_one]
      ring
    · intro A _ ha
      have h : insert j A ≠ B := by
        intro he
        apply ha
        simp only [mem_insert, mem_singleton]
        by_cases hA : j ∈ A
        · exact Or.inl (by rwa [insert_eq_of_mem hA] at he)
        · exact Or.inr (by rw [← he, erase_insert hA])
      simp [h]
  · rw [if_neg hj]
    apply sum_eq_zero
    intro A _
    have h : insert j A ≠ B := fun e => hj (e ▸ mem_insert_self j A)
    simp [h]

/-- Pointwise (24), without the optional normalization w X = 0. -/
def Balance : Prop :=
  ∀ B, a.w B + a.terminal B = (if B = ∅ then 1 else 0) + a.incoming Q B

/-- Balance tested against a function of the seen set. -/
def Flow : Prop :=
  ∀ g : Finset X → ℝ, ∑ A, a.terminal A * g A =
    g ∅ + ∑ A, a.w A * ((∑ j, Q.q j * g (insert j A)) - g A)

theorem balance_iff_flow : a.Balance Q ↔ a.Flow Q := by
  constructor
  · intro hb g
    have hi : ∑ B, a.incoming Q B * g B =
        ∑ A, a.w A * ∑ j, Q.q j * g (insert j A) := by
      unfold incoming
      simp only [sum_mul, mul_assoc]
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      rw [← mul_sum, sum_comm]
      apply congrArg (a.w A * ·)
      apply sum_congr rfl
      intro j _
      simp [← mul_sum, ite_mul]
    have e := sum_congr (s₁ := univ) rfl (fun B _ => congrArg (· * g B) (hb B))
    simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, if_true, hi] at e
    simp only [mul_sub, sum_sub_distrib]
    linarith
  · intro hf B
    have e := hf (fun A => if A = B then 1 else 0)
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, if_true] at e
    unfold incoming
    simp only [mul_ite, mul_one, mul_zero]
    simp only [eq_comm (a := B) (b := ∅)]
    linarith

end Phase

/-- Feasibility at budget C and required unread probability u. Only the
cut inequalities are used for the continuation, with no assumption on
which sets are tight or on how many proposals were drawn. -/
structure Fits (P : Table I X) (Q : Law X) (a : Phase X) (C u : ℝ) : Prop where
  w_nonneg : ∀ A, 0 ≤ a.w A
  y_nonneg : ∀ A j, 0 ≤ a.y A j
  z_nonneg : ∀ A T, 0 ≤ a.z A T
  y_seen : ∀ A j, j ∉ A → a.y A j = 0
  z_seen : ∀ A T, ¬ T ⊆ A → a.z A T = 0
  balance : a.Balance Q
  cost : a.c ≤ C
  cap : ∀ j, a.f j ≤ P.m j
  unread : u ≤ ∑ j, a.f j
  cut : ∀ i B, (∑ j ∈ B, (P.p i j - a.f j)) ≤ a.L B + (C - a.c) * ∑ j ∈ B, Q.q j

namespace Phase

/-- Requests after the letter j was already seen. Each such request draws
another copy of j with conditional probability q j. -/
def seenWork (a : Phase X) (j : X) := ∑ A, if j ∈ A then a.w A else 0

/-- Expected number of common requests beyond the first. -/
def later (a : Phase X) := ∑ A, if A = ∅ then 0 else a.w A

theorem split_cost (a : Phase X) : a.c = a.w ∅ + a.later := by
  have h : a.w ∅ = ∑ A : Finset X, if A = ∅ then a.w A else 0 := by simp
  rw [h, later, ← sum_add_distrib]
  exact sum_congr rfl fun A _ => by by_cases e : A = ∅ <;> simp [e]

end Phase

namespace Fits

variable {P : Table I X} {Q : Law X} {a : Phase X} {C u : ℝ} (H : Fits P Q a C u)

theorem terminal_nonneg (A : Finset X) : 0 ≤ a.terminal A :=
  add_nonneg (sum_nonneg fun j _ => H.y_nonneg A j)
    (sum_nonneg fun T _ => H.z_nonneg A T)

theorem first_le_one : a.w ∅ ≤ 1 := by
  have e := H.balance ∅
  simp [Phase.incoming] at e
  exact (le_add_of_nonneg_right (H.terminal_nonneg ∅)).trans e.le

theorem later_nonneg : 0 ≤ a.later :=
  sum_nonneg fun A _ => ite_nonneg le_rfl (H.w_nonneg A)

theorem seen_nonneg (j : X) : 0 ≤ a.seenWork j :=
  sum_nonneg fun A _ => ite_nonneg (H.w_nonneg A) le_rfl

/-- The test function 1{j ∈ A} increases exactly on the first hit of j. -/
theorem hit_identity (j : X) :
    (∑ A, if j ∈ A then a.terminal A else 0) = (a.c - a.seenWork j) * Q.q j := by
  have e := (a.balance_iff_flow Q).mp H.balance (fun A => if j ∈ A then 1 else 0)
  simp only [not_mem_empty, if_false, zero_add, mul_ite, mul_one, mul_zero] at e
  rw [e, Phase.c, Phase.seenWork, ← sum_sub_distrib, sum_mul]
  apply sum_congr rfl
  intro A _
  by_cases h : j ∈ A
  · simp [h, Q.norm]
  · simp [h]

/-- An unread return of j and a read retaining j are disjoint terminal
events, and both require that j was seen. -/
theorem old_supply_le (j : X) :
    a.f j + a.L {j} ≤ (a.c - a.seenWork j) * Q.q j := by
  rw [← H.hit_identity, Phase.f, Phase.L, ← sum_add_distrib]
  apply sum_le_sum
  intro A _
  by_cases h : j ∈ A
  · rw [if_pos h]
    apply add_le_add
    · exact single_le_sum (f := a.y A) (fun k _ => H.y_nonneg A k) (mem_univ j)
    · apply sum_le_sum
      intro T _
      split
      · exact H.z_nonneg A T
      · exact le_rfl
  · rw [if_neg h, H.y_seen A j h, zero_add]
    apply le_of_eq
    apply sum_eq_zero
    intro T _
    by_cases ht : T ⊆ A
    · have hj : j ∉ T := fun hj => h (ht hj)
      simp [hj]
    · simp [H.z_seen A T ht]

/-- Stronger than (7). All requests made with j already present are priced,
including those made after other distinct letters have arrived. -/
theorem duplicate_price (j : X) :
    a.seenWork j * Q.q j ≤ C * Q.q j - P.M j := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (univ_nonempty : (univ : Finset I).Nonempty)
    (fun i => P.p i j)
  have hcut := H.cut i {j}
  simp only [sum_singleton] at hcut
  unfold Table.M
  rw [hi]
  linarith only [hcut, H.old_supply_le j]

theorem column (j : X) : P.M j ≤ C * Q.q j := by
  have h := mul_nonneg (H.seen_nonneg j) (Q.pos j).le
  exact sub_nonneg.mp (h.trans (H.duplicate_price j))

theorem price_sum (P : Table I X) (Q : Law X) (C : ℝ) : (∑ j, (C * Q.q j - P.M j)) = C - P.S := by
  rw [sum_sub_distrib, ← mul_sum, Q.norm, mul_one, Table.S]

theorem lower : P.S ≤ C := by
  apply sub_nonneg.mp
  rw [← (price_sum P Q C)]
  exact sum_nonneg fun j _ => sub_nonneg.mpr (H.column j)

theorem tight_column (hC : C = P.S) (j : X) : C * Q.q j = P.M j := by
  have e := (price_sum P Q C).trans (sub_eq_zero.mpr hC)
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun k _ => sub_nonneg.mpr (H.column k))).mp e j (mem_univ j))

theorem tight_law (hC : C = P.S) (j : X) : Q.q j = P.optimal.q j := by
  change Q.q j = P.M j / P.S
  rw [eq_div_iff P.S_pos.ne', mul_comm, ← hC]
  exact H.tight_column hC j

theorem state_price {A : Finset X} {j : X} (hj : j ∈ A) :
    a.w A * Q.q j ≤ C * Q.q j - P.M j := by
  have e := single_le_sum (s := univ) (f := fun B : Finset X =>
    if j ∈ B then a.w B else 0)
    (fun B _ => ite_nonneg (H.w_nonneg B) le_rfl) (mem_univ A)
  have hw : a.w A ≤ a.seenWork j := by simpa only [Phase.seenWork, if_pos hj] using e
  exact (mul_le_mul_of_nonneg_right hw (Q.pos j).le).trans (H.duplicate_price j)

/-- No common request at any nonempty state, even with unlimited reuse. -/
theorem no_second (hC : C = P.S) (A : Finset X) (hA : A ≠ ∅) : a.w A = 0 := by
  obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hA
  have he := H.state_price hj
  rw [H.tight_column hC, sub_self] at he
  exact le_antisymm (nonpos_of_mul_nonpos_left he (Q.pos j)) (H.w_nonneg A)

/-- The sum of expected duplicate counts is covered by the price gap.
A request at a nonempty state has duplicate probability at least b whenever
all proposal probabilities are at least b. -/
theorem later_price (b : ℝ) (hb : ∀ j, b ≤ Q.q j) :
    b * a.later ≤ C - P.S := by
  calc
    b * a.later ≤ ∑ j, a.seenWork j * Q.q j := by
      simp only [Phase.later, Phase.seenWork, sum_mul, mul_sum]
      rw [sum_comm (s := (univ : Finset X))]
      apply sum_le_sum
      intro A _
      have hn : ∀ j : X, j ∈ univ →
          0 ≤ (if j ∈ A then a.w A else 0) * Q.q j :=
        fun j _ => mul_nonneg (ite_nonneg (H.w_nonneg A) le_rfl) (Q.pos j).le
      by_cases e : A = ∅
      · rw [if_pos e, mul_zero]
        exact sum_nonneg hn
      · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr e
        rw [if_neg e, mul_comm]
        have h := single_le_sum hn (mem_univ j)
        rw [if_pos hj] at h
        exact (mul_le_mul_of_nonneg_left (hb j) (H.w_nonneg A)).trans h
    _ ≤ ∑ j, (C * Q.q j - P.M j) := sum_le_sum fun j _ => H.duplicate_price j
    _ = C - P.S := price_sum P Q C

theorem unread_column (j : X) : a.f j ≤ (1 + a.later) * Q.q j := by
  have hL : 0 ≤ a.L {j} := sum_nonneg fun A _ => sum_nonneg fun T _ =>
    ite_nonneg le_rfl (H.z_nonneg A T)
  apply le_trans ((le_add_of_nonneg_right hL).trans (H.old_supply_le j))
  apply mul_le_mul_of_nonneg_right _ (Q.pos j).le
  rw [a.split_cost]
  linarith only [H.first_le_one, H.seen_nonneg j]

/-- At a one-request deadline the unread threshold for a fixed law is exact. -/
theorem first_bound (h1 : ∀ A, A ≠ ∅ → a.w A = 0) : u ≤ ∑ j, P.give Q j := by
  have e : a.later = 0 := by
    apply sum_eq_zero
    intro A _
    split
    · rfl
    · exact h1 A ‹_›
  apply H.unread.trans
  apply sum_le_sum
  intro j _
  exact le_min (H.cap j) (by simpa only [e, add_zero, one_mul] using H.unread_column j)

theorem tight_unread (hC : C = P.S) : u ≤ P.threshold := by
  apply (H.first_bound (H.no_second hC)).trans
  apply sum_le_sum
  intro j _
  rw [Table.give, H.tight_law hC]
  exact le_rfl

/-- This estimate uses no lower bound on q. -/
theorem unread_gap : u ≤ P.threshold + (C - P.S) / P.S + a.later := by
  have h : ∀ j, a.f j ≤ P.give P.optimal j + (C * Q.q j - P.M j) / P.S +
      a.later * Q.q j := by
    intro j
    have hd := div_nonneg (sub_nonneg.mpr (H.column j)) P.S_pos.le
    have hw := mul_nonneg H.later_nonneg (Q.pos j).le
    unfold Table.give
    rcases le_total (P.m j) (P.optimal.q j) with hj | hj
    · rw [min_eq_left hj]
      exact (H.cap j).trans ((le_add_of_nonneg_right hd).trans (le_add_of_nonneg_right hw))
    · rw [min_eq_right hj]
      change a.f j ≤ P.M j / P.S + _ + _
      rw [← add_div, add_sub_cancel, ← sub_le_iff_le_add, le_div_iff P.S_pos]
      have he : a.f j - a.later * Q.q j ≤ Q.q j := by
        linarith only [H.unread_column j]
      exact (mul_le_mul_of_nonneg_right he P.S_pos.le).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right H.lower (Q.pos j).le)
  have e := H.unread.trans (sum_le_sum fun j _ => h j)
  rwa [sum_add_distrib, sum_add_distrib, ← sum_div, price_sum, ← mul_sum,
    Q.norm, mul_one] at e

theorem near (b : ℝ) (hb : 0 < b) (hq : ∀ j, b ≤ Q.q j) :
    u ≤ P.threshold + (P.S⁻¹ + b⁻¹) * (C - P.S) := by
  have h : a.later ≤ (C - P.S) / b := by
    rw [le_div_iff hb, mul_comm]
    exact H.later_price b hq
  apply H.unread_gap.trans
  apply (add_le_add_left h _).trans
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact le_of_eq (by ring)

end Fits

namespace Phase
variable (Q : Law X) (g : X → ℝ)

/-- Request once. On letter j, return g j units unread and read with
the singleton {j} eligible on the remaining q j - g j units. -/
def first : Phase X where
  w A := if A = ∅ then 1 else 0
  y A j := if A = {j} then g j else 0
  z A T := if T = A then ∑ j, (if A = {j} then Q.q j - g j else 0) else 0

theorem first_c : (first Q g).c = 1 := by simp [c, first]

theorem first_f (j : X) : (first Q g).f j = g j := by simp [f, first]

theorem first_L (B : Finset X) :
    (first Q g).L B = ∑ j ∈ B, (Q.q j - g j) := by
  have e (A : Finset X) :
      (∑ T, if Disjoint T B then 0 else (first Q g).z A T) =
      ∑ j, if A = {j} then (if j ∈ B then Q.q j - g j else 0) else 0 := by
    rw [sum_eq_single A]
    · simp only [first, if_true]
      by_cases d : Disjoint A B
      · rw [if_pos d]
        symm
        apply sum_eq_zero
        intro j _
        by_cases h : A = {j}
        · subst A
          simp_all
        · simp [h]
      · rw [if_neg d]
        apply sum_congr rfl
        intro j _
        by_cases h : A = {j}
        · subst A
          simp_all
        · simp [h]
    · intro T _ ht
      simp [first, ht]
    · simp
  unfold L
  simp_rw [e]
  rw [sum_comm]
  simp [← sum_filter]

theorem first_terminal (A : Finset X) :
    (first Q g).terminal A = ∑ j, if A = {j} then Q.q j else 0 := by
  simp only [terminal, first, sum_ite_eq', mem_univ, if_true, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> ring

theorem first_balance : (first Q g).Balance Q := by
  intro A
  rw [first_terminal]
  simp [incoming, first, ite_mul, mul_ite, eq_comm]

/-- One eligible position suffices, and the request budget at every
nonempty state is zero. These are facts about the witness only. -/
def Short (a : Phase X) : Prop :=
  (∀ A, A ≠ ∅ → a.w A = 0) ∧ (∀ A T, a.z A T ≠ 0 → T.card ≤ 1)

theorem first_short : (first Q g).Short := by
  constructor
  · intro A hA
    simp [first, hA]
  · intro A T ht
    by_contra hc
    apply ht
    simp only [first]
    split
    · rename_i e
      subst T
      apply sum_eq_zero
      intro j _
      exact if_neg (fun h => hc (by rw [h, card_singleton]))
    · rfl

end Phase

variable {P : Table I X} {Q : Law X} {a : Phase X} {C u : ℝ}

/-- Every cut (25) holds for the explicit construction. This works for
any admissible vector of giveaways, including one summing to exactly u. -/
theorem first_fits (g : X → ℝ) (hg : ∀ j, 0 ≤ g j)
    (hcap : ∀ j, g j ≤ P.give Q j) (hu : u ≤ ∑ j, g j)
    (hC : 1 ≤ C) (hcol : ∀ j, P.M j ≤ C * Q.q j) :
    Fits P Q (Phase.first Q g) C u where
  w_nonneg A := ite_nonneg zero_le_one le_rfl
  y_nonneg A j := ite_nonneg (hg j) le_rfl
  z_nonneg A T := ite_nonneg (sum_nonneg fun j _ =>
    ite_nonneg (sub_nonneg.mpr ((hcap j).trans (min_le_right _ _))) le_rfl) le_rfl
  y_seen A j h := if_neg (fun e => h (by rw [e]; exact mem_singleton_self j))
  z_seen A T h := if_neg (fun e => h (by rw [e]))
  balance := Phase.first_balance Q g
  cost := by rwa [Phase.first_c]
  cap j := by rw [Phase.first_f]; exact (hcap j).trans (min_le_left _ _)
  unread := by simpa only [Phase.first_f] using hu
  cut i B := by
    simp only [Phase.first_f, Phase.first_c, Phase.first_L, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    linarith only [(P.le_M i j).trans (hcol j)]

theorem budget_one (hcol : ∀ j, P.M j ≤ C * Q.q j) : 1 ≤ C := by
  have h := sum_le_sum (s := univ) (fun j _ => hcol j)
  rw [← mul_sum, Q.norm, mul_one] at h
  exact P.one_le_S.trans h

/-- A prescribed unread mass can also be met with equality by thinning
the maximal giveaways with a single common factor. -/
theorem exact_give (hu : 0 ≤ u) (hu' : u ≤ ∑ j, P.give Q j) :
    ∃ g : X → ℝ, (∀ j, 0 ≤ g j) ∧ (∀ j, g j ≤ P.give Q j) ∧ ∑ j, g j = u := by
  have hv (j : X) : 0 ≤ P.give Q j := (lt_min (P.m_pos j) (Q.pos j)).le
  rcases hu.eq_or_lt with hz | hp
  · exact ⟨fun _ => 0, fun _ => le_rfl, hv, by simp [← hz]⟩
  let t := u / ∑ j, P.give Q j
  have hd := hp.trans_le hu'
  have ht : 0 ≤ t := div_nonneg hu hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr hu'
  refine ⟨fun j => t * P.give Q j, fun j => mul_nonneg ht (hv j),
    fun j => mul_le_of_le_one_left (hv j) ht1, ?_⟩
  rw [← mul_sum]
  exact div_mul_cancel₀ _ hd.ne'

/-- For a fixed proposal law, a deadline of one needs exactly the column
test and the first-request threshold. -/
theorem fixed_one_iff :
    (∃ a, a.Short ∧ Fits P Q a C u) ↔
    (∀ j, P.M j ≤ C * Q.q j) ∧ u ≤ ∑ j, P.give Q j := by
  constructor
  · rintro ⟨a, ha, H⟩
    exact ⟨H.column, H.first_bound ha.1⟩
  · rintro ⟨hcol, hu⟩
    exact ⟨_, Phase.first_short Q (P.give Q), first_fits (P.give Q)
      (fun j => (lt_min (P.m_pos j) (Q.pos j)).le) (fun _ => le_rfl)
      hu (budget_one hcol) hcol⟩

/-- The unrestricted occupation region and the one-step construction.
A policy class between them need not be closed under limits. -/
def prices (P : Table I X) (u : ℝ) (D : Phase X → Prop) : Set ℝ :=
  {C | ∃ Q a, D a ∧ Fits P Q a C u}

theorem sufficient (hu : u ≤ P.threshold) : P.S ∈ prices P u Phase.Short := by
  refine ⟨P.optimal, fixed_one_iff.mpr ⟨?_, hu⟩⟩
  intro j
  change P.M j ≤ P.S * (P.M j / P.S)
  rw [mul_div_cancel₀ _ P.S_pos.ne']

theorem tight_iff {R : Set ℝ} (lo : prices P u Phase.Short ⊆ R)
    (hi : R ⊆ prices P u (fun _ => True)) :
    P.S ∈ R ↔ u ≤ P.threshold := by
  constructor
  · intro h
    obtain ⟨_, _, _, H⟩ := hi h
    exact H.tight_unread rfl
  · exact fun h => lo (sufficient h)

/-- A positive constant for the whole table, independent of the law
or sampler. Only prices within one unit of S need this constant. -/
theorem uniform_near (P : Table I X) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Q : Law X} {a : Phase X} {C u : ℝ},
      Fits P Q a C u → C ≤ P.S + 1 → u ≤ P.threshold + K * (C - P.S) := by
  have hx : (univ : Finset X).Nonempty := by
    by_contra e
    have hz : P.S = 0 := by unfold Table.S; rw [not_nonempty_iff_eq_empty.mp e, sum_empty]
    exact P.S_pos.ne' hz
  let b := univ.inf' hx (fun j => P.M j / (P.S + 1))
  have hs := add_pos P.S_pos zero_lt_one
  have hb : 0 < b := by
    obtain ⟨j, _, he⟩ := exists_mem_eq_inf' hx (fun j => P.M j / (P.S + 1))
    exact lt_of_lt_of_eq (div_pos (P.M_pos j) hs) he.symm
  refine ⟨P.S⁻¹ + b⁻¹, add_pos (inv_pos.mpr P.S_pos) (inv_pos.mpr hb), ?_⟩
  intro Q a C u H hC
  apply H.near b hb
  intro j
  apply (inf'_le (fun k => P.M k / (P.S + 1)) (mem_univ j)).trans
  rw [div_le_iff hs, mul_comm]
  exact (H.column j).trans (mul_le_mul_of_nonneg_right hC (Q.pos j).le)

/-- Proposition 2, including nonattained infima. Both directions apply to
any price set between the short witnesses and the full occupation region. -/
theorem infimum_iff {R : Set ℝ} (lo : prices P u Phase.Short ⊆ R)
    (hi : R ⊆ prices P u (fun _ => True)) :
    sInf R = P.S ↔ u ≤ P.threshold := by
  have hl : ∀ C ∈ R, P.S ≤ C := by
    intro C hC
    obtain ⟨_, _, _, H⟩ := hi hC
    exact H.lower
  constructor
  · intro hinf
    have hn : R.Nonempty := by
      by_contra e
      rw [Set.not_nonempty_iff_eq_empty.mp e, Real.sInf_empty] at hinf
      exact P.S_pos.ne hinf
    obtain ⟨K, hK, hk⟩ := uniform_near P
    by_contra! h
    let d := min 1 ((u - P.threshold) / K)
    have hd : 0 < d := lt_min zero_lt_one (div_pos (sub_pos.mpr h) hK)
    obtain ⟨C, hC, hc⟩ := exists_lt_of_csInf_lt hn
      (show sInf R < P.S + d by rw [hinf]; exact lt_add_of_pos_right _ hd)
    obtain ⟨Q, a, _, H⟩ := hi hC
    have hd' : C - P.S < d := by linarith only [hc]
    have hsmall := hd'.trans_le (min_le_left _ _)
    have hgap := (lt_div_iff hK).mp (hd'.trans_le (min_le_right _ _))
    linarith only [hgap, hk H (by linarith only [hsmall])]
  · intro h
    have hs := lo (sufficient h)
    exact le_antisymm (csInf_le ⟨P.S, hl⟩ hs) (le_csInf ⟨P.S, hs⟩ hl)

/-! ## From the one-request witness to private coins

For a zero-mass branch the coin is zero (real division by zero in Lean).
Attempt n, starting at n = 0, is reached on the branch and after n failures.
The sums below price requests and count outputs separately.
-/

namespace Coins

def Valid (r : X → ℝ) := ∀ j, 0 ≤ r j ∧ r j ≤ 1

theorem split_mass {d b : ℝ} (hd : 0 ≤ d) (hb : d ≤ b) :
    (0 ≤ d / b ∧ d / b ≤ 1) ∧ b * (d / b) = d := by
  rcases (hd.trans hb).eq_or_lt with e | e
  · have h : d = 0 := le_antisymm (hb.trans e.ge) hd
    simp [h]
  · exact ⟨⟨div_nonneg hd e.le, (div_le_one e).mpr hb⟩, mul_div_cancel₀ d e.ne'⟩

def success (Q : Law X) (r : X → ℝ) := ∑ j, Q.q j * r j

def reach (Q : Law X) (r : X → ℝ) (b : ℝ) (n : ℕ) :=
  b * (1 - success Q r) ^ n

/-- Fresh rejection with unconditional demands d, entered with mass sum d.
The first series counts fresh requests, the others count delivered letters.
In particular an empty residual branch never consumes a proposal. -/
theorem rejection (Q : Law X) (d : X → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hd : ∀ j, 0 ≤ d j) (hbound : ∀ j, d j ≤ T * Q.q j) :
    ∃ r : X → ℝ, Valid r ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧
      HasSum (reach Q r (∑ j, d j)) t ∧
      ∀ j, HasSum (fun n => reach Q r (∑ k, d k) n * (Q.q j * r j)) (d j) := by
  let r := fun j => d j / (T * Q.q j)
  have hv : Valid r := fun j => (split_mass (hd j) (hbound j)).1
  have hm (j : X) : T * (Q.q j * r j) = d j := by
    rw [← mul_assoc]
    exact (split_mass (hd j) (hbound j)).2
  have he : T * success Q r = ∑ j, d j := by
    rw [success, mul_sum]
    exact sum_congr rfl fun j _ => hm j
  have hs : success Q r ≤ 1 := by
    rw [← Q.norm]
    exact sum_le_sum fun j _ => mul_le_of_le_one_right (Q.pos j).le (hv j).2
  refine ⟨r, hv, ?_⟩
  rcases (sum_nonneg (s := univ) (fun j _ => hd j)).eq_or_lt with h | h
  · refine ⟨0, le_rfl, hT, ?_, ?_⟩
    · unfold reach
      simp only [← h, zero_mul]
      exact hasSum_zero
    · intro j
      have hz := (sum_eq_zero_iff_of_nonneg (fun k _ => hd k)).mp h.symm j (mem_univ j)
      simp only [reach, ← h, hz, zero_mul]
      exact hasSum_zero
  · have hp : 0 < success Q r := pos_of_mul_pos_right (h.trans_eq he.symm) hT
    have hg := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hs)
      (sub_lt_self 1 hp)).mul_left (∑ j, d j)
    rw [sub_sub_cancel, ← he, mul_inv_cancel_right₀ hp.ne', he] at hg
    refine ⟨T, hT, le_rfl, hg, ?_⟩
    intro j
    have hj := hg.mul_right (Q.q j * r j)
    rw [hm] at hj
    exact hj

/-- e is tossed before reading, k after reading if the first toss fails. -/
def returned (Q : Law X) (e k : X → ℝ) (j : X) :=
  Q.q j * e j + Q.q j * (1 - e j) * k j

def pending (Q : Law X) (e k : X → ℝ) :=
  ∑ j, Q.q j * (1 - e j) * (1 - k j)

/-- Direct implementation, with the order of quantifiers enforcing that
the unread coin e is common. The mean is one plus the fresh tail sum.
The output series supplies exactly the mass missing after first reuse. -/
theorem sample_one (g : X → ℝ) (hg : ∀ j, 0 ≤ g j)
    (hcap : ∀ j, g j ≤ P.give Q j) (hcol : ∀ j, P.M j ≤ C * Q.q j) :
    ∃ e : X → ℝ, Valid e ∧ (∀ j, Q.q j * e j = g j) ∧
      ∀ i, ∃ k r : X → ℝ, Valid k ∧ Valid r ∧
        (∀ j, returned Q e k j = min (P.p i j) (Q.q j)) ∧
        ∃ t : ℝ, 0 ≤ t ∧ 1 + t ≤ C ∧
          HasSum (reach Q r (pending Q e k)) t ∧
          ∀ j, HasSum (fun n => reach Q r (pending Q e k) n * (Q.q j * r j))
            (P.p i j - returned Q e k j) := by
  have hc := budget_one hcol
  let e := fun j => g j / Q.q j
  have hq (j : X) := (hcap j).trans (min_le_right _ _)
  have he (j : X) : Q.q j * e j = g j := (split_mass (hg j) (hq j)).2
  refine ⟨e, fun j => (split_mass (hg j) (hq j)).1, he, ?_⟩
  intro i
  let v := fun j => min (P.p i j) (Q.q j)
  let k := fun j => (v j - g j) / (Q.q j - g j)
  have hv (j : X) : g j ≤ v j :=
    le_min (((hcap j).trans (min_le_left _ _)).trans (P.m_le i j)) (hq j)
  have hk (j : X) := split_mass (sub_nonneg.mpr (hv j))
    (sub_le_sub_right (show v j ≤ Q.q j from min_le_right _ _) (g j))
  have hold (j : X) : returned Q e k j = v j := by
    dsimp only [returned, k]
    rw [mul_sub, mul_one, he, (hk j).2, add_sub_cancel]
  let d := fun j => P.p i j - returned Q e k j
  have hd (j : X) : 0 ≤ d j := by
    dsimp only [d]
    rw [hold]
    exact sub_nonneg.mpr (min_le_left _ _)
  have hcost (j : X) : d j ≤ (C - 1) * Q.q j := by
    dsimp only [d]
    rw [hold]
    dsimp only [v]
    rcases le_total (P.p i j) (Q.q j) with h | h
    · rw [min_eq_left h, sub_self]
      exact mul_nonneg (sub_nonneg.mpr hc) (Q.pos j).le
    · rw [min_eq_right h, sub_mul, one_mul]
      exact sub_le_sub_right ((P.le_M i j).trans (hcol j)) _
  have hp : pending Q e k = ∑ j, d j := by
    calc
      pending Q e k = ∑ j, (Q.q j - returned Q e k j) := by
        apply sum_congr rfl
        intro j _
        unfold returned
        ring
      _ = ∑ j, d j := by simp only [d, sum_sub_distrib, Q.norm, P.norm]
  obtain ⟨r, hr, t, ht, hle, hsum, hout⟩ :=
    rejection Q d (C - 1) (sub_nonneg.mpr hc) hd hcost
  refine ⟨k, r, fun j => (hk j).1, hr, hold, t, ht, by linarith only [hle], ?_⟩
  rw [hp]
  exact ⟨hsum, hout⟩

end Coins

/-! ## The least price at a one-request deadline

Eliminate q from the test in Section 2. The resulting finite maximum also
proves attainment, without a compactness or a sampler-existence assumption.
-/

namespace One

private theorem interpolate (l r : X → ℝ) (hl : ∀ j, 0 < l j) (hlr : ∀ j, l j ≤ r j)
    (hl1 : ∑ j, l j ≤ 1) (hr1 : 1 ≤ ∑ j, r j) :
    ∃ Q : Law X, (∀ j, l j ≤ Q.q j) ∧ (∀ j, Q.q j ≤ r j) := by
  rcases hl1.eq_or_lt with he | he
  · exact ⟨⟨l, hl, he⟩, fun _ => le_rfl, hlr⟩
  let t := (1 - ∑ j, l j) / ((∑ j, r j) - ∑ j, l j)
  have hd := sub_pos.mpr (he.trans_le hr1)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl1) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hr1 _)
  let v := fun j => l j + t * (r j - l j)
  have hv (j : X) : l j ≤ v j :=
    le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.mpr (hlr j)))
  have hn : (∑ j, v j) = 1 := by
    simp only [v, sum_add_distrib, ← mul_sum, sum_sub_distrib, t]
    rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]
  refine ⟨⟨v, fun j => (hl j).trans_le (hv j), hn⟩, hv, ?_⟩
  intro j
  change l j + t * (r j - l j) ≤ r j
  have h := mul_le_of_le_one_left (sub_nonneg.mpr (hlr j)) ht1
  linarith only [h]

private theorem overlap (P : Table I X) (Q : Law X) :
    (∑ j, max (P.m j) (Q.q j)) + (∑ j, P.give Q j) = P.h + 1 := by
  unfold Table.h Table.give
  rw [← Q.norm, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases le_total (P.m j) (Q.q j) with h | h
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · rw [max_eq_left h, min_eq_right h]

def need (P : Table I X) (C : ℝ) (j : X) := max (P.m j) (P.M j / C)

/-- The unavoidable excess above m consumes at most 1 - u. -/
theorem capacity_iff (hc : 0 < C) (hu : u ≤ P.h) :
    C ∈ prices P u Phase.Short ↔
    P.S ≤ C ∧ (∑ j, need P C j) ≤ P.h + 1 - u := by
  constructor
  · rintro ⟨Q, a, ha, H⟩
    refine ⟨H.lower, ?_⟩
    have h (j : X) : need P C j ≤ max (P.m j) (Q.q j) := by
      apply max_le_max le_rfl
      rw [div_le_iff hc, mul_comm]
      exact H.column j
    apply (sum_le_sum fun j _ => h j).trans
    linarith only [overlap P Q, H.first_bound ha.1]
  · rintro ⟨hS, hmax⟩
    let l := fun j => P.M j / C
    have hl (j : X) : 0 < l j := div_pos (P.M_pos j) hc
    have hle (j : X) : l j ≤ need P C j := le_max_right _ _
    have build (Q : Law X) (hQ : ∀ j, l j ≤ Q.q j)
        (hg : u ≤ ∑ j, P.give Q j) : C ∈ prices P u Phase.Short := by
      refine ⟨Q, fixed_one_iff.mpr ⟨?_, hg⟩⟩
      intro j
      rw [mul_comm]
      exact (div_le_iff hc).mp (hQ j)
    rcases le_total (∑ j, need P C j) 1 with h | h
    · let v := fun j => need P C j + (1 - ∑ k, need P C k) * P.optimal.q j
      have hv (j : X) : need P C j ≤ v j :=
        le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (P.optimal.pos j).le)
      have hn : (∑ j, v j) = 1 := by
        simp only [v, sum_add_distrib, ← mul_sum, P.optimal.norm, mul_one, add_sub_cancel]
      let Q : Law X := ⟨v, fun j => (hl j).trans_le ((hle j).trans (hv j)), hn⟩
      apply build Q (fun j => (hle j).trans (hv j))
      apply hu.trans
      exact sum_le_sum fun j _ => le_min le_rfl ((le_max_left _ _).trans (hv j))
    · have hl1 : ∑ j, l j ≤ 1 := by
        dsimp only [l]
        rw [← sum_div, div_le_one hc]
        exact hS
      obtain ⟨Q, hQ, hq⟩ := interpolate l (need P C) hl hle hl1 h
      apply build Q hQ
      have hw : (∑ j, max (P.m j) (Q.q j)) ≤ ∑ j, need P C j :=
        sum_le_sum fun j _ => max_le (le_max_left _ _) (hq j)
      linarith only [overlap P Q, hw, hmax]

/-- The full-unread criterion printed after (6). -/
theorem full_iff (hc : 0 < C) :
    C ∈ prices P P.h Phase.Short ↔ (∑ j, max (P.m j) (P.M j / C)) ≤ 1 := by
  rw [capacity_iff hc le_rfl, add_sub_cancel_left]
  refine and_iff_right_of_imp ?_
  intro h
  have he : (∑ j, P.M j / C) ≤ 1 :=
    (sum_le_sum fun j _ => le_max_right (P.m j) (P.M j / C)).trans h
  rwa [← sum_div, div_le_one hc] at he

private theorem subsets (P : Table I X) (C u : ℝ) :
    (∑ j, need P C j) ≤ P.h + 1 - u ↔
    ∀ B : Finset X, (∑ j ∈ B, (P.M j / C - P.m j)) ≤ 1 - u := by
  have he : (∑ j, (need P C j - P.m j)) = (∑ j, need P C j) - P.h :=
    sum_sub_distrib
  constructor
  · intro h B
    calc
      _ ≤ ∑ j ∈ B, (need P C j - P.m j) :=
        sum_le_sum fun j _ => sub_le_sub_right (le_max_right _ _) _
      _ ≤ ∑ j, (need P C j - P.m j) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
          sub_nonneg.mpr (le_max_left _ _)
      _ ≤ 1 - u := by linarith only [he, h]
  · intro h
    have h' := h (univ.filter (fun j => P.m j ≤ P.M j / C))
    rw [sum_filter] at h'
    have hf (j : X) :
        (if P.m j ≤ P.M j / C then P.M j / C - P.m j else 0) =
        need P C j - P.m j := by
      unfold need
      split
      · rw [max_eq_right ‹_›]
      · rw [max_eq_left (le_of_not_ge ‹_›), sub_self]
    simp_rw [hf] at h'
    linarith only [he, h']

def quote (P : Table I X) (u : ℝ) (B : Finset X) :=
  if B = ∅ then 0 else (∑ j ∈ B, P.M j) / (1 - u + ∑ j ∈ B, P.m j)

def price (P : Table I X) (u : ℝ) :=
  max P.S (univ.sup' univ_nonempty (quote P u))

theorem price_iff (hu : u ≤ P.h) :
    C ∈ prices P u Phase.Short ↔ price P u ≤ C := by
  have h1 : u ≤ 1 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact hu.trans ((sum_le_sum fun j _ => P.m_le i j).trans (P.norm i).le)
  by_cases hc : 0 < C
  · rw [capacity_iff hc hu, subsets, price, max_le_iff, sup'_le_iff]
    apply and_congr_right
    intro _
    simp only [mem_univ, forall_true_left]
    apply forall_congr'
    intro B
    by_cases e : B = ∅
    · simp [quote, e, hc.le, h1]
    · have hp := add_pos_of_nonneg_of_pos (sub_nonneg.mpr h1)
        (sum_pos (fun j _ => P.m_pos j) (nonempty_iff_ne_empty.mpr e))
      rw [quote, if_neg e, sum_sub_distrib, ← sum_div, sub_le_iff_le_add,
        div_le_iff hc, div_le_iff hp, mul_comm]
  · constructor
    · rintro ⟨_, _, _, H⟩
      exact (hc (P.S_pos.trans_le H.lower)).elim
    · intro h
      exact (hc (P.S_pos.trans_le ((le_max_left _ _).trans h))).elim

/-- An attained finite maximum for the entire J = 1 price curve. -/
theorem least (P : Table I X) (hu : u ≤ P.h) :
    IsLeast (prices P u Phase.Short) (price P u) :=
  ⟨(price_iff hu).mpr le_rfl, fun _ h => (price_iff hu).mp h⟩

end One

/-! ## Finite deadlines

Layer n records the actions after n proposals, with layer J still allowed
to read or return. Summing over layers recovers the same pointwise balance.
-/

namespace Layers

variable (x : ℕ → Phase X) (J : ℕ)

def pool : Phase X where
  w A := ∑ n ∈ range (J+1), (x n).w A
  y A j := ∑ n ∈ range (J+1), (x n).y A j
  z A T := ∑ n ∈ range (J+1), (x n).z A T

theorem balance (Q : Law X)
    (start : ∀ B, (x 0).w B + (x 0).terminal B = if B = ∅ then 1 else 0)
    (step : ∀ n < J, ∀ B, (x (n+1)).w B + (x (n+1)).terminal B = (x n).incoming Q B)
    (stop : ∀ A, (x J).w A = 0) : (pool x J).Balance Q := by
  intro B
  have ht : (pool x J).terminal B = ∑ n ∈ range (J+1), (x n).terminal B := by
    simp only [Phase.terminal, pool, sum_add_distrib]
    exact congrArg₂ (· + ·) sum_comm sum_comm
  have hi : (pool x J).incoming Q B = ∑ n ∈ range (J+1), (x n).incoming Q B := by
    simp only [Phase.incoming, pool, sum_mul]
    exact sum_comm
  have hw : (pool x J).w B = ∑ n ∈ range (J+1), (x n).w B := rfl
  have he : (∑ n ∈ range J, ((x (n+1)).w B + (x (n+1)).terminal B)) =
      ∑ n ∈ range J, (x n).incoming Q B :=
    sum_congr rfl fun n hn => step n (mem_range.mp hn) B
  have hz : (x J).incoming Q B = 0 := by simp [Phase.incoming, stop]
  rw [ht, hi, hw, ← sum_add_distrib, sum_range_succ', he, start, sum_range_succ,
    hz, add_zero, add_comm]

/-- In the layered representation w at (1,{j}) is exactly Pr(E_j) in
Section 2. Compare (7). The pointwise budget does not assume it is zero. -/
theorem second_price (hJ : 1 ≤ J)
    (hn : ∀ n ≤ J, ∀ A, 0 ≤ (x n).w A) (H : Fits P Q (pool x J) C u) (j : X) :
    (x 1).w {j} * Q.q j ≤ C * Q.q j - P.M j := by
  have hw : (x 1).w {j} ≤ (pool x J).w {j} :=
    single_le_sum (s := range (J+1)) (f := fun n => (x n).w {j})
      (fun n h => hn n (Nat.le_of_lt_succ (mem_range.mp h)) {j})
      (mem_range.mpr (Nat.lt_succ_of_le hJ))
  exact (mul_le_mul_of_nonneg_right hw (Q.pos j).le).trans (H.state_price (mem_singleton_self j))

end Layers


end TightDraw
end

#print axioms TightDraw.Phase.incoming_eq
#print axioms TightDraw.Phase.balance_iff_flow
#print axioms TightDraw.Fits.hit_identity
#print axioms TightDraw.Fits.duplicate_price
#print axioms TightDraw.Fits.lower
#print axioms TightDraw.Fits.tight_law
#print axioms TightDraw.Fits.no_second
#print axioms TightDraw.Fits.tight_unread
#print axioms TightDraw.Fits.later_price
#print axioms TightDraw.Fits.near
#print axioms TightDraw.first_fits
#print axioms TightDraw.exact_give
#print axioms TightDraw.fixed_one_iff
#print axioms TightDraw.sufficient
#print axioms TightDraw.tight_iff
#print axioms TightDraw.uniform_near
#print axioms TightDraw.infimum_iff
#print axioms TightDraw.Coins.rejection
#print axioms TightDraw.Coins.sample_one
#print axioms TightDraw.One.capacity_iff
#print axioms TightDraw.One.full_iff
#print axioms TightDraw.One.price_iff
#print axioms TightDraw.One.least
#print axioms TightDraw.Layers.balance
#print axioms TightDraw.Layers.second_price
