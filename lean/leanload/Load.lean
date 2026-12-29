import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum

/-!
# The component step of the two-level capacity bound

Parents are vertices. Two parents are linked in one step when they touch a
common input. Repeated edges have no effect on reachability. The second part
constructs these incidences from individual positive child maxima.

* `decompose` and `certify` give the partition and its inequalities.
* `Certificate.statistics` computes the weighted quantities for averaging.
* `realize` and `eight_capacity` attain the discrete bounds.
* `raw_counterexample` tests the missing baseline in an unshifted ratio.
-/

open Finset
open scoped BigOperators Classical

noncomputable section
namespace Load

section Graph

variable {P I : Type*} [Fintype P] [DecidableEq P] [DecidableEq I]
variable (s : P → Finset I)

/-- Alternating walks, written two edges at a time. A parent can be isolated. -/
inductive Linked (p : P) : P → Prop
  | start : Linked p p
  | step {q r : P} {i : I} : Linked p q → i ∈ s q → i ∈ s r → Linked p r

variable {s} {p q r : P}

theorem Linked.trans (h : Linked s p q) (k : Linked s q r) : Linked s p r := by
  induction k with
  | start => exact h
  | step _ hi hj ih => exact .step ih hi hj

theorem Linked.symm (h : Linked s p q) : Linked s q p := by
  induction h with
  | start => exact .start
  | step _ hi hj ih => exact Linked.trans (.step .start hj hi) ih

variable (s)

/-- Exactly the parents reachable from a given parent. -/
def component (p : P) : Finset P := univ.filter (Linked s p)

def blocks : Finset (Finset P) := univ.image (component s)

@[simp] theorem mem_component : q ∈ component s p ↔ Linked s p q := by
  simp [component]

theorem component_eq (h : Linked s p q) : component s p = component s q := by
  ext r
  rw [mem_component, mem_component]
  exact ⟨h.symm.trans, h.trans⟩

theorem block_nonempty {C : Finset P} (hC : C ∈ blocks s) : C.Nonempty := by
  obtain ⟨p, _, rfl⟩ := mem_image.mp hC
  exact ⟨p, (mem_component s).mpr .start⟩

/-- Every member generates the entire block, including for singleton blocks. -/
theorem block_eq {C : Finset P} (hC : C ∈ blocks s) (hp : p ∈ C) :
    C = component s p := by
  obtain ⟨q, _, rfl⟩ := mem_image.mp hC
  exact component_eq s ((mem_component s).mp hp)

theorem cover : (blocks s).biUnion id = univ := by
  refine eq_univ_of_forall fun p => mem_biUnion.mpr ?_
  exact ⟨component s p, mem_image_of_mem _ (mem_univ p), (mem_component s).mpr .start⟩

theorem parents_disjoint (C : Finset P) (hC : C ∈ blocks s)
    (D : Finset P) (hD : D ∈ blocks s) (hne : C ≠ D) : Disjoint C D := by
  refine disjoint_left.mpr fun p hp hq => hne ?_
  exact (block_eq s hC hp).trans (block_eq s hD hq).symm

theorem inputs_disjoint (C : Finset P) (hC : C ∈ blocks s)
    (D : Finset P) (hD : D ∈ blocks s) (hne : C ≠ D) :
    Disjoint (C.biUnion s) (D.biUnion s) := by
  refine disjoint_left.mpr fun i hi hj => hne ?_
  obtain ⟨p, hp, hip⟩ := mem_biUnion.mp hi
  obtain ⟨q, hq, hiq⟩ := mem_biUnion.mp hj
  exact (block_eq s hC hp).trans
    ((component_eq s (.step .start hip hiq)).trans (block_eq s hD hq).symm)

theorem total_parents : ∑ C ∈ blocks s, C.card = Fintype.card P := by
  have h := card_biUnion (s := blocks s) (t := id) (parents_disjoint s)
  rw [cover, card_univ] at h
  exact h.symm

theorem total_inputs [Fintype I] :
    ∑ C ∈ blocks s, (C.biUnion s).card ≤ Fintype.card I := by
  have h := card_biUnion (s := blocks s) (t := fun C : Finset P => C.biUnion s)
    (inputs_disjoint s)
  exact le_trans (le_of_eq h.symm) (card_le_univ _)

/-- Start at a root and maximize the size of a set paying for all its vertices.
Any walk that leaves this set would pay for the next parent with a repeated
input. This proves the edge bound for the actual component of the root. -/
theorem edge_bound {C : Finset P} (hC : C ∈ blocks s) :
    (C.biUnion s).card + C.card ≤ (∑ p ∈ C, (s p).card) + 1 := by
  obtain ⟨p, _, rfl⟩ := mem_image.mp hC
  let candidates := (component s p).powerset.filter fun T =>
    p ∈ T ∧ (T.biUnion s).card + T.card ≤ (∑ q ∈ T, (s q).card) + 1
  have hroot : p ∈ component s p := (mem_component s).mpr .start
  have hinit : candidates.Nonempty := ⟨{p}, by simp [candidates, hroot, Linked.start]⟩
  obtain ⟨T, hT, hmax⟩ := exists_max_image candidates card hinit
  obtain ⟨hsub, hp, hbound⟩ := mem_filter.mp hT
  have hTC := mem_powerset.mp hsub
  have hall : component s p ⊆ T := by
    intro q hq
    have hw := (mem_component s).mp hq
    clear hq
    induction hw with
    | start => exact hp
    | @step q r i hw hi hj ih =>
      by_contra hr
      have hrC : r ∈ component s p := (mem_component s).mpr (.step hw hi hj)
      have hbig : insert r T ∈ candidates := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hrC hTC),
          mem_insert_of_mem hp, ?_⟩
        rw [biUnion_insert, card_insert_of_not_mem hr, sum_insert hr]
        have hcount := card_union_add_card_inter (s r) (T.biUnion s)
        have hpos : 0 < (s r ∩ T.biUnion s).card :=
          card_pos.mpr ⟨i, mem_inter.mpr ⟨hj, mem_biUnion.mpr ⟨q, ih, hi⟩⟩⟩
        omega
      have hle := hmax _ hbig
      rw [card_insert_of_not_mem hr] at hle
      omega
  rw [Subset.antisymm hall hTC]
  exact hbound

theorem input_bound {b : ℕ} (hb : ∀ p, (s p).card ≤ b)
    {C : Finset P} (hC : C ∈ blocks s) :
    (C.biUnion s).card ≤ (b - 1) * C.card + 1 := by
  have hs : (∑ p ∈ C, (s p).card) ≤ (b - 1 + 1) * C.card := by
    calc
      _ ≤ ∑ _p ∈ C, (b - 1 + 1) := sum_le_sum fun p _ => (hb p).trans (by omega)
      _ = _ := by simp [mul_comm]
  rw [add_mul, one_mul] at hs
  have he := edge_bound s hC
  omega

end Graph

/-- The integer obstruction with an arbitrary natural baseline per parent. -/
theorem ratio_gap {a c t d : ℕ} (hc : 0 < c) (hd : 0 < d) (ha : a ≤ t * c + 1) :
    (a : ℝ) / c ≤ t + 1 / ((d : ℝ) + 1) ∨
      (t : ℝ) + 1 / d ≤ (a : ℝ) / c := by
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  by_cases h : a ≤ t * c
  · left
    have hle : (a : ℝ) / c ≤ t := (div_le_iff hc').mpr (by exact_mod_cast h)
    exact hle.trans (le_add_of_nonneg_right
      (one_div_nonneg.mpr (add_pos hd' zero_lt_one).le))
  have he : (a : ℝ) = t * (c : ℝ) + 1 := by
    exact_mod_cast (show a = t * c + 1 by omega)
  rw [he, add_div, mul_div_cancel_right₀ _ hc'.ne']
  rcases le_or_lt c d with hcd | hdc
  · exact Or.inr (add_le_add_left (one_div_le_one_div_of_le hc' (by exact_mod_cast hcd)) _)
  · left
    have hle : (d : ℝ) + 1 ≤ c := by exact_mod_cast Nat.succ_le_of_lt hdc
    exact add_le_add_left (one_div_le_one_div_of_le (add_pos hd' zero_lt_one) hle) _

/-- Equivalently, only the surplus per parent avoids the *unshifted* gap. -/
theorem surplus_gap {a c t d : ℕ} (hc : 0 < c) (hd : 0 < d) (ha : a ≤ t * c + 1) :
    ¬ (1 / ((d : ℝ) + 1) < (a : ℝ) / c - t ∧ (a : ℝ) / c - t < 1 / d) := by
  rintro ⟨hl, hh⟩
  rcases ratio_gap hc hd ha with h | h
  · exact (not_lt_of_ge h) (by rw [add_comm]; exact lt_sub_iff_add_lt.mp hl)
  · exact (not_lt_of_ge h) (by rw [add_comm]; exact sub_lt_iff_lt_add.mp hh)

section Residuals

variable {m N b : ℕ}

/-- Input, parent, child. All children of a parent have distinct indices. -/
abbrev Table (m N b : ℕ) := Fin m → Fin N → Fin b → ℝ

structure Rows (X : Table m N b) : Prop where
  nonneg : ∀ i p k, 0 ≤ X i p k
  unit : ∀ i, ∑ p, ∑ k, X i p k = 1

variable (X : Table m N b)

/-- Adjoining zero makes the empty family total. For nonempty admissible
tables the maximum is attained by an actual input, even on a zero column. -/
def values (p : Fin N) (k : Fin b) : Finset ℝ :=
  insert 0 (univ.image fun i => X i p k)

def peak (p : Fin N) (k : Fin b) : ℝ :=
  (values X p k).max' (insert_nonempty _ _)

def loadAt (p : Fin N) : ℝ := ∑ k, peak X p k

theorem peak_nonneg (p : Fin N) (k : Fin b) : 0 ≤ peak X p k :=
  le_max' (values X p k) 0 (mem_insert_self _ _)

theorem entry_le_peak (i : Fin m) (p : Fin N) (k : Fin b) :
    X i p k ≤ peak X p k :=
  le_max' (values X p k) _ (mem_insert_of_mem (mem_image_of_mem (fun j => X j p k) (mem_univ i)))

theorem peak_cases (p : Fin N) (k : Fin b) :
    peak X p k = 0 ∨ ∃ i, X i p k = peak X p k := by
  have h : peak X p k ∈ values X p k := max'_mem _ _
  simpa only [values, mem_insert, mem_image, mem_univ, true_and] using h

theorem peak_attained (h : Rows X) (hm : 0 < m) (p : Fin N) (k : Fin b) :
    ∃ i, X i p k = peak X p k := by
  rcases peak_cases X p k with hz | hj
  · exact ⟨⟨0, hm⟩, le_antisymm (entry_le_peak X _ _ _) (hz.symm ▸ h.nonneg _ _ _)⟩
  · exact hj

/-- Tie breaking can be arbitrary. There is no input to choose at zero. -/
structure Owners where
  pick : ∀ p k, 0 < peak X p k → Fin m
  wins : ∀ p k h, X (pick p k h) p k = peak X p k

theorem owners_exist : Nonempty (Owners X) := by
  have hit : ∀ p k, 0 < peak X p k → ∃ i, X i p k = peak X p k := by
    intro p k h
    exact (peak_cases X p k).resolve_left h.ne'
  exact ⟨⟨fun p k h => (hit p k h).choose, fun p k h => (hit p k h).choose_spec⟩⟩

def active (p : Fin N) : Finset (Fin b) := univ.filter fun k => 0 < peak X p k

variable {X} (o : Owners X)

theorem active_pos {p : Fin N} {k : Fin b} (hk : k ∈ active X p) :
    0 < peak X p k := by simpa [active] using hk

/-- The distinct input neighbors of one parent. -/
def neighbors (p : Fin N) : Finset (Fin m) :=
  (active X p).attach.image fun k => o.pick p k.val (active_pos k.property)

theorem mem_neighbors {i : Fin m} {p : Fin N} :
    i ∈ neighbors o p ↔ ∃ k h, o.pick p k h = i := by
  constructor
  · intro h
    obtain ⟨k, _, he⟩ := mem_image.mp h
    exact ⟨k.val, (active_pos k.property), he⟩
  · rintro ⟨k, hk, he⟩
    let a : {k // k ∈ active X p} := ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩
    exact mem_image.mpr ⟨a, mem_attach _ a, he⟩

theorem degree_bound (p : Fin N) : (neighbors o p).card ≤ b := by
  unfold neighbors
  refine card_image_le.trans ?_
  rw [card_attach]
  simpa using card_le_univ (active X p)

def used (C : Finset (Fin N)) : Finset (Fin m) := C.biUnion (neighbors o)

/-- A single child contributes its entire positive weight to its owner. -/
def charge (i : Fin m) (p : Fin N) (k : Fin b) : ℝ :=
  if h : 0 < peak X p k then (if o.pick p k h = i then peak X p k else 0) else 0

theorem charge_le (h : Rows X) (i : Fin m) (p : Fin N) (k : Fin b) :
    charge o i p k ≤ X i p k := by
  unfold charge
  split
  · rename_i hk
    split
    · rename_i he
      rw [← he, o.wins]
    · exact h.nonneg i p k
  · exact h.nonneg i p k

/-- The bound includes parallel edges, even when restricted to a parent subset. -/
theorem incident_bound (h : Rows X) (i : Fin m) (C : Finset (Fin N)) :
    ∑ p ∈ C, ∑ k, charge o i p k ≤ 1 := by
  calc
    _ ≤ ∑ p ∈ C, ∑ k, X i p k :=
      sum_le_sum fun p _ => sum_le_sum fun k _ => charge_le o h i p k
    _ ≤ ∑ p, ∑ k, X i p k := sum_le_sum_of_subset_of_nonneg (subset_univ C)
      (fun p _ _ => sum_nonneg fun k _ => h.nonneg i p k)
    _ = 1 := h.unit i

theorem column_charge {C : Finset (Fin N)} {p : Fin N} (hp : p ∈ C) (k : Fin b) :
    ∑ i ∈ used o C, charge o i p k = peak X p k := by
  by_cases hk : 0 < peak X p k
  · have hi : o.pick p k hk ∈ used o C :=
      mem_biUnion.mpr ⟨p, hp, (mem_neighbors o).mpr ⟨k, hk, rfl⟩⟩
    simp [charge, hk, hi]
  · have hz := le_antisymm (le_of_not_gt hk) (peak_nonneg X p k)
    simp [charge, hz]

/-- The mass inequality works even for sets that are not components. -/
theorem mass_bound (h : Rows X) (C : Finset (Fin N)) :
    ∑ p ∈ C, loadAt X p ≤ ((used o C).card : ℝ) := by
  calc
    _ = ∑ p ∈ C, ∑ k, ∑ i ∈ used o C, charge o i p k :=
      sum_congr rfl fun p hp => sum_congr rfl fun k _ => (column_charge o hp k).symm
    _ = ∑ p ∈ C, ∑ i ∈ used o C, ∑ k, charge o i p k :=
      sum_congr rfl fun p _ => sum_comm
    _ = ∑ i ∈ used o C, ∑ p ∈ C, ∑ k, charge o i p k := sum_comm
    _ ≤ ∑ _i ∈ used o C, (1 : ℝ) := sum_le_sum fun i _ => incident_bound o h i C
    _ = _ := by simp

/-- The complete discrete certificate, without a change in the residual table.
The input set of a block is computed from its edges. -/
structure Certificate (B : Finset (Finset (Fin N))) : Prop where
  covers : B.biUnion id = univ
  separate : ∀ C ∈ B, ∀ D ∈ B, C ≠ D → Disjoint C D
  connected : ∀ C ∈ B, ∀ p ∈ C, ∀ q, q ∈ C ↔ Linked (neighbors o) p q
  positive : ∀ C ∈ B, 0 < C.card
  different : ∀ C ∈ B, ∀ D ∈ B, C ≠ D → Disjoint (used o C) (used o D)
  count : ∑ C ∈ B, C.card = N
  budget : ∑ C ∈ B, (used o C).card ≤ m
  mass : ∀ C ∈ B, ∑ p ∈ C, loadAt X p ≤ ((used o C).card : ℝ)
  cap : ∀ C ∈ B, (used o C).card ≤ (b - 1) * C.card + 1
  gap : ∀ C ∈ B, ∀ d : ℕ, 0 < d →
    ((used o C).card : ℝ) / C.card ≤ ((b - 1 : ℕ) : ℝ) + 1 / ((d : ℝ) + 1) ∨
    ((b - 1 : ℕ) : ℝ) + 1 / d ≤ ((used o C).card : ℝ) / C.card

/-- Every permitted tie choice works. No numerical range conditions on N, b, m. -/
theorem certify (h : Rows X) : Certificate o (blocks (neighbors o)) where
  covers := cover _
  separate := parents_disjoint _
  connected := by
    intro C hC p hp q
    rw [block_eq _ hC hp, mem_component]
  positive := fun _ hC => card_pos.mpr (block_nonempty _ hC)
  different := inputs_disjoint _
  count := (total_parents _).trans (Fintype.card_fin _)
  budget := (total_inputs (neighbors o)).trans_eq (Fintype.card_fin _)
  mass := fun C _ => mass_bound o h C
  cap := fun _ hC => input_bound _ (degree_bound o) hC
  gap := fun _ hC _ hd => ratio_gap (card_pos.mpr (block_nonempty _ hC)) hd
    (input_bound _ (degree_bound o) hC)

/-- Existence from just a nonnegative row-normalized real array. -/
theorem decompose (h : Rows X) :
    ∃ o : Owners X, ∃ B, Certificate o B := by
  obtain ⟨w⟩ := owners_exist X
  exact ⟨w, _, certify w h⟩

variable {o} {B : Finset (Finset (Fin N))}

/-- Summing any parent statistic over these blocks preserves its total. -/
theorem Certificate.regroup (H : Certificate o B) (f : Fin N → ℝ) :
    ∑ C ∈ B, ∑ p ∈ C, f p = ∑ p, f p := by
  have hd : (B : Set (Finset (Fin N))).PairwiseDisjoint id :=
    fun C hC D hD hne => H.separate C hC D hD hne
  have he := sum_biUnion (s := B) (t := id) (f := f) hd
  rw [H.covers] at he
  exact he.symm

/-- Use the real subtraction of the chapter for positive branching factors. -/
theorem Certificate.chapter_gap (H : Certificate o B) (hb : 1 ≤ b)
    {C : Finset (Fin N)} (hC : C ∈ B) {d : ℕ} (hd : 0 < d) :
    ¬ ((b : ℝ) - 1 + 1 / ((d : ℝ) + 1) < ((used o C).card : ℝ) / C.card ∧
      ((used o C).card : ℝ) / C.card < (b : ℝ) - 1 + 1 / d) := by
  have hgap := H.gap C hC d hd
  rw [Nat.cast_sub hb, Nat.cast_one] at hgap
  rintro ⟨hl, hh⟩
  exact hgap.elim (not_le.mpr hl) (not_le.mpr hh)

/-- The mass of one input under one parent never exceeds its row budget. -/
theorem Rows.branch (h : Rows X) (i : Fin m) (p : Fin N) :
    ∑ k, X i p k ≤ 1 := by
  rw [← h.unit i]
  exact single_le_sum (fun q _ => sum_nonneg fun k _ => h.nonneg i q k) (mem_univ p)

/-- The real weights and both coordinates passed to the averaging argument.
The last comparison is the direction needed for a decreasing cost. -/
theorem Certificate.statistics (H : Certificate o B) (hb : 1 ≤ b) {d : ℕ} (hd : 0 < d)
    {r : ℝ} {y : Fin N → ℝ} (hy : ∀ p, 0 ≤ y p) (hr : ∑ p, y p = r) :
    let w := fun C : Finset (Fin N) => (C.card : ℝ)
    let x := fun C => (∑ p ∈ C, y p) / w C
    let z := fun C => ((used o C).card : ℝ) / w C
    (∀ C ∈ B, 0 ≤ w C) ∧ (∀ C ∈ B, 0 ≤ x C) ∧ (∀ C ∈ B, 0 ≤ z C) ∧
    (∀ C ∈ B, z C ≤ (b : ℝ) - 1 + 1 / ((d : ℝ) + 1) ∨
      (b : ℝ) - 1 + 1 / d ≤ z C) ∧
    (∑ C ∈ B, w C) = N ∧ (∑ C ∈ B, w C * x C) = r ∧
    (∑ C ∈ B, w C * z C) ≤ m ∧
    ∀ C ∈ B, (∑ p ∈ C, loadAt X p) / w C ≤ z C := by
  intro w x z
  have hp (C) (hC : C ∈ B) : 0 < w C := by
    change 0 < (C.card : ℝ)
    exact_mod_cast H.positive C hC
  have cancel (C) (hC : C ∈ B) (a : ℝ) : w C * (a / w C) = a := by
    rw [mul_comm, div_mul_cancel₀ _ (hp C hC).ne']
  refine ⟨fun C hC => (hp C hC).le,
    fun C hC => div_nonneg (sum_nonneg fun p _ => hy p) (hp C hC).le,
    fun C hC => div_nonneg (Nat.cast_nonneg _) (hp C hC).le, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    have h := H.gap C hC d hd
    rw [Nat.cast_sub hb, Nat.cast_one] at h
    exact h
  · change (∑ C ∈ B, (C.card : ℝ)) = (N : ℝ)
    exact_mod_cast H.count
  · calc
      _ = ∑ C ∈ B, ∑ p ∈ C, y p := sum_congr rfl fun C hC => cancel C hC _
      _ = r := (H.regroup y).trans hr
  · calc
      _ = ∑ C ∈ B, ((used o C).card : ℝ) := sum_congr rfl fun C hC => cancel C hC _
      _ ≤ m := by exact_mod_cast H.budget
  · intro C hC
    exact div_le_div_of_nonneg_right (H.mass C hC) (hp C hC).le

end Residuals

section Construction

variable {m N s t : ℕ}

/-- One private input per (parent, private child) and one per group. -/
abbrev Label (N t s : ℕ) := (Fin N × Fin t) ⊕ Fin s

def numbering (hm : m = t * N + s) : Fin m ≃ Label N t s :=
  (finCongr (show m = N * t + s by rw [hm, mul_comm])).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)))

theorem private_index (hm : m = t * N + s) (p : Fin N) (j : Fin t) :
    ((numbering hm).symm (.inl (p, j))).val = j.val + t * p.val := rfl

theorem shared_index (hm : m = t * N + s) (j : Fin s) :
    ((numbering hm).symm (.inr j)).val = N * t + j.val := rfl

variable (g : Fin N → Fin s) (e : Fin m ≃ Label N t s)

def group (j : Fin s) : Finset (Fin N) := univ.filter fun p => g p = j

@[simp] theorem mem_group {p : Fin N} {j : Fin s} : p ∈ group g j ↔ g p = j := by
  simp [group]

theorem group_pos (p : Fin N) : 0 < (group g (g p)).card :=
  card_pos.mpr ⟨p, (mem_group g).mpr rfl⟩

/-- Child zero is shared, the successors are private. -/
def label (p : Fin N) (k : Fin (t + 1)) : Label N t s :=
  Fin.cases (.inr (g p)) (fun j => .inl (p, j)) k

def weight (p : Fin N) (k : Fin (t + 1)) : ℝ :=
  Fin.cases (1 / ((group g (g p)).card : ℝ)) (fun _ => 1) k

theorem weight_pos (p : Fin N) (k : Fin (t + 1)) : 0 < weight g p k := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [weight, Fin.cases_zero]
    exact one_div_pos.mpr (by exact_mod_cast group_pos g p)
  · simp [weight]

def atoms : Table m N (t + 1) := fun i p k =>
  if e i = label g p k then weight g p k else 0

theorem private_atom (p : Fin N) (j : Fin t) (q : Fin N) (k : Fin (t + 1)) :
    atoms g e (e.symm (.inl (p, j))) q k =
      if q = p ∧ k = j.succ then 1 else 0 := by
  refine Fin.cases ?_ (fun l => ?_) k
  · simp [atoms, label, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
  · simp [atoms, label, weight, eq_comm]

theorem shared_atom (j : Fin s) (p : Fin N) (k : Fin (t + 1)) :
    atoms g e (e.symm (.inr j)) p k =
      if g p = j ∧ k = 0 then 1 / ((group g j).card : ℝ) else 0 := by
  refine Fin.cases ?_ (fun l => ?_) k
  · by_cases hj : g p = j
    · simp [atoms, label, weight, hj]
    · simp [atoms, label, Ne.symm hj, hj]
  · simp [atoms, label, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

theorem rows_atoms (hg : Function.Surjective g) : Rows (atoms g e) where
  nonneg := by
    intro i p k
    unfold atoms
    split
    · exact (weight_pos g p k).le
    · exact le_rfl
  unit := by
    intro i
    obtain ⟨a, rfl⟩ := e.symm.surjective i
    rcases a with ⟨p, j⟩ | j
    · simp [private_atom, ite_and]
    · obtain ⟨p, rfl⟩ := hg j
      have hpos : (0 : ℝ) < (group g (g p)).card := by exact_mod_cast group_pos g p
      simp only [shared_atom, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq',
        mem_univ, if_true]
      rw [← sum_filter]
      change (∑ _q ∈ group g (g p), 1 / ((group g (g p)).card : ℝ)) = 1
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_self hpos.ne']

/-- A private or shared label owns its entire column. -/
theorem peak_atoms (p : Fin N) (k : Fin (t + 1)) :
    peak (atoms g e) p k = weight g p k := by
  have hpos := weight_pos g p k
  apply le_antisymm
  · rcases peak_cases (atoms g e) p k with hz | ⟨i, hi⟩
    · exact hz.le.trans hpos.le
    · rw [← hi, atoms]
      split
      · exact le_rfl
      · exact hpos.le
  · have h := entry_le_peak (atoms g e) (e.symm (label g p k)) p k
    simpa only [atoms, Equiv.apply_symm_apply, if_true] using h

theorem load_atoms (p : Fin N) :
    loadAt (atoms g e) p = (t : ℝ) + 1 / ((group g (g p)).card : ℝ) := by
  unfold loadAt
  rw [Fin.sum_univ_succ]
  simp [peak_atoms, weight, add_comm]

theorem owner_label (o : Owners (atoms g e)) (p : Fin N) (k : Fin (t + 1))
    (h : 0 < peak (atoms g e) p k) : e (o.pick p k h) = label g p k := by
  by_contra hn
  have hw := o.wins p k h
  rw [atoms, if_neg hn] at hw
  exact h.ne hw

theorem neighbor_label (o : Owners (atoms g e)) (p : Fin N) (i : Fin m) :
    i ∈ neighbors o p ↔ ∃ k : Fin (t + 1), e i = label g p k := by
  rw [mem_neighbors]
  constructor
  · rintro ⟨k, h, rfl⟩
    exact ⟨k, owner_label g e o p k h⟩
  · rintro ⟨k, he⟩
    have h : 0 < peak (atoms g e) p k := (peak_atoms g e p k).symm ▸ weight_pos g p k
    exact ⟨k, h, e.injective ((owner_label g e o p k h).trans he.symm)⟩

def labelGroup : Label N t s → Fin s := Sum.elim (fun a => g a.1) id

theorem neighbor_group (o : Owners (atoms g e)) {p : Fin N} {i : Fin m}
    (hi : i ∈ neighbors o p) : labelGroup g (e i) = g p := by
  obtain ⟨k, hk⟩ := (neighbor_label g e o p i).mp hi
  rw [hk]
  refine Fin.cases ?_ (fun _ => ?_) k <;> simp [labelGroup, label]

/-- Each fiber, and only that fiber, is a connected block. -/
theorem component_atoms (o : Owners (atoms g e)) (p : Fin N) :
    component (neighbors o) p = group g (g p) := by
  ext q
  rw [mem_component, mem_group]
  constructor
  · intro h
    induction h with
    | start => rfl
    | step _ hi hj ih =>
      exact (neighbor_group g e o hj).symm.trans ((neighbor_group g e o hi).trans ih)
  · intro he
    have hn (r : Fin N) (hr : g r = g p) : e.symm (.inr (g p)) ∈ neighbors o r := by
      apply (neighbor_label g e o r _).mpr
      exact ⟨0, by simp [label, hr]⟩
    exact .step .start (hn p rfl) (hn q he)

theorem group_block (hg : Function.Surjective g) (o : Owners (atoms g e)) (j : Fin s) :
    group g j ∈ blocks (neighbors o) := by
  obtain ⟨p, rfl⟩ := hg j
  exact mem_image.mpr ⟨p, mem_univ _, component_atoms g e o p⟩

theorem group_load (hg : Function.Surjective g) (j : Fin s) :
    ∑ p ∈ group g j, loadAt (atoms g e) p = (t : ℝ) * (group g j).card + 1 := by
  obtain ⟨p, rfl⟩ := hg j
  have hc : 0 < ((group g (g p)).card : ℝ) := by exact_mod_cast group_pos g p
  calc
    _ = ∑ _q ∈ group g (g p), ((t : ℝ) + 1 / ((group g (g p)).card : ℝ)) := by
      refine sum_congr rfl fun q hq => ?_
      rw [load_atoms, (mem_group g).mp hq]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, mul_add, ← mul_div_assoc, mul_one, div_self hc.ne', mul_comm]

/-- Every group saturates both the combinatorial cap and the mass bound. -/
theorem group_tight (hg : Function.Surjective g) (o : Owners (atoms g e)) (j : Fin s) :
    (used o (group g j)).card = t * (group g j).card + 1 ∧
    ∑ p ∈ group g j, loadAt (atoms g e) p = ((used o (group g j)).card : ℝ) := by
  have H := certify o (rows_atoms g e hg)
  have hB := group_block g e hg o j
  have hi := H.cap _ hB
  have lo := H.mass _ hB
  rw [group_load g e hg j] at lo
  have he : (used o (group g j)).card = t * (group g j).card + 1 :=
    le_antisymm hi (by exact_mod_cast lo)
  exact ⟨he, by rw [he, group_load g e hg j]; push_cast; rfl⟩

/-- The three witnesses used on paths through the two reporting levels. -/
structure Witnesses {b : ℕ} (X : Table m N b) : Prop where
  outside : ∀ p, ∃ i, (∑ k, X i p k) = 0
  avoid : ∀ p k, ∃ i, (∑ l, X i p l) = 1 ∧ X i p k = 0
  unique : ∀ p k, 0 < peak X p k ∧
    ∃ i, X i p k = peak X p k ∧ ∀ j, j ≠ i → X j p k = 0

theorem witnesses_atoms (hN : 2 ≤ N) (ht : 2 ≤ t) : Witnesses (atoms g e) where
  outside := by
    intro p
    obtain ⟨q, hq⟩ : ∃ q : Fin N, q ≠ p := by
      by_cases h : p.val = 0
      · exact ⟨⟨1, by omega⟩, fun he => by simp [← he] at h⟩
      · exact ⟨⟨0, by omega⟩, fun he => h (congrArg Fin.val he.symm)⟩
    exact ⟨e.symm (.inl (q, ⟨0, by omega⟩)), by simp [private_atom, Ne.symm hq]⟩
  avoid := by
    intro p k
    obtain ⟨j, hj⟩ : ∃ j : Fin t, k ≠ j.succ := by
      by_cases h : k.val = 1
      · exact ⟨⟨1, by omega⟩, fun he => by simp [he] at h⟩
      · exact ⟨⟨0, by omega⟩, fun he => h (congrArg Fin.val he)⟩
    exact ⟨e.symm (.inl (p, j)), by simp [private_atom], by simp [private_atom, hj]⟩
  unique := by
    intro p k
    rw [peak_atoms]
    refine ⟨weight_pos g p k, e.symm (label g p k), by simp [atoms], ?_⟩
    intro j hj
    have hn : e j ≠ label g p k := by
      intro he
      exact hj (e.injective (by rw [he, Equiv.apply_symm_apply]))
    exact if_neg hn

theorem load_pos (p : Fin N) : 0 < loadAt (atoms g e) p := by
  rw [load_atoms]
  have hc : (0 : ℝ) < (group g (g p)).card := by exact_mod_cast group_pos g p
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg t) (one_div_pos.mpr hc)

/-- Proportional common mass, including a zero parent mass. -/
def splitMass {b : ℕ} (X : Table m N b) (x : Fin N → ℝ) (p : Fin N) (k : Fin b) :=
  x p * peak X p k / loadAt X p

structure Proportional {b : ℕ} (X : Table m N b) (x : Fin N → ℝ) : Prop where
  nonneg : ∀ p k, 0 ≤ splitMass X x p k
  sums : ∀ p, ∑ k, splitMass X x p k = x p
  ratio : ∀ p k, splitMass X x p k * loadAt X p = x p * peak X p k

theorem split_atoms {x : Fin N → ℝ} (hx : ∀ p, 0 ≤ x p) :
    Proportional (atoms g e) x where
  nonneg := fun p k => div_nonneg (mul_nonneg (hx p) (peak_nonneg _ _ _)) (load_pos g e p).le
  sums := by
    intro p
    unfold splitMass
    rw [← sum_div, ← mul_sum]
    exact mul_div_cancel_right₀ _ (load_pos g e p).ne'
  ratio := fun p _ => div_mul_cancel₀ _ (load_pos g e p).ne'

end Construction

section Sizes

variable {N s d l : ℕ}

/-- The sizes of the fibers can be prescribed exactly. -/
theorem prescribe (w : Fin s → ℕ) (hw : ∀ j, 0 < w j) (hN : N = ∑ j, w j) :
    ∃ g : Fin N → Fin s, Function.Surjective g ∧ ∀ j, (group g j).card = w j := by
  let e : Fin N ≃ (Σ j, Fin (w j)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hN])
  let g : Fin N → Fin s := fun p => (e p).1
  have hs : Function.Surjective g := fun j =>
    ⟨e.symm ⟨j, ⟨0, hw j⟩⟩, by simp [g]⟩
  refine ⟨g, hs, fun j => ?_⟩
  let f : Fin (w j) → Fin N := fun k => e.symm ⟨j, k⟩
  have hf : Function.Injective f := by
    intro k r h
    simpa [f] using h
  have he : group g j = univ.image f := by
    ext p
    rw [mem_group, mem_image]
    obtain ⟨⟨a, k⟩, rfl⟩ := e.symm.surjective p
    simp only [g, Equiv.apply_symm_apply, mem_univ, true_and]
    constructor
    · rintro rfl
      exact ⟨k, rfl⟩
    · rintro ⟨i, hi⟩
      exact (congrArg Sigma.fst (e.symm.injective hi)).symm
  rw [he, card_image_of_injective _ hf, card_univ, Fintype.card_fin]

/-- J marks the larger groups, i.e. the lower of the two loads. -/
def sizeOfGroup (J : Finset (Fin s)) (d : ℕ) (j : Fin s) : ℕ :=
  d + if j ∈ J then 1 else 0

theorem two_sizes (hd : 0 < d) (hl : l ≤ s) (hN : N = s * d + l) :
    ∃ (J : Finset (Fin s)) (g : Fin N → Fin s), J.card = l ∧
      Function.Surjective g ∧ ∀ j, (group g j).card = sizeOfGroup J d j := by
  obtain ⟨J, _, hj⟩ := exists_subset_card_eq (s := (univ : Finset (Fin s)))
    (n := l) (by simpa using hl)
  have hw : ∀ j, 0 < sizeOfGroup J d j := fun _ => Nat.add_pos_left hd _
  have he : N = ∑ j, sizeOfGroup J d j := by
    simp [sizeOfGroup, sum_add_distrib, ← sum_filter, hj, hN]
  obtain ⟨g, hg, hcard⟩ := prescribe _ hw he
  exact ⟨J, g, hj, hg, hcard⟩

/-- Count parents in the two classes, retaining arbitrary real statistics. -/
theorem class_sum {J : Finset (Fin s)} {g : Fin N → Fin s}
    (hj : J.card = l) (hc : ∀ j, (group g j).card = sizeOfGroup J d j)
    (xL xH : ℝ) :
    (∑ p, if g p ∈ J then xL else xH) =
      ((l * (d + 1) : ℕ) : ℝ) * xL + (((s - l) * d : ℕ) : ℝ) * xH := by
  rw [← sum_fiberwise' univ g (fun j => if j ∈ J then xL else xH)]
  calc
    _ = ∑ j, if j ∈ J then ((d + 1 : ℕ) : ℝ) * xL else (d : ℝ) * xH := by
      refine sum_congr rfl fun j _ => ?_
      rw [sum_const, nsmul_eq_mul]
      change ((group g j).card : ℝ) * _ = _
      rw [hc]
      by_cases h : j ∈ J <;> simp [sizeOfGroup, h]
    _ = _ := by
      rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have h1 : univ.filter (fun j => j ∈ J) = J := by ext; simp
      have h2 : univ.filter (fun j => j ∉ J) = univ \ J := by ext; simp
      rw [h1, h2, card_sdiff (subset_univ J), card_univ, Fintype.card_fin, hj,
        Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc]

end Sizes

/-- The discrete realization in Theorem 5. Here b = t + 1. -/
theorem realize {N m t s d l : ℕ} (hN : 2 ≤ N) (ht : 2 ≤ t) (hd : 0 < d)
    (hl : l ≤ s) (hn : N = s * d + l) (hm : m = t * N + s) :
    ∃ (X : Table m N (t + 1)) (J : Finset (Fin s)) (g : Fin N → Fin s),
      Rows X ∧ Witnesses X ∧ J.card = l ∧ Function.Surjective g ∧
      (∀ j, (group g j).card = sizeOfGroup J d j) ∧
      (∀ p, loadAt X p =
        if g p ∈ J then (t : ℝ) + 1 / ((d : ℝ) + 1) else (t : ℝ) + 1 / d) ∧
      (∀ o : Owners X, ∀ j, group g j ∈ blocks (neighbors o) ∧
        (used o (group g j)).card = t * (group g j).card + 1 ∧
        ∑ p ∈ group g j, loadAt X p = ((used o (group g j)).card : ℝ)) ∧
      ∀ x : Fin N → ℝ, (∀ p, 0 ≤ x p) → Proportional X x := by
  obtain ⟨J, g, hj, hg, hc⟩ := two_sizes hd hl hn
  let e := numbering hm
  refine ⟨atoms g e, J, g, rows_atoms g e hg, witnesses_atoms g e hN ht, hj, hg, hc,
    ?_, fun o j => ⟨group_block g e hg o j, group_tight g e hg o j⟩,
    fun _ hx => split_atoms g e hx⟩
  intro p
  rw [load_atoms, hc]
  by_cases h : g p ∈ J <;> simp [sizeOfGroup, h]

section Eight

/-- The first two parents share an input, the third has its own group. -/
def pairFirst (p : Fin 3) : Fin 2 := if p.val < 2 then 0 else 1

def labels8 : Fin 8 ≃ Label 3 2 2 := numbering (by decide)

def eight : Table 8 3 3 := atoms pairFirst labels8

theorem pairFirst_onto : Function.Surjective pairFirst := by
  change ∀ j : Fin 2, ∃ p : Fin 3, pairFirst p = j
  decide

theorem sizes_eight : (group pairFirst 0).card = 2 ∧ (group pairFirst 1).card = 1 := by
  decide

theorem eight_capacity :
    Rows eight ∧ Witnesses eight ∧
    loadAt eight 0 = 5 / 2 ∧ loadAt eight 1 = 5 / 2 ∧ loadAt eight 2 = 3 ∧
    ∀ o : Owners eight, (used o (group pairFirst 0)).card = 5 ∧
      (used o (group pairFirst 1)).card = 3 := by
  obtain ⟨h0, h1⟩ := sizes_eight
  refine ⟨rows_atoms pairFirst labels8 pairFirst_onto,
    witnesses_atoms pairFirst labels8 (by decide) (by decide), ?_, ?_, ?_, ?_⟩
  · rw [eight, load_atoms, show pairFirst 0 = 0 by decide, h0]
    norm_num
  · rw [eight, load_atoms, show pairFirst 1 = 0 by decide, h0]
    norm_num
  · rw [eight, load_atoms, show pairFirst 2 = 1 by decide, h1]
    norm_num
  · intro o
    have h := fun j => (group_tight pairFirst labels8 pairFirst_onto o j).1
    rw [h 0, h 1, h0, h1]
    decide

def common8 (u v : ℝ) (p : Fin 3) := if p.val < 2 then u else v

theorem eight_split {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Proportional eight (common8 u v) ∧
    ∑ p, ∑ k, splitMass eight (common8 u v) p k = 2 * u + v := by
  have hx : ∀ p, 0 ≤ common8 u v p := by
    intro p
    unfold common8
    split <;> assumption
  have h : Proportional eight (common8 u v) := split_atoms pairFirst labels8 hx
  refine ⟨h, ?_⟩
  simp only [h.sums]
  norm_num [Fin.sum_univ_succ, common8]
  rw [two_mul, add_assoc]

end Eight

section Counterexample

/-- An 8 by 3 by 3 table with strictly positive entries. All three parents
look alike. Input zero wins the first column and input one wins the others. -/
def dense (i : Fin 8) (_p k : Fin 3) : ℝ :=
  if i = 0 then (if k = 0 then 1 / 4 else 1 / 24)
  else if i = 1 then (if k = 0 then 1 / 12 else 1 / 8)
  else 1 / 9

def leader (k : Fin 3) : Fin 8 := if k = 0 then 0 else 1

theorem dense_pos (i : Fin 8) (p k : Fin 3) : 0 < dense i p k := by
  unfold dense
  split_ifs <;> norm_num

theorem dense_rows : Rows dense where
  nonneg := fun i p k => (dense_pos i p k).le
  unit := by
    intro i
    by_cases hi : i = 0
    · subst i
      norm_num [Fin.sum_univ_succ, dense, show (2 : Fin 3) ≠ 0 by decide]
    · by_cases hj : i = 1
      · subst i
        norm_num [Fin.sum_univ_succ, dense, show (2 : Fin 3) ≠ 0 by decide]
      · norm_num [Fin.sum_univ_succ, dense, hi, hj]

theorem leader_strict {i : Fin 8} {k : Fin 3} (p : Fin 3) (hi : i ≠ leader k) :
    dense i p k < dense (leader k) p k := by
  by_cases hk : k = 0
  · have h : i ≠ 0 := by simpa [leader, hk] using hi
    by_cases h1 : i = 1 <;> norm_num [leader, dense, hk, h, h1]
  · have h : i ≠ 1 := by simpa [leader, hk] using hi
    by_cases h0 : i = 0 <;> norm_num [leader, dense, hk, h, h0]

theorem dense_neighbors (o : Owners dense) (p : Fin 3) :
    neighbors o p = {0, 1} := by
  have win (k : Fin 3) (h : 0 < peak dense p k) : o.pick p k h = leader k := by
    by_contra hn
    have hl := leader_strict p hn
    rw [o.wins] at hl
    exact not_lt_of_ge (entry_le_peak dense (leader k) p k) hl
  have hp (k : Fin 3) : 0 < peak dense p k :=
    (dense_pos 0 p k).trans_le (entry_le_peak dense _ _ _)
  ext i
  rw [mem_neighbors, mem_insert, mem_singleton]
  constructor
  · rintro ⟨k, h, rfl⟩
    rw [win]
    unfold leader
    split <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, hp 0, by rw [win]; decide⟩
    · exact ⟨1, hp 1, by rw [win]; decide⟩

/-- The unshifted assertion for the raw ratio is false even at the
parameters of the eight-input example. The three-parent component uses
two inputs, hence lands strictly between 1/2 and 1. -/
theorem raw_counterexample :
    Rows dense ∧ (∀ i p k, 0 < dense i p k) ∧
    ∀ o : Owners dense, ∃ C ∈ blocks (neighbors o),
      C.card = 3 ∧ (used o C).card = 2 ∧
      (1 : ℝ) / 2 < ((used o C).card : ℝ) / C.card ∧ ((used o C).card : ℝ) / C.card < 1 := by
  refine ⟨dense_rows, dense_pos, fun o => ?_⟩
  have h0 (p : Fin 3) : 0 ∈ neighbors o p := by simp [dense_neighbors]
  have hC : component (neighbors o) 0 = univ := by
    refine eq_univ_of_forall fun p => (mem_component _).mpr ?_
    exact .step .start (h0 0) (h0 p)
  have hu : used o univ = {0, 1} := by
    ext i
    simp [used, dense_neighbors]
  refine ⟨univ, mem_image.mpr ⟨0, mem_univ _, hC⟩, ?_⟩
  rw [hu]
  norm_num

end Counterexample

end Load

#print axioms Load.edge_bound
#print axioms Load.ratio_gap
#print axioms Load.surplus_gap
#print axioms Load.peak_attained
#print axioms Load.incident_bound
#print axioms Load.mass_bound
#print axioms Load.certify
#print axioms Load.decompose
#print axioms Load.Certificate.regroup
#print axioms Load.Certificate.chapter_gap
#print axioms Load.Rows.branch
#print axioms Load.Certificate.statistics
#print axioms Load.component_atoms
#print axioms Load.class_sum
#print axioms Load.realize
#print axioms Load.eight_capacity
#print axioms Load.eight_split
#print axioms Load.raw_counterexample
