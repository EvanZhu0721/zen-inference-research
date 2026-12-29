import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.Ring

/-!
# Unread prefix flows, priced first reads and checkpoint records

All masses are real. A vertex names a committed prefix, including the empty
prefix. A nonroot vertex also names its incoming edge. Products and sums
range over actual vertices of a finite tree of arbitrary shape.
-/

set_option autoImplicit false
open Finset
open scoped BigOperators
noncomputable section

namespace Bill

/-- Parent pointers strictly decrease rank off the root. The root's pointer
is ignored. Ranks need not count edges or be distinct on siblings. -/
structure Tree (V : Type*) where
  root : V
  parent : V → V
  rank : V → ℕ
  descent : ∀ v, v ≠ root → rank (parent v) < rank v

namespace Tree
variable {V : Type*} (T : Tree V)

theorem fromRoot {p : V → Prop} (start : p T.root)
    (step : ∀ v, v ≠ T.root → p (T.parent v) → p v) (v : V) : p v := by
  induction v using (measure T.rank).wf.induction with
  | h v ih =>
    by_cases hv : v = T.root
    · exact hv.symm ▸ start
    · exact step v hv (ih _ (T.descent v hv))

/-- Extend any local transition to the unique path from the root. -/
def scan {A : Type*} (init : A) (step : V → A → A) (v : V) : A := by
  classical
  exact if _h : v = T.root then init else step v (scan init step (T.parent v))
termination_by T.rank v
decreasing_by exact T.descent v _h

@[simp] theorem scan_root {A : Type*} (a : A) (b : V → A → A) :
    T.scan a b T.root = a := by rw [scan]; simp

theorem scan_step {A : Type*} (a : A) (b : V → A → A) {v : V} (h : v ≠ T.root) :
    T.scan a b v = b v (T.scan a b (T.parent v)) := by rw [scan]; simp [h]

variable [DecidableEq V]

def path : V → Finset V := T.scan {T.root} fun v S => insert v S

@[simp] theorem path_root : T.path T.root = {T.root} := by simp [path]

theorem path_step {v : V} (h : v ≠ T.root) :
    T.path v = insert v (T.path (T.parent v)) := T.scan_step _ _ h

theorem self_mem (v : V) : v ∈ T.path v := by
  by_cases h : v = T.root
  · simp [h]
  · rw [T.path_step h]; exact mem_insert_self _ _

theorem root_mem (v : V) : T.root ∈ T.path v := by
  refine T.fromRoot (p := fun w => T.root ∈ T.path w) (T.self_mem _) ?_ v
  intro w hw ih
  rw [T.path_step hw]
  exact mem_insert_of_mem ih

theorem path_le {u v : V} (h : u ∈ T.path v) : T.rank u ≤ T.rank v := by
  revert h
  refine T.fromRoot (p := fun w => u ∈ T.path w → T.rank u ≤ T.rank w) ?_ ?_ v
  · simp only [path_root, mem_singleton]; rintro rfl; exact le_rfl
  · intro w hw ih hm
    rw [T.path_step hw, mem_insert] at hm
    rcases hm with rfl | hm
    · exact le_rfl
    · exact (ih hm).trans (T.descent w hw).le

theorem fresh {v : V} (h : v ≠ T.root) : v ∉ T.path (T.parent v) :=
  fun hm => (T.descent v h).not_le (T.path_le hm)

theorem subpath {u v : V} (h : u ∈ T.path v) : T.path u ⊆ T.path v := by
  revert h
  refine T.fromRoot (p := fun w => u ∈ T.path w → T.path u ⊆ T.path w) ?_ ?_ v
  · simp only [path_root, mem_singleton]; rintro rfl; rw [T.path_root]
  · intro w hw ih hm
    rw [T.path_step hw, mem_insert] at hm
    rcases hm with rfl | hm
    · exact Subset.rfl
    · rw [T.path_step hw]
      exact (ih hm).trans (subset_insert _ _)

variable [Fintype V]

def kids (u : V) : Finset V := univ.filter fun v => v ≠ T.root ∧ T.parent v = u

@[simp] theorem edge {u v : V} :
    v ∈ T.kids u ↔ v ≠ T.root ∧ T.parent v = u := by simp [kids]

theorem incoming {v : V} (h : v ≠ T.root) : v ∈ T.kids (T.parent v) :=
  T.edge.mpr ⟨h, rfl⟩

def leaves : Finset V := univ.filter fun u => T.kids u = ∅

def stop (s : V → ℝ) (u : V) : ℝ := s u - ∑ v ∈ T.kids u, s v

def below (x : V → ℝ) (u : V) : ℝ := ∑ v, if u ∈ T.path v then x v else 0

/-- Reindex edges, with no contribution from the dummy parent of the root. -/
theorem edges (F : V → V → ℝ) :
    (∑ u, ∑ v ∈ T.kids u, F u v) =
      ∑ v, if v = T.root then 0 else F (T.parent v) v := by
  simp only [kids, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : v = T.root <;> simp [h]

def diff (g : V → ℝ) (v : V) := g v - if v = T.root then 0 else g (T.parent v)
def along (t : V → ℝ) (v : V) := ∑ u ∈ T.path v, t u

/-- Summation by parts, with the root boundary included in the difference. -/
theorem byParts (g s : V → ℝ) :
    ∑ u, g u * T.stop s u = ∑ v, T.diff g v * s v := by
  simp only [stop, mul_sub, mul_sum, sum_sub_distrib, diff, sub_mul]
  rw [T.edges (fun u v => g u * s v)]
  simp only [ite_mul, zero_mul]

theorem swap (t x : V → ℝ) :
    ∑ u, t u * T.below x u = ∑ v, T.along t v * x v := by
  simp only [below, along, mul_sum, sum_mul, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter]
  simp

theorem diff_along (t : V → ℝ) : T.diff (T.along t) = t := by
  funext v
  by_cases hv : v = T.root
  · simp [hv, diff, along]
  · simp [diff, along, hv, T.path_step hv, sum_insert (T.fresh hv)]

theorem along_diff (g : V → ℝ) : T.along (T.diff g) = g := by
  funext v
  refine T.fromRoot (p := fun w => T.along (T.diff g) w = g w) ?_ ?_ v
  · simp [along, diff]
  · intro w hw ih
    unfold along at *
    rw [T.path_step hw, sum_insert (T.fresh hw), ih]
    simp [diff, hw]

private theorem separate {a b : V → ℝ}
    (h : ∀ t : V → ℝ, ∑ u, t u * a u = ∑ u, t u * b u) : a = b := by
  funext v
  simpa [ite_mul] using h (fun u => if v = u then 1 else 0)

@[simp] theorem below_stop (s : V → ℝ) : T.below (T.stop s) = s := by
  apply separate
  intro t
  rw [T.swap, T.byParts, T.diff_along]

@[simp] theorem stop_below (x : V → ℝ) : T.stop (T.below x) = x := by
  apply separate
  intro g
  rw [T.byParts, T.swap, T.along_diff]

theorem below_root (x : V → ℝ) : T.below x T.root = ∑ v, x v := by
  simp [below, T.root_mem]

theorem total_stop (s : V → ℝ) : ∑ u, T.stop s u = s T.root := by
  rw [← T.below_root, T.below_stop]

theorem below_nn {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (u : V) : 0 ≤ T.below x u :=
  sum_nonneg fun v _ => ite_nonneg (hx v) le_rfl


/-! ## Prefix laws and the common envelope -/

/-- Conservation is required only at internal vertices. -/
structure Law (p : V → ℝ) : Prop where
  nn : ∀ u, 0 ≤ p u
  start : p T.root = 1
  split : ∀ u, (T.kids u).Nonempty → ∑ v ∈ T.kids u, p v = p u

def terminal (s : V → ℝ) (v : V) := if v ∈ T.leaves then s v else 0

theorem law_stops {p : V → ℝ} (hp : T.Law p) : T.stop p = T.terminal p := by
  funext u
  rcases (T.kids u).eq_empty_or_nonempty with h | h
  · simp [stop, terminal, leaves, h]
  · simp [stop, terminal, leaves, hp.split u h, h.ne_empty]

/-- Equivalence with summing a probability distribution on complete answers. -/
theorem law_iff (p : V → ℝ) :
    T.Law p ↔ ∃ x : V → ℝ, (∀ u, 0 ≤ x u) ∧ (∑ u, x u) = 1 ∧
      (∀ u, (T.kids u).Nonempty → x u = 0) ∧ p = T.below x := by
  constructor
  · intro h
    refine ⟨T.stop p, ?_, (T.total_stop p).trans h.start, ?_, (T.below_stop p).symm⟩
    · rw [T.law_stops h]
      exact fun u => ite_nonneg (h.nn u) le_rfl
    · intro u hu; simp [stop, h.split u hu]
  · rintro ⟨x, hx, ht, hi, rfl⟩
    refine ⟨T.below_nn hx, (T.below_root x).trans ht, ?_⟩
    intro u hu
    exact (sub_eq_zero.mp (show T.stop (T.below x) u = 0 by rw [T.stop_below, hi u hu])).symm

variable {I : Type*} [Fintype I] [Nonempty I]

def common (P : I → V → ℝ) (v : V) : ℝ := univ.inf' univ_nonempty fun i => P i v

theorem common_le (P : I → V → ℝ) (i : I) (v : V) : common P v ≤ P i v :=
  inf'_le (fun j => P j v) (mem_univ i)

theorem le_common {P : I → V → ℝ} {v : V} {a : ℝ} (h : ∀ i, a ≤ P i v) :
    a ≤ common P v := le_inf' _ _ fun i _ => h i

theorem minimizer (P : I → V → ℝ) (v : V) : ∃ i, common P v = P i v := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_inf' univ_nonempty fun i => P i v
  exact ⟨i, h⟩

/-- Equation (1), including completed unread leaves. -/
structure Feasible (C s : V → ℝ) : Prop where
  nn : ∀ u, 0 ≤ s u
  start : s T.root = 1
  cap : ∀ u, s u ≤ C u
  split : ∀ u, ∑ v ∈ T.kids u, s v ≤ s u

variable {P : I → V → ℝ} {s C : V → ℝ}

theorem stop_nn (h : T.Feasible C s) (u : V) : 0 ≤ T.stop s u :=
  sub_nonneg.mpr (h.split u)

theorem common_feasible (hp : ∀ i, T.Law (P i)) :
    T.Feasible (common P) (common P) := by
  have nn : ∀ u, 0 ≤ common P u := fun u => le_common fun i => (hp i).nn u
  refine ⟨nn, ?_, fun _ => le_rfl, ?_⟩
  · obtain ⟨i, hi⟩ := minimizer P T.root
    exact hi.trans (hp i).start
  · intro u
    rcases (T.kids u).eq_empty_or_nonempty with hu | hu
    · simpa [hu] using nn u
    · apply le_common
      intro i
      exact (sum_le_sum fun v _ => common_le P i v).trans_eq ((hp i).split u hu)


/-! ## Proposition 1. Local stochastic implementation -/

def Prob (S : Finset V) (p : V → ℝ) : Prop :=
  (∀ v ∈ S, 0 ≤ p v) ∧ ∑ v ∈ S, p v = 1

/-- Normalize even an empty stream of arrivals. The arbitrary point mass in
that case never changes an outgoing mass. -/
theorem normalize {S : Finset V} (hs : S.Nonempty) {x : V → ℝ}
    (hx : ∀ v ∈ S, 0 ≤ x v) {a : ℝ} (ha : ∑ v ∈ S, x v = a) :
    ∃ p, Prob S p ∧ ∀ v ∈ S, a * p v = x v := by
  have hn : 0 ≤ a := ha ▸ sum_nonneg hx
  rcases hn.eq_or_lt with h | h
  · obtain ⟨w, hw⟩ := hs
    have hz := (sum_eq_zero_iff_of_nonneg hx).mp (ha.trans h.symm)
    refine ⟨fun v => if v = w then 1 else 0, ⟨fun _ _ => ite_nonneg zero_le_one le_rfl,
      by simp [hw]⟩, ?_⟩
    intro v hv
    rw [← h, zero_mul, hz v hv]
  · refine ⟨fun v => x v / a, ⟨fun v hv => div_nonneg (hx v hv) h.le, ?_⟩, ?_⟩
    · rw [← sum_div, ha, div_self h.ne']
    · intro v _
      exact mul_div_cancel₀ _ h.ne'

/-- One input-blind choice among the children and a first read. -/
def Blind (s : V → ℝ) (u : V) (go : V → ℝ) (buy : ℝ) : Prop :=
  (∀ v ∈ T.kids u, 0 ≤ go v) ∧ 0 ≤ buy ∧
  (∑ v ∈ T.kids u, go v) + buy = 1 ∧
  ∀ v ∈ T.kids u, s u * go v = s v

theorem blind_balance {u : V} {go : V → ℝ} {b : ℝ} (h : T.Blind s u go b) :
    T.stop s u = s u * b := by
  obtain ⟨_, _, hsum, hedge⟩ := h
  unfold stop
  rw [← sum_congr (s₁ := T.kids u) rfl hedge, ← mul_sum]
  have he := congrArg (fun z => s u * z) hsum
  dsimp at he
  rw [mul_add, mul_one] at he
  exact sub_eq_of_eq_add' he.symm

theorem make_blind (h : T.Feasible C s) (u : V) :
    ∃ go b, T.Blind s u go b := by
  rcases (h.nn u).eq_or_lt with hu | hu
  · refine ⟨fun _ => 0, 1, fun _ _ => le_rfl, zero_le_one, by simp, ?_⟩
    intro v hv
    have hz := (single_le_sum (f := s) (fun w _ => h.nn w) hv).trans (h.split u)
    rw [mul_zero]
    exact le_antisymm (h.nn v) (hz.trans_eq hu.symm)
  · refine ⟨fun v => s v / s u, T.stop s u / s u,
      fun v _ => div_nonneg (h.nn v) hu.le, div_nonneg (T.stop_nn h u) hu.le, ?_, ?_⟩
    · rw [← sum_div, ← add_div, stop, add_sub_cancel, div_self hu.ne']
    · intro v _
      exact mul_div_cancel₀ _ hu.ne'

/-- A finite stochastic flow. Once informed, old and new arrivals can be
pooled before their next draw. The witness k is the informed mass.
The equations determine all masses inductively, starting with k = 0. -/
def Emits (P : I → V → ℝ) (s : V → ℝ) : Prop :=
  ∃ k : I → V → ℝ, s T.root = 1 ∧ (∀ i, k i T.root = 0) ∧
    (∀ i u, s u + k i u = P i u) ∧
    ∀ u, (T.kids u).Nonempty → ∃ go b, T.Blind s u go b ∧
      ∀ i, ∃ p, Prob (T.kids u) p ∧
        ∀ v ∈ T.kids u, (k i u + s u * b) * p v = k i v

theorem necessary (h : T.Emits P s) : T.Feasible (common P) s := by
  obtain ⟨k, hs, hk, he, moves⟩ := h
  have hn : ∀ u, 0 ≤ s u ∧ ∀ i, 0 ≤ k i u := by
    refine T.fromRoot (p := fun u => 0 ≤ s u ∧ ∀ i, 0 ≤ k i u) ?_ ?_
    · simp [hs, hk]
    · intro v hv ih
      have e := T.incoming hv
      obtain ⟨go, b, hb, informed⟩ := moves _ ⟨v, e⟩
      refine ⟨(hb.2.2.2 v e) ▸ mul_nonneg ih.1 (hb.1 v e), ?_⟩
      intro i
      obtain ⟨p, hp, eq⟩ := informed i
      rw [← eq v e]
      exact mul_nonneg (add_nonneg (ih.2 i) (mul_nonneg ih.1 hb.2.1)) (hp.1 v e)
  refine ⟨fun u => (hn u).1, hs, ?_, ?_⟩
  · intro u
    exact le_common fun i => (le_add_of_nonneg_right ((hn u).2 i)).trans_eq (he i u)
  · intro u
    rcases (T.kids u).eq_empty_or_nonempty with hu | hu
    · simpa [hu] using (hn u).1
    · obtain ⟨go, b, hb, _⟩ := moves u hu
      exact sub_nonneg.mp (show 0 ≤ T.stop s u by
        rw [T.blind_balance hb]
        exact mul_nonneg (hn u).1 hb.2.1)

theorem implement (hp : ∀ i, T.Law (P i)) (h : T.Feasible (common P) s) :
    T.Emits P s := by
  refine ⟨fun i u => P i u - s u, h.start, ?_, ?_, ?_⟩
  · intro i; simp [(hp i).start, h.start]
  · intro i u; simp
  · intro u hu
    obtain ⟨go, b, hb⟩ := T.make_blind h u
    refine ⟨go, b, hb, ?_⟩
    intro i
    apply normalize (x := fun v => P i v - s v) hu
    · exact fun v _ => sub_nonneg.mpr ((h.cap v).trans (common_le P i v))
    · rw [sum_sub_distrib, (hp i).split u hu, ← T.blind_balance hb, stop]
      ring

theorem prop1 (hp : ∀ i, T.Law (P i)) (s : V → ℝ) :
    T.Emits P s ↔ T.Feasible (common P) s := ⟨T.necessary, T.implement hp⟩

theorem envelope_attained (hp : ∀ i, T.Law (P i)) : T.Emits P (common P) :=
  T.implement hp (T.common_feasible hp)


/-! ## Proposition 2. A bill that depends on the prefix -/

def bill (c s : V → ℝ) : ℝ := ∑ u, c u * T.stop s u

def running (c : V → ℝ) (v : V) : ℝ :=
  (T.path v).inf' ⟨v, T.self_mem v⟩ c

theorem running_le (c : V → ℝ) (u : V) : T.running c u ≤ c u :=
  inf'_le c (T.self_mem u)

theorem running_falls (c : V → ℝ) {u v : V} (h : v ∈ T.kids u) :
    T.running c v ≤ T.running c u := by
  obtain ⟨hv, rfl⟩ := T.edge.mp h
  apply le_inf'
  intro w hw
  apply inf'_le
  rw [T.path_step hv]
  exact mem_insert_of_mem hw

/-- Arbitrary potentials work here. Only the root masses must match. -/
theorem telescope (c g : V → ℝ) (h : s T.root = C T.root) :
    T.bill c s - T.bill g C =
      (∑ u, (c u - g u) * T.stop s u) +
      ∑ u, ∑ v ∈ T.kids u, (g u - g v) * (C v - s v) := by
  have edge_gap :
      T.bill g s - T.bill g C = ∑ u, ∑ v ∈ T.kids u, (g u - g v) * (C v - s v) := by
    unfold bill
    rw [T.byParts, T.byParts, ← sum_sub_distrib, T.edges]
    apply sum_congr rfl
    intro v _
    by_cases hv : v = T.root
    · simp [hv, h]
    · simp only [diff, if_neg hv]
      ring
  rw [← edge_gap]
  simp only [sub_mul, sum_sub_distrib, bill]
  ring

theorem lower (c : V → ℝ) (hc : C T.root = 1) (h : T.Feasible C s) :
    T.bill (T.running c) C ≤ T.bill c s := by
  apply sub_nonneg.mp
  rw [T.telescope c (T.running c) (h.start.trans hc.symm)]
  exact add_nonneg
    (sum_nonneg fun u _ => mul_nonneg (sub_nonneg.mpr (T.running_le c u)) (T.stop_nn h u))
    (sum_nonneg fun _ _ => sum_nonneg fun v hv =>
      mul_nonneg (sub_nonneg.mpr (T.running_falls c hv)) (sub_nonneg.mpr (h.cap v)))

/-- Exact equality test. Positive stops must be at a running minimum,
and a strict drop in that minimum forces a saturated incoming edge. -/
theorem tight_iff (c : V → ℝ) (hc : C T.root = 1) (h : T.Feasible C s) :
    T.bill c s = T.bill (T.running c) C ↔
      (∀ u, c u = T.running c u ∨ T.stop s u = 0) ∧
      ∀ u v, v ∈ T.kids u → T.running c u = T.running c v ∨ C v = s v := by
  let a := fun u => (c u - T.running c u) * T.stop s u
  let b := fun u v => (T.running c u - T.running c v) * (C v - s v)
  have ha : ∀ u ∈ univ, 0 ≤ a u := fun u _ =>
    mul_nonneg (sub_nonneg.mpr (T.running_le c u)) (T.stop_nn h u)
  have hb : ∀ u v, v ∈ T.kids u → 0 ≤ b u v := fun _ v e =>
    mul_nonneg (sub_nonneg.mpr (T.running_falls c e)) (sub_nonneg.mpr (h.cap v))
  have he : ∀ u ∈ univ, 0 ≤ ∑ v ∈ T.kids u, b u v :=
    fun u _ => sum_nonneg (hb u)
  rw [← sub_eq_zero, T.telescope c (T.running c) (h.start.trans hc.symm)]
  have split : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → (x + y = 0 ↔ x = 0 ∧ y = 0) := by
    intro x y hx hy
    constructor
    · intro hxy
      exact ⟨le_antisymm ((le_add_of_nonneg_right hy).trans_eq hxy) hx,
        le_antisymm ((le_add_of_nonneg_left hx).trans_eq hxy) hy⟩
    · rintro ⟨rfl, rfl⟩; exact zero_add _
  rw [split (sum_nonneg ha) (sum_nonneg he),
      sum_eq_zero_iff_of_nonneg ha, sum_eq_zero_iff_of_nonneg he]
  simp only [mem_univ, forall_true_left]
  apply and_congr
  · simp only [a, mul_eq_zero, sub_eq_zero]
  · apply forall_congr'
    intro u
    rw [sum_eq_zero_iff_of_nonneg (hb u)]
    simp only [b, mul_eq_zero, sub_eq_zero]

variable {Ω : Type*} [Fintype Ω]

/-- Push forward stopping masses. No injectivity of the destination map
is needed. Many descendants can select the same cheapest ancestor. -/
def move (a : Ω → V) (x : Ω → ℝ) (v : V) := ∑ z, if a z = v then x z else 0

theorem move_cost (a : Ω → V) (x : Ω → ℝ) (c : V → ℝ) :
    ∑ v, c v * move a x v = ∑ z, c (a z) * x z := by
  simp only [move, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp

theorem move_total (a : Ω → V) (x : Ω → ℝ) : ∑ v, move a x v = ∑ z, x z := by
  simpa using move_cost a x (fun _ => 1)

theorem below_move (z : Ω → V) (w : Ω → ℝ) (u : V) :
    T.below (move z w) u = ∑ a, if u ∈ T.path (z a) then w a else 0 := by
  simpa only [below, ite_mul, one_mul, zero_mul] using
    move_cost z w (fun v => if u ∈ T.path v then 1 else 0)

/-- Independent necessity check, with no Markov or pooling restriction.
An atom names a shared unread stopping prefix z and one continuation
per input. The prefix marginals specify the text laws. The continuations
can have arbitrary correlations, including with the private past. -/
theorem coupled_feasible {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    {z : Ω → V} {answer : I → Ω → V}
    (hz : ∀ i a, w a ≠ 0 → z a ∈ T.path (answer i a))
    (hm : ∀ i u, (∑ a, if u ∈ T.path (answer i a) then w a else 0) = P i u) :
    T.Feasible (common P) (T.below (move z w)) := by
  have hn : ∀ v, 0 ≤ move z w v :=
    fun _ => sum_nonneg fun a _ => ite_nonneg (hw a) le_rfl
  refine ⟨T.below_nn hn, ?_, ?_, ?_⟩
  · rw [T.below_root, move_total, ht]
  · intro u
    apply le_common
    intro i
    rw [T.below_move, ← hm i u]
    apply sum_le_sum
    intro a _
    by_cases ha : w a = 0
    · simp [ha]
    by_cases hu : u ∈ T.path (z a)
    · rw [if_pos hu, if_pos (T.subpath (hz i a ha) hu)]
    · rw [if_neg hu]; exact ite_nonneg (hw a) le_rfl
  · intro u
    apply sub_nonneg.mp
    change 0 ≤ T.stop (T.below (move z w)) u
    rw [T.stop_below]
    exact hn u

theorem coupled_lower (hp : ∀ i, T.Law (P i)) (c : V → ℝ)
    {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    {z : Ω → V} {answer : I → Ω → V}
    (hz : ∀ i a, w a ≠ 0 → z a ∈ T.path (answer i a))
    (hm : ∀ i u, (∑ a, if u ∈ T.path (answer i a) then w a else 0) = P i u) :
    T.bill (T.running c) (common P) ≤ ∑ a, c (z a) * w a := by
  have h := T.lower c (T.common_feasible hp).start (T.coupled_feasible hw ht hz hm)
  rwa [bill, bill, T.stop_below, move_cost] at h

theorem subtree_loses {a : V → V} (ha : ∀ z, a z ∈ T.path z)
    {x : V → ℝ} (hx : ∀ z, 0 ≤ x z) (u : V) :
    T.below (move a x) u ≤ T.below x u := by
  rw [T.below_move, below]
  apply sum_le_sum
  intro z _
  by_cases hz : u ∈ T.path (a z)
  · rw [if_pos hz, if_pos (T.subpath (ha z) hz)]
  · rw [if_neg hz]
    exact ite_nonneg (hx z) le_rfl

def shifted (C : V → ℝ) (a : V → V) := T.below (move a (T.stop C))

/-- Any upward redistribution is feasible. -/
theorem reassign (h : T.Feasible C C) {a : V → V} (ha : ∀ z, a z ∈ T.path z) :
    T.Feasible C (T.shifted C a) := by
  have hn : ∀ v, 0 ≤ move a (T.stop C) v :=
    fun _ => sum_nonneg fun z _ => ite_nonneg (T.stop_nn h z) le_rfl
  refine ⟨T.below_nn hn, ?_, ?_, ?_⟩
  · rw [shifted, T.below_root, move_total, T.total_stop, h.start]
  · intro u
    simpa [shifted] using T.subtree_loses ha (T.stop_nn h) u
  · intro u
    apply sub_nonneg.mp
    change 0 ≤ T.stop (T.shifted C a) u
    rw [shifted, T.stop_below]
    exact hn u

theorem cheapest (c : V → ℝ) :
    ∃ a : V → V, (∀ z, a z ∈ T.path z) ∧ ∀ z, c (a z) = T.running c z := by
  have ex : ∀ z, ∃ w ∈ T.path z, T.running c z = c w :=
    fun z => exists_mem_eq_inf' ⟨z, T.self_mem z⟩ c
  exact ⟨fun z => (ex z).choose, fun z => (ex z).choose_spec.1,
    fun z => (ex z).choose_spec.2.symm⟩

theorem shifted_bill (c : V → ℝ) {a : V → V} (ha : ∀ z, c (a z) = T.running c z) :
    T.bill c (T.shifted C a) = T.bill (T.running c) C := by
  rw [bill, shifted, T.stop_below, move_cost]
  simp only [ha, bill]

/-- Stronger algebraic form. At the leaves c prices completion, and can
even be signed. Setting those prices to zero gives a read-only bill. -/
theorem prop2 (hp : ∀ i, T.Law (P i)) (c : V → ℝ) :
    IsLeast {z | ∃ s, T.Emits P s ∧ T.bill c s = z}
      (∑ u, T.running c u * T.stop (common P) u) := by
  have h := T.common_feasible hp
  constructor
  · obtain ⟨a, ha, hc⟩ := T.cheapest c
    exact ⟨_, T.implement hp (T.reassign h ha), T.shifted_bill c hc⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact T.lower c h.start (T.necessary hs)

/-- Explicit link between the bill and the internal first-read events. -/
theorem bill_internal (c s : V → ℝ) (hc : ∀ u ∈ T.leaves, c u = 0) :
    T.bill c s = ∑ u ∈ univ.filter (fun u => (T.kids u).Nonempty), c u * T.stop s u := by
  rw [bill, sum_filter]
  apply sum_congr rfl
  intro u _
  rcases (T.kids u).eq_empty_or_nonempty with hu | hu
  · simp [hu, hc u (by simp [leaves, hu])]
  · simp [hu]


/-! ## Proposition 3. The checkpoint tree

An edge is now a whole block. A conditional probability is indexed by its
destination. The incoming edge of the root is never used.
-/

def readChance (s : V → ℝ) := 1 - ∑ y ∈ T.leaves, s y

theorem read_internal (h : s T.root = 1) :
    T.readChance s = ∑ u ∈ univ.filter (fun u => (T.kids u).Nonempty), T.stop s u := by
  have ht := (T.total_stop s).trans h
  rw [readChance, sub_eq_iff_eq_add, ← ht, leaves, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rcases (T.kids u).eq_empty_or_nonempty with hu | hu
  · simp [hu, stop]
  · simp [hu, hu.ne_empty]

theorem prop3_text (hp : ∀ i, T.Law (P i)) :
    IsLeast {z | ∃ s, T.Emits P s ∧ T.readChance s = z}
      (1 - ∑ y ∈ T.leaves, common P y) := by
  refine ⟨⟨_, T.envelope_attained hp, rfl⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact sub_le_sub_left (sum_le_sum fun y _ => (T.necessary hs).cap y) _

/-- Each input has a probability vector at every internal node. The chain
rule binds it to the target law. Null prefixes are allowed. -/
structure Next (P r : I → V → ℝ) : Prop where
  prob : ∀ i u, (T.kids u).Nonempty → Prob (T.kids u) (r i)
  chain : ∀ i u v, v ∈ T.kids u → P i u * r i v = P i v

variable {r : I → V → ℝ}

theorem next_exists (hp : ∀ i, T.Law (P i)) : ∃ r, T.Next P r := by
  have ex : ∀ i u, ∃ p, (T.kids u).Nonempty →
      Prob (T.kids u) p ∧ ∀ v ∈ T.kids u, P i u * p v = P i v := by
    intro i u
    by_cases h : (T.kids u).Nonempty
    · obtain ⟨p, hp'⟩ := normalize h (fun v _ => (hp i).nn v) ((hp i).split u h)
      exact ⟨p, fun _ => hp'⟩
    · exact ⟨fun _ => 0, fun hu => (h hu).elim⟩
  let p := fun i u => (ex i u).choose
  have valid : ∀ i u, (T.kids u).Nonempty →
      Prob (T.kids u) (p i u) ∧ ∀ v ∈ T.kids u, P i u * p i u v = P i v :=
    fun i u => (ex i u).choose_spec
  refine ⟨fun i v => p i (T.parent v) v, ?_, ?_⟩
  · intro i u hu
    obtain ⟨hn, hs⟩ := (valid i u hu).1
    constructor
    · intro v hv; simpa only [(T.edge.mp hv).2] using hn v hv
    · exact (sum_congr rfl fun v hv => by simp only [(T.edge.mp hv).2]).trans hs
  · intro i u v hv
    rw [(T.edge.mp hv).2]
    exact (valid i u ⟨v, hv⟩).2 v hv

theorem next_ratio (hr : T.Next P r) (i : I) {u v : V} (hv : v ∈ T.kids u)
    (hu : P i u ≠ 0) : r i v = P i v / P i u := by
  rw [eq_div_iff hu, mul_comm, hr.chain i u v hv]

theorem next_nn (hr : T.Next P r) (i : I) {u v : V} (h : v ∈ T.kids u) :
    0 ≤ r i v := (hr.prob i u ⟨v, h⟩).1 v h

/-- A pointwise inequality on edges. No products enter this predicate. -/
structure Bounded (r : I → V → ℝ) (s : V → ℝ) : Prop where
  start : s T.root = 1
  nn : ∀ u, 0 ≤ s u
  edge_le : ∀ u v, v ∈ T.kids u → s v ≤ s u * common r v

theorem input_bound (h : T.Bounded r s) (i : I) {u v : V} (hv : v ∈ T.kids u) :
    s v ≤ s u * r i v :=
  (h.edge_le u v hv).trans (mul_le_mul_of_nonneg_left (common_le r i v) (h.nn u))

theorem bounded_feasible (hp : ∀ i, T.Law (P i)) (hr : T.Next P r)
    (h : T.Bounded r s) : T.Feasible (common P) s := by
  refine ⟨h.nn, h.start, ?_, ?_⟩
  · have cap : ∀ u, ∀ i, s u ≤ P i u := by
      refine T.fromRoot (p := fun u => ∀ i, s u ≤ P i u) ?_ ?_
      · intro i; rw [h.start, (hp i).start]
      · intro v hv ih i
        have e := T.incoming hv
        exact (T.input_bound h i e).trans
          ((mul_le_mul_of_nonneg_right (ih i) (T.next_nn hr i e)).trans_eq
            (hr.chain i _ v e))
    exact fun u => le_common (cap u)
  · intro u
    rcases (T.kids u).eq_empty_or_nonempty with hu | hu
    · simpa [hu] using h.nn u
    · obtain ⟨i⟩ := ‹Nonempty I›
      calc
        _ ≤ ∑ v ∈ T.kids u, s u * r i v := sum_le_sum fun _ hv => T.input_bound h i hv
        _ = s u := by rw [← mul_sum, (hr.prob i u hu).2, mul_one]

/-- The product of edge minima on the path, omitting the empty prefix. -/
def product (r : I → V → ℝ) (v : V) :=
  ∏ w ∈ (T.path v).erase T.root, common r w

@[simp] theorem product_root (r : I → V → ℝ) : T.product r T.root = 1 := by simp [product]

theorem product_edge (r : I → V → ℝ) {u v : V} (e : v ∈ T.kids u) :
    T.product r v = T.product r u * common r v := by
  obtain ⟨hv, rfl⟩ := T.edge.mp e
  have fresh' : v ∉ (T.path (T.parent v)).erase T.root :=
    fun hm => T.fresh hv (mem_of_mem_erase hm)
  unfold product
  rw [T.path_step hv, erase_insert_of_ne hv, prod_insert fresh', mul_comm]

theorem product_bounded (hr : T.Next P r) : T.Bounded r (T.product r) := by
  refine ⟨T.product_root r, ?_, fun _ _ e => (T.product_edge r e).le⟩
  refine T.fromRoot (p := fun u => 0 ≤ T.product r u) (by simp) ?_
  intro v hv ih
  rw [T.product_edge r (T.incoming hv)]
  exact mul_nonneg ih (le_common fun i => T.next_nn hr i (T.incoming hv))

theorem product_upper (hr : T.Next P r) (h : T.Bounded r s) :
    ∀ u, s u ≤ T.product r u := by
  refine T.fromRoot (p := fun u => s u ≤ T.product r u) (by simp [h.start]) ?_
  intro v hv ih
  have e := T.incoming hv
  rw [T.product_edge r e]
  exact (h.edge_le _ _ e).trans
    (mul_le_mul_of_nonneg_right ih (le_common fun i => T.next_nn hr i e))


/-! ### Conditioning on a record

On first reading in a block, draw a child and attach a mark. The mark
then persists. Before the read there is one unread state. After the read,
the contractual edge law is r even when conditioned on the mark. Thus
previously informed mass with mark a sends exactly k(i,u,a) r(i,v)
to v. A fresh read may have a completely different child distribution.
-/

variable {H : Type*} [Fintype H]

/-- Which marks can be logged by a first read on a given edge? -/
def Available (allowed : V → V → H → Prop) : Prop :=
  ∀ u v, v ∈ T.kids u → ∃ a, allowed u v a

/-- The conditional law on an unread entry is enforced *after* mixing
unread and newly informed exits. All conditional laws are expressed by
joint masses so that zero-probability conditioning is harmless. -/
def Recorded (P r : I → V → ℝ) (allowed : V → V → H → Prop) (s : V → ℝ) : Prop :=
  ∃ k : I → V → H → ℝ, s T.root = 1 ∧ (∀ i a, k i T.root a = 0) ∧
    (∀ i u a, 0 ≤ k i u a) ∧ (∀ i u, s u + ∑ a, k i u a = P i u) ∧
    ∀ u, (T.kids u).Nonempty → ∃ go b, T.Blind s u go b ∧
      ∀ i, ∃ draw, Prob (T.kids u) draw ∧
        ∀ v ∈ T.kids u,
          s v + s u * b * draw v = s u * r i v ∧
          ∃ mark, Prob (univ : Finset H) mark ∧
            (∀ a, ¬allowed u v a → mark a = 0) ∧
            ∀ a, k i v a = k i u a * r i v + s u * b * draw v * mark a

variable {allowed : V → V → H → Prop}

theorem recorded_bound (h : T.Recorded P r allowed s) : T.Bounded r s := by
  obtain ⟨_, hs, _, _, _, moves⟩ := h
  have hn : ∀ u, 0 ≤ s u := by
    refine T.fromRoot (p := fun u => 0 ≤ s u) (by simp [hs]) ?_
    intro v hv ih
    have e := T.incoming hv
    obtain ⟨go, b, hb, _⟩ := moves _ ⟨v, e⟩
    rw [← hb.2.2.2 v e]
    exact mul_nonneg ih (hb.1 v e)
  refine ⟨hs, hn, ?_⟩
  intro u v e
  obtain ⟨go, b, hb, informed⟩ := moves u ⟨v, e⟩
  obtain ⟨i, hi⟩ := minimizer r v
  obtain ⟨p, hp, mix⟩ := informed i
  rw [hi, ← (mix v e).1]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hn u) hb.2.1) (hp.1 v e))

/-- Direct upper bound even if new reads carry randomized marks. -/
theorem recorded_upper (hr : T.Next P r) (h : T.Recorded P r allowed s) :
    ∀ u, s u ≤ T.product r u := T.product_upper hr (T.recorded_bound h)

/-- Conditional residual sampler for a new read, including b = 0. -/
theorem fresh_draw (hr : T.Next P r) (h : T.Bounded r s) {u : V}
    (hu : (T.kids u).Nonempty) {go : V → ℝ} {b : ℝ}
    (hb : T.Blind s u go b) (i : I) :
    ∃ p, Prob (T.kids u) p ∧ ∀ v ∈ T.kids u, s u * b * p v = s u * r i v - s v := by
  apply normalize (x := fun v => s u * r i v - s v) hu
  · exact fun _ hv => sub_nonneg.mpr (T.input_bound h i hv)
  · rw [sum_sub_distrib, ← mul_sum, (hr.prob i u hu).2, mul_one, ← T.blind_balance hb, stop]


/-- Each incoming edge gets a legal mark distribution. A deterministic
legal mark suffices. No distribution is ever used at the root. -/
theorem choose_marks (ha : T.Available allowed) :
    ∃ tag : V → H → ℝ, ∀ u v, v ∈ T.kids u →
      Prob univ (tag v) ∧ ∀ a, ¬allowed u v a → tag v a = 0 := by
  classical
  have ex : ∀ v, ∃ p : H → ℝ, v ≠ T.root →
      Prob univ p ∧ ∀ a, ¬allowed (T.parent v) v a → p a = 0 := by
    intro v
    by_cases hv : v = T.root
    · exact ⟨fun _ => 0, fun h => (h hv).elim⟩
    · obtain ⟨a, h⟩ := ha _ v (T.incoming hv)
      refine ⟨fun b => if b = a then 1 else 0, fun _ =>
        ⟨⟨fun _ _ => ite_nonneg zero_le_one le_rfl, by simp⟩, ?_⟩⟩
      intro b hb
      exact if_neg (show b ≠ a from fun he => hb (he.symm ▸ h))
  refine ⟨fun v => (ex v).choose, ?_⟩
  intro u v hv
  obtain ⟨hne, rfl⟩ := T.edge.mp hv
  exact (ex v).choose_spec hne

/-- Forward propagation of the already-informed mass, by mark. -/
def ledger (r : I → V → ℝ) (s : V → ℝ) (tag : V → H → ℝ) (i : I) : V → H → ℝ :=
  T.scan (fun _ => 0) fun v old a =>
    old a * r i v + (s (T.parent v) * r i v - s v) * tag v a

theorem ledger_step (r : I → V → ℝ) (s : V → ℝ) (tag : V → H → ℝ)
    (i : I) {u v : V} (e : v ∈ T.kids u) (a : H) :
    T.ledger r s tag i v a = T.ledger r s tag i u a * r i v +
      (s u * r i v - s v) * tag v a := by
  obtain ⟨hv, rfl⟩ := T.edge.mp e
  unfold ledger
  rw [T.scan_step _ _ hv]

theorem ledger_correct (hp : ∀ i, T.Law (P i)) (hr : T.Next P r) (h : T.Bounded r s)
    {tag : V → H → ℝ} (ht : ∀ u v, v ∈ T.kids u → Prob univ (tag v)) (i : I) :
    ∀ v, (∀ a, 0 ≤ T.ledger r s tag i v a) ∧
      s v + ∑ a, T.ledger r s tag i v a = P i v := by
  refine T.fromRoot (p := fun v => (∀ a, 0 ≤ T.ledger r s tag i v a) ∧
    s v + ∑ a, T.ledger r s tag i v a = P i v) ?_ ?_
  · simp [ledger, h.start, (hp i).start]
  · intro v hv ih
    have e := T.incoming hv
    have ht' := ht _ _ e
    constructor
    · intro a
      rw [T.ledger_step r s tag i e]
      exact add_nonneg (mul_nonneg (ih.1 a) (T.next_nn hr i e))
        (mul_nonneg (sub_nonneg.mpr (T.input_bound h i e)) (ht'.1 a (mem_univ _)))
    · simp only [T.ledger_step r s tag i e, sum_add_distrib, ← sum_mul, ← mul_sum, ht'.2]
      rw [← hr.chain i _ v e, ← ih.2]
      ring

/-- Lift every edge-bounded survival table to the requested record.
Each old mark uses the target kernel. Only a fresh read uses the residual. -/
theorem restart (hp : ∀ i, T.Law (P i)) (hr : T.Next P r) (ha : T.Available allowed)
    (h : T.Bounded r s) : T.Recorded P r allowed s := by
  obtain ⟨tag, ht⟩ := T.choose_marks ha
  have hc := T.ledger_correct hp hr h (tag := tag) (fun u v e => (ht u v e).1)
  refine ⟨T.ledger r s tag, h.start, by simp [ledger],
    fun i u => (hc i u).1, fun i u => (hc i u).2, ?_⟩
  intro u hu
  obtain ⟨go, b, hb⟩ := T.make_blind (T.bounded_feasible hp hr h) u
  refine ⟨go, b, hb, ?_⟩
  intro i
  obtain ⟨p, hprob, hf⟩ := T.fresh_draw hr h hu hb i
  refine ⟨p, hprob, ?_⟩
  intro v hv
  rw [hf v hv]
  exact ⟨add_sub_cancel _ _, tag v, (ht u v hv).1, (ht u v hv).2,
    T.ledger_step r s tag i hv⟩

theorem recorded_iff (hp : ∀ i, T.Law (P i)) (hr : T.Next P r)
    (ha : T.Available allowed) (s : V → ℝ) :
    T.Recorded P r allowed s ↔ T.Bounded r s :=
  ⟨T.recorded_bound, T.restart hp hr ha⟩

/-- The sole informed state is "already read". -/
def Flag (P r : I → V → ℝ) := T.Recorded P r (fun _ _ (_ : Unit) => True)

/-- Forget the actual mark by summing its masses. This direction keeps
the same unread and fresh-read kernels and needs no restart. -/
theorem forget_marks (h : T.Recorded P r allowed s) : T.Flag P r s := by
  obtain ⟨k, hs, hk, hn, he, hm⟩ := h
  refine ⟨fun i u _ => ∑ a, k i u a, hs, by simp [hk],
    fun i u _ => sum_nonneg fun a _ => hn i u a, ?_, ?_⟩
  · intro i u; simpa using he i u
  · intro u hu
    obtain ⟨go, b, hb, hi⟩ := hm u hu
    refine ⟨go, b, hb, ?_⟩
    intro i
    obtain ⟨p, hprob, hf⟩ := hi i
    refine ⟨p, hprob, ?_⟩
    intro v hv
    obtain ⟨hmix, mark, hmprob, _, update⟩ := hf v hv
    refine ⟨hmix, fun _ => 1, ⟨fun _ _ => zero_le_one, by simp⟩,
      fun _ hfalse => (hfalse trivial).elim, ?_⟩
    intro _
    simp only [update, sum_add_distrib, ← sum_mul, ← mul_sum, hmprob.2, mul_one]

/-- Store the parent checkpoint of the first read. Together with the text
path this determines the full sequence of past read flags. -/
def History (P r : I → V → ℝ) := T.Recorded P r (fun u _ a => a = u)

theorem flag_history (hp : ∀ i, T.Law (P i)) (hr : T.Next P r) (s : V → ℝ) :
    T.Flag P r s ↔ T.History P r s := by
  unfold Flag History
  exact (T.recorded_iff (allowed := fun _ _ (_ : Unit) => True) hp hr
    (fun _ _ _ => ⟨(), trivial⟩) s).trans
    (T.recorded_iff (allowed := fun u _ a => a = u) hp hr (fun u _ _ => ⟨u, rfl⟩) s).symm

theorem product_attained (hp : ∀ i, T.Law (P i)) (hr : T.Next P r)
    (ha : T.Available allowed) : T.Recorded P r allowed (T.product r) :=
  T.restart hp hr ha (T.product_bounded hr)

theorem prop3_record (hp : ∀ i, T.Law (P i)) (hr : T.Next P r)
    (ha : T.Available allowed) :
    IsLeast {z | ∃ s, T.Recorded P r allowed s ∧ T.readChance s = z}
      (1 - ∑ y ∈ T.leaves, ∏ v ∈ (T.path y).erase T.root, common r v) := by
  refine ⟨⟨_, T.product_attained hp hr ha, rfl⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact sub_le_sub_left (sum_le_sum fun y _ => T.recorded_upper hr hs y) _

theorem text_le_record (hp : ∀ i, T.Law (P i)) (hr : T.Next P r) :
    T.readChance (common P) ≤ T.readChance (T.product r) := by
  have hc := T.bounded_feasible hp hr (T.product_bounded hr)
  exact sub_le_sub_left (sum_le_sum fun y _ => hc.cap y) _


/-- A prefix excluded by even one law cannot be reached unread. -/
theorem null_prefix (hp : ∀ i, T.Law (P i)) (hr : T.Next P r)
    {v : V} {i : I} (hv : P i v = 0) : T.product r v = 0 := by
  have hb := T.product_bounded hr
  have hc := T.bounded_feasible hp hr hb
  exact le_antisymm (((hc.cap v).trans (common_le P i v)).trans_eq hv) (hb.nn v)

/-- Changing conditionals on null entries changes no path survival. -/
theorem product_unique (hp : ∀ i, T.Law (P i)) {r' : I → V → ℝ}
    (hr : T.Next P r) (hr' : T.Next P r') : T.product r = T.product r' := by
  funext v
  refine T.fromRoot (p := fun w => T.product r w = T.product r' w) (by simp) ?_ v
  intro w hw ih
  have e := T.incoming hw
  rw [T.product_edge r e, T.product_edge r' e]
  by_cases h : ∃ i, P i (T.parent w) = 0
  · obtain ⟨i, hi⟩ := h
    rw [T.null_prefix hp hr hi, T.null_prefix hp hr' hi, zero_mul, zero_mul]
  · have he : ∀ i, r i w = r' i w := by
      intro i
      have hn : P i (T.parent w) ≠ 0 := fun hz => h ⟨i, hz⟩
      rw [T.next_ratio hr i e hn, T.next_ratio hr' i e hn]
    rw [ih]
    simp only [common, he]

/-! ### Backward recursion versus the path product -/

def heightBound (u : V) := univ.sup T.rank - T.rank u

theorem smaller {u v : V} (e : v ∈ T.kids u) : T.heightBound v < T.heightBound u := by
  obtain ⟨hv, rfl⟩ := T.edge.mp e
  have he := T.descent v hv
  have h : T.rank v ≤ univ.sup T.rank := le_sup (f := T.rank) (mem_univ v)
  unfold heightBound
  omega

/-- Evaluate W from the leaves up. Attaching the membership proof makes
the decrease along every recursive call visible to the kernel. -/
def W (r : I → V → ℝ) (u : V) : ℝ :=
  if T.kids u = ∅ then 1
  else ∑ v ∈ (T.kids u).attach, common r v.val * W r v.val
termination_by T.heightBound u
decreasing_by exact T.smaller v.property

theorem W_leaf (r : I → V → ℝ) {u : V} (h : T.kids u = ∅) : T.W r u = 1 := by
  rw [W, if_pos h]

theorem W_step (r : I → V → ℝ) {u : V} (h : (T.kids u).Nonempty) :
    T.W r u = ∑ v ∈ T.kids u, common r v * T.W r v := by
  rw [W, if_neg h.ne_empty]
  exact sum_attach _ (fun v => common r v * T.W r v)

/-- At an internal vertex all survival mass weighted by W is conserved.
Only a completed answer contributes to its stopping measure. -/
theorem W_product (r : I → V → ℝ) :
    T.W r T.root = ∑ y ∈ T.leaves, ∏ v ∈ (T.path y).erase T.root, common r v := by
  let x := fun u => T.product r u * T.W r u
  have he : T.stop x = T.terminal (T.product r) := by
    funext u
    rcases (T.kids u).eq_empty_or_nonempty with h | h
    · simp [stop, x, terminal, leaves, h, T.W_leaf r h]
    · simp only [stop, terminal, leaves, mem_filter, mem_univ, h.ne_empty,
        and_false, if_false, sub_eq_zero, x]
      rw [T.W_step r h, mul_sum]
      exact sum_congr rfl fun v hv => by rw [T.product_edge r hv, mul_assoc]
  have ht := T.total_stop x
  rw [he] at ht
  change T.W r T.root = ∑ y ∈ T.leaves, T.product r y
  rw [leaves, sum_filter]
  simpa [terminal, leaves, x] using ht.symm


/-- Both checkpoint contracts have the same attained minimum in (3). -/
theorem prop3_checkpoints (hp : ∀ i, T.Law (P i)) (hr : T.Next P r) :
    IsLeast {z | ∃ s, T.Flag P r s ∧ T.readChance s = z} (1 - T.W r T.root) ∧
    IsLeast {z | ∃ s, T.History P r s ∧ T.readChance s = z} (1 - T.W r T.root) := by
  rw [T.W_product]
  exact ⟨T.prop3_record (allowed := fun _ _ (_ : Unit) => True) hp hr
      (fun _ _ _ => ⟨(), trivial⟩),
    T.prop3_record (allowed := fun u _ a => a = u) hp hr (fun u _ _ => ⟨u, rfl⟩)⟩

end Tree
end Bill
end

/- Kernel dependency audit for the main statements and constructions. -/
#print axioms Bill.Tree.law_iff
#print axioms Bill.Tree.below_stop
#print axioms Bill.Tree.stop_below
#print axioms Bill.Tree.prop1
#print axioms Bill.Tree.envelope_attained
#print axioms Bill.Tree.telescope
#print axioms Bill.Tree.tight_iff
#print axioms Bill.Tree.coupled_lower
#print axioms Bill.Tree.subtree_loses
#print axioms Bill.Tree.reassign
#print axioms Bill.Tree.cheapest
#print axioms Bill.Tree.shifted_bill
#print axioms Bill.Tree.prop2
#print axioms Bill.Tree.bill_internal
#print axioms Bill.Tree.read_internal
#print axioms Bill.Tree.prop3_text
#print axioms Bill.Tree.next_exists
#print axioms Bill.Tree.next_ratio
#print axioms Bill.Tree.recorded_upper
#print axioms Bill.Tree.restart
#print axioms Bill.Tree.recorded_iff
#print axioms Bill.Tree.forget_marks
#print axioms Bill.Tree.flag_history
#print axioms Bill.Tree.product_attained
#print axioms Bill.Tree.prop3_record
#print axioms Bill.Tree.text_le_record
#print axioms Bill.Tree.product_unique
#print axioms Bill.Tree.W_product
#print axioms Bill.Tree.prop3_checkpoints
