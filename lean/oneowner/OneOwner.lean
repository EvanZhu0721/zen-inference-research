import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.NormNum

/-!
# One input for all minima along a checkpoint path

The first section works with arbitrary finite sets of edge occurrences. The
tree sections prove mass conservation, the input bound and its attainment
on every finite rooted tree. A three-leaf example tests the zero case.
-/

open scoped BigOperators
open Finset

noncomputable section
namespace OneOwner

section Paths

variable {I E Y : Type*} [Fintype I] [Nonempty I]

/-- A minimum over the same finite, nonempty input set throughout. -/
def least (g : I → ℝ) : ℝ := univ.inf' univ_nonempty g

theorem least_le (g : I → ℝ) (i : I) : least g ≤ g i :=
  inf'_le g (mem_univ i)

theorem attained (g : I → ℝ) : ∃ i, least g = g i := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_inf' univ_nonempty g
  exact ⟨i, h⟩

variable (p : I → E → ℝ)

/-- The minimum transition to a child, over inputs. -/
def f (e : E) := least fun i => p i e

/-- The smallest mass any input assigns to the whole prefix. -/
def C (s : Finset E) := least fun i => ∏ e ∈ s, p i e

/-- Product of the edge minima from the root. The book's backward value
W at a node instead sums the products on continuations from that node. -/
def F (s : Finset E) := ∏ e ∈ s, f p e

/-- Input i attains every edge minimum on s. Ties are allowed. -/
def Owns (s : Finset E) (i : I) := ∀ e ∈ s, p i e = f p e

theorem f_le (i : I) (e : E) : f p e ≤ p i e :=
  least_le (fun j => p j e) i

theorem f_pos (hp : ∀ i e, 0 < p i e) (e : E) : 0 < f p e := by
  obtain ⟨i, hi⟩ := attained fun j => p j e
  exact (hp i e).trans_eq hi.symm

variable {p}
variable (hp : ∀ i e, 0 ≤ p i e)

theorem f_nonneg (e : E) : 0 ≤ f p e :=
  le_inf' univ_nonempty _ fun i _ => hp i e

theorem F_le_C (s : Finset E) : F p s ≤ C p s :=
  le_inf' univ_nonempty _ fun i _ =>
    prod_le_prod (fun e _ => f_nonneg hp e) (fun e _ => f_le p i e)

/-- One zero factor gives an actual zero-probability input for the whole path. -/
theorem C_eq_zero_iff (s : Finset E) : C p s = 0 ↔ F p s = 0 := by
  have hF : 0 ≤ F p s := prod_nonneg fun e _ => f_nonneg hp e
  constructor
  · intro hc
    exact le_antisymm ((F_le_C hp s).trans hc.le) hF
  · intro hpos
    obtain ⟨e, he, hz⟩ := prod_eq_zero_iff.mp hpos
    obtain ⟨i, hi⟩ := attained fun j => p j e
    have hi0 : p i e = 0 := hi.symm.trans hz
    have hprod : (∏ a ∈ s, p i a) = 0 := prod_eq_zero_iff.mpr ⟨e, he, hi0⟩
    exact le_antisymm ((least_le (fun j => ∏ a ∈ s, p j a) i).trans hprod.le)
      (hF.trans (F_le_C hp s))

theorem F_pos_iff (s : Finset E) : 0 < F p s ↔ ∀ e ∈ s, 0 < f p e := by
  refine ⟨fun h e he => lt_of_le_of_ne (f_nonneg hp e) ?_, fun h => prod_pos h⟩
  exact fun h0 => h.ne' (prod_eq_zero_iff.mpr ⟨e, he, h0.symm⟩)

/-- Equality on a path requires a common minimizer exactly in the positive case. -/
theorem C_eq_F_iff (s : Finset E) :
    C p s = F p s ↔ (0 < F p s → ∃ i, Owns p s i) := by
  constructor
  · intro h hpos
    obtain ⟨i, hi⟩ := attained fun j => ∏ e ∈ s, p j e
    refine ⟨i, fun e he => le_antisymm (le_of_not_gt fun hlt => ?_) (f_le p i e)⟩
    have hprod : F p s < ∏ a ∈ s, p i a :=
      prod_lt_prod ((F_pos_iff hp s).mp hpos) (fun a _ => f_le p i a) ⟨e, he, hlt⟩
    exact hprod.ne (h.symm.trans hi)
  · intro h
    by_cases hpos : 0 < F p s
    · obtain ⟨i, hi⟩ := h hpos
      have heq : (∏ e ∈ s, p i e) = F p s := prod_congr rfl hi
      exact le_antisymm ((least_le (fun j => ∏ e ∈ s, p j e) i).trans heq.le) (F_le_C hp s)
    · have hz := le_antisymm (le_of_not_gt hpos) (prod_nonneg fun e _ => f_nonneg hp e)
      exact ((C_eq_zero_iff hp s).mpr hz).trans hz.symm

variable [Fintype Y] (path : Y → Finset E)

/-- The two expressions in (3), with one term for each terminal answer. -/
def q (p : I → E → ℝ) (paths : Y → Finset E) := 1 - ∑ y, C p (paths y)
def Q (p : I → E → ℝ) (paths : Y → Finset E) := 1 - ∑ y, F p (paths y)

theorem q_le_Q : q p path ≤ Q p path :=
  sub_le_sub_left (sum_le_sum fun y _ => F_le_C hp (path y)) 1

theorem q_eq_Q_iff :
    q p path = Q p path ↔ ∀ y, 0 < F p (path y) → ∃ i, Owns p (path y) i := by
  rw [q, Q, sub_right_inj, eq_comm, sum_eq_sum_iff_of_le (fun y _ => F_le_C hp (path y))]
  simp only [mem_univ, forall_true_left, eq_comm (a := F p _), C_eq_F_iff hp]

theorem q_lt_Q_iff :
    q p path < Q p path ↔ ∃ y, 0 < F p (path y) ∧ ¬ ∃ i, Owns p (path y) i := by
  rw [lt_iff_le_and_ne, and_iff_right (q_le_Q hp path), ne_eq, q_eq_Q_iff hp path]
  rw [not_forall]
  exact exists_congr fun _ => Classical.not_imp

end Paths

/-! ## Rooted trees

Every non-root vertex names its incoming edge. The path equations certify
that following parents terminates, since each step removes one vertex.
The value of parent at the root is immaterial.
-/

structure Tree (V : Type*) [DecidableEq V] where
  root : V
  parent : V → V
  path : V → Finset V
  start : path root = ∅
  step : ∀ v, v ≠ root → path v = insert v (path (parent v))
  fresh : ∀ v, v ≠ root → v ∉ path (parent v)

namespace Tree

variable {V : Type*} [DecidableEq V] [Fintype V] (T : Tree V)

def children (u : V) := (univ.erase T.root).filter fun v => T.parent v = u

theorem child_iff {u v : V} :
    v ∈ T.children u ↔ v ≠ T.root ∧ T.parent v = u := by
  simp [children]

abbrev Leaf := {y : V // T.children y = ∅}

def route (y : T.Leaf) := T.path y.val

def depth (u : V) := (T.path u).card

theorem deeper {u v : V} (h : v ∈ T.children u) : T.depth u < T.depth v := by
  obtain ⟨hv, rfl⟩ := T.child_iff.mp h
  unfold depth
  rw [T.step v hv, card_insert_of_not_mem (T.fresh v hv)]
  exact Nat.lt_succ_self _

/-- Induction from the root, justified by the cardinalities of the paths. -/
theorem fromRoot {P : V → Prop} (base : P T.root)
    (step : ∀ u v, v ∈ T.children u → P u → P v) (v : V) : P v := by
  induction v using (measure T.depth).wf.induction with
  | h v ih =>
    by_cases hv : v = T.root
    · exact hv.symm ▸ base
    · have hc : v ∈ T.children (T.parent v) := T.child_iff.mpr ⟨hv, rfl⟩
      exact step _ _ hc (ih _ (T.deeper hc))

def Anc (u v : V) := u = T.root ∨ u ∈ T.path v

theorem self_anc (u : V) : T.Anc u u := by
  by_cases h : u = T.root
  · exact Or.inl h
  · exact Or.inr (by rw [T.step u h]; exact mem_insert_self _ _)

theorem child_path {u v : V} (h : v ∈ T.children u) :
    T.path v = insert v (T.path u) := by
  obtain ⟨hv, rfl⟩ := T.child_iff.mp h
  exact T.step v hv

theorem next_child {a y : V} (ha : T.Anc a y) (hne : a ≠ y) :
    ∃ b ∈ T.children a, b ∈ T.path y := by
  induction y using T.fromRoot with
  | base => simp [Anc, T.start, hne] at ha
  | step u v h ih =>
    rw [T.child_path h]
    by_cases hau : a = u
    · exact ⟨v, hau.symm ▸ h, mem_insert_self _ _⟩
    · have hprev : T.Anc a u := by
        simpa [Anc, T.child_path h, hne] using ha
      obtain ⟨b, hb, hb'⟩ := ih hprev hau
      exact ⟨b, hb, mem_insert_of_mem hb'⟩

/-- Two different outgoing edges of one node cannot lie on the same route. -/
theorem siblings_exclusive {u a b : V} (ha : a ∈ T.children u)
    (hb : b ∈ T.children u) (hne : a ≠ b) (y : V) :
    a ∈ T.path y → b ∉ T.path y := by
  obtain ⟨ha0, ha1⟩ := T.child_iff.mp ha
  obtain ⟨hb0, hb1⟩ := T.child_iff.mp hb
  induction y using T.fromRoot with
  | base => simp [T.start]
  | step x y h ih =>
    rw [T.child_path h, mem_insert, mem_insert]
    have hy := (T.child_iff.mp h).2
    rintro (rfl | hax) (rfl | hbx)
    · exact hne rfl
    · exact T.fresh b hb0 (by rwa [hb1, ← ha1, hy])
    · exact T.fresh a ha0 (by rwa [ha1, ← hb1, hy])
    · exact ih hax hbx

/-- A deepest descendant must be a leaf. -/
theorem leaf_below (a : V) : ∃ y : T.Leaf, T.Anc a y.val := by
  classical
  let s := univ.filter (T.Anc a)
  have hs : s.Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ a, T.self_anc a⟩⟩
  obtain ⟨u, hu, hmax⟩ := exists_max_image s T.depth hs
  have hau := (mem_filter.mp hu).2
  have ht : T.children u = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨v, hv⟩
    apply (T.deeper hv).not_le
    apply hmax v
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact hau.imp_right (by rw [T.child_path hv]; exact mem_insert_of_mem)
  exact ⟨⟨u, ht⟩, hau⟩

instance leafNonempty : Nonempty T.Leaf := (T.leaf_below T.root).nonempty

theorem end_of_route {y : T.Leaf} {v : V} (h : T.Anc y.val v) : y.val = v := by
  by_contra hne
  obtain ⟨b, hb, _⟩ := T.next_child h hne
  rw [y.property] at hb
  exact not_mem_empty b hb

/-- The last common vertex of different leaves has two distinct next edges. -/
theorem split {y z : T.Leaf} (hne : y ≠ z) :
    ∃ u a b, a ∈ T.children u ∧ b ∈ T.children u ∧ a ≠ b ∧
      a ∈ T.route y ∧ b ∈ T.route z := by
  classical
  let s := univ.filter fun v => T.Anc v y.val ∧ T.Anc v z.val
  have hs : s.Nonempty :=
    ⟨T.root, mem_filter.mpr ⟨mem_univ _, Or.inl rfl, Or.inl rfl⟩⟩
  obtain ⟨u, hu, hmax⟩ := exists_max_image s T.depth hs
  obtain ⟨hy, hz⟩ := (mem_filter.mp hu).2
  have ny : u ≠ y.val := by
    rintro rfl
    exact hne (Subtype.ext (T.end_of_route hz))
  have nz : u ≠ z.val := by
    rintro rfl
    exact hne (Subtype.ext (T.end_of_route hy).symm)
  obtain ⟨a, ha, ay⟩ := T.next_child hy ny
  obtain ⟨b, hb, bz⟩ := T.next_child hz nz
  refine ⟨u, a, b, ha, hb, ?_, ay, bz⟩
  rintro rfl
  exact (T.deeper ha).not_le
    (hmax a (mem_filter.mpr ⟨mem_univ _, Or.inr ay, Or.inr bz⟩))

/-! ## Path sums and normalized rows -/

/-- Flow on every child edge is counted once, including at unary nodes. -/
theorem child_sum (g : V → ℝ) :
    ∑ u, ∑ v ∈ T.children u, g v = ∑ v ∈ univ.erase T.root, g v :=
  sum_fiberwise _ T.parent g

/-- The net flow at internal vertices telescopes to a boundary difference. -/
theorem balance (g : V → ℝ) :
    (∑ y : T.Leaf, g y.val) = g T.root +
      ∑ u ∈ univ.filter (fun u => T.children u ≠ ∅), ((∑ v ∈ T.children u, g v) - g u) := by
  have hpart := sum_filter_add_sum_filter_not univ (fun u => T.children u = ∅) g
  have hleaf : ∑ u ∈ univ.filter (fun u => T.children u = ∅), g u =
      ∑ y : T.Leaf, g y.val := sum_subtype _ (fun _ => by simp) g
  have hsum : (∑ u ∈ univ.filter (fun u => T.children u ≠ ∅), ∑ v ∈ T.children u, g v)
      = ∑ v ∈ univ.erase T.root, g v := by
    rw [← T.child_sum g]
    refine sum_subset (filter_subset _ _) ?_
    intro u hu h
    have hem : T.children u = ∅ := by simpa [hu] using h
    rw [hem, sum_empty]
  rw [sum_sub_distrib, hsum, ← add_sub_assoc, add_comm (g T.root),
    sum_erase_add _ _ (mem_univ _), ← hleaf, ← hpart, add_sub_cancel_right]

theorem path_mul (r : V → ℝ) {u v : V} (h : v ∈ T.children u) :
    (∏ e ∈ T.path v, r e) = (∏ e ∈ T.path u, r e) * r v := by
  obtain ⟨hv, rfl⟩ := T.child_iff.mp h
  rw [T.step v hv, prod_insert (T.fresh v hv), mul_comm]

/-- Expand the book's backward recursion at the root into a sum over leaves. -/
theorem expand (r B : V → ℝ) (ht : ∀ y : T.Leaf, B y.val = 1)
    (hb : ∀ u, T.children u ≠ ∅ → B u = ∑ v ∈ T.children u, r v * B v) :
    B T.root = ∑ y : T.Leaf, ∏ e ∈ T.route y, r e := by
  let g := fun u => (∏ e ∈ T.path u, r e) * B u
  have flow : ∀ u, T.children u ≠ ∅ → (∑ v ∈ T.children u, g v) = g u := by
    intro u hu
    dsimp [g]
    rw [hb u hu, mul_sum]
    exact sum_congr rfl fun v hv => by rw [T.path_mul r hv, mul_assoc]
  have h := T.balance g
  rw [sum_eq_zero (fun u hu => sub_eq_zero.mpr (flow u (mem_filter.mp hu).2)), add_zero] at h
  calc
    B T.root = g T.root := by simp [g, T.start]
    _ = ∑ y : T.Leaf, g y.val := h.symm
    _ = _ := sum_congr rfl fun y _ => by simp only [g, ht y, mul_one, route]

/-- Only nonterminal nodes have a conditional probability row. -/
def Normalized (r : V → ℝ) :=
  ∀ u, T.children u ≠ ∅ → ∑ v ∈ T.children u, r v = 1

theorem total_mass {r : V → ℝ} (h : T.Normalized r) :
    ∑ y : T.Leaf, ∏ e ∈ T.route y, r e = 1 := by
  exact (T.expand r (fun _ => 1) (fun _ => rfl)
    (fun u hu => by simpa using (h u hu).symm)).symm

/-- For a normalized family, summing over terminals below a prefix recovers
its path probability. This connects C to prefix masses defined by summation. -/
theorem prefix_mass {r : V → ℝ} (h : T.Normalized r) (a : V) :
    (∑ y : T.Leaf, if a = T.root ∨ a ∈ T.route y then (∏ e ∈ T.route y, r e) else 0) =
      ∏ e ∈ T.path a, r e := by
  by_cases ha : a = T.root
  · subst a
    simpa [T.start] using T.total_mass h
  let m := fun u => ∏ e ∈ T.path u, r e
  let g := fun u => if a ∈ T.path u then m u else 0
  have localFlow : ∀ u v, v ∈ T.children u →
      g v = g u * r v + (if v = a then m a else 0) := by
    intro u v hv
    by_cases he : v = a
    · subst v
      have hu := (T.child_iff.mp hv).2
      have hn : a ∉ T.path u := hu ▸ T.fresh a ha
      simp [g, T.child_path hv, hn]
    · have hm : m v = m u * r v := T.path_mul r hv
      by_cases hu : a ∈ T.path u <;> simp [g, T.child_path hv, he, Ne.symm he, hu, hm]
  have defect : ∀ u, T.children u ≠ ∅ →
      (∑ v ∈ T.children u, g v) - g u = if T.parent a = u then m a else 0 := by
    intro u hu
    rw [sum_congr rfl (localFlow u), sum_add_distrib, ← mul_sum, h u hu,
      mul_one, add_sub_cancel_left, sum_ite_eq']
    simp only [T.child_iff, ha, ne_eq, not_false_eq_true, true_and]
  have hp : T.parent a ∈ univ.filter (fun u => T.children u ≠ ∅) :=
    mem_filter.mpr ⟨mem_univ _, nonempty_iff_ne_empty.mp ⟨a, T.child_iff.mpr ⟨ha, rfl⟩⟩⟩
  have ht := T.balance g
  rw [sum_congr rfl (fun u hu => defect u (mem_filter.mp hu).2),
      sum_ite_eq, if_pos hp, show g T.root = 0 by simp [g, T.start], zero_add] at ht
  simpa only [ha, false_or, route, g, m] using ht

/-- Conversely the multiplicative chain rule works even at an unreachable
parent. Its outgoing probabilities need no division by that parent's mass. -/
theorem chain_rule (P r : V → ℝ) (hr : P T.root = 1)
    (hs : ∀ u v, v ∈ T.children u → P v = P u * r v) (y : V) :
    P y = ∏ e ∈ T.path y, r e := by
  induction y using T.fromRoot with
  | base => simp [T.start, hr]
  | step u v h ih => rw [hs u v h, ih, T.path_mul r h]

theorem root_absent (y : V) : T.root ∉ T.path y := by
  induction y using T.fromRoot with
  | base => simp [T.start]
  | step u v hv ih =>
    simp [T.child_path hv, ih, Ne.symm (T.child_iff.mp hv).1]

/-! ## The edge criterion in the text following (4) -/

theorem anc_subset {u y : V} (h : T.Anc u y) : T.path u ⊆ T.path y := by
  induction y using T.fromRoot with
  | base =>
    have hu : u = T.root := by simpa [Anc, T.start] using h
    rw [hu]
  | step a b hb ih =>
    by_cases hu : u = b
    · rw [hu]
    · have hp : T.Anc u a := by simpa [Anc, T.child_path hb, hu] using h
      rw [T.child_path hb]
      exact Subset.trans (ih hp) (subset_insert _ _)

/-- An edge may have its own witness, but that input must minimize *both*
the parent's whole prefix probability and the outgoing conditional. -/
theorem local_iff {I : Type*} [Fintype I] [Nonempty I] {p : I → V → ℝ}
    (hp : ∀ i e, 0 < p i e) :
    q p T.route = Q p T.route ↔
      ∀ u v, v ∈ T.children u → ∃ i,
        (∏ e ∈ T.path u, p i e) = C p (T.path u) ∧ p i v = f p v := by
  have hn := fun i e => (hp i e).le
  constructor
  · intro heq u v hv
    obtain ⟨y, hy⟩ := T.leaf_below v
    have hpos : 0 < F p (T.route y) := prod_pos fun e _ => f_pos p hp e
    obtain ⟨i, hi⟩ := (q_eq_Q_iff hn T.route).mp heq y hpos
    have hsub := T.anc_subset hy
    rw [T.child_path hv] at hsub
    have hown : Owns p (T.path u) i := fun e he => hi e (hsub (mem_insert_of_mem he))
    refine ⟨i, ?_, hi v (hsub (mem_insert_self _ _))⟩
    exact (prod_congr rfl hown).trans
      ((C_eq_F_iff hn _).mpr (fun _ => ⟨i, hown⟩)).symm
  · intro h
    have all : ∀ v, C p (T.path v) = F p (T.path v) := by
      intro v
      induction v using T.fromRoot with
      | base =>
        exact (C_eq_F_iff hn _).mpr fun _ =>
          ⟨Classical.arbitrary I, by simp [Owns, T.start]⟩
      | step u v hv ih =>
        obtain ⟨i, hi, he⟩ := h u v hv
        have hm : (∏ e ∈ T.path v, p i e) = F p (T.path v) := by
          rw [T.path_mul (p i) hv, hi, he, ih, F, F, T.path_mul (f p) hv]
        exact le_antisymm
          ((least_le (fun j => ∏ e ∈ T.path v, p j e) i).trans hm.le) (F_le_C hn _)
    exact congrArg (fun r : ℝ => 1 - r) (sum_congr rfl fun y _ => all y.val)

/-! ## Counting the inputs -/

variable {I : Type*} [Fintype I] [Nonempty I]

/-- Distinct children of the same node have disjoint sets of minimizers. -/
def Separated (p : I → V → ℝ) :=
  ∀ u a b, a ∈ T.children u → b ∈ T.children u → a ≠ b →
    ∀ i, p i a = f p a → p i b ≠ f p b

variable {T} {p : I → V → ℝ}

theorem unique_route (hd : T.Separated p) {y z : T.Leaf} {i : I}
    (hy : Owns p (T.route y) i) (hz : Owns p (T.route z) i) : y = z := by
  by_contra hne
  obtain ⟨u, a, b, ha, hb, hab, ay, bz⟩ := T.split hne
  exact hd u a b ha hb hab i (hy a ay) (hz b bz)

/-- Even with zeros, any set of positive-survival leaves needs at least
as many inputs if the two costs agree and sibling minima are disjoint. -/
theorem positive_leaf_bound (hp : ∀ i e, 0 ≤ p i e) (hd : T.Separated p)
    (heq : q p T.route = Q p T.route) (s : Finset T.Leaf)
    (hs : ∀ y ∈ s, 0 < F p (T.route y)) :
    s.card ≤ Fintype.card I := by
  have h : ∀ x : ↥s, ∃ i, Owns p (T.route x.val) i :=
    fun x => (q_eq_Q_iff hp T.route).mp heq x.val (hs _ x.property)
  let chooseOwner := fun x => Classical.choose (h x)
  have inj : Function.Injective chooseOwner := by
    intro x z hxz
    have hx : Owns p (T.route x.val) (chooseOwner x) := Classical.choose_spec (h x)
    rw [hxz] at hx
    exact Subtype.ext (unique_route hd hx (Classical.choose_spec (h z)))
  simpa using Fintype.card_le_of_injective chooseOwner inj

theorem leaf_bound (hp : ∀ i e, 0 < p i e) (hd : T.Separated p)
    (heq : q p T.route = Q p T.route) :
    Fintype.card T.Leaf ≤ Fintype.card I := by
  have h : ∀ y ∈ (univ : Finset T.Leaf), 0 < F p (T.route y) := by
    intro y _
    exact prod_pos fun e _ => f_pos p hp e
  exact positive_leaf_bound (fun i e => (hp i e).le) hd heq univ h

theorem strict_of_fewer_inputs (hp : ∀ i e, 0 < p i e) (hd : T.Separated p)
    (hcard : Fintype.card I < Fintype.card T.Leaf) : q p T.route < Q p T.route :=
  lt_of_le_of_ne (q_le_Q (fun i e => (hp i e).le) T.route)
    fun heq => hcard.not_le (leaf_bound hp hd heq)

/-! ## Attainment on every finite tree

Use one input per leaf. At each node, give weight 1 to the edge on the
input's route and 2 to every other child. Away from that route all weights
are 2. Divide by the row sum. No regularity of the branching degrees or
of the leaf depths is required.
-/

variable (T)

def weight (y : T.Leaf) (v : V) : ℝ := if v ∈ T.route y then 1 else 2

def rowSum (y : T.Leaf) (u : V) := ∑ v ∈ T.children u, T.weight y v

/-- The root is a dummy argument. There is no edge entering it. -/
def law (y : T.Leaf) (v : V) : ℝ :=
  if v = T.root then 1 else T.weight y v / T.rowSum y (T.parent v)

theorem weight_bounds (y : T.Leaf) (v : V) :
    1 ≤ T.weight y v ∧ T.weight y v ≤ 2 := by
  unfold weight
  split <;> simp [one_le_two]

theorem row_pos (y : T.Leaf) {u : V} (hu : T.children u ≠ ∅) :
    0 < T.rowSum y u :=
  sum_pos (fun v _ => zero_lt_one.trans_le (T.weight_bounds y v).1)
    (nonempty_iff_ne_empty.mpr hu)

theorem law_pos (y : T.Leaf) (v : V) : 0 < T.law y v := by
  unfold law
  split
  · exact zero_lt_one
  · rename_i hv
    have hc : v ∈ T.children (T.parent v) := T.child_iff.mpr ⟨hv, rfl⟩
    exact div_pos (zero_lt_one.trans_le (T.weight_bounds y v).1)
      (T.row_pos y (nonempty_iff_ne_empty.mp ⟨v, hc⟩))

theorem law_child (y : T.Leaf) {u v : V} (hv : v ∈ T.children u) :
    T.law y v = T.weight y v / T.rowSum y u := by
  obtain ⟨hne, hpar⟩ := T.child_iff.mp hv
  rw [law, if_neg hne, hpar]

theorem law_normalized (y : T.Leaf) : T.Normalized (T.law y) := by
  intro u hu
  rw [sum_congr rfl (fun _ hv => T.law_child y hv), ← sum_div]
  exact div_self (T.row_pos y hu).ne'

/-- Compare the normalized entries on an edge traversed by y but not z.
The comparison is strict as soon as the row has a second child. -/
theorem crossing (y z : T.Leaf) {u a : V} (ha : a ∈ T.children u)
    (hy : a ∈ T.route y) (hz : a ∉ T.route z) :
    T.law y a ≤ T.law z a ∧
      (∀ b ∈ T.children u, a ≠ b → T.law y a < T.law z a) := by
  have hu : T.children u ≠ ∅ := nonempty_iff_ne_empty.mp ⟨a, ha⟩
  have hle : ∀ c ∈ T.children u, T.weight z c ≤ 2 * T.weight y c := by
    intro c _
    exact (T.weight_bounds z c).2.trans
      (le_mul_of_one_le_right zero_le_two (T.weight_bounds y c).1)
  rw [T.law_child y ha, T.law_child z ha,
      show T.weight y a = 1 from if_pos hy, show T.weight z a = 2 from if_neg hz]
  constructor
  · rw [div_le_div_iff (T.row_pos y hu) (T.row_pos z hu), one_mul, rowSum, rowSum, mul_sum]
    exact sum_le_sum hle
  · intro b hb hab
    rw [div_lt_div_iff (T.row_pos y hu) (T.row_pos z hu), one_mul, rowSum, rowSum, mul_sum]
    apply sum_lt_sum hle
    refine ⟨b, hb, (T.weight_bounds z b).2.trans_lt ?_⟩
    have hn : b ∉ T.route y := T.siblings_exclusive ha hb hab y.val hy
    rw [show T.weight y b = 2 from if_neg hn]
    exact lt_mul_of_one_lt_right zero_lt_two one_lt_two

theorem law_owns (y : T.Leaf) : Owns T.law (T.route y) y := by
  intro a hy
  have ha0 : a ≠ T.root := by
    rintro rfl
    exact T.root_absent y.val hy
  have ha : a ∈ T.children (T.parent a) := T.child_iff.mpr ⟨ha0, rfl⟩
  refine le_antisymm (le_inf' univ_nonempty _ ?_) (f_le T.law y a)
  intro z _
  by_cases hz : a ∈ T.route z
  · have hrow : T.rowSum y (T.parent a) = T.rowSum z (T.parent a) := by
      refine sum_congr rfl fun b hb => ?_
      by_cases hab : a = b
      · subst b
        simp [weight, hy, hz]
      · have hby : b ∉ T.route y := T.siblings_exclusive ha hb hab y.val hy
        have hbz : b ∉ T.route z := T.siblings_exclusive ha hb hab z.val hz
        simp [weight, hby, hbz]
    rw [T.law_child y ha, T.law_child z ha, hrow]
    simp [weight, hy, hz]
  · exact (T.crossing y z ha hy hz).1

/-- At a branching node an edge's minimizers are exactly the leaves below it. -/
theorem law_min_iff {u a b : V} (ha : a ∈ T.children u) (hb : b ∈ T.children u)
    (hab : a ≠ b) (z : T.Leaf) : T.law z a = f T.law a ↔ a ∈ T.route z := by
  refine ⟨fun h => ?_, T.law_owns z a⟩
  by_contra hz
  obtain ⟨y, hy⟩ := T.leaf_below a
  have hay : a ∈ T.route y := hy.resolve_left (T.child_iff.mp ha).1
  exact ((T.crossing y z ha hay hz).2 b hb hab).not_le
    (h.le.trans (f_le T.law y a))

theorem law_separated : T.Separated T.law := by
  intro u a b ha hb hab y hy hz
  exact T.siblings_exclusive ha hb hab y.val
    ((T.law_min_iff ha hb hab y).mp hy) ((T.law_min_iff hb ha hab.symm y).mp hz)

theorem law_equal : q T.law T.route = Q T.law T.route :=
  (q_eq_Q_iff (fun y e => (T.law_pos y e).le) T.route).mpr fun y _ => ⟨y, T.law_owns y⟩

/-- A matching upper bound, with the input type literally equal to the leaf type. -/
theorem sharp :
    ∃ r : T.Leaf → V → ℝ, (∀ i e, 0 < r i e) ∧ (∀ i, T.Normalized (r i)) ∧
      T.Separated r ∧ q r T.route = Q r T.route :=
  ⟨T.law, T.law_pos, T.law_normalized, T.law_separated, T.law_equal⟩

/-- On a tree with at least two leaves, this equality has a genuine cost
strictly between zero and one. -/
theorem sharp_cost [Nontrivial T.Leaf] :
    0 < q T.law T.route ∧ q T.law T.route < 1 := by
  obtain ⟨y, z, hne⟩ := exists_pair_ne T.Leaf
  have hpos : ∀ v, 0 < f T.law v := f_pos T.law T.law_pos
  rw [T.law_equal, Q]
  constructor
  · apply sub_pos.mpr
    rw [← T.total_mass (T.law_normalized z)]
    refine sum_lt_sum (fun x _ => prod_le_prod (fun e _ => (hpos e).le)
      (fun e _ => f_le T.law z e)) ⟨y, mem_univ _, ?_⟩
    refine prod_lt_prod (fun e _ => hpos e) (fun e _ => f_le T.law z e) ?_
    by_contra h
    apply hne
    refine unique_route T.law_separated (i := z) ?_ (T.law_owns z)
    intro e he
    exact le_antisymm (le_of_not_gt fun hlt => h ⟨e, he, hlt⟩) (f_le T.law z e)
  · exact sub_lt_self _ (sum_pos (fun _ _ => prod_pos fun e _ => hpos e) univ_nonempty)

end Tree

/-! ## Why zero-survival leaves must be exempt

Take root 0 with children 1 and 2. Node 1 has children 3 and 4.
Both inputs reach every internal vertex. Only the transition to 3 has a
zero, and its minimizer conflicts with that of the transition to 1.
-/

namespace ZeroCase

def T : Tree (Fin 5) where
  root := 0
  parent := fun v => if v = 3 ∨ v = 4 then 1 else 0
  path := fun v => if v = 0 then ∅ else if v = 3 ∨ v = 4 then {v, 1} else {v}
  start := by decide
  step := by decide
  fresh := by decide

def p : Bool → Fin 5 → ℝ
  | false, v => if v = 1 then 1/4 else if v = 2 then 3/4 else 1/2
  | true, v => if v = 3 then 0 else if v = 4 then 1 else 1/2

private theorem val_three : ((3 : Fin 5) : ℕ) = 3 := rfl
private theorem val_four : ((4 : Fin 5) : ℕ) = 4 := rfl

theorem rows : (∀ i v, 0 ≤ p i v) ∧ (∀ i, T.Normalized (p i)) := by
  constructor
  · intro i v
    cases i <;> simp only [p] <;> split_ifs <;> norm_num
  · intro i u hu
    have branches : ∀ v, T.children v ≠ ∅ → v = 0 ∨ v = 1 := by decide
    rcases branches u hu with rfl | rfl
    · rw [show T.children 0 = {1, 2} by decide]
      cases i <;> norm_num [p, Fin.ext_iff, val_three, val_four, sum_insert]
    · rw [show T.children 1 = {3, 4} by decide]
      cases i <;> norm_num [p, Fin.ext_iff, val_three, val_four, sum_insert]

theorem least_bool (g : Bool → ℝ) : least g = min (g false) (g true) := by
  refine le_antisymm (le_min (least_le g false) (least_le g true))
    (le_inf' univ_nonempty _ ?_)
  intro i _
  cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem leaf_sum (g : Finset (Fin 5) → ℝ) :
    ∑ y : T.Leaf, g (T.route y) = g {2} + (g {3, 1} + g {4, 1}) := by
  have hl : ∀ v, v ∈ ({2, 3, 4} : Finset (Fin 5)) ↔ T.children v = ∅ := by decide
  have h : (∑ v ∈ ({2, 3, 4} : Finset (Fin 5)), g (T.path v)) =
      ∑ y : T.Leaf, g (T.route y) :=
    sum_subtype {2, 3, 4} hl (fun v => g (T.path v))
  rw [← h]
  norm_num [sum_insert, Fin.ext_iff, val_three, val_four, T]

/-- The stronger statement without the positivity test fails for
normalized laws of ordinary trees, with a nontrivial common cost. -/
theorem counterexample :
    q p T.route = 3/8 ∧ Q p T.route = 3/8 ∧
    ∃ y : T.Leaf, F p (T.route y) = 0 ∧ ¬ ∃ i, Owns p (T.route y) i := by
  refine ⟨?_, ?_, ⟨3, by decide⟩, ?_, ?_⟩
  · rw [q, leaf_sum (C p)]
    norm_num [C, least_bool, prod_insert, Fin.ext_iff, val_three, val_four, p, min_def]
  · rw [Q, leaf_sum (F p)]
    norm_num [F, f, least_bool, prod_insert, Fin.ext_iff, val_three, val_four, p, min_def]
  · change F p {3, 1} = 0
    norm_num [F, f, least_bool, prod_insert, Fin.ext_iff, val_three, val_four, p, min_def]
  · change ¬ ∃ i, Owns p {3, 1} i
    rintro ⟨i, hi⟩
    cases i
    · have h := hi 3 (by decide)
      norm_num [f, least_bool, Fin.ext_iff, val_three, val_four, p, min_def] at h
    · have h := hi 1 (by decide)
      norm_num [f, least_bool, Fin.ext_iff, val_three, val_four, p, min_def] at h

/-- This same example disproves counting *all* leaves in the presence
of zeros, even when the sibling separation hypothesis is retained. -/
theorem failure_of_full_count :
    T.Separated p ∧ Fintype.card Bool < Fintype.card T.Leaf := by
  constructor
  · have pairs : ∀ u a b, a ∈ T.children u → b ∈ T.children u → a ≠ b →
        (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
        (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by decide
    intro u a b ha hb hab i h1 h2
    rcases pairs u a b ha hb hab with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      cases i <;>
      norm_num [f, least_bool, Fin.ext_iff, val_three, val_four, p, min_def] at h1 h2
  · decide

end ZeroCase

/-! ## Dependency audit -/

#print axioms C_eq_zero_iff
#print axioms C_eq_F_iff
#print axioms q_le_Q
#print axioms q_eq_Q_iff
#print axioms q_lt_Q_iff
#print axioms Tree.expand
#print axioms Tree.total_mass
#print axioms Tree.prefix_mass
#print axioms Tree.chain_rule
#print axioms Tree.local_iff
#print axioms Tree.positive_leaf_bound
#print axioms Tree.leaf_bound
#print axioms Tree.strict_of_fewer_inputs
#print axioms Tree.law_min_iff
#print axioms Tree.sharp
#print axioms Tree.sharp_cost
#print axioms ZeroCase.rows
#print axioms ZeroCase.counterexample
#print axioms ZeroCase.failure_of_full_count

end OneOwner
end
