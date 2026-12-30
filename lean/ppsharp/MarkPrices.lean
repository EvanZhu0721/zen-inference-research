import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

/-!
# Exact prior prices for a random single mark

A tree pays for every probe, including repeats and probes after the first true
answer. Its observation is the entire transcript. We evaluate TV as a supremum
over events and the optimal price as an infimum over actual trees.
-/

noncomputable section
namespace MarkPrices

abbrev Word := ℕ → Bool
abbrev Trace := List (ℕ × Bool)

def blank : Word := fun _ => false
def marked (i : ℕ) : Word := fun j => decide (j = i)

inductive Tree where
  | stop
  | ask (bit : ℕ) (no yes : Tree)

namespace Tree

def run : Tree → Word → Trace
  | .stop, _ => []
  | .ask i a b, x => (i, x i) :: (if x i then b.run x else a.run x)

def depth : Tree → ℕ
  | .stop => 0
  | .ask _ a b => 1 + max a.depth b.depth

def legal (n : ℕ) : Tree → Prop
  | .stop => True
  | .ask i a b => i < n ∧ a.legal n ∧ b.legal n

def path : Tree → List ℕ
  | .stop => []
  | .ask i a _ => i :: a.path

/-- Stop on the first positive answer. -/
def scan : List ℕ → Tree
  | [] => .stop
  | i :: l => .ask i (scan l) .stop

@[simp] theorem path_scan (l : List ℕ) : (scan l).path = l := by
  induction l <;> simp [scan, path, *]

@[simp] theorem depth_scan (l : List ℕ) : (scan l).depth = l.length := by
  induction l <;> simp [scan, depth, *, Nat.add_comm]

theorem legal_scan {n : ℕ} {l : List ℕ} (h : ∀ i ∈ l, i < n) : (scan l).legal n := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    simp only [List.forall_mem_cons] at h
    exact ⟨h.1, ih h.2, trivial⟩

theorem path_le_depth (t : Tree) : t.path.length ≤ t.depth := by
  induction t with
  | stop => exact le_rfl
  | ask i a b ha _ =>
    simp only [path, List.length_cons, depth]
    omega

theorem path_legal {n : ℕ} {t : Tree} (h : t.legal n) : ∀ i ∈ t.path, i < n := by
  induction t with
  | stop => simp [path]
  | ask i a b ha _ =>
    rw [legal] at h
    rw [path, List.forall_mem_cons]
    exact ⟨h.1, ha h.2.1⟩

theorem blank_length (t : Tree) : (t.run blank).length = t.path.length := by
  induction t <;> simp [run, blank, path, *]

theorem same_trace (t : Tree) (i : ℕ) :
    t.run (marked i) = t.run blank ↔ i ∉ t.path := by
  induction t with
  | stop => simp [run, path]
  | ask j a b ha _ =>
    by_cases e : j = i
    · subst j
      simp [run, marked, blank, path]
    · simp [run, path, marked, blank, e, Ne.symm e] at ha ⊢
      exact ha

end Tree

def mass (w : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, w i

structure Law (n : ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ i < n, 0 ≤ w i
  total : mass w n = 1

variable {n : ℕ} {w : ℕ → ℝ} {p q : ℝ}

def seen (n : ℕ) (w : ℕ → ℝ) (l : List ℕ) : ℝ :=
  ∑ i ∈ (range n).filter (· ∈ l), w i

theorem seen_le_one (hw : Law n w) (l : List ℕ) : seen n w l ≤ 1 := by
  rw [← hw.total]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ =>
    hw.nonneg i (mem_range.mp hi)

/-- Probability of a transcript event under side zero. -/
def eventMass (n : ℕ) (w : ℕ → ℝ) (t : Tree) (E : Set Trace) : ℝ := by
  classical
  exact ∑ i ∈ range n, if t.run (marked i) ∈ E then w i else 0

def gap (n : ℕ) (w : ℕ → ℝ) (t : Tree) (E : Set Trace) : ℝ := by
  classical
  exact |(if t.run blank ∈ E then (1 : ℝ) else 0) - eventMass n w t E|

def tv (n : ℕ) (w : ℕ → ℝ) (t : Tree) : ℝ :=
  sSup (Set.range (gap n w t))

theorem best_event (hw : Law n w) (t : Tree) :
    IsGreatest (Set.range (gap n w t)) (seen n w t.path) := by
  classical
  have nonneg (i : ℕ) (hi : i ∈ range n) := hw.nonneg i (mem_range.mp hi)
  constructor
  · refine ⟨{x | x ≠ t.run blank}, ?_⟩
    have h : 0 ≤ seen n w t.path :=
      sum_nonneg fun i hi => nonneg i (mem_filter.mp hi).1
    simp [gap, eventMass, Ne, Tree.same_trace, seen, sum_filter] at h ⊢
    exact h
  · rintro _ ⟨E, rfl⟩
    unfold gap eventMass seen
    rw [sum_filter, abs_le]
    by_cases he : t.run blank ∈ E
    · rw [if_pos he, ← hw.total, mass, ← sum_sub_distrib, ← sum_neg_distrib]
      constructor <;> apply sum_le_sum <;> intro i hi <;> have h := nonneg i hi
      all_goals
        by_cases hp : i ∈ t.path
        · simp only [if_pos hp]
          split <;> linarith
        · rw [(t.same_trace i).mpr hp, if_pos he, if_neg hp]
          simp
    · rw [if_neg he, zero_sub, ← sum_neg_distrib, ← sum_neg_distrib]
      constructor <;> apply sum_le_sum <;> intro i hi <;> have h := nonneg i hi
      all_goals
        by_cases hp : i ∈ t.path
        · simp only [if_pos hp]
          split <;> linarith
        · rw [(t.same_trace i).mpr hp, if_neg he, if_neg hp] <;> simp

theorem tv_eq_seen (hw : Law n w) (t : Tree) : tv n w t = seen n w t.path :=
  (best_event hw t).csSup_eq

/-! ## Cost before and after stopping on a hit -/

/-- Query j is charged exactly when none of its predecessors saw the mark. -/
def effort (l : List ℕ) (i : ℕ) : ℝ :=
  ∑ j ∈ range l.length, if i ∈ l.take j then (0 : ℝ) else 1

theorem effort_cons (a : ℕ) (l : List ℕ) (i : ℕ) :
    effort (a :: l) i = 1 + if a = i then 0 else effort l i := by
  unfold effort
  rw [List.length_cons, sum_range_succ']
  by_cases e : a = i
  · subst a
    simp
  · simp [e, Ne.symm e, add_comm]

theorem effort_le (t : Tree) (i : ℕ) :
    effort t.path i ≤ ((t.run (marked i)).length : ℝ) := by
  induction t with
  | stop => simp [Tree.path, Tree.run, effort]
  | ask j a b ha _ =>
    rw [Tree.path, effort_cons, Tree.run, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_comm 1]
    by_cases e : j = i
    · simp [marked, e]
    · simpa [marked, e] using ha

theorem effort_scan (l : List ℕ) (i : ℕ) :
    (((Tree.scan l).run (marked i)).length : ℝ) = effort l i := by
  induction l with
  | nil => simp [Tree.scan, Tree.run, effort]
  | cons j l ih =>
    rw [Tree.scan, Tree.run, List.length_cons, Nat.cast_add, Nat.cast_one, effort_cons,
      add_comm 1]
    by_cases e : j = i
    · simp [marked, e, Tree.run]
    · simp [marked, e] at ih ⊢
      exact ih

/-- Direct expectation of the number of queries, with side one of prior p. -/
def cost (n : ℕ) (w : ℕ → ℝ) (p : ℝ) (t : Tree) : ℝ :=
  (1 - p) * (∑ i ∈ range n, w i * (t.run (marked i)).length) + p * (t.run blank).length

theorem stop_le (hw : Law n w) (hp : p ≤ 1) (t : Tree) :
    cost n w p (.scan t.path) ≤ cost n w p t := by
  unfold cost
  rw [Tree.blank_length, Tree.blank_length, Tree.path_scan]
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp)
  refine sum_le_sum fun i hi => ?_
  rw [effort_scan]
  exact mul_le_mul_of_nonneg_left (effort_le t i) (hw.nonneg i (mem_range.mp hi))

theorem scan_cost (hw : Law n w) (p : ℝ) (l : List ℕ) :
    cost n w p (.scan l) =
      ∑ j ∈ range l.length, (1 - (1 - p) * seen n w (l.take j)) := by
  have one_step (j : ℕ) :
      (∑ i ∈ range n, w i * if i ∈ l.take j then (0 : ℝ) else 1) =
        1 - seen n w (l.take j) := by
    conv_rhs => rw [← hw.total, mass, seen, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp
  unfold cost
  rw [Tree.blank_length, Tree.path_scan]
  have total_effort : (∑ i ∈ range n, w i * effort l i) =
      ∑ j ∈ range l.length, (1 - seen n w (l.take j)) := by
    simp_rw [effort, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => one_step j
  simp_rw [effort_scan, total_effort]
  rw [mul_sum, show p * (l.length : ℝ) = ∑ _j ∈ range l.length, p by
    rw [sum_const, card_range, nsmul_eq_mul, mul_comm], ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-! ## Exchange argument for prefixes -/

/-- Replace every lost index by an at least as heavy one. The larger set may
have extra elements, so only weights on that side need be nonnegative. -/
theorem exchange {s t : Finset ℕ} (hc : s.card ≤ t.card)
    (ht : ∀ j ∈ t, 0 ≤ w j)
    (he : ∀ i ∈ s \ t, ∀ j ∈ t \ s, w i ≤ w j) :
    ∑ i ∈ s, w i ≤ ∑ j ∈ t, w j := by
  have hcard : (s \ t).card ≤ (t \ s).card := by
    have a := card_sdiff_add_card_inter s t
    have b := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at b
    omega
  have left := sum_sdiff (f := w) (inter_subset_left : s ∩ t ⊆ s)
  have right := sum_sdiff (f := w) (inter_subset_right : s ∩ t ⊆ t)
  rw [sdiff_inter_self_left] at left
  rw [sdiff_inter_self_right] at right
  rw [← left, ← right]
  refine add_le_add ?_ le_rfl
  by_cases h : (t \ s).Nonempty
  · obtain ⟨j, hj, hmin⟩ := exists_min_image _ w h
    calc
      _ ≤ ∑ _i ∈ s \ t, w j := sum_le_sum fun i hi => he i hi j hj
      _ ≤ ∑ _i ∈ t \ s, w j := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
          (ht j (mem_sdiff.mp hj).1)
      _ ≤ _ := sum_le_sum hmin
  · have h₁ := not_nonempty_iff_eq_empty.mp h
    have h₂ : s \ t = ∅ := card_eq_zero.mp (by simpa [h₁] using hcard)
    simp [h₁, h₂]

theorem seen_valid {l : List ℕ} (h : ∀ i ∈ l, i < n) :
    seen n w l = ∑ i ∈ l.toFinset, w i := by
  have e : (range n).filter (· ∈ l) = l.toFinset := by
    ext i
    simp only [mem_filter, mem_range, List.mem_toFinset]
    exact and_iff_right_of_imp (h i)
  rw [seen, e]

def descending (w : ℕ → ℝ) (l : List ℕ) : List ℕ :=
  l.dedup.mergeSort (fun i j => w j ≤ w i)

theorem descending_spec (w : ℕ → ℝ) (l : List ℕ) :
    let d := descending w l
    d.Nodup ∧ List.Sorted (fun i j => w j ≤ w i) d ∧
    (∀ i, i ∈ d ↔ i ∈ l) ∧ d.length ≤ l.length := by
  let r := fun i j => w j ≤ w i
  letI : IsTotal ℕ r := ⟨fun i j => le_total (w j) (w i)⟩
  letI : IsTrans ℕ r := ⟨fun _ _ _ a b => le_trans b a⟩
  have perm := List.perm_mergeSort r l.dedup
  have hd : (descending w l).Nodup := perm.nodup_iff.mpr (List.nodup_dedup l)
  have hm : ∀ i, i ∈ descending w l ↔ i ∈ l :=
    fun i => perm.mem_iff.trans List.mem_dedup
  refine ⟨hd, List.sorted_mergeSort r _, hm, ?_⟩
  have he : (descending w l).toFinset = l.toFinset := by
    ext i
    simp [hm]
  rw [← List.toFinset_card_of_nodup hd, he]
  exact List.toFinset_card_le l

theorem descending_prefix (hw : Law n w) {l : List ℕ} (hl : ∀ i ∈ l, i < n) (k : ℕ) :
    seen n w (l.take k) ≤ seen n w ((descending w l).take k) := by
  let d := descending w l
  obtain ⟨hd, hs, hm, _⟩ := descending_spec w l
  have valid : ∀ i ∈ d, i < n := fun i hi => hl i ((hm i).mp hi)
  rw [seen_valid (fun i hi => hl i (List.take_subset k l hi)),
    seen_valid (fun i hi => valid i (List.take_subset k d hi))]
  apply exchange
  · have sub : (l.take k).toFinset ⊆ d.toFinset := by
      intro i hi
      exact List.mem_toFinset.mpr ((hm i).mpr (List.take_subset k l (List.mem_toFinset.mp hi)))
    have a := card_le_card sub
    have b := List.toFinset_card_le (l.take k)
    rw [List.toFinset_card_of_nodup hd] at a
    rw [List.length_take] at b
    rw [List.toFinset_card_of_nodup (hd.sublist (List.take_sublist k d)), List.length_take]
    exact le_min (b.trans (min_le_left _ _)) a
  · exact fun j hj => hw.nonneg j (valid j (List.take_subset k d (List.mem_toFinset.mp hj)))
  · intro i hi j hj
    obtain ⟨hi₁, hi₂⟩ := mem_sdiff.mp hi
    have mem : i ∈ d := (hm i).mpr (List.take_subset k l (List.mem_toFinset.mp hi₁))
    rw [← List.take_append_drop k d, List.mem_append] at mem
    exact hs.rel_of_mem_take_of_mem_drop (List.mem_toFinset.mp (mem_sdiff.mp hj).1)
      (mem.resolve_left fun h => hi₂ (List.mem_toFinset.mpr h))

/-- The same queried set, sorted and stopped on a hit, preserves TV while
weakly improving both conditional costs. This includes trees with repeats. -/
theorem reorder_tree (hw : Law n w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {t : Tree} (ht : t.legal n) :
    let s := Tree.scan (descending w t.path)
    s.legal n ∧ s.depth ≤ t.depth ∧ tv n w s = tv n w t ∧ cost n w p s ≤ cost n w p t := by
  let d := descending w t.path
  obtain ⟨_, _, hm, hlen⟩ := descending_spec w t.path
  have hl := Tree.path_legal ht
  refine ⟨Tree.legal_scan (fun i hi => hl i ((hm i).mp hi)), ?_, ?_, ?_⟩
  · rw [Tree.depth_scan]
    exact hlen.trans t.path_le_depth
  · rw [tv_eq_seen hw, tv_eq_seen hw, Tree.path_scan]
    simp [seen, hm]
  · refine le_trans ?_ (stop_le hw hp' t)
    rw [scan_cost hw, scan_cost hw]
    calc
      _ ≤ ∑ j ∈ range d.length, (1 - (1 - p) * seen n w (t.path.take j)) :=
        sum_le_sum fun j _ => sub_le_sub_left
          (mul_le_mul_of_nonneg_left (descending_prefix hw hl j) (sub_nonneg.mpr hp')) 1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hlen) fun j _ _ =>
        sub_nonneg.mpr (le_trans (mul_le_mul_of_nonneg_left (seen_le_one hw _)
          (sub_nonneg.mpr hp')) (by rw [mul_one]; exact sub_le_self _ hp))

/-! ## Best set of a given size -/

/-- Only the n coordinates of the cube must be ordered. -/
def Ranked (n : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≤ j → j < n → w j ≤ w i

theorem seen_le_mass (hw : Law n w) (hr : Ranked n w)
    {l : List ℕ} {k : ℕ} (hl : l.length ≤ k) (hk : k ≤ n) : seen n w l ≤ mass w k := by
  apply exchange
  · have sub : (range n).filter (· ∈ l) ⊆ l.toFinset :=
      fun _ hi => List.mem_toFinset.mpr (mem_filter.mp hi).2
    rw [card_range]
    exact (card_le_card sub).trans ((List.toFinset_card_le l).trans hl)
  · exact fun j hj => hw.nonneg j (lt_of_lt_of_le (mem_range.mp hj) hk)
  · intro i hi j hj
    obtain ⟨hi₁, hi₂⟩ := mem_sdiff.mp hi
    have hki : k ≤ i := Nat.le_of_not_lt (fun h => hi₂ (mem_range.mpr h))
    exact hr (le_trans (mem_range.mp (mem_sdiff.mp hj).1).le hki)
      (mem_range.mp (mem_filter.mp hi₁).1)

theorem seen_range {k : ℕ} (hk : k ≤ n) : seen n w (List.range k) = mass w k := by
  have e : (range n).filter (· ∈ List.range k) = range k := by
    ext i
    simp only [mem_filter, mem_range, List.mem_range]
    exact and_iff_right_of_imp fun h => lt_of_lt_of_le h hk
  rw [seen, e, mass]

def step (w : ℕ → ℝ) (p : ℝ) (i : ℕ) : ℝ := 1 - (1 - p) * mass w i

def bill (w : ℕ → ℝ) (p : ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, step w p i

def ordered (k : ℕ) : Tree := .scan (List.range k)

theorem ordered_valid {k : ℕ} (hk : k ≤ n) :
    (ordered k).legal n ∧ (ordered k).depth = k := by
  exact ⟨Tree.legal_scan (fun i hi => lt_of_lt_of_le (List.mem_range.mp hi) hk),
    by simp [ordered]⟩

theorem ordered_values (hw : Law n w) (p : ℝ) {k : ℕ} (hk : k ≤ n) :
    tv n w (ordered k) = mass w k ∧ cost n w p (ordered k) = bill w p k := by
  unfold ordered
  constructor
  · rw [tv_eq_seen hw, Tree.path_scan, seen_range hk]
  · rw [scan_cost hw, List.length_range]
    refine sum_congr rfl fun j hj => ?_
    have hjk := (mem_range.mp hj).le
    rw [List.take_range, min_eq_left hjk, seen_range (hjk.trans hk), step]

/-- For every adaptive tree, the global top k positions dominate its blank
branch of length k in *both* coordinates of the optimization problem. -/
theorem best_prefix (hw : Law n w) (hr : Ranked n w) (hp : p ≤ 1)
    {t : Tree} (hd : t.depth ≤ n) :
    tv n w t ≤ mass w t.path.length ∧ bill w p t.path.length ≤ cost n w p t := by
  have hk := t.path_le_depth.trans hd
  constructor
  · rw [tv_eq_seen hw]
    exact seen_le_mass hw hr le_rfl hk
  · refine le_trans ?_ (stop_le hw hp t)
    rw [scan_cost hw]
    refine sum_le_sum fun j hj => sub_le_sub_left (mul_le_mul_of_nonneg_left
      (seen_le_mass hw hr ?_ ((mem_range.mp hj).le.trans hk)) (sub_nonneg.mpr hp)) _
    rw [List.length_take]
    exact min_le_left _ _

/-- Prices are infima over positive-TV trees on the n-bit cube. -/
def prices (n : ℕ) (w : ℕ → ℝ) (p : ℝ) : Set ℝ :=
  {x | ∃ t : Tree, t.legal n ∧ t.depth ≤ n ∧ 0 < tv n w t ∧
    cost n w p t / tv n w t = x}

def V (n : ℕ) (w : ℕ → ℝ) (p : ℝ) : ℝ := sInf (prices n w p)

theorem step_nonneg (hw : Law n w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {i : ℕ} (hi : i ≤ n) : 0 ≤ step w p i := by
  have hm : mass w i ≤ 1 := by rw [← seen_range hi]; exact seen_le_one hw _
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hp')).trans
    (by rw [mul_one]; exact sub_le_self _ hp))

/-- A constant ratio at q is a local algebraic condition on w. -/
def Flat (n : ℕ) (w : ℕ → ℝ) (q D : ℝ) : Prop :=
  ∀ i < n, step w q i = D * w i

variable {D : ℝ}

theorem flat_bill (hf : Flat n w q D) {k : ℕ} (hk : k ≤ n) :
    bill w q k = D * mass w k := by
  rw [bill, mass, mul_sum]
  exact sum_congr rfl fun i hi => hf i (lt_of_lt_of_le (mem_range.mp hi) hk)

theorem prefix_price (hw : Law n w) (hf : Flat n w q D)
    {k : ℕ} (hk : k ≤ n) (hm : 0 < mass w k) :
    cost n w q (ordered k) / tv n w (ordered k) = D := by
  obtain ⟨h₁, h₂⟩ := ordered_values hw q hk
  rw [h₁, h₂, flat_bill hf hk, mul_div_cancel_right₀ _ hm.ne']

/-! ## Why the full scan attains the lower-prior minimum

Moving from q down to p subtracts (q-p) times the mass already tested
from each charge. Earlier positions have larger weights and less mass
already tested. Hence earlier charges per unit mass are weakly larger.
The cross products below also make sense at zero weights.
-/

theorem cross_step (hw : Law n w) (hr : Ranked n w) (hf : Flat n w q D)
    (hpq : p ≤ q) {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    step w p j * w i ≤ step w p i * w j := by
  have hi := lt_of_le_of_lt hij hj
  have mono : mass w i ≤ mass w j :=
    sum_le_sum_of_subset_of_nonneg (range_mono hij) fun a ha _ =>
      hw.nonneg a (lt_trans (mem_range.mp ha) hj)
  have h0 : 0 ≤ mass w j :=
    sum_nonneg fun a ha => hw.nonneg a (lt_trans (mem_range.mp ha) hj)
  have m := mul_le_mul_of_nonneg_left
    (mul_le_mul mono (hr hij hj) (hw.nonneg j hj) h0) (sub_nonneg.mpr hpq)
  have e (a : ℕ) (ha : a < n) :
      step w p a = D * w a - (q - p) * mass w a := by
    rw [← hf a ha, step, step]
    ring
  rw [e i hi, e j hj]
  linarith only [m]

theorem full_le_prefix (hw : Law n w) (hr : Ranked n w) (hf : Flat n w q D)
    (hpq : p ≤ q) {k : ℕ} (hk : k ≤ n) :
    bill w p n * mass w k ≤ bill w p k := by
  have h : (∑ j ∈ range n \ range k, step w p j) * mass w k ≤
      bill w p k * ∑ j ∈ range n \ range k, w j := by
    rw [sum_mul, mul_sum]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hj₁, hj₂⟩ := mem_sdiff.mp hj
    have hkj : k ≤ j := Nat.le_of_not_lt (fun h => hj₂ (mem_range.mpr h))
    rw [mass, bill, mul_sum, sum_mul]
    exact sum_le_sum fun i hi => cross_step hw hr hf hpq
      ((mem_range.mp hi).le.trans hkj) (mem_range.mp hj₁)
  have c : (∑ j ∈ range n \ range k, step w p j) + bill w p k = bill w p n :=
    sum_sdiff (range_mono hk)
  have m : (∑ j ∈ range n \ range k, w j) + mass w k = 1 :=
    (sum_sdiff (range_mono hk)).trans hw.total
  rw [← c, add_mul]
  calc
    _ ≤ bill w p k * (∑ j ∈ range n \ range k, w j) + bill w p k * mass w k :=
      add_le_add h le_rfl
    _ = _ := by rw [← mul_add, m, mul_one]

theorem tree_bound (hw : Law n w) (hr : Ranked n w) (hf : Flat n w q D)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) {t : Tree} (hd : t.depth ≤ n) :
    bill w p n * tv n w t ≤ cost n w p t := by
  have hp' := hpq.trans hq
  obtain ⟨hm, hc⟩ := best_prefix hw hr hp' hd
  have hbill : 0 ≤ bill w p n :=
    sum_nonneg fun _ hi => step_nonneg hw hp hp' (mem_range.mp hi).le
  exact (mul_le_mul_of_nonneg_left hm hbill).trans
    ((full_le_prefix hw hr hf hpq (t.path_le_depth.trans hd)).trans hc)

theorem minimum_full (hw : Law n w) (hr : Ranked n w) (hf : Flat n w q D)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    IsLeast (prices n w p) (bill w p n) := by
  constructor
  · obtain ⟨legal, depth⟩ := ordered_valid (le_refl n)
    obtain ⟨variation, expense⟩ := ordered_values hw p (le_refl n)
    rw [hw.total] at variation
    exact ⟨ordered n, legal, depth.le, variation.symm ▸ zero_lt_one,
      by rw [expense, variation, div_one]⟩
  · rintro _ ⟨t, _, hd, htv, rfl⟩
    exact (le_div_iff htv).mpr (tree_bound hw hr hf hp hpq hq hd)

theorem value_pair (hw : Law n w) (hr : Ranked n w) (hf : Flat n w q D)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    V n w p = bill w p n ∧ V n w q = D := by
  refine ⟨(minimum_full hw hr hf hp hpq hq).csInf_eq, ?_⟩
  have h := (minimum_full hw hr hf (hp.trans hpq) le_rfl hq).csInf_eq
  rw [flat_bill hf (le_refl n), hw.total, mul_one] at h
  exact h

/-! ## The endpoint q = 1 -/

def uniform (n : ℕ) (_i : ℕ) : ℝ := 1 / (n : ℝ)

theorem uniform_mass (n k : ℕ) : mass (uniform n) k = (k : ℝ) / n := by
  unfold mass uniform
  rw [sum_const, nsmul_eq_mul, card_range]
  ring

theorem uniform_spec (hn : 0 < n) :
    Law n (uniform n) ∧ Ranked n (uniform n) ∧ Flat n (uniform n) 1 n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨⟨fun i _ => by unfold uniform; positivity, ?_⟩, fun _ _ _ _ => le_rfl, ?_⟩
  · rw [uniform_mass, div_self hn'.ne']
  · intro i _
    rw [step, uniform]
    field_simp

theorem uniform_bill (n k : ℕ) (p : ℝ) :
    bill (uniform n) p k =
      (k : ℝ) - (1 - p) * k * ((k : ℝ) - 1) / (2 * (n : ℝ)) := by
  induction k with
  | zero => simp [bill]
  | succ k ih =>
    rw [bill, sum_range_succ, ← bill, ih, step, uniform_mass, Nat.cast_succ]
    by_cases e : (n : ℝ) = 0
    · simp [e]
    · field_simp
      ring

/-- Stopping on a hit alone does not imply that the blank path is distinct.
In dimension two a valid stopping scan can double the cost at prior one
without changing the positive TV. -/
theorem repeated_probe :
    let t := Tree.scan [0, 0]
    let s := Tree.scan [0]
    t.legal 2 ∧ t.depth = 2 ∧ ¬t.path.Nodup ∧
    tv 2 (uniform 2) t = tv 2 (uniform 2) s ∧ tv 2 (uniform 2) s = 1 / 2 ∧
    cost 2 (uniform 2) 1 t = 2 ∧ cost 2 (uniform 2) 1 s = 1 := by
  have hw := (uniform_spec (n := 2) (by simp)).1
  dsimp only
  refine ⟨Tree.legal_scan (by simp), by simp, by simp, ?_, ?_, ?_, ?_⟩
  · simp [tv_eq_seen hw, seen]
  · rw [tv_eq_seen hw, Tree.path_scan, seen_valid (by simp)]
    simp [uniform]
  · simp [cost, Tree.blank_length]
  · simp [cost, Tree.blank_length]

theorem endpoint_values (hn : 0 < n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    V n (uniform n) 1 = n ∧
    V n (uniform n) p =
      (p + (1 - p) * ((n : ℝ) + 1) / (2 * n)) * V n (uniform n) 1 := by
  obtain ⟨hw, hr, hf⟩ := uniform_spec hn
  obtain ⟨h₁, h₂⟩ := value_pair hw hr hf hp hp' le_rfl
  refine ⟨h₂, ?_⟩
  rw [h₁, h₂, uniform_bill]
  field_simp
  ring

theorem opposite_values (hn : 0 < n) :
    V n (uniform n) 0 = ((n : ℝ) + 1) / 2 ∧ V n (uniform n) 1 = n := by
  obtain ⟨h₁, h₀⟩ := endpoint_values hn (le_refl 0) zero_le_one
  refine ⟨?_, h₁⟩
  rw [h₀, h₁]
  field_simp
  ring

theorem opposite_ratio (hn : 0 < n) :
    V n (uniform n) 1 / V n (uniform n) 0 = 2 * (n : ℝ) / (n + 1) := by
  obtain ⟨h₀, h₁⟩ := opposite_values hn
  rw [h₀, h₁]
  field_simp
  ring

/-- The same explicit law refutes every smaller comparison factor. -/
theorem opposite_obstruction (hn : 0 < n) {C : ℝ} (h : C < 2 * (n : ℝ) / (n + 1)) :
    Law n (uniform n) ∧ C * V n (uniform n) 0 < V n (uniform n) 1 := by
  rw [← opposite_ratio hn] at h
  have pos : 0 < V n (uniform n) 0 := by
    rw [(opposite_values hn).1]
    positivity
  exact ⟨(uniform_spec hn).1, (lt_div_iff pos).mp h⟩

/-! ## Interior geometric construction -/

def root (n : ℕ) (q : ℝ) : ℝ := q ^ (1 / (n : ℝ))

def geometric (n : ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  (1 - root n q) / (1 - q) * root n q ^ i

def geoPrice (n : ℕ) (q : ℝ) : ℝ := (1 - q) / (1 - root n q)

theorem root_spec (hn : 0 < n) (hq : 0 < q) (hq' : q < 1) :
    0 < root n q ∧ root n q < 1 ∧ root n q ^ n = q := by
  unfold root
  refine ⟨Real.rpow_pos_of_pos hq _, Real.rpow_lt_one hq.le hq' (by positivity), ?_⟩
  rw [one_div, Real.rpow_inv_natCast_pow hq.le hn.ne']

theorem geometric_mass (n k : ℕ) (q : ℝ) :
    mass (geometric n q) k = (1 - root n q ^ k) / (1 - q) := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass, sum_range_succ, ← mass, ih, geometric, pow_succ]
    ring

theorem geometric_step (n i : ℕ) (hq' : q < 1) :
    step (geometric n q) q i = root n q ^ i := by
  rw [step, geometric_mass, mul_div_cancel₀ _ (sub_pos.mpr hq').ne']
  ring

theorem geometric_spec (hn : 0 < n) (hq : 0 < q) (hq' : q < 1) :
    Law n (geometric n q) ∧ Ranked n (geometric n q) ∧
      Flat n (geometric n q) q (geoPrice n q) := by
  obtain ⟨hr, hr', he⟩ := root_spec hn hq hq'
  have a := sub_pos.mpr hr'
  have b := sub_pos.mpr hq'
  refine ⟨⟨fun i _ => ?_, ?_⟩, ?_, ?_⟩
  · unfold geometric
    positivity
  · rw [geometric_mass, he, div_self b.ne']
  · intro i j hij _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le hij)
      (div_nonneg a.le b.le)
  · intro i _
    rw [geometric_step n i hq', geoPrice, geometric, ← mul_assoc]
    field_simp

theorem change_prior (w : ℕ → ℝ) (p q : ℝ) (k : ℕ) :
    (1 - q) * bill w p k = (1 - p) * bill w q k - (q - p) * k := by
  have e : (q - p) * k = ∑ _i ∈ range k, (q - p) := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  rw [bill, bill, e, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold step; ring

theorem geometric_values (hn : 0 < n) (hp : 0 ≤ p) (hpq : p < q) (hq : q < 1) :
    V n (geometric n q) q = geoPrice n q ∧
    V n (geometric n q) p =
      ((1 - p) / (1 - q) - (q - p) * n * (1 - root n q) / (1 - q) ^ 2) *
        V n (geometric n q) q := by
  have hq₀ := hp.trans_lt hpq
  obtain ⟨hw, hr, hf⟩ := geometric_spec hn hq₀ hq
  obtain ⟨hpv, hqv⟩ := value_pair hw hr hf hp hpq.le hq.le
  refine ⟨hqv, ?_⟩
  have eq := change_prior (geometric n q) p q n
  rw [flat_bill hf (le_refl n), hw.total, mul_one] at eq
  have a := sub_pos.mpr (root_spec hn hq₀ hq).2.1
  have b := sub_pos.mpr hq
  rw [hpv, hqv]
  apply mul_left_cancel₀ b.ne'
  rw [eq, geoPrice]
  field_simp
  ring

/-! ## Partition identification and sharpness for every p < q -/

/-- Residual mass z after the first i coordinates. -/
def residual (w : ℕ → ℝ) (i : ℕ) : ℝ := 1 - mass w i

theorem drop_eq_weight (w : ℕ → ℝ) (i : ℕ) :
    residual w i - residual w (i + 1) = w i := by
  unfold residual mass
  rw [sum_range_succ]
  ring

theorem uniform_partition (n i : ℕ) :
    residual (uniform n) i = 1 - (i : ℝ) / n := by
  rw [residual, uniform_mass]

theorem geometric_partition (n i : ℕ) (hq : 0 < q) (hq' : q < 1) :
    q + (1 - q) * residual (geometric n q) i = q ^ ((i : ℝ) / n) := by
  calc
    _ = step (geometric n q) q i := by unfold residual step; ring
    _ = root n q ^ i := geometric_step n i hq'
    _ = _ := by
      rw [root, ← Real.rpow_mul_natCast hq.le]
      congr 1
      ring

def witness (n : ℕ) (q : ℝ) : ℕ → ℝ :=
  if q = 1 then uniform n else geometric n q

def factor (n : ℕ) (p q : ℝ) : ℝ :=
  if q = 1 then p + (1 - p) * ((n : ℝ) + 1) / (2 * n)
  else (1 - p) / (1 - q) - (q - p) * n * (1 - root n q) / (1 - q) ^ 2

theorem witness_spec (hn : 0 < n) (hq : 0 < q) (hq' : q ≤ 1) :
    Law n (witness n q) ∧ Ranked n (witness n q) ∧
      Flat n (witness n q) q (if q = 1 then (n : ℝ) else geoPrice n q) := by
  rcases hq'.eq_or_lt with e | h
  · subst q
    simpa only [witness, if_true] using uniform_spec hn
  · simpa only [witness, if_neg h.ne] using geometric_spec hn hq h

/-- Every nonempty prefix is informative and attains the same optimal price
at q. The valid depth of each tree is given by ordered_valid. -/
theorem prefix_optimal (hn : 0 < n) (hq : 0 < q) (hq' : q ≤ 1)
    {k : ℕ} (hk : k ≤ n) (hk' : 0 < k) :
    let u := witness n q
    0 < tv n u (ordered k) ∧ cost n u q (ordered k) / tv n u (ordered k) = V n u q ∧
    V n u q = if q = 1 then (n : ℝ) else geoPrice n q := by
  obtain ⟨hw, hr, hf⟩ := witness_spec hn hq hq'
  have h₀ : 0 < witness n q 0 := by
    refine lt_of_le_of_ne (hw.nonneg 0 hn) fun e => ?_
    have bad := hf 0 hn
    simp [step, mass, ← e] at bad
  have hm : 0 < mass (witness n q) k := by
    apply sum_pos'
    · exact fun i hi => hw.nonneg i (lt_of_lt_of_le (mem_range.mp hi) hk)
    · exact ⟨0, mem_range.mpr hk', h₀⟩
  have hv := (value_pair hw hr hf hq.le le_rfl hq').2
  exact ⟨(ordered_values hw q hk).1.symm ▸ hm, (prefix_price hw hf hk hm).trans hv.symm, hv⟩

/-- The infimum at p is actually achieved by this concrete depth-n tree. -/
theorem full_attains (hn : 0 < n) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    tv n (witness n q) (ordered n) = 1 ∧
    cost n (witness n q) p (ordered n) = V n (witness n q) p := by
  obtain ⟨hw, hr, hf⟩ := witness_spec hn (hp.trans_lt hpq) hq
  obtain ⟨ht, hc⟩ := ordered_values hw p (le_refl n)
  rw [ht, hw.total, hc, (value_pair hw hr hf hp hpq.le hq).1]
  exact ⟨rfl, rfl⟩

/-- Both cases of A_n are attained by the cube witness. The strict inequality
gives a counterexample to every proposed larger lower bound coefficient. -/
theorem sharp (hn : 0 < n) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    let u := witness n q
    Law n u ∧ 0 < V n u q ∧ V n u p = factor n p q * V n u q ∧
    ∀ B : ℝ, factor n p q < B → V n u p < B * V n u q := by
  have hq₀ := hp.trans_lt hpq
  have h : 0 < V n (witness n q) q ∧
      V n (witness n q) p = factor n p q * V n (witness n q) q := by
    rcases hq.eq_or_lt with e | hlt
    · subst q
      obtain ⟨h₁, h₂⟩ := endpoint_values hn hp hpq.le
      simp only [witness, factor, if_true]
      exact ⟨by rw [h₁]; positivity, h₂⟩
    · obtain ⟨h₁, h₂⟩ := geometric_values hn hp hpq hlt
      simp only [witness, factor, if_neg hlt.ne]
      refine ⟨?_, h₂⟩
      rw [h₁, geoPrice]
      exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr (root_spec hn hq₀ hlt).2.1)
  exact ⟨(witness_spec hn hq₀ hq).1, h.1, h.2, fun _ hb =>
    h.2.trans_lt (mul_lt_mul_of_pos_right hb h.1)⟩

#print axioms tv_eq_seen
#print axioms reorder_tree
#print axioms best_prefix
#print axioms minimum_full
#print axioms repeated_probe
#print axioms prefix_optimal
#print axioms opposite_values
#print axioms opposite_ratio
#print axioms opposite_obstruction
#print axioms drop_eq_weight
#print axioms uniform_partition
#print axioms geometric_partition
#print axioms full_attains
#print axioms sharp

end MarkPrices
end
