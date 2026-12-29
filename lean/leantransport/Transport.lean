import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Cover
import Mathlib.Tactic.Linarith

/-!
# Transport on finite prefix trees

The order points from ancestors to descendants. A row records the old prefix,
a column the new one. All masses are real and the finite sums include every
vertex. The construction first fills rows for the most constrained sources.
-/

noncomputable section
open Finset
open scoped Classical

namespace TreeTransport

variable {V : Type*} [Fintype V]

structure Law (p : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ p v
  total : ∑ v, p v = 1

variable [PartialOrder V]

/-- For a rooted tree, take the root to be the least vertex. The transport
proof also works for a forest, so it only needs chains of ancestors. -/
def AncestorChains (V : Type*) [PartialOrder V] : Prop :=
  ∀ ⦃x y z : V⦄, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x

def subtree (p : V → ℝ) (u : V) : ℝ :=
  ∑ v, if u ≤ v then p v else 0

def Dominates (p q : V → ℝ) : Prop := ∀ u, subtree p u ≤ subtree q u

structure Coupling (p q : V → ℝ) (M : V → V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ M x y
  row : ∀ x, ∑ y, M x y = p x
  col : ∀ y, ∑ x, M x y = q y
  support : ∀ x y, M x y ≠ 0 → x ≤ y

/-- The mass crossing into the subtree, including jumps over several edges. -/
def crossing (M : V → V → ℝ) (u : V) : ℝ :=
  ∑ x, if u ≤ x then 0 else subtree (M x) u

private theorem cut_sum (M : V → V → ℝ) (u : V) :
    subtree (fun y => ∑ x, M x y) u = ∑ x, subtree (M x) u := by
  unfold subtree
  rw [sum_comm (f := fun x y => if u ≤ y then M x y else 0)]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : u ≤ y <;> simp [h]

private theorem cut_row {M : V → V → ℝ} (hs : ∀ x y, M x y ≠ 0 → x ≤ y)
    {u x : V} (h : u ≤ x) : subtree (M x) u = ∑ y, M x y := by
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : M x y = 0
  · simp [hy]
  · exact if_pos (h.trans (hs x y hy))

theorem Coupling.crossing_eq {p q : V → ℝ} {M : V → V → ℝ}
    (h : Coupling p q M) (u : V) : crossing M u = subtree q u - subtree p u := by
  apply eq_sub_iff_add_eq.mpr
  rw [← show (fun y => ∑ x, M x y) = q from funext h.col, cut_sum]
  unfold crossing
  change _ + (∑ x, if u ≤ x then p x else 0) = _
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : u ≤ x
  · rw [if_pos hx, if_pos hx, zero_add, cut_row h.support hx, h.row]
  · simp [hx]

theorem Coupling.dominates {p q : V → ℝ} {M : V → V → ℝ}
    (h : Coupling p q M) : Dominates p q := by
  intro u
  rw [← sub_nonneg, ← h.crossing_eq]
  apply sum_nonneg
  intro x _
  split
  · exact le_rfl
  · exact sum_nonneg fun y _ => ite_nonneg (h.nonneg x y) le_rfl

/-- Allocate a row proportionally to residual capacity. At zero capacity
the required row has mass zero as well. -/
private theorem allocate (d : V → ℝ) (hd : ∀ y, 0 ≤ d y) (u : V)
    (a : ℝ) (ha : 0 ≤ a) (h : a ≤ subtree d u) :
    ∃ r : V → ℝ, (∀ y, 0 ≤ r y) ∧ (∑ y, r y) = a ∧
      (∀ y, r y ≤ d y) ∧ (∀ y, r y ≠ 0 → u ≤ y) := by
  by_cases hz : subtree d u = 0
  · have : a = 0 := le_antisymm (h.trans_eq hz) ha
    exact ⟨fun _ => 0, fun _ => le_rfl, by simp [this], hd, by simp⟩
  have hp := lt_of_le_of_ne (ha.trans h) (Ne.symm hz)
  let t := a / subtree d u
  have ht : 0 ≤ t := div_nonneg ha hp.le
  have ht' : t ≤ 1 := (div_le_iff hp).mpr (by simpa using h)
  refine ⟨fun y => t * (if u ≤ y then d y else 0), ?_, ?_, ?_, ?_⟩
  · exact fun y => mul_nonneg ht (ite_nonneg (hd y) le_rfl)
  · rw [← mul_sum]
    exact div_mul_cancel₀ a hz
  · intro y
    by_cases hy : u ≤ y
    · simp only [if_pos hy]
      exact mul_le_of_le_one_left (hd y) ht'
    · simpa [hy] using hd y
  · intro y hne
    by_contra hy
    simp [hy] at hne

/-- With a minimal source held back, no previously processed row outside
its subtree can use a destination in that subtree. -/
private theorem reserve (tree : AncestorChains V) {p q : V → ℝ} (hp : ∀ x, 0 ≤ p x)
    (dom : Dominates p q) (s : Finset V) (u : V) (hu : ∀ x ∈ s, ¬x < u)
    (M : V → V → ℝ) (nn : ∀ x y, 0 ≤ M x y)
    (row : ∀ x, ∑ y, M x y = if x ∈ s.erase u then p x else 0)
    (hs : ∀ x y, M x y ≠ 0 → x ≤ y) :
    p u ≤ subtree (fun y => q y - ∑ x, M x y) u := by
  have key : (∑ x, subtree (M x) u) + p u ≤ subtree p u := by
    rw [← show (∑ x, if x = u then p x else 0) = p u by simp, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : u ≤ x
    · rw [cut_row hs hx, row, if_pos hx]
      by_cases he : x = u
      · subst x
        simp
      · simp only [if_neg he, add_zero]
        split
        · exact le_rfl
        · exact hp x
    · have hx' : x ≠ u := fun h => hx (le_of_eq h.symm)
      rw [if_neg hx', if_neg hx, add_zero]
      apply le_of_eq
      refine sum_eq_zero fun y _ => ?_
      by_cases hy : u ≤ y
      · rw [if_pos hy]
        by_contra hxy
        have hxu := (tree (hs x y hxy) hy).resolve_right hx
        have hout : x ∉ s.erase u :=
          fun h => hu x (mem_of_mem_erase h) (lt_of_le_of_ne hxu hx')
        have hz := row x
        rw [if_neg hout] at hz
        exact hxy ((sum_eq_zero_iff_of_nonneg (fun v _ => nn x v)).mp hz y (mem_univ y))
      · exact if_neg hy
  have hd : subtree (fun y => q y - ∑ x, M x y) u =
      subtree q u - subtree (fun y => ∑ x, M x y) u := by
    unfold subtree
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : u ≤ y <;> simp [h]
  rw [hd, cut_sum, le_sub_iff_add_le, add_comm]
  exact key.trans (dom u)

private theorem partial_plan (tree : AncestorChains V) {p q : V → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (dom : Dominates p q) (s : Finset V) :
    ∃ M : V → V → ℝ, (∀ x y, 0 ≤ M x y) ∧
      (∀ x, ∑ y, M x y = if x ∈ s then p x else 0) ∧
      (∀ y, ∑ x, M x y ≤ q y) ∧ (∀ x y, M x y ≠ 0 → x ≤ y) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      exact ⟨fun _ _ => 0, by simp, by simp, by simpa using hq, by simp⟩
    obtain ⟨u, hu, hmin⟩ := s.exists_minimal h
    obtain ⟨M, nn, row, col, hs⟩ := ih (s.erase u) (erase_ssubset hu)
    obtain ⟨r, rn, rt, rb, rs⟩ := allocate _ (fun y => sub_nonneg.mpr (col y)) u (p u)
      (hp u) (reserve tree hp dom s u hmin M nn row hs)
    refine ⟨fun x y => M x y + if x = u then r y else 0, ?_, ?_, ?_, ?_⟩
    · exact fun x y => add_nonneg (nn x y) (ite_nonneg (rn y) le_rfl)
    · intro x
      by_cases he : x = u
      · subst x
        simp [sum_add_distrib, row, hu, rt]
      · simp [he, row]
    · intro y
      simpa [sum_add_distrib, add_comm] using (le_sub_iff_add_le.mp (rb y))
    · intro x y hxy
      by_contra h
      have hm : M x y = 0 := by_contra fun hn => h (hs x y hn)
      by_cases he : x = u
      · subst x
        exact h (rs y (by simpa [hm] using hxy))
      · simp [he, hm] at hxy

/-- Tree transport, also valid for equal finite masses other than one. -/
theorem transport_iff (tree : AncestorChains V) {p q : V → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 ≤ q x) (mass : ∑ x, p x = ∑ x, q x) :
    (∃ M, Coupling p q M) ↔ Dominates p q := by
  constructor
  · rintro ⟨M, h⟩
    exact h.dominates
  · intro dom
    obtain ⟨M, nn, r, c, hs⟩ := partial_plan tree hp hq dom univ
    have row : ∀ x, ∑ y, M x y = p x := by simpa using r
    refine ⟨M, nn, row, ?_, hs⟩
    have hz : ∑ y, (q y - ∑ x, M x y) = 0 := by
      rw [sum_sub_distrib, sum_comm]
      simp_rw [row, mass, sub_self]
    intro y
    exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun v _ => sub_nonneg.mpr (c v))).mp hz y (mem_univ y))).symm

theorem probability_transport_iff (tree : AncestorChains V) {p q : V → ℝ}
    (hp : Law p) (hq : Law q) : (∃ M, Coupling p q M) ↔ Dominates p q :=
  transport_iff tree hp.nonneg hq.nonneg (hp.total.trans hq.total.symm)

/-! ## Cumulative tables and the two differences in (F) -/

def children (s : V → ℝ) (u : V) : ℝ :=
  ∑ v, if u ⋖ v then s v else 0

def stop (s : V → ℝ) (u : V) : ℝ := s u - children s u

private theorem child_on_path (tree : AncestorChains V) {u y : V} (h : u < y) :
    ∃! v, u ⋖ v ∧ v ≤ y := by
  let s := univ.filter fun v => u < v ∧ v ≤ y
  have hs : s.Nonempty := ⟨y, mem_filter.mpr ⟨mem_univ y, h, le_rfl⟩⟩
  obtain ⟨v, hv, hmin⟩ := s.exists_minimal hs
  obtain ⟨huv, hvy⟩ := (mem_filter.mp hv).2
  have hc : u ⋖ v := ⟨huv, fun w huw hwv =>
    hmin w (mem_filter.mpr ⟨mem_univ w, huw, hwv.le.trans hvy⟩) hwv⟩
  refine ⟨v, ⟨hc, hvy⟩, ?_⟩
  rintro w ⟨hw, hwy⟩
  rcases tree hwy hvy with h' | h'
  · exact h'.eq_of_not_lt (hc.2 hw.lt)
  · exact (h'.eq_of_not_lt (hw.2 hc.lt)).symm

theorem stop_subtree (tree : AncestorChains V) (p : V → ℝ) : stop (subtree p) = p := by
  funext u
  have partition : children (subtree p) u = ∑ y, if u < y then p y else 0 := by
    calc
      _ = ∑ v, ∑ y, if u ⋖ v ∧ v ≤ y then p y else 0 := by
        refine sum_congr rfl fun v _ => ?_
        by_cases hv : u ⋖ v <;> simp [hv, subtree]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        by_cases h : u < y
        · obtain ⟨v, hv, huniq⟩ := child_on_path tree h
          rw [if_pos h, sum_eq_single v]
          · exact if_pos hv
          · exact fun w _ hw => if_neg (fun h' => hw (huniq w h'))
          · simp
        · rw [if_neg h]
          exact sum_eq_zero fun v _ => if_neg (fun hv => h (hv.1.lt.trans_le hv.2))
  unfold stop
  rw [partition]
  unfold subtree
  rw [← sum_sub_distrib, sum_eq_single u]
  · simp
  · intro y _ hy
    by_cases h : u ≤ y
    · simp [h, lt_of_le_of_ne h (Ne.symm hy)]
    · simp [h, show ¬u < y from fun hl => h hl.le]
  · simp

/-- At a maximal point of disagreement all child values coincide. -/
theorem stop_injective : Function.Injective (stop (V := V)) := by
  intro s t he
  by_contra hne
  let bad := univ.filter fun u => s u ≠ t u
  have hb : bad.Nonempty := by
    by_contra h
    exact hne (funext fun u => by_contra fun h' =>
      h ⟨u, mem_filter.mpr ⟨mem_univ u, h'⟩⟩)
  obtain ⟨u, hu, hmax⟩ := bad.exists_maximal hb
  have hchild : children s u = children t u := by
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : u ⋖ v
    · have e : s v = t v := by_contra fun h =>
        hmax v (mem_filter.mpr ⟨mem_univ v, h⟩) hv.lt
      simp [e]
    · simp [hv]
  have e := congrFun he u
  unfold stop at e
  rw [hchild] at e
  exact (mem_filter.mp hu).2 (sub_left_inj.mp e)

theorem subtree_stop (tree : AncestorChains V) (s : V → ℝ) : subtree (stop s) = s :=
  stop_injective (stop_subtree tree (stop s))

theorem edge_balance (b s : V → ℝ) (u : V) :
    stop b u + (s u - b u) = stop s u + children (fun v => s v - b v) u := by
  have hc : children (fun v => s v - b v) u = children s u - children b u := by
    unfold children
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : u ⋖ v <;> simp [h]
  rw [hc]
  unfold stop
  linarith

def Valid [OrderBot V] (s : V → ℝ) : Prop :=
  s ⊥ = 1 ∧ ∀ u, children s u ≤ s u

theorem valid_iff [OrderBot V] (tree : AncestorChains V) (s : V → ℝ) :
    Valid s ↔ Law (stop s) := by
  have hr : ∑ v, stop s v = s ⊥ := by
    simpa [subtree] using congrFun (subtree_stop tree s) ⊥
  exact ⟨fun h => ⟨fun v => sub_nonneg.mpr (h.2 v), hr.trans h.1⟩,
    fun h => ⟨hr.symm.trans h.total, fun v => sub_nonneg.mp (h.nonneg v)⟩⟩

theorem cumulative_transport_iff [OrderBot V] (tree : AncestorChains V) {b s : V → ℝ}
    (hb : Valid b) (hs : Valid s) :
    (∃ M, Coupling (stop b) (stop s) M) ↔ ∀ u, b u ≤ s u := by
  rw [probability_transport_iff tree ((valid_iff tree b).mp hb) ((valid_iff tree s).mp hs)]
  unfold Dominates
  rw [subtree_stop tree, subtree_stop tree]

theorem Coupling.leaf_stays {p q : V → ℝ} {M : V → V → ℝ}
    (h : Coupling p q M) {x y : V} (leaf : IsMax x) (hne : M x y ≠ 0) : x = y :=
  le_antisymm (h.support x y hne) (leaf (h.support x y hne))

/-! ## Stochastic kernels, including null fibres -/

variable {X : Type*} [Fintype X]

def point (x y : V) : ℝ := if y = x then 1 else 0

theorem point_law (x : V) : Law (point x) :=
  ⟨fun _ => ite_nonneg zero_le_one le_rfl, by simp [point]⟩

def normalize (r : V → ℝ) (a : ℝ) (fallback : V) (y : V) : ℝ :=
  if a = 0 then point fallback y else r y / a

/-- Both stochasticity and the multiplication identity hold on null fibres. -/
theorem normalize_spec (r : V → ℝ) (a : ℝ) (fallback : V)
    (nn : ∀ y, 0 ≤ r y) (mass : ∑ y, r y = a) :
    Law (normalize r a fallback) ∧ ∀ y, a * normalize r a fallback y = r y := by
  by_cases h : a = 0
  · have hz := (sum_eq_zero_iff_of_nonneg (fun y _ => nn y)).mp (mass.trans h)
    constructor
    · have he : normalize r a fallback = point fallback := by
        funext y
        simp [normalize, h]
      rw [he]
      exact point_law fallback
    · intro y
      rw [h, zero_mul, hz y (mem_univ y)]
  · have ha : 0 ≤ a := mass ▸ sum_nonneg fun y _ => nn y
    refine ⟨⟨fun y => ?_, ?_⟩, fun y => ?_⟩
    · simpa [normalize, h] using div_nonneg (nn y) ha
    · simp only [normalize, if_neg h, ← sum_div, mass, div_self h]
    · simpa [normalize, h] using mul_div_cancel₀ (r y) h

def forward (p : V → ℝ) (M : V → V → ℝ) (x : V) := normalize (M x) (p x) x

def backward (q : V → ℝ) (M : V → V → ℝ) (y : V) :=
  normalize (fun x => M x y) (q y) y

theorem Coupling.disintegrate {p q : V → ℝ} {M : V → V → ℝ}
    (h : Coupling p q M) :
    (∀ x, Law (forward p M x)) ∧ (∀ y, Law (backward q M y)) ∧
    ∀ x y, p x * forward p M x y = M x y ∧ q y * backward q M y x = M x y := by
  have r := fun x => normalize_spec (M x) (p x) x (h.nonneg x) (h.row x)
  have c := fun y => normalize_spec (fun x => M x y) (q y) y (fun x => h.nonneg x y) (h.col y)
  exact ⟨fun x => (r x).1, fun y => (c y).1, fun x y => ⟨(r x).2 y, (c y).2 x⟩⟩

theorem Coupling.forward_support {p q : V → ℝ} {M : V → V → ℝ}
    (h : Coupling p q M) (x y : V) (hne : forward p M x y ≠ 0) : x ≤ y := by
  by_cases hz : p x = 0
  · by_cases he : y = x
    · exact le_of_eq he.symm
    · simp [forward, normalize, hz, point, he] at hne
  · exact h.support x y (by rw [← (h.disintegrate.2.2 x y).1]; exact mul_ne_zero hz hne)

def mix (a : X → ℝ) (p : X → V → ℝ) (v : V) : ℝ :=
  ∑ x, a x * p x v

theorem mix_law {a : X → ℝ} {p : X → V → ℝ} (ha : Law a) (hp : ∀ x, Law (p x)) :
    Law (mix a p) := by
  refine ⟨fun v => sum_nonneg fun x _ => mul_nonneg (ha.nonneg x) ((hp x).nonneg v), ?_⟩
  unfold mix
  rw [sum_comm]
  simp_rw [← mul_sum, fun x => (hp x).total, mul_one, ha.total]

theorem subtree_mix (a : X → ℝ) (p : X → V → ℝ) :
    subtree (mix a p) = mix a (fun x => subtree (p x)) := by
  funext u
  unfold mix subtree
  simp_rw [mul_sum]
  rw [sum_comm (f := fun x v => a x * if u ≤ v then p x v else 0)]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : u ≤ y <;> simp [h]

theorem root_start [OrderBot V] (p : V → ℝ) (hp : Law p) :
    Coupling (point ⊥) p (fun x y => point (⊥ : V) x * p y) := by
  refine ⟨fun x y => mul_nonneg ((point_law ⊥).nonneg x) (hp.nonneg y), ?_, ?_, ?_⟩
  · intro x
    rw [← mul_sum, hp.total, mul_one]
  · intro y
    rw [← sum_mul, (point_law ⊥).total, one_mul]
  · intro x y h
    by_cases he : x = ⊥
    · rw [he]
      exact bot_le
    · simp [point, he] at h

/-! ## Complete histories

`Past W n` holds the first n entries, in order. The current entry is
separate. In particular, at level zero there is exactly one empty past.
The same finite state alphabet can be used at all layers by tagging states.
-/

universe u

def Past (W : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => Past W n × W

instance pastFinite (W : Type u) [Fintype W] : (n : ℕ) → Fintype (Past W n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 =>
    letI := pastFinite W n
    inferInstanceAs (Fintype (Past W n × W))

/-- A reverse transition indexed by i goes from layer i+1 to layer i. -/
abbrev Reverse (X : Type*) := ℕ → X → X → ℝ
abbrev Tables (X V : Type*) := ℕ → X → V → ℝ
abbrev Steps (X V : Type*) := ℕ → X → V → V → ℝ
abbrev Test (X V : Type*) (n : ℕ) := X → Past X n → Past V n → V → ℝ

variable (A : Reverse X) (p : Tables X V) (K : Steps X V)

/-- (R) with the last observation z fixed. -/
def experiment : (n : ℕ) → X → Past X n → ℝ
  | 0, _, _ => 1
  | n+1, z, x => A n z x.2 * experiment n x.2 x.1

/-- Conditional probability of the entire delivery path given the observations.
This product uses only the current observation and the previous prefix. -/
def policy : (n : ℕ) → Test X V n
  | 0, z, _, _, d => p 0 z d
  | n+1, z, x, h, d => policy n x.2 x.1 h.1 h.2 * K n z h.2 d

def joint (n : ℕ) (z : X) (x : Past X n) (h : Past V n) (d : V) : ℝ :=
  experiment A n z x * policy p K n z x h d

def mean (n : ℕ) (z : X) (f : Test X V n) : ℝ :=
  ∑ x, ∑ h, ∑ d, joint A p K n z x h d * f z x h d

/-- Test the history ending m observations before the current one. -/
def earlier {k : ℕ} (f : Test X V k) : (m : ℕ) → Test X V (k+m)
  | 0 => f
  | m+1 => fun _ x h _ => earlier f m x.2 x.1 h.1 h.2

/-- Integrate a function of observation k using m reverse transitions. -/
def pull (k : ℕ) (g : X → ℝ) : ℕ → X → ℝ
  | 0 => g
  | m+1 => fun z => ∑ w, A (k+m) z w * pull k g m w

def Increasing : (n : ℕ) → Past V n → V → Prop
  | 0, _, _ => True
  | n+1, h, d => Increasing n h.1 h.2 ∧ h.2 ≤ d

private theorem mean_zero (z : X) (f : Test X V 0) :
    mean A p K 0 z f = ∑ d, p 0 z d * f z PUnit.unit PUnit.unit d := by
  simp [mean, joint, experiment, policy, Past, pastFinite]

private theorem past_sum {W : Type*} [Fintype W] {n : ℕ} (f : Past W (n+1) → ℝ) :
    ∑ t, f t = ∑ x : Past W n, ∑ w : W, f (x,w) :=
  Fintype.sum_prod_type (f := fun t : Past W n × W => f t)

private theorem mean_succ (n : ℕ) (z : X) (f : Test X V (n+1)) :
    mean A p K (n+1) z f =
      ∑ w, A n z w * mean A p K n w
        (fun _ x h d => ∑ y, K n z d y * f z (x,w) (h,d) y) := by
  unfold mean
  rw [past_sum, sum_comm]
  simp only [past_sum, mul_sum, joint, experiment, policy, mul_assoc]

variable {A p K} {N : ℕ}

/-- Quantifiers stop at the horizon. No assumptions on fictitious later rows. -/
def ReverseLaws (A : Reverse X) (N : ℕ) := ∀ i, i < N → ∀ z, Law (A i z)
def LayerLaws (p : Tables X V) (N : ℕ) := ∀ i, i ≤ N → ∀ z, Law (p i z)
def StepLaws (K : Steps X V) (N : ℕ) := ∀ i, i < N → ∀ z d, Law (K i z d)

theorem experiment_law (ha : ReverseLaws A N) {n : ℕ} (hn : n ≤ N) (z : X) :
    Law (experiment A n z) := by
  induction n generalizing z with
  | zero =>
    constructor
    · intro _
      exact zero_le_one
    · simp [experiment, Past, pastFinite]
  | succ n ih =>
    have prev := ih (Nat.le_of_succ_le hn)
    constructor
    · intro x
      exact mul_nonneg ((ha n hn z).nonneg x.2) ((prev x.2).nonneg x.1)
    · rw [past_sum, sum_comm]
      simp only [experiment, ← mul_sum, fun w => (prev w).total, mul_one, (ha n hn z).total]

theorem policy_law (hp : ∀ z, Law (p 0 z)) (hk : StepLaws K N) {n : ℕ} (hn : n ≤ N)
    (z : X) (x : Past X n) :
    (∀ h d, 0 ≤ policy p K n z x h d) ∧ (∑ h, ∑ d, policy p K n z x h d) = 1 := by
  induction n generalizing z with
  | zero =>
    constructor
    · exact fun _ d => (hp z).nonneg d
    · simp [policy, Past, pastFinite, (hp z).total]
  | succ n ih =>
    obtain ⟨nn, tot⟩ := ih (Nat.le_of_succ_le hn) x.2 x.1
    constructor
    · exact fun h d => mul_nonneg (nn h.1 h.2) ((hk n hn z h.2).nonneg d)
    · rw [past_sum]
      simp only [policy, ← mul_sum, fun d => (hk n hn z d).total, mul_one, tot]

/-- Recover each complete observation path, even if its probability is zero. -/
theorem joint_observations (hp : ∀ z, Law (p 0 z)) (hk : StepLaws K N)
    {n : ℕ} (hn : n ≤ N) (z : X) (x : Past X n) :
    ∑ h, ∑ d, joint A p K n z x h d = experiment A n z x := by
  simp only [joint, ← mul_sum, (policy_law hp hk hn z x).2, mul_one]

theorem joint_law (ha : ReverseLaws A N) (hp : ∀ z, Law (p 0 z)) (hk : StepLaws K N)
    {n : ℕ} (hn : n ≤ N) (z : X) :
    (∀ x h d, 0 ≤ joint A p K n z x h d) ∧
    (∑ x, ∑ h, ∑ d, joint A p K n z x h d) = 1 := by
  constructor
  · exact fun x h d => mul_nonneg ((experiment_law ha hn z).nonneg x)
      ((policy_law hp hk hn z x).1 h d)
  · exact (sum_congr rfl fun x _ => joint_observations (A := A) hp hk hn z x).trans
      (experiment_law ha hn z).total

/-- An arbitrary test of the whole past retains its expectation after a
reverse mixture. Taking point indicators recovers all finite marginals. -/
theorem mean_earlier (A : Reverse X) (p : Tables X V) (hk : StepLaws K N)
    {k : ℕ} (f : Test X V k) (m : ℕ) (hm : k+m ≤ N) (z : X) :
    mean A p K (k+m) z (earlier f m) =
      pull A k (fun w => mean A p K k w f) m z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    change mean A p K (k+m+1) z (earlier f (m+1)) = _
    rw [mean_succ, pull]
    refine sum_congr rfl fun w _ => ?_
    simp only [earlier, ← sum_mul, fun d => (hk (k+m) hm z d).total, one_mul]
    exact congrArg (fun a => A (k+m) z w * a) (ih (Nat.le_of_succ_le hm) w)

/-! ## Realizing arbitrary given bridges -/

def incoming (A : Reverse X) (p : Tables X V) (i : ℕ) (z : X) :=
  mix (A i z) (p i)

def Bridges (A : Reverse X) (p : Tables X V) (M : Steps X V) (N : ℕ) : Prop :=
  ∀ i, i < N → ∀ z, Coupling (incoming A p i z) (p (i+1) z) (M i z)

def deliver (A : Reverse X) (p : Tables X V) (M : Steps X V) : Steps X V :=
  fun i z => forward (incoming A p i z) (M i z)

variable {M : Steps X V}

theorem Bridges.laws (hb : Bridges A p M N) : StepLaws (deliver A p M) N :=
  fun i hi z => (hb i hi z).disintegrate.1

theorem Bridges.monotone (hb : Bridges A p M N) {n : ℕ} (hn : n ≤ N)
    (z : X) (x : Past X n) (h : Past V n) (d : V)
    (hne : joint A p (deliver A p M) n z x h d ≠ 0) : Increasing n h d := by
  induction n generalizing z d with
  | zero => trivial
  | succ n ih =>
    have hprev : joint A p (deliver A p M) n x.2 x.1 h.1 h.2 ≠ 0 := by
      unfold joint at *
      rw [experiment, policy, mul_assoc, ← mul_assoc (experiment A n x.2 x.1)] at hne
      exact left_ne_zero_of_mul (right_ne_zero_of_mul hne)
    have hs : deliver A p M n z h.2 d ≠ 0 := by
      unfold joint at hne
      rw [policy] at hne
      exact right_ne_zero_of_mul (right_ne_zero_of_mul hne)
    exact ⟨ih (Nat.le_of_succ_le hn) x.2 x.1 h.1 h.2 hprev,
      (hb n hn z).forward_support _ _ hs⟩

/-- Testing the adjacent pair ending at layer i+1. -/
def pairTest (i : ℕ) (f : X → V → V → ℝ) : Test X V (i+1) :=
  fun z _ h y => f z h.2 y

def nodeTest (i : ℕ) (f : X → V → ℝ) : Test X V i :=
  fun z _ _ d => f z d

private theorem pair_step (hb : Bridges A p M N) (i : ℕ) (hi : i < N)
    (ih : ∀ w (g : V → ℝ),
      mean A p (deliver A p M) i w (fun _ _ _ d => g d) = ∑ d, p i w d * g d)
    (z : X) (f : X → V → V → ℝ) :
    mean A p (deliver A p M) (i+1) z (pairTest i f) =
      ∑ d, ∑ y, M i z d y * f z d y := by
  let g := fun d => ∑ y, deliver A p M i z d y * f z d y
  rw [mean_succ]
  change (∑ w, A i z w * mean A p (deliver A p M) i w (fun _ _ _ d => g d)) = _
  simp_rw [fun w => ih w g, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_mul]
  change incoming A p i z d * (∑ y, deliver A p M i z d y * f z d y) = _
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, deliver, ((hb i hi z).disintegrate.2.2 d y).1]

theorem Bridges.endpoint (hb : Bridges A p M N) {n : ℕ} (hn : n ≤ N) (z : X)
    (g : V → ℝ) :
    mean A p (deliver A p M) n z (fun _ _ _ d => g d) = ∑ d, p n z d * g d := by
  induction n generalizing z g with
  | zero => exact mean_zero _ _ _ _ _
  | succ n ih =>
    rw [show mean A p (deliver A p M) (n+1) z (fun _ _ _ d => g d) = _ from
      pair_step hb n hn (ih (Nat.le_of_succ_le hn)) z (fun _ _ y => g y)]
    rw [sum_comm]
    simp_rw [← sum_mul, (hb n hn z).col]

/-- Under any fixed terminal observation, every earlier node table
is mixed by exactly the reverse experiment. -/
theorem Bridges.nodes (hb : Bridges A p M N) (k m : ℕ) (hm : k+m ≤ N) (z : X)
    (f : X → V → ℝ) :
    mean A p (deliver A p M) (k+m) z (earlier (nodeTest k f) m) =
      pull A k (fun w => ∑ d, p k w d * f w d) m z := by
  rw [mean_earlier A p hb.laws _ m hm]
  have he : (fun w => mean A p (deliver A p M) k w (nodeTest k f)) =
      (fun w => ∑ d, p k w d * f w d) := by
    funext w
    exact hb.endpoint ((Nat.le_add_right k m).trans hm) w (f w)
  rw [he]

/-- In particular every supplied adjacent coupling survives gluing,
including zero entries and all dependence on the current observation. -/
theorem Bridges.pairs (hb : Bridges A p M N) (i m : ℕ) (hm : i+1+m ≤ N) (z : X)
    (f : X → V → V → ℝ) :
    mean A p (deliver A p M) (i+1+m) z (earlier (pairTest i f) m) =
      pull A (i+1) (fun w => ∑ d, ∑ y, M i w d y * f w d y) m z := by
  rw [mean_earlier A p hb.laws _ m hm]
  have hi : i < N := (Nat.le_add_right (i+1) m).trans hm
  have he : (fun w => mean A p (deliver A p M) (i+1) w (pairTest i f)) =
      (fun w => ∑ d, ∑ y, M i w d y * f w d y) := by
    funext w
    exact pair_step hb i hi (hb.endpoint (Nat.le_of_lt hi)) w f
  rw [he]

/-- Unnormalized slicing avoids division by the observation probability.
Choose a subtree indicator to read off the promised prefix probability. -/
theorem Bridges.prefix_slice (hb : Bridges A p M N) (k m : ℕ) (hm : k+m ≤ N)
    (z w : X) (u : V) :
    mean A p (deliver A p M) (k+m) z
      (earlier (nodeTest k (fun b d => if b = w ∧ u ≤ d then 1 else 0)) m) =
      pull A k (point w) m z * subtree (p k w) u := by
  rw [hb.nodes k m hm]
  have scale (g : X → ℝ) (a : ℝ) (l : ℕ) (b : X) :
      pull A k (fun t => g t * a) l b = pull A k g l b * a := by
    induction l generalizing b with
    | zero => rfl
    | succ l ih =>
      rw [pull, pull, sum_mul]
      simp_rw [ih, mul_assoc]
  rw [← scale]
  have he : (fun b => ∑ d, p k b d * (if b = w ∧ u ≤ d then (1 : ℝ) else 0)) =
      (fun b => point w b * subtree (p k w) u) := by
    funext b
    by_cases h : b = w
    · subst b
      simp [point, subtree, mul_ite]
    · simp [point, h]
  rw [he]

/-- The point marginal is an explicit finite sum over the full history. -/
theorem Bridges.last_mass (hb : Bridges A p M N) {n : ℕ} (hn : n ≤ N) (z : X) (y : V) :
    (∑ x, ∑ h, joint A p (deliver A p M) n z x h y) = p n z y := by
  simpa [mean, point, mul_ite] using hb.endpoint hn z (point y)

theorem Bridges.zero_column (hb : Bridges A p M N) (ha : ReverseLaws A N)
    (hp : ∀ z, Law (p 0 z)) {n : ℕ} (hn : n ≤ N) (z : X) (y : V) (hy : p n z y = 0)
    (x : Past X n) (h : Past V n) : joint A p (deliver A p M) n z x h y = 0 := by
  have nn := (joint_law ha hp hb.laws hn z).1
  have hz := (hb.last_mass hn z y).trans hy
  have row := (sum_eq_zero_iff_of_nonneg (fun b _ => sum_nonneg
    (fun c _ => nn b c y))).mp hz x (mem_univ x)
  exact (sum_eq_zero_iff_of_nonneg (fun c _ => nn x c y)).mp row h (mem_univ h)

/-! ## A path-level converse

W n z is a joint table on the observation past and the entire delivery
sequence through n, given current observation z. Coherence refers to the
whole past, even when a path finishes at an earlier layer.
-/

abbrev Histories (X V : Type*) := (n : ℕ) → Test X V n

structure Realization (A : Reverse X) (p : Tables X V) (W : Histories X V) (N : ℕ) : Prop where
  nonneg : ∀ n, n ≤ N → ∀ z x h d, 0 ≤ W n z x h d
  terminal : ∀ n, n ≤ N → ∀ z d, (∑ x, ∑ h, W n z x h d) = p n z d
  ordered : ∀ n, n ≤ N → ∀ z x h d, W n z x h d ≠ 0 → Increasing n h d
  coherent : ∀ i, i < N → ∀ z w (x : Past X i) (h : Past V i) d,
    (∑ y, W (i+1) z (x,w) (h,d) y) = A i z w * W i w x h d

theorem Bridges.realize (hb : Bridges A p M N) (ha : ReverseLaws A N)
    (hp : ∀ z, Law (p 0 z)) :
    Realization A p (joint A p (deliver A p M)) N := by
  refine ⟨fun _ hn z => (joint_law ha hp hb.laws hn z).1,
    fun _ hn => hb.last_mass hn, fun _ hn => hb.monotone hn, ?_⟩
  intro i hi z w x h d
  simp only [joint, experiment, policy, ← mul_sum, (hb.laws i hi z d).total, mul_one,
    mul_assoc]

def adjacent (W : Histories X V) (i : ℕ) (z : X) (d y : V) : ℝ :=
  ∑ w : X, ∑ x : Past X i, ∑ h : Past V i, W (i+1) z (x,w) (h,d) y

variable {W : Histories X V}

/-- No Markov assumption on the delivery process is used in this direction. -/
theorem Realization.bridges (hw : Realization A p W N) : Bridges A p (adjacent W) N := by
  intro i hi z
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun d y => sum_nonneg fun w _ => sum_nonneg fun x _ => sum_nonneg fun h _ =>
      hw.nonneg (i+1) hi z (x,w) (h,d) y
  · intro d
    unfold adjacent incoming mix
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm, ← hw.terminal i (Nat.le_of_lt hi) w d, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun h _ => hw.coherent i hi z w x h d
  · intro y
    unfold adjacent
    rw [← hw.terminal (i+1) hi z y, past_sum]
    simp only [past_sum]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
  · intro d y hne
    by_contra h
    apply hne
    refine sum_eq_zero fun w _ => sum_eq_zero fun x _ => sum_eq_zero fun t _ => ?_
    by_contra he
    exact h (hw.ordered (i+1) hi z (x,w) (t,d) y he).2

/-- At each observation the new table must dominate the incoming mixture. -/
def LowerBounds (A : Reverse X) (p : Tables X V) (N : ℕ) : Prop :=
  ∀ i, i < N → ∀ z, Dominates (incoming A p i z) (p (i+1) z)

theorem bridges_of_bounds (tree : AncestorChains V) (ha : ReverseLaws A N) (hp : LayerLaws p N)
    (bounds : LowerBounds A p N) : ∃ M, Bridges A p M N := by
  have step (i : ℕ) (z : X) :
      ∃ R, i < N → Coupling (incoming A p i z) (p (i+1) z) R := by
    by_cases hi : i < N
    · have pin := mix_law (ha i hi z) (hp i (Nat.le_of_lt hi))
      obtain ⟨R, hr⟩ := (probability_transport_iff tree pin (hp (i+1) hi z)).mpr (bounds i hi z)
      exact ⟨R, fun _ => hr⟩
    · exact ⟨fun _ _ => 0, fun h => (hi h).elim⟩
  choose M hm using step
  exact ⟨M, fun i hi z => hm i z hi⟩

/-- Full history laws exist exactly when every incoming mixture is dominated. -/
theorem paths_iff (tree : AncestorChains V) (ha : ReverseLaws A N) (hp : LayerLaws p N) :
    (∃ W, Realization A p W N) ↔ LowerBounds A p N := by
  constructor
  · rintro ⟨W, hw⟩ i hi z
    exact (hw.bridges i hi z).dominates
  · intro h
    obtain ⟨M, hb⟩ := bridges_of_bounds tree ha hp h
    exact ⟨_, hb.realize ha (hp 0 (Nat.zero_le N))⟩

/-! ## Cumulative statement in the notation of the reverse experiment -/

def departures (s : Tables X V) : Tables X V := fun i z => stop (s i z)

def PrefixBounds (A : Reverse X) (s : Tables X V) (N : ℕ) : Prop :=
  ∀ i, i < N → ∀ z u, mix (A i z) (s i) u ≤ s (i+1) z u

variable {s : Tables X V}

theorem incoming_subtree (tree : AncestorChains V) (A : Reverse X) (s : Tables X V)
    (i : ℕ) (z : X) :
    subtree (incoming A (departures s) i z) = mix (A i z) (s i) := by
  unfold incoming departures
  rw [subtree_mix]
  simp only [subtree_stop tree]

theorem lower_iff_prefix (tree : AncestorChains V) :
    LowerBounds A (departures s) N ↔ PrefixBounds A s N := by
  unfold LowerBounds Dominates PrefixBounds
  simp only [incoming_subtree tree, departures, subtree_stop tree]

theorem cumulative_paths_iff [OrderBot V] (tree : AncestorChains V) (ha : ReverseLaws A N)
    (hs : ∀ i, i ≤ N → ∀ z, Valid (s i z)) :
    (∃ W, Realization A (departures s) W N) ↔ PrefixBounds A s N := by
  have hp : LayerLaws (departures s) N := fun i hi z =>
    (valid_iff tree _).mp (hs i hi z)
  exact (paths_iff tree ha hp).trans (lower_iff_prefix tree)

/-- A single policy works simultaneously for each fixed terminal input.
No averaging over inputs occurs. The slice equation remains meaningful
even when the intermediate observation has zero probability. -/
theorem cumulative_sampler [OrderBot V] (tree : AncestorChains V) (ha : ReverseLaws A N)
    (hs : ∀ i, i ≤ N → ∀ z, Valid (s i z)) (bounds : PrefixBounds A s N) :
    ∃ M, Bridges A (departures s) M N ∧
      let K := deliver A (departures s) M
      Realization A (departures s) (joint A (departures s) K) N ∧
      (∀ z x, (∑ h, ∑ d, joint A (departures s) K N z x h d) = experiment A N z x) ∧
      ∀ k m, k+m ≤ N → ∀ z w u,
        mean A (departures s) K (k+m) z
          (earlier (nodeTest k (fun b d => if b = w ∧ u ≤ d then 1 else 0)) m) =
          pull A k (point w) m z * s k w u := by
  have hp : LayerLaws (departures s) N := fun i hi z =>
    (valid_iff tree _).mp (hs i hi z)
  obtain ⟨M, hb⟩ := bridges_of_bounds tree ha hp ((lower_iff_prefix tree).mpr bounds)
  have h0 := hp 0 (Nat.zero_le N)
  refine ⟨M, hb, hb.realize ha h0, joint_observations h0 hb.laws le_rfl, ?_⟩
  intro k m hm z w u
  rw [hb.prefix_slice k m hm, departures, subtree_stop tree]

/-- Any terminal target can be recovered. A leaf target has zero mass at
each internal vertex, as used in the next theorem. -/
theorem Realization.target (hw : Realization A (departures s) W N) (tree : AncestorChains V)
    {P : X → V → ℝ} (ht : ∀ z, s N z = subtree (P z)) (z : X) (d : V) :
    (∑ x, ∑ h, W N z x h d) = P z d := by
  rw [hw.terminal N le_rfl, departures, ht z, stop_subtree tree]

theorem Bridges.terminal_leaf (hb : Bridges A (departures s) M N) (tree : AncestorChains V)
    (ha : ReverseLaws A N) (h0 : ∀ z, Law (departures s 0 z))
    {P : X → V → ℝ} (ht : ∀ z, s N z = subtree (P z))
    (leaf : ∀ z d, P z d ≠ 0 → IsMax d)
    (z : X) (x : Past X N) (h : Past V N) (d : V)
    (hne : joint A (departures s) (deliver A (departures s) M) N z x h d ≠ 0) :
    IsMax d := by
  apply leaf z d
  intro hz
  have hd : departures s N z d = 0 := by rw [departures, ht z, stop_subtree tree, hz]
  exact hne (hb.zero_column ha h0 le_rfl z d hd x h)

/-! ## Support of the observation experiment

On a common alphabet some rows may not exist at a particular level. Extend
the table by copying a live row, including its reverse transition. This
does not affect even a single full path probability at a live endpoint.
-/

theorem extend_live [OrderBot V] (S : ℕ → X → Prop)
    (inh : ∀ i, i ≤ N → ∃ z, S i z)
    (ha : ∀ i, i < N → ∀ z, S (i+1) z → Law (A i z))
    (closed : ∀ i, i < N → ∀ z, S (i+1) z → ∀ w, A i z w ≠ 0 → S i w)
    (hs : ∀ i, i ≤ N → ∀ z, S i z → Valid (s i z))
    (bounds : ∀ i, i < N → ∀ z, S (i+1) z → ∀ u,
      mix (A i z) (s i) u ≤ s (i+1) z u) :
    ∃ A' s', ReverseLaws A' N ∧ (∀ i, i ≤ N → ∀ z, Valid (s' i z)) ∧
      PrefixBounds A' s' N ∧
      (∀ i, i < N → ∀ z, S (i+1) z → A' i z = A i z) ∧
      (∀ i, i ≤ N → ∀ z, S i z → s' i z = s i z) ∧
      ∀ i, i ≤ N → ∀ z, S i z → ∀ x, experiment A' i z x = experiment A i z x := by
  have pick (i : ℕ) (z : X) : ∃ w, (i ≤ N → S i w) ∧ (S i z → w = z) := by
    by_cases hz : S i z
    · exact ⟨z, fun _ => hz, fun _ => rfl⟩
    by_cases hi : i ≤ N
    · obtain ⟨w, hw⟩ := inh i hi
      exact ⟨w, fun _ => hw, fun h => (hz h).elim⟩
    · exact ⟨z, fun h => (hi h).elim, fun _ => rfl⟩
  choose rep hr using pick
  let A' : Reverse X := fun i z => A i (rep (i+1) z)
  let s' : Tables X V := fun i z => s i (rep i z)
  have same (i : ℕ) (z : X) (hz : S i z) : s' i z = s i z := by
    simp only [s', (hr i z).2 hz]
  have stay (i : ℕ) (z : X) (hz : S (i+1) z) : A' i z = A i z := by
    simp only [A', (hr (i+1) z).2 hz]
  refine ⟨A', s', fun i hi z => ha i hi _ ((hr (i+1) z).1 hi),
    fun i hi z => hs i hi _ ((hr i z).1 hi), ?_,
    fun i _ => stay i, fun i _ => same i, ?_⟩
  · intro i hi z u
    have live := (hr (i+1) z).1 hi
    apply le_trans _ (bounds i hi _ live u)
    apply le_of_eq
    refine sum_congr rfl fun w _ => ?_
    dsimp only [A']
    by_cases h : A i (rep (i+1) z) w = 0
    · simp [h]
    · rw [same i w (closed i hi _ live w h)]
  · intro i hi
    induction i with
    | zero => exact fun _ _ _ => rfl
    | succ i ih =>
      intro z hz x
      rw [experiment, experiment, stay i z hz]
      by_cases h : A i z x.2 = 0
      · simp [h]
      · rw [ih (Nat.le_of_succ_le hi) x.2 (closed i hi z hz x.2 h)]

/-! ## Sharpness of the tree hypothesis

If two incomparable vertices can merge, both sources can count the same
unit at the merge. For a general rooted poset they can have many common
ancestors. Put compensating target mass on *all* of them, and balance the
total at the root. This defeats every principal cut at once.
-/

theorem subtree_point (v u : V) :
    subtree (point v) u = if u ≤ v then 1 else 0 := by
  unfold subtree
  rw [sum_eq_single v]
  · simp [point]
  · intro w _ hw
    simp [point, hw]
  · simp

private theorem cut_three (a b : V) (r : V → ℝ) (t : ℝ) (u : V) :
    subtree (fun v => (point a v + point b v + r v) / t) u =
      ((if u ≤ a then 1 else 0) + (if u ≤ b then 1 else 0) + subtree r u) / t := by
  rw [← subtree_point, ← subtree_point]
  unfold subtree
  rw [← sum_add_distrib, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : u ≤ v <;> simp [h]

theorem merge_obstruction [OrderBot V] {a b z : V} (az : a ≤ z) (bz : b ≤ z)
    (ab : ¬a ≤ b) (ba : ¬b ≤ a) :
    ∃ p q : V → ℝ, Law p ∧ Law q ∧ Dominates p q ∧ ¬∃ M, Coupling p q M := by
  let r : V → ℝ := fun v => if v ≤ a ∧ v ≤ b then 1 else 0
  let c := ∑ v, r v
  let t := 1 + 1 + c
  have rn (v : V) : 0 ≤ r v := ite_nonneg zero_le_one le_rfl
  have cn : 0 ≤ c := sum_nonneg fun v _ => rn v
  have tp : 0 < t := add_pos_of_pos_of_nonneg (add_pos zero_lt_one zero_lt_one) cn
  let p := fun v => (point a v + point b v + c * point ⊥ v) / t
  let q := fun v => (point z v + point ⊥ v + r v) / t
  have pn (x v : V) := (point_law x).nonneg v
  have hp : Law p := by
    refine ⟨fun v => div_nonneg (add_nonneg (add_nonneg (pn a v) (pn b v))
      (mul_nonneg cn (pn ⊥ v))) tp.le, ?_⟩
    simp only [p, ← sum_div, sum_add_distrib, ← mul_sum, fun v => (point_law v).total, mul_one]
    exact div_self tp.ne'
  have hq : Law q := by
    refine ⟨fun v => div_nonneg (add_nonneg (add_nonneg (pn z v) (pn ⊥ v)) (rn v)) tp.le, ?_⟩
    simp only [q, ← sum_div, sum_add_distrib, fun v => (point_law v).total]
    exact div_self tp.ne'
  refine ⟨p, q, hp, hq, ?_, ?_⟩
  · intro u
    by_cases hu : u ≤ ⊥
    · have he := le_antisymm hu bot_le
      subst u
      simp [subtree, hp.total, hq.total]
    have hr : 0 ≤ subtree r u := sum_nonneg fun v _ => ite_nonneg (rn v) le_rfl
    have h0 : subtree (fun v => c * point ⊥ v) u = 0 := by
      refine sum_eq_zero fun v _ => ?_
      by_cases h : v = ⊥ <;> simp [h, hu, point]
    dsimp only [p, q]
    rw [cut_three, cut_three, h0, if_neg hu]
    apply div_le_div_of_nonneg_right _ tp.le
    by_cases ua : u ≤ a
    · rw [if_pos ua, if_pos (ua.trans az)]
      by_cases ub : u ≤ b
      · have h1 : 1 ≤ subtree r u := by
          have h := single_le_sum (s := univ)
            (f := fun v => if u ≤ v then r v else 0)
            (fun v _ => ite_nonneg (rn v) le_rfl) (mem_univ u)
          change (if u ≤ u then r u else 0) ≤ subtree r u at h
          rw [if_pos le_rfl, show r u = 1 from if_pos ⟨ua, ub⟩] at h
          exact h
        simp [ub, h1]
      · simp [ub, hr]
    · rw [if_neg ua]
      by_cases ub : u ≤ b
      · simp [ub, ub.trans bz, hr]
      · simp only [if_neg ub, zero_add, add_zero]
        exact add_nonneg (ite_nonneg zero_le_one le_rfl) hr
  · rintro ⟨M, hm⟩
    have only_z (v : V) (hv : a ≤ v ∨ b ≤ v) : M v z = p v := by
      rw [← hm.row, sum_eq_single z]
      · intro y _ hy
        by_contra hne
        have hlt : ¬(y ≤ a ∧ y ≤ b) := by
          intro h
          rcases hv with h' | h'
          · exact ab ((h'.trans (hm.support v y hne)).trans h.2)
          · exact ba ((h'.trans (hm.support v y hne)).trans h.1)
        have hy0 : y ≠ ⊥ := fun he => hlt (he.symm ▸ ⟨bot_le, bot_le⟩)
        have hz : ∑ x, M x y = 0 := by rw [hm.col]; simp [q, point, r, hy, hy0, hlt]
        exact hne ((sum_eq_zero_iff_of_nonneg (fun x _ => hm.nonneg x y)).mp hz v (mem_univ v))
      · simp
    have ne : a ≠ b := fun h => ab h.le
    have ha : a ≠ ⊥ := fun h => ab (h.le.trans bot_le)
    have hb : b ≠ ⊥ := fun h => ba (h.le.trans bot_le)
    have hz : z ≠ ⊥ := fun h => ab (az.trans (h.le.trans bot_le))
    have hza : ¬z ≤ a := fun h => ba (bz.trans h)
    have h := sum_le_univ_sum_of_nonneg (s := {a,b}) (fun v => hm.nonneg v z)
    rw [sum_pair ne, only_z a (.inl le_rfl), only_z b (.inr le_rfl), hm.col] at h
    simp [p, q, point, r, ne, Ne.symm ne, ha, hb, hz, hza] at h
    linarith [div_pos (show (0 : ℝ) < 1 from zero_lt_one) tp]

theorem tree_iff_transport [OrderBot V] :
    AncestorChains V ↔ ∀ p q : V → ℝ, Law p → Law q → Dominates p q → ∃ M, Coupling p q M := by
  constructor
  · exact fun tree _ _ hp hq => (probability_transport_iff tree hp hq).mpr
  · intro h a b z az bz
    by_cases ab : a ≤ b
    · exact Or.inl ab
    by_cases ba : b ≤ a
    · exact Or.inr ba
    obtain ⟨p, q, hp, hq, dom, no⟩ := merge_obstruction az bz ab ba
    exact (no (h p q hp hq dom)).elim

/-! ## Kernel dependency audit -/

#print axioms transport_iff
#print axioms probability_transport_iff
#print axioms Coupling.crossing_eq
#print axioms cumulative_transport_iff
#print axioms edge_balance
#print axioms Coupling.disintegrate
#print axioms root_start
#print axioms experiment_law
#print axioms joint_law
#print axioms Bridges.pairs
#print axioms Bridges.zero_column
#print axioms Realization.bridges
#print axioms paths_iff
#print axioms cumulative_paths_iff
#print axioms cumulative_sampler
#print axioms Realization.target
#print axioms Bridges.terminal_leaf
#print axioms extend_live
#print axioms tree_iff_transport

end TreeTransport
end
