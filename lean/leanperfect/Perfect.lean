import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The sharp checkpoint multiplier on a finite tree

All intermediate rows can be unnormalised. For the lower bound a mark has
mass one. We choose the base mass bottom up, then normalise only at the root.
-/

open Finset
open scoped Classical

noncomputable section
namespace Perfect

variable {I : Type} [Fintype I] [Nonempty I]

def lo (p : I → ℝ) := univ.inf' univ_nonempty p
def hi (p : I → ℝ) := univ.sup' univ_nonempty p
def width (p : I → ℝ) := hi p - lo p

lemma lo_le (p : I → ℝ) (i : I) : lo p ≤ p i := inf'_le _ (mem_univ i)
lemma le_hi (p : I → ℝ) (i : I) : p i ≤ hi p := le_sup' _ (mem_univ i)
lemma le_lo {p : I → ℝ} {a : ℝ} (h : ∀ i, a ≤ p i) : a ≤ lo p :=
  le_inf' _ _ fun i _ => h i
lemma hi_le {p : I → ℝ} {a : ℝ} (h : ∀ i, p i ≤ a) : hi p ≤ a :=
  sup'_le _ _ fun i _ => h i

lemma attains_lo (p : I → ℝ) : ∃ i, lo p = p i := by
  obtain ⟨i, _, h⟩ := exists_min_image univ p univ_nonempty
  exact ⟨i, le_antisymm (lo_le p i) (le_lo fun j => h j (mem_univ j))⟩

lemma attains_hi (p : I → ℝ) : ∃ i, hi p = p i := by
  obtain ⟨i, _, h⟩ := exists_max_image univ p univ_nonempty
  exact ⟨i, le_antisymm (hi_le fun j => h j (mem_univ j)) (le_hi p i)⟩

lemma width_nonneg (p : I → ℝ) : 0 ≤ width p := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact sub_nonneg.mpr ((lo_le p i).trans (le_hi p i))

lemma lo_const (a : ℝ) : lo (fun _ : I => a) = a := by
  obtain ⟨_, h⟩ := attains_lo (fun _ : I => a)
  exact h

inductive Tree
  | tip
  | node {n : ℕ} (c : Fin (n+1) → Tree)

namespace Tree

/-- Each leaf is a path. Equal subtrees at different children have disjoint leaves. -/
def Leaf : Tree → Type
  | tip => Unit
  | node c => Σ j, (c j).Leaf

instance leaves : (t : Tree) → Fintype t.Leaf
  | tip => inferInstanceAs (Fintype Unit)
  | node c =>
    letI := fun j => leaves (c j)
    inferInstanceAs (Fintype (Σ j, (c j).Leaf))

instance inhabitedLeaf : (t : Tree) → Nonempty t.Leaf
  | tip => ⟨()⟩
  | node c => ⟨⟨0, Classical.choice (inhabitedLeaf (c 0))⟩⟩

variable {n : ℕ} (c : Fin (n+1) → Tree)
abbrev Row (t : Tree) := t.Leaf → ℝ
abbrev Rows (t : Tree) (I : Type) := I → t.Row

def sub (b : (node c).Row) (j : Fin (n+1)) : (c j).Row :=
  fun x => b ⟨j, x⟩
def part (P : (node c).Rows I) (j : Fin (n+1)) : (c j).Rows I :=
  fun i => sub c (P i) j
def join (b : ∀ j, (c j).Row) : (node c).Row :=
  fun x => b x.1 x.2

variable (t : Tree)
def mass (p : t.Row) : ℝ := ∑ x, p x
def totals (P : t.Rows I) : I → ℝ := fun i => t.mass (P i)
def common (P : t.Rows I) : ℝ := lo (t.totals P)
def shared (P : t.Rows I) : ℝ := t.mass fun x => lo fun i => P i x
def Positive (P : t.Rows I) : Prop := ∀ i x, 0 < P i x
def Laws (P : t.Rows I) : Prop := t.Positive P ∧ ∀ i, t.totals P i = 1

lemma mass_node (b : (node c).Row) :
    (node c).mass b = ∑ j, (c j).mass (sub c b j) := by
  letI := fun j => leaves (c j)
  exact sum_sigma univ (fun j => (univ : Finset (c j).Leaf)) b

lemma mass_tip (p : tip.Row) : tip.mass p = p () := by
  change (∑ x : Unit, p x) = p ()
  simp

lemma totals_node (P : (node c).Rows I) (i : I) :
    (node c).totals P i = ∑ j, (c j).totals (part c P j) i :=
  mass_node c (P i)

lemma shared_node (P : (node c).Rows I) :
    (node c).shared P = ∑ j, (c j).shared (part c P j) :=
  mass_node c (fun x => lo fun i => P i x)

lemma part_positive {P : (node c).Rows I} (h : (node c).Positive P) (j : Fin (n+1)) :
    (c j).Positive (part c P j) := fun i x => h i ⟨j,x⟩

lemma totals_pos {P : t.Rows I} (h : t.Positive P) (i : I) :
    0 < t.totals P i := sum_pos (fun x _ => h i x) univ_nonempty

def edge (P : (node c).Rows I) (j : Fin (n+1)) :=
  lo fun i => (c j).totals (part c P j) i / (node c).totals P i

/-- Equation (3) on the contracted checkpoint tree. -/
def W : (t : Tree) → t.Rows I → ℝ
  | tip, _ => 1
  | node c, P => ∑ j, edge c P j * (c j).W (part c P j)

/-- Sum of row-mass ranges at branching vertices. A node has n + 1 children. -/
def loss : (t : Tree) → t.Rows I → ℝ
  | tip, _ => 0
  | @node n c, P =>
    (if n = 0 then 0 else width ((node c).totals P)) + ∑ j, (c j).loss (part c P j)

def q (P : t.Rows I) := 1 - t.shared P
def Q (P : t.Rows I) := 1 - t.W P
/-- The subtree common leaf mass minus common entry mass times survival.
Only at the normalised root is this immediately Q minus q. -/
def excess (P : t.Rows I) := t.shared P - t.common P * t.W P

/-! ## From the product recursion to a sum of ranges -/

lemma edge_nonneg {P : (node c).Rows I} (h : (node c).Positive P) (j : Fin (n+1)) :
    0 ≤ edge c P j :=
  le_lo fun i => (div_pos ((c j).totals_pos (part_positive c h j) i)
    ((node c).totals_pos h i)).le

lemma W_bounds {P : t.Rows I} (h : t.Positive P) : 0 ≤ t.W P ∧ t.W P ≤ 1 := by
  induction t with
  | tip => simp [W]
  | node c ih =>
    rw [W]
    constructor
    · exact sum_nonneg fun j _ =>
        mul_nonneg (edge_nonneg c h j) (ih j (part_positive c h j)).1
    · obtain ⟨i⟩ := ‹Nonempty I›
      calc
        _ ≤ ∑ j, (c j).totals (part c P j) i / (node c).totals P i := by
          refine sum_le_sum fun j _ => le_trans ?_
            (lo_le (fun k => (c j).totals (part c P j) k / (node c).totals P k) i)
          exact mul_le_of_le_one_right (edge_nonneg c h j) (ih j (part_positive c h j)).2
        _ = 1 := by
          rw [← sum_div, ← totals_node, div_self ((node c).totals_pos h i).ne']

lemma common_edge_le {P : (node c).Rows I} (h : (node c).Positive P) (j : Fin (n+1)) :
    (node c).common P * edge c P j ≤ (c j).common (part c P j) := by
  refine le_lo fun i => ?_
  calc
    _ ≤ (node c).totals P i * edge c P j :=
      mul_le_mul_of_nonneg_right (lo_le _ i) (edge_nonneg c h j)
    _ ≤ _ := by
      rw [mul_comm, ← le_div_iff ((node c).totals_pos h i)]
      exact lo_le _ i

lemma common_le_hi_edge {P : (node c).Rows I} (h : (node c).Positive P) (j : Fin (n+1)) :
    (c j).common (part c P j) ≤ hi ((node c).totals P) * edge c P j := by
  obtain ⟨i, he⟩ := attains_lo (fun i => (c j).totals (part c P j) i / (node c).totals P i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_hi _ i) (edge_nonneg c h j))
  unfold edge
  rw [he, mul_div_cancel₀ _ ((node c).totals_pos h i).ne']
  exact lo_le _ i

lemma unary_excess (d : Fin 1 → Tree) {P : (node d).Rows I} (h : (node d).Positive P) :
    (node d).excess P = ∑ j, (d j).excess (part d P j) := by
  letI : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
  have hm : (node d).totals P = (d 0).totals (part d P 0) := by
    funext i
    rw [totals_node, Fintype.sum_unique]
    rfl
  have he : edge d P 0 = 1 := by
    unfold edge
    rw [← hm]
    simp only [fun i => div_self ((node d).totals_pos h i).ne', lo_const]
  unfold excess common
  rw [shared_node, W, hm]
  simp only [Fintype.sum_unique, Fin.default_eq_zero, he, one_mul]

lemma shared_le_common (P : t.Rows I) : t.shared P ≤ t.common P :=
  le_lo fun i => sum_le_sum fun _ _ => lo_le _ i

/-- A local telescoping estimate. The upper inequality keeps the factor
W at the parent, which will rule out attainment at a positive loss. -/
lemma excess_step {P : (node c).Rows I} (h : (node c).Positive P) :
    let d := (node c).excess P - ∑ j, (c j).excess (part c P j)
    0 ≤ d ∧ d ≤ (if n = 0 then 0 else width ((node c).totals P)) * (node c).W P := by
  dsimp only
  by_cases hn : n = 0
  · subst n
    rw [if_pos rfl, unary_excess c h, sub_self, zero_mul]
    exact ⟨le_rfl, le_rfl⟩
  rw [if_neg hn]
  let s := ∑ j, (c j).common (part c P j) * (c j).W (part c P j)
  have hlo : (node c).common P * (node c).W P ≤ s := by
    rw [W, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (common_edge_le c h j)
      ((c j).W_bounds (part_positive c h j)).1
  have hhi : s ≤ hi ((node c).totals P) * (node c).W P := by
    rw [W, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (common_le_hi_edge c h j)
      ((c j).W_bounds (part_positive c h j)).1
  unfold excess
  rw [shared_node, sum_sub_distrib, width, sub_mul]
  dsimp only [s] at hlo hhi
  unfold common at *
  constructor <;> linarith only [hlo, hhi]

theorem excess_range {P : t.Rows I} (h : t.Positive P) :
    0 ≤ t.excess P ∧ t.excess P ≤ t.loss P ∧ (t.excess P = t.loss P → t.excess P = 0) := by
  induction t with
  | tip =>
    have he : tip.shared P = tip.common P := by
      unfold shared common totals
      simp only [mass_tip]
    simp [excess, he, W, loss]
  | @node n c ih =>
    let u := if n = 0 then (0 : ℝ) else width ((node c).totals P)
    let e := fun j => (c j).excess (part c P j)
    let l := fun j => (c j).loss (part c P j)
    have hu : 0 ≤ u := by
      dsimp only [u]
      split
      · exact le_rfl
      · exact width_nonneg _
    have step := excess_step c h
    have hn : (∑ j, e j) ≤ (node c).excess P := sub_nonneg.mp step.1
    have hb : (node c).excess P - (∑ j, e j) ≤ u * (node c).W P := step.2
    have hw := ((node c).W_bounds h).2
    have hb' := hb.trans (mul_le_of_le_one_right hu hw)
    have hchild (j) := ih j (part_positive c h j)
    have hl : ∀ j ∈ univ, e j ≤ l j := fun j _ => (hchild j).2.1
    have hs := sum_le_sum hl
    have h0 := (sum_nonneg (s := univ) (f := e) fun j _ => (hchild j).1).trans hn
    rw [loss]
    change _ ∧ _ ≤ u + (∑ j, l j) ∧ (_ = u + (∑ j, l j) → _)
    refine ⟨h0, by linarith only [hs, hb'], fun he => ?_⟩
    have ht : (∑ j, e j) = ∑ j, l j := by linarith only [he, hb', hs]
    have hz : ∑ j, e j = 0 := sum_eq_zero fun j hj =>
      (hchild j).2.2 ((sum_eq_sum_iff_of_le hl).mp ht j hj)
    rw [← ht, hz, add_zero] at he
    by_contra hne
    have hp : 0 < u := he ▸ lt_of_le_of_ne h0 (Ne.symm hne)
    have hW : (node c).W P = 1 := by
      apply le_antisymm hw
      apply le_of_mul_le_mul_left _ hp
      rw [mul_one]
      rwa [hz, sub_zero, he] at hb
    have hle := (node c).shared_le_common P
    unfold excess at h0 hne
    rw [hW, mul_one] at h0 hne
    exact hne (sub_eq_zero.mpr (le_antisymm hle (sub_nonneg.mp h0)))

theorem excess_le_loss {P : t.Rows I} (h : t.Positive P) : t.excess P ≤ t.loss P :=
  (t.excess_range h).2.1

/-! ## A finite mixture bound with an arbitrary common part -/

lemma mass_mixture {A : Type} [Fintype A] (b : t.Row) (w : A → ℝ) (F : A → t.Row) :
    t.mass (fun x => b x + ∑ a, w a * F a x) =
      t.mass b + ∑ a, w a * t.mass (F a) := by
  unfold mass
  rw [sum_add_distrib, sum_comm (f := fun x a => w a * F a x)]
  simp only [mul_sum]

lemma width_mixture {A : Type} [Fintype A] (b : ℝ) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (F : A → I → ℝ) :
    width (fun i => b + ∑ a, w a * F a i) ≤ ∑ a, w a * width (F a) := by
  unfold width
  obtain ⟨i, hi'⟩ := attains_hi (fun i => b + ∑ a, w a * F a i)
  obtain ⟨j, hj⟩ := attains_lo (fun i => b + ∑ a, w a * F a i)
  rw [hi', hj, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (le_hi _ i) (lo_le _ j)) (hw a)

theorem loss_mixture {A : Type} [Fintype A] (b : t.Row) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (F : A → t.Rows I) :
    t.loss (fun i x => b x + ∑ a, w a * F a i x) ≤ ∑ a, w a * t.loss (F a) := by
  induction t with
  | tip => simp [loss]
  | @node n c ih =>
    have hroot : (node c).totals (fun i x => b x + ∑ a, w a * F a i x) =
        fun i => (node c).mass b + ∑ a, w a * (node c).totals (F a) i :=
      funext fun i => mass_mixture _ b w (fun a => F a i)
    simp only [loss, mul_add, sum_add_distrib, hroot]
    apply add_le_add
    · by_cases hn : n = 0
      · simp [hn]
      simp only [if_neg hn]
      exact width_mixture _ w hw (fun a => (node c).totals (F a))
    · simp only [mul_sum]
      rw [sum_comm (f := fun a j => w a * (c j).loss (part c (F a) j))]
      exact sum_le_sum fun j _ => ih j (sub c b j) (fun a => part c (F a) j)

def spike {L : Type} (Y : I → L) (i : I) (x : L) : ℝ := if Y i = x then 1 else 0

/-- The finite product of the residual laws has the required marginals. -/
lemma product_marginal {L : Type} [Fintype L] (E : I → L → ℝ)
    (hE : ∀ i, ∑ x, E i x = 1) (i : I) (x : L) :
    (∑ Y : I → L, (∏ k, E k (Y k)) * spike Y i x) = E i x := by
  let g : I → L → ℝ := fun k y => if k = i then (if y = x then 1 else 0) else 1
  have hg (Y : I → L) : (∏ k, g k (Y k)) = spike Y i x := by
    simp [g, spike]
  calc
    _ = ∑ Y : I → L, ∏ k, E k (Y k) * g k (Y k) := by
      refine sum_congr rfl fun Y _ => ?_
      rw [prod_mul_distrib, hg]
    _ = ∏ k, ∑ y, E k y * g k y := (Fintype.prod_sum fun k y => E k y * g k y).symm
    _ = ∏ k, if k = i then E i x else 1 := by
      refine prod_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · subst k
        simp [g]
      · simp [g, hk, hE]
    _ = _ := by simp

/-! ## Counting partial occupations

Restricting a tuple of point masses may delete a mark, but cannot split it.
The following invariant handles such restricted tuples.
-/

structure Marks (Z : t.Rows I) : Prop where
  bits : ∀ i x, Z i x = 0 ∨ Z i x = 1
  cap : ∀ i, t.totals Z i ≤ 1

def Mixed (Z : t.Rows I) : Prop :=
  (∃ i, t.totals Z i = 1) ∧ ∃ i, t.totals Z i = 0

def count : (t : Tree) → t.Rows I → ℕ
  | tip, _ => 0
  | @node n c, Z =>
    (if n ≠ 0 ∧ (node c).Mixed Z then 1 else 0) + ∑ j, (c j).count (part c Z j)

/-- A direct combinatorial count. The embedding e locates a subtree in
the original leaf set. The root uses the identity embedding. -/
def occupied {L : Type} (Y : I → L) : (t : Tree) → (t.Leaf → L) → ℕ
  | tip, _ => 0
  | @node n c, e =>
    (if n ≠ 0 ∧ (∃ i, Y i ∈ Set.range e) ∧ ∃ o, Y o ∉ Set.range e then 1 else 0) +
      ∑ j, (c j).occupied Y (fun x => e ⟨j, x⟩)

def D (I : Type) [Fintype I] : ℕ :=
  univ.sup' univ_nonempty fun Y : I → t.Leaf => t.occupied Y id

lemma mark_at {L : Type} (Y : I → L) (e : t.Leaf → L) (he : Function.Injective e)
    (i : I) : t.totals (fun k x => spike Y k (e x)) i =
      if Y i ∈ Set.range e then 1 else 0 := by
  by_cases h : Y i ∈ Set.range e
  · rw [if_pos h]
    obtain ⟨y, hy⟩ := h
    simp [totals, mass, spike, ← hy, he.eq_iff]
  · rw [if_neg h]
    refine sum_eq_zero fun x _ => if_neg ?_
    exact fun hx => h ⟨x, hx.symm⟩

theorem count_occupied {L : Type} (Y : I → L) (e : t.Leaf → L) (he : Function.Injective e) :
    t.count (fun i x => spike Y i (e x)) = t.occupied Y e := by
  induction t with
  | tip => rfl
  | @node n c ih =>
    have hm : (node c).Mixed (fun i x => spike Y i (e x)) ↔
        (∃ i, Y i ∈ Set.range e) ∧ ∃ o, Y o ∉ Set.range e := by
      simp [Mixed, mark_at _ Y e he]
    rw [count, occupied]
    simp only [hm]
    congr 1
    refine sum_congr rfl fun j _ => ih j (fun x => e ⟨j, x⟩) ?_
    intro x y hxy
    have heq : (⟨j, x⟩ : Σ k, (c k).Leaf) = ⟨j, y⟩ := he hxy
    simpa using heq

lemma count_id (Y : I → t.Leaf) : t.count (spike Y) = t.occupied Y id :=
  t.count_occupied Y id Function.injective_id

lemma spike_total (Y : I → t.Leaf) (i : I) : t.totals (spike Y) i = 1 := by
  simp [totals, mass, spike]

lemma spike_marks (Y : I → t.Leaf) : t.Marks (spike Y) where
  bits i x := by unfold spike; split <;> simp
  cap i := (t.spike_total Y i).le

lemma mark_nonneg {Z : t.Rows I} (h : t.Marks Z) (i : I) (x : t.Leaf) :
    0 ≤ Z i x := by
  rcases h.bits i x with h0 | h1 <;> simp [*]

lemma mark_bit {Z : t.Rows I} (h : t.Marks Z) (i : I) :
    t.totals Z i = 0 ∨ t.totals Z i = 1 := by
  by_cases hz : ∀ x, Z i x = 0
  · left
    simp [totals, mass, hz]
  · obtain ⟨x, hx⟩ := not_forall.mp hz
    right
    refine le_antisymm (h.cap i) ?_
    rw [← (h.bits i x).resolve_left hx]
    exact single_le_sum (f := Z i) (fun y _ => t.mark_nonneg h i y) (mem_univ x)

lemma mark_total_nonneg {Z : t.Rows I} (h : t.Marks Z) (i : I) : 0 ≤ t.totals Z i :=
  sum_nonneg fun x _ => t.mark_nonneg h i x

lemma part_marks {Z : (node c).Rows I} (h : (node c).Marks Z) (j : Fin (n+1)) :
    (c j).Marks (part c Z j) where
  bits i x := h.bits i ⟨j,x⟩
  cap i := by
    apply le_trans _ (h.cap i)
    rw [totals_node]
    exact single_le_sum (f := fun k => (c k).totals (part c Z k) i)
      (fun k _ => sum_nonneg fun x _ => (node c).mark_nonneg h i ⟨k,x⟩) (mem_univ j)

lemma width_marks {Z : t.Rows I} (h : t.Marks Z) :
    width (t.totals Z) = if t.Mixed Z then 1 else 0 := by
  unfold width
  split
  · next hm =>
      obtain ⟨⟨i, hi'⟩, ⟨j, hj⟩⟩ := hm
      have hmax := le_antisymm (hi_le h.cap) (hi' ▸ le_hi (t.totals Z) i : 1 ≤ hi (t.totals Z))
      have hmin := le_antisymm ((lo_le _ j).trans hj.le) (le_lo (t.mark_total_nonneg h))
      rw [hmax, hmin, sub_zero]
  · next hm =>
      obtain ⟨i, hi'⟩ := attains_hi (t.totals Z)
      obtain ⟨j, hj⟩ := attains_lo (t.totals Z)
      have hji := (lo_le (t.totals Z) i)
      rw [hj] at hji
      rw [hi', hj]
      rcases t.mark_bit h i with e | e
      · exact sub_eq_zero.mpr (le_antisymm (e.le.trans (t.mark_total_nonneg h j)) hji)
      · have hj1 := (t.mark_bit h j).resolve_left (fun f => hm ⟨⟨i,e⟩,⟨j,f⟩⟩)
        rw [e, hj1, sub_self]

theorem loss_eq_count {Z : t.Rows I} (h : t.Marks Z) : t.loss Z = t.count Z := by
  induction t with
  | tip => simp [loss, count]
  | @node n c ih =>
    rw [loss, count, Nat.cast_add, Nat.cast_sum, width_marks _ h]
    congr 1
    · by_cases hn : n = 0 <;> by_cases hm : (node c).Mixed Z <;> simp [hn, hm]
    · exact sum_congr rfl fun j _ => ih j (part_marks c h j)

lemma count_le_D (Y : I → t.Leaf) : t.count (spike Y) ≤ t.D I :=
  (t.count_id Y).le.trans (le_sup' (fun Y : I → t.Leaf => t.occupied Y id) (mem_univ Y))

theorem loss_le_q_D {P : t.Rows I} (h : t.Laws P) (hq : 0 < t.q P) :
    t.loss P ≤ t.q P * t.D I := by
  let b : t.Row := fun x => lo fun i => P i x
  let E : t.Rows I := fun i x => (P i x - b x) / t.q P
  have he (i : I) (x : t.Leaf) : 0 ≤ E i x :=
    div_nonneg (sub_nonneg.mpr (lo_le _ i)) hq.le
  have ht (i : I) : ∑ x, E i x = 1 := by
    dsimp only [E]
    rw [← sum_div, sum_sub_distrib]
    change (t.totals P i - t.shared P) / t.q P = 1
    rw [h.2 i]
    exact div_self hq.ne'
  let w := fun Y : I → t.Leaf => t.q P * ∏ i, E i (Y i)
  have hw (Y) : 0 ≤ w Y :=
    mul_nonneg hq.le (prod_nonneg fun i _ => he i (Y i))
  have hwq : ∑ Y, w Y = t.q P := by
    dsimp only [w]
    rw [← mul_sum, ← Fintype.prod_sum E]
    simp only [ht, prod_const_one, mul_one]
  have hm : P = fun i x => b x + ∑ Y, w Y * spike Y i x := by
    funext i x
    simp only [w, mul_assoc, ← mul_sum, product_marginal E ht]
    dsimp only [E]
    rw [mul_div_cancel₀ _ hq.ne']
    exact (add_sub_cancel _ _).symm
  calc
    t.loss P = t.loss (fun i x => b x + ∑ Y, w Y * spike Y i x) := congrArg _ hm
    _ ≤ ∑ Y, w Y * t.loss (spike Y) := t.loss_mixture b w hw spike
    _ ≤ ∑ Y, w Y * (t.D I : ℝ) := by
      refine sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left ?_ (hw Y)
      rw [t.loss_eq_count (t.spike_marks Y)]
      exact Nat.cast_le.mpr (t.count_le_D Y)
    _ = _ := by rw [← sum_mul, hwq]

lemma price_difference {P : t.Rows I} (h : t.Laws P) :
    t.Q P - t.q P = t.excess P := by
  have hc : t.common P = 1 := by
    unfold common
    rw [show t.totals P = fun _ => 1 from funext h.2, lo_const]
  unfold Q q excess
  rw [hc, one_mul]
  ring

theorem upper {P : t.Rows I} (h : t.Laws P) (hq : 0 < t.q P) :
    t.Q P / t.q P ≤ 1 + (t.D I : ℝ) := by
  have he := (t.excess_le_loss h.1).trans (t.loss_le_q_D h hq)
  apply (div_le_iff hq).mpr
  linarith only [he, t.price_difference h]

/-- The sharp coefficient is never attained if a mark tuple can score. -/
theorem attains_iff {P : t.Rows I} (h : t.Laws P) (hq : 0 < t.q P) :
    t.Q P / t.q P = 1 + (t.D I : ℝ) ↔ t.D I = 0 := by
  obtain ⟨hn, he, hz⟩ := t.excess_range h.1
  have hb := t.loss_le_q_D h hq
  rw [div_eq_iff hq.ne']
  constructor
  · intro htop
    have hprod : t.excess P = t.q P * t.D I := by
      linarith only [htop, t.price_difference h]
    have hzero := hz (le_antisymm he (hb.trans hprod.ge))
    rw [hprod] at hzero
    exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hq.ne')
  · intro hd
    rw [hd, Nat.cast_zero, mul_zero] at hb
    rw [hd, Nat.cast_zero, add_zero, one_mul]
    linarith only [hn, he, hb, t.price_difference h]

/-! ## A positive perturbation with one unit of residual mass

For a subtree, `Separate` says no leaf carries a mark from every input.
`Earns` is the inductive estimate, with the base mass still free to grow.
-/

def Separate (Z : t.Rows I) : Prop := ∀ x, ∃ i, Z i x = 0
def addBase (b : t.Row) (Z : t.Rows I) : t.Rows I := fun i x => b x + Z i x
def Earns (Z : t.Rows I) (r : ℝ) (b : t.Row) : Prop :=
  (∀ x, 0 < b x) ∧
  t.common (t.addBase b Z) * t.W (t.addBase b Z) ≤ t.mass b - r * t.count Z

lemma total_addBase (b : t.Row) (Z : t.Rows I) (i : I) :
    t.totals (t.addBase b Z) i = t.mass b + t.totals Z i :=
  sum_add_distrib

lemma base_pos {Z : t.Rows I} (h : t.Marks Z) {b : t.Row} (hb : ∀ x, 0 < b x) :
    t.Positive (t.addBase b Z) := fun i x => add_pos_of_pos_of_nonneg (hb x) (t.mark_nonneg h i x)

lemma mass_le_common {Z : t.Rows I} (h : t.Marks Z) (b : t.Row) :
    t.mass b ≤ t.common (t.addBase b Z) := by
  refine le_lo fun i => ?_
  rw [total_addBase]
  exact le_add_of_nonneg_right (t.mark_total_nonneg h i)

lemma shared_addBase {Z : t.Rows I} (h : t.Marks Z) (hs : t.Separate Z) (b : t.Row) :
    t.shared (t.addBase b Z) = t.mass b := by
  refine sum_congr rfl fun x _ => le_antisymm ?_ ?_
  · obtain ⟨i, hi'⟩ := hs x
    refine le_trans (lo_le (fun k => t.addBase b Z k x) i) ?_
    simp [addBase, hi']
  · exact le_lo (fun i => le_add_of_nonneg_right (t.mark_nonneg h i x))

lemma mass_join (b : ∀ j, (c j).Row) :
    (node c).mass (join c b) = ∑ j, (c j).mass (b j) := mass_node c _

lemma join_positive {b : ∀ j, (c j).Row} (hb : ∀ j x, 0 < b j x) :
    ∀ x, 0 < join c b x := fun x => hb x.1 x.2

lemma join_dominates {b : ∀ j, (c j).Row} (hb : ∀ j x, 0 < b j x) (j : Fin (n+1)) :
    (c j).mass (b j) ≤ (node c).mass (join c b) := by
  rw [mass_join]
  exact single_le_sum (f := fun k => (c k).mass (b k))
    (fun k _ => sum_nonneg fun x _ => (hb k x).le) (mem_univ j)

/-- With input i marked inside, there is a child j such that all
siblings have zero mass from this mark. -/
lemma mark_child {Z : (node c).Rows I} (h : (node c).Marks Z) {i : I}
    (hi' : (node c).totals Z i = 1) :
    ∃ j, ∀ k, k ≠ j → (c k).totals (part c Z k) i = 0 := by
  let z := fun k => (c k).totals (part c Z k) i
  have htotal : ∑ k, z k = 1 := (totals_node c Z i).symm.trans hi'
  have hex : ∃ j, z j ≠ 0 := by
    by_contra hn
    have hz : ∀ j, z j = 0 := fun j => by_contra fun hj => hn ⟨j,hj⟩
    simp [hz] at htotal
  obtain ⟨j, hj⟩ := hex
  have hj1 : z j = 1 := ((c j).mark_bit (part_marks c h j) i).resolve_left hj
  have hz (k) : 0 ≤ z k := (c k).mark_total_nonneg (part_marks c h k) i
  refine ⟨j, fun k hk => le_antisymm ?_ (hz k)⟩
  have he := add_sum_erase univ z (mem_univ j)
  rw [htotal, hj1] at he
  have hk' := single_le_sum (f := z) (fun a _ => hz a)
    (mem_erase.mpr ⟨hk, mem_univ k⟩)
  change z k ≤ 0
  linarith only [he, hk']

lemma earns_child {Z : (node c).Rows I} (h : (node c).Marks Z)
    {r : ℝ} {b : ∀ j, (c j).Row} (hb : ∀ j, (c j).Earns (part c Z j) r (b j))
    (j : Fin (n+1)) :
    let P := (node c).addBase (join c b) Z
    (node c).common P * edge c P j * (c j).W (part c P j) ≤
      (c j).mass (b j) - r * (c j).count (part c Z j) := by
  have hp := (node c).base_pos h (join_positive c (fun k => (hb k).1))
  exact (mul_le_mul_of_nonneg_right (common_edge_le c hp j)
    ((c j).W_bounds (part_positive c hp j)).1).trans (hb j).2

/-- An input marked in a sibling witnesses a small conditional probability.
The factor B+1 is kept on the left so that no lower estimate on W is needed. -/
lemma earns_sibling {Z : (node c).Rows I} (h : (node c).Marks Z)
    {r : ℝ} {b : ∀ j, (c j).Row} (hb : ∀ j, (c j).Earns (part c Z j) r (b j))
    {i o : I} (hin : (node c).totals Z i = 1) (hout : (node c).totals Z o = 0)
    (k : Fin (n+1)) (hk : (c k).totals (part c Z k) i = 0) :
    let P := (node c).addBase (join c b) Z
    let B := (node c).mass (join c b)
    (node c).common P * edge c P k * (c k).W (part c P k) * (B + 1) ≤
      B * ((c k).mass (b k) - r * (c k).count (part c Z k)) := by
  intro P B
  have hpos := join_positive c (fun j => (hb j).1)
  have hp : (node c).Positive P := (node c).base_pos h hpos
  have hB : 0 < B := sum_pos (fun x _ => hpos x) univ_nonempty
  have hc : (node c).common P ≤ B := by
    apply le_trans (lo_le _ o)
    rw [total_addBase, hout, add_zero]
  have ht : (node c).totals P i = B + 1 := by rw [total_addBase, hin]
  have he : edge c P k * (B + 1) ≤ (c k).common (part c P k) := by
    rw [← ht]
    refine le_trans ?_ ((c k).mass_le_common (part_marks c h k) (b k))
    apply (le_div_iff ((node c).totals_pos hp i)).mp
    have he' := lo_le (fun l => (c k).totals (part c P k) l / (node c).totals P l) i
    have hh : (c k).totals (part c P k) i = (c k).mass (b k) := by
      change (c k).totals ((c k).addBase (b k) (part c Z k)) i = _
      rw [total_addBase, hk, add_zero]
    rw [hh] at he'
    exact he'
  have hs := mul_le_mul hc he (mul_nonneg (edge_nonneg c hp k)
    (add_nonneg hB.le zero_le_one)) hB.le
  calc
    _ = (node c).common P * (edge c P k * (B + 1)) * (c k).W (part c P k) := by ring
    _ ≤ B * (c k).common (part c P k) * (c k).W (part c P k) :=
      mul_le_mul_of_nonneg_right hs ((c k).W_bounds (part_positive c hp k)).1
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb k).2 hB.le

/-- Sacrifice just the child j. Its entire mass is a conservative bound
on the lost saving, even when other children are also occupied. -/
lemma sum_siblings {A : Type} [Fintype A] (j : A) (m u a : A → ℝ) (B r : ℝ)
    (hm : ∑ k, m k = B) (hB : 0 < B) (hu : 0 ≤ u j)
    (hj : a j ≤ m j - u j)
    (hs : ∀ k, k ≠ j → a k * (B + 1) ≤ B * (m k - u k))
    (hlarge : m j + (∑ k, u k) + r ≤ (1 - r) * B) :
    ∑ k, a k ≤ B - (r + ∑ k, u k) := by
  have hlin : (∑ k, a k * (B + 1)) ≤
      ∑ k, (B * (m k - u k) + if k = j then m j else 0) := by
    refine sum_le_sum fun k _ => ?_
    by_cases hk : k = j
    · subst k
      rw [if_pos rfl]
      linarith only [mul_le_mul_of_nonneg_left hj hB.le, hj, hu]
    · rw [if_neg hk, add_zero]
      exact hs k hk
  rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib, hm] at hlin
  simp only [sum_ite_eq', mem_univ, if_true] at hlin
  apply le_of_mul_le_mul_right _ (add_pos hB zero_lt_one)
  linarith only [hlin, hlarge]

lemma earns_uncounted {Z : (node c).Rows I} (h : (node c).Marks Z)
    {r : ℝ} {b : ∀ j, (c j).Row} (hb : ∀ j, (c j).Earns (part c Z j) r (b j))
    (hn : ¬ (n ≠ 0 ∧ (node c).Mixed Z)) :
    (node c).Earns Z r (join c b) := by
  refine ⟨join_positive c (fun k => (hb k).1), ?_⟩
  rw [W, mul_sum, count, if_neg hn, zero_add, Nat.cast_sum, mul_sum, mass_join,
    ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact earns_child c h hb j

lemma earns_counted {Z : (node c).Rows I} (h : (node c).Marks Z)
    {r : ℝ} (hr : 0 ≤ r) {b : ∀ j, (c j).Row}
    (hb : ∀ j, (c j).Earns (part c Z j) r (b j)) (hn : n ≠ 0)
    {i o : I} (hin : (node c).totals Z i = 1) (hout : (node c).totals Z o = 0)
    (j : Fin (n+1)) (hj : ∀ k, k ≠ j → (c k).totals (part c Z k) i = 0)
    (hlarge : (c j).mass (b j) + (∑ k, r * (c k).count (part c Z k)) + r ≤
        (1 - r) * (node c).mass (join c b)) :
    (node c).Earns Z r (join c b) := by
  let P := (node c).addBase (join c b) Z
  have hpos := join_positive c (fun k => (hb k).1)
  have hm : (node c).Mixed Z := ⟨⟨i, hin⟩,⟨o, hout⟩⟩
  refine ⟨hpos, ?_⟩
  rw [W, mul_sum, count, if_pos ⟨hn, hm⟩, Nat.cast_add, Nat.cast_one, Nat.cast_sum,
    mul_add, mul_one, mul_sum]
  have hs := sum_siblings j (fun k => (c k).mass (b k))
    (fun k => r * (c k).count (part c Z k))
    (fun k => (node c).common P * edge c P k * (c k).W (part c P k))
    ((node c).mass (join c b)) r (mass_join c b).symm
    (sum_pos (fun x _ => hpos x) univ_nonempty)
    (mul_nonneg hr (Nat.cast_nonneg _)) (earns_child c h hb j)
    (fun k hk => earns_sibling c h hb hin hout k (hj k hk)) hlarge
  simp only [mul_assoc] at hs
  exact hs

/-- Bottom-up sharpness. A subtree can pay for every counted vertex at rate r
while exceeding any prescribed lower bound K on its base mass. -/
theorem exists_base {Z : t.Rows I} (h : t.Marks Z) (hs : t.Separate Z)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (K : ℝ) :
    ∃ b : t.Row, t.Earns Z r b ∧ K ≤ t.mass b := by
  induction t generalizing K with
  | tip =>
    let b : tip.Row := fun _ => max K 1
    refine ⟨b, ⟨fun _ => lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩, ?_⟩
    · have ht : tip.common (tip.addBase b Z) = tip.shared (tip.addBase b Z) := by
        unfold shared common totals
        simp only [mass_tip]
      rw [ht, shared_addBase _ h hs, W, count, Nat.cast_zero, mul_one, mul_zero, sub_zero]
    · rw [mass_tip]
      exact le_max_left _ _
  | @node n c ih =>
    have select (L : ℝ) : ∃ b : ∀ j, (c j).Row, ∀ j,
        (c j).Earns (part c Z j) r (b j) ∧ L ≤ (c j).mass (b j) := by
      have ex (j) := ih j (part_marks c h j) (fun x => hs ⟨j,x⟩) L
      exact ⟨fun j => Classical.choose (ex j), fun j => Classical.choose_spec (ex j)⟩
    obtain ⟨b₀, hb₀⟩ := select K
    by_cases hm : n ≠ 0 ∧ (node c).Mixed Z
    · obtain ⟨hn, ⟨i, hin⟩, ⟨o, hout⟩⟩ := hm
      obtain ⟨j, hj⟩ := mark_child c h hin
      haveI : Nontrivial (Fin (n+1)) := by
        apply Fintype.one_lt_card_iff_nontrivial.mp
        rw [Fintype.card_fin]
        exact Nat.succ_lt_succ (Nat.pos_of_ne_zero hn)
      obtain ⟨k, hk⟩ := exists_ne j
      let L := ((c j).mass (b₀ j) + (∑ a, r * (c a).count (part c Z a)) + r) / (1 - r)
      obtain ⟨b₁, hb₁⟩ := select L
      let b : ∀ a, (c a).Row := fun a => if a = j then b₀ a else b₁ a
      have hb (a) : (c a).Earns (part c Z a) r (b a) := by
        dsimp only [b]
        split
        · exact (hb₀ a).1
        · exact (hb₁ a).1
      have hdom := join_dominates c (fun a => (hb a).1)
      have bj : b j = b₀ j := if_pos rfl
      have bk : b k = b₁ k := if_neg hk
      refine ⟨join c b, earns_counted c h hr hb hn hin hout j hj ?_, ?_⟩
      · rw [bj, mul_comm (1 - r), ← div_le_iff (sub_pos.mpr hr1)]
        refine le_trans ?_ (hdom k)
        rw [bk]
        exact (hb₁ k).2
      · refine le_trans ?_ (hdom j)
        rw [bj]
        exact (hb₀ j).2
    · refine ⟨join c b₀, earns_uncounted c h (fun j => (hb₀ j).1) hm, ?_⟩
      exact (hb₀ 0).2.trans (join_dominates c (fun j => (hb₀ j).1.1) 0)

/-! ## Selecting nonconstant maximisers, including the case D = 0 -/

lemma loss_identical (b : t.Row) : t.loss (fun _ : I => b) = 0 := by
  induction t with
  | tip => rfl
  | @node n c ih =>
    have hw : width ((node c).totals (fun _ : I => b)) = 0 := by
      obtain ⟨i,hhi⟩ := attains_hi ((node c).totals (fun _ : I => b))
      obtain ⟨j,hlo⟩ := attains_lo ((node c).totals (fun _ : I => b))
      unfold width
      rw [hhi,hlo]
      exact sub_self _
    rw [loss, hw, ite_self, zero_add]
    exact sum_eq_zero fun j _ => ih j (sub c b j)

lemma separated_pair [Nontrivial I] [Nontrivial t.Leaf] :
    ∃ Y : I → t.Leaf, t.Separate (spike Y) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  obtain ⟨x, y, hxy⟩ := exists_pair_ne t.Leaf
  refine ⟨fun k => if k = i then x else y, fun z => ?_⟩
  by_cases hz : x = z
  · refine ⟨j, ?_⟩
    subst z
    simp [spike, hij.symm, hxy.symm]
  · exact ⟨i, by simp [spike, hz]⟩

theorem separated_max [Nontrivial I] [Nontrivial t.Leaf] :
    ∃ Y : I → t.Leaf, t.Separate (spike Y) ∧ t.count (spike Y) = t.D I := by
  obtain ⟨Y, _, hY⟩ := exists_max_image univ
    (fun Y : I → t.Leaf => t.count (spike Y)) univ_nonempty
  have hmax : t.count (spike Y) = t.D I :=
    le_antisymm (t.count_le_D Y) (sup'_le _ _ fun Y' h => (t.count_id Y').ge.trans (hY Y' h))
  by_cases hs : t.Separate (spike Y)
  · exact ⟨Y, hs, hmax⟩
  obtain ⟨x, hx⟩ := not_forall.mp hs
  have hc (i : I) : Y i = x := by
    by_contra hi'
    exact hx ⟨i, by simp [spike, hi']⟩
  have hz : (t.count (spike Y) : ℝ) = 0 := by
    rw [← loss_eq_count _ (t.spike_marks Y), show Y = (fun _ => x) from funext hc]
    exact t.loss_identical (fun z => if x = z then 1 else 0)
  have hzero : t.count (spike Y) = 0 := Nat.cast_eq_zero.mp hz
  obtain ⟨Y', hs'⟩ := t.separated_pair (I := I)
  exact ⟨Y', hs', le_antisymm (t.count_le_D Y') (by rw [← hmax, hzero]; exact Nat.zero_le _)⟩

/-! ## Root normalisation -/

def rescale (P : t.Rows I) (a : ℝ) : t.Rows I := fun i x => P i x / a

lemma totals_rescale (P : t.Rows I) (a : ℝ) (i : I) :
    t.totals (t.rescale P a) i = t.totals P i / a := (sum_div univ (P i) a).symm

lemma shared_rescale (P : t.Rows I) {a : ℝ} (ha : 0 < a) :
    t.shared (t.rescale P a) = t.shared P / a := by
  unfold shared mass
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨j, hj⟩ := attains_lo fun i => P i x
  apply le_antisymm
  · rw [hj]
    exact lo_le (fun i => P i x / a) j
  · exact le_lo (fun i => div_le_div_of_nonneg_right (lo_le _ i) ha.le)

lemma W_rescale (P : t.Rows I) {a : ℝ} (ha : 0 < a) :
    t.W (t.rescale P a) = t.W P := by
  induction t with
  | tip => rfl
  | node c ih =>
    rw [W, W]
    refine sum_congr rfl fun j _ => ?_
    have he : edge c ((node c).rescale P a) j = edge c P j := by
      unfold edge
      apply congrArg lo
      funext i
      change (c j).totals ((c j).rescale (part c P j) a) i / _ = _
      rw [totals_rescale, totals_rescale, div_div_eq_mul_div, div_mul_cancel₀ _ ha.ne']
    rw [he, show part c ((node c).rescale P a) j =
          (c j).rescale (part c P j) a from rfl, ih]

/-- The witnesses can also be required to have arbitrarily small private cost. -/
theorem sharp_at_marks (Y : I → t.Leaf) (hs : t.Separate (spike Y))
    {r δ : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hd : 0 < δ) :
    ∃ P : t.Rows I, t.Laws P ∧ 0 < t.q P ∧ t.q P < δ ∧
      1 + r * t.count (spike Y) ≤ t.Q P / t.q P := by
  have hz := t.spike_marks Y
  obtain ⟨b, hb, hbig⟩ := t.exists_base hz hs hr hr1 (1 / δ)
  let A := t.addBase b (spike Y)
  let N := t.mass b + 1
  have hN : 1 / δ < N := hbig.trans_lt (lt_add_one _)
  have hn : 0 < N := (one_div_pos.mpr hd).trans hN
  have ht (i : I) : t.totals A i = N := by rw [total_addBase, spike_total]
  have hc : t.common A = N := by
    unfold common
    rw [show t.totals A = fun _ => N from funext ht, lo_const]
  have hl : t.Laws (t.rescale A N) := by
    refine ⟨fun i x => div_pos (t.base_pos hz hb.1 i x) hn, fun i => ?_⟩
    rw [totals_rescale, ht, div_self hn.ne']
  have hq : t.q (t.rescale A N) = 1 / N := by
    rw [q, shared_rescale _ A hn, shared_addBase _ hz hs]
    rw [sub_eq_iff_eq_add, ← add_div, add_comm (1 : ℝ)]
    exact (div_self hn.ne').symm
  refine ⟨t.rescale A N, hl, hq.symm ▸ one_div_pos.mpr hn, ?_, ?_⟩
  · rw [hq, div_lt_iff hn, mul_comm]
    exact (div_lt_iff hd).mp hN
  · have hgain : t.common A * t.W A ≤ t.mass b - r * t.count (spike Y) := hb.2
    rw [hc] at hgain
    rw [Q, hq, W_rescale _ A hn, div_div_eq_mul_div, div_one]
    dsimp only [N] at hgain ⊢
    linarith only [hgain]

/-- A nonconstant maximiser exists even if no vertex can ever be counted. -/
theorem sharp [Nontrivial I] [Nontrivial t.Leaf]
    {r δ : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hd : 0 < δ) :
    ∃ P : t.Rows I, t.Laws P ∧ 0 < t.q P ∧ t.q P < δ ∧
      1 + r * t.D I ≤ t.Q P / t.q P := by
  obtain ⟨Y, hs, hy⟩ := t.separated_max (I := I)
  rw [← hy]
  exact t.sharp_at_marks Y hs hr hr1 hd

def ratios (I : Type) [Fintype I] [Nonempty I] : Set ℝ :=
  {a | ∃ P : t.Rows I, t.Laws P ∧ 0 < t.q P ∧ t.Q P / t.q P = a}

theorem ratios_nonempty [Nontrivial I] [Nontrivial t.Leaf] :
    (t.ratios I).Nonempty := by
  obtain ⟨P, hl, hq, _⟩ := t.sharp (I := I) le_rfl zero_lt_one zero_lt_one
  exact ⟨_, P, hl, hq, rfl⟩

theorem checkpoint_isLUB [Nontrivial I] [Nontrivial t.Leaf] :
    IsLUB (t.ratios I) (1 + (t.D I : ℝ)) := by
  constructor
  · rintro a ⟨P, hl, hq, rfl⟩
    exact t.upper hl hq
  · intro b hb
    by_contra h
    have hlt := lt_of_not_ge h
    have hex : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ b < 1 + r * t.D I := by
      by_cases hb1 : b < 1
      · exact ⟨0, le_rfl, zero_lt_one, by simpa using hb1⟩
      have hd : 0 < (t.D I : ℝ) := by linarith only [hb1, hlt]
      have hu : (b - 1) / t.D I < 1 := (div_lt_iff hd).mpr (by linarith only [hlt])
      obtain ⟨r, hr, hr1⟩ := exists_between hu
      exact ⟨r, (div_nonneg (sub_nonneg.mpr (le_of_not_gt hb1)) hd.le).trans hr.le, hr1,
        by linarith only [(div_lt_iff hd).mp hr]⟩
    obtain ⟨r, hr, hr1, he⟩ := hex
    obtain ⟨P, hl, hq, _, hp⟩ := t.sharp (I := I) hr hr1 zero_lt_one
    exact (he.trans_le hp).not_le (hb ⟨P, hl, hq, rfl⟩)

/-- Chapter 2, Theorem 4, equation (5). -/
theorem checkpoint_sup [Nontrivial I] [Nontrivial t.Leaf] :
    sSup (t.ratios I) = 1 + (t.D I : ℝ) :=
  t.checkpoint_isLUB.csSup_eq t.ratios_nonempty

#check @checkpoint_sup
#check @sharp
#print axioms excess_range
#print axioms count_occupied
#print axioms loss_eq_count
#print axioms product_marginal
#print axioms loss_le_q_D
#print axioms exists_base
#print axioms sharp_at_marks
#print axioms attains_iff
#print axioms upper
#print axioms sharp
#print axioms checkpoint_isLUB
#print axioms checkpoint_sup

end Tree
end Perfect
