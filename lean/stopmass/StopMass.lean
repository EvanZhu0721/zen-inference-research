import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators

noncomputable section
namespace StopMass

/-!
# Maximal mass on a finite prefix tree

A node is its event of descendant leaves. Nodes on a common path are
nested by inclusion. The first crossing is the *largest* crossing event
on that path. No time index, branching factor or stopping theorem is needed.
-/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A finite laminar family of leaf events with both path endpoints.
Repeated copies of the same event have the same average and are identified. -/
structure Tree (α : Type*) [Fintype α] [DecidableEq α] where
  nodes : Finset (Finset α)
  root : univ ∈ nodes
  tips : ∀ y : α, {y} ∈ nodes
  nested : ∀ s ∈ nodes, ∀ t ∈ nodes, ∀ y ∈ s, y ∈ t → s ⊆ t ∨ t ⊆ s

/-- Reference mass, or any other weighted sum over a leaf event. -/
def mass (Q : α → ℝ) (s : Finset α) : ℝ := ∑ y ∈ s, Q y

/-- Leaf masses of the measure with terminal density d relative to Q. -/
def tilt (Q d : α → ℝ) (y : α) : ℝ := Q y * d y

/-- Conditional average. Lean assigns zero to a quotient on a null event. -/
def mean (Q d : α → ℝ) (s : Finset α) : ℝ := mass (tilt Q d) s / mass Q s

variable (T : Tree α) (Q d : α → ℝ)

def path (y : α) : Finset (Finset α) := T.nodes.filter fun s => y ∈ s

theorem path_nonempty (y : α) : (path T y).Nonempty :=
  ⟨univ, mem_filter.mpr ⟨T.root, mem_univ _⟩⟩

def peak (y : α) : ℝ := (path T y).sup' (path_nonempty T y) (mean Q d)

theorem mean_le_peak {s : Finset α} (hs : s ∈ T.nodes) {y : α} (hy : y ∈ s) :
    mean Q d s ≤ peak T Q d y :=
  le_sup' (mean Q d) (show s ∈ path T y from mem_filter.mpr ⟨hs, hy⟩)

theorem tip_mean (y : α) (hy : 0 < Q y) : mean Q d {y} = d y := by
  simp only [mean, mass, sum_singleton, tilt]
  exact mul_div_cancel_left₀ _ hy.ne'

/-- Even a null subtree satisfies the mass identity, since nonnegative
reference weights summing to zero vanish separately. -/
theorem mean_mass (hQ : ∀ y, 0 ≤ Q y) (s : Finset α) :
    mean Q d s * mass Q s = mass (tilt Q d) s := by
  unfold mean
  by_cases hs : mass Q s = 0
  · have hz : ∀ y ∈ s, Q y = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun y _ => hQ y)).mp hs
    rw [hs, mul_zero]
    exact (sum_eq_zero fun y hy => by simp [tilt, hz y hy]).symm
  · exact div_mul_cancel₀ _ hs

/-- Keep the inclusion-maximal events among eligible nodes. -/
def first (B : Finset (Finset α)) : Finset (Finset α) :=
  B.filter fun s => ∀ t ∈ B, ¬ s < t

theorem first_cover (B : Finset (Finset α)) :
    (first B).biUnion id = B.biUnion id := by
  ext y
  simp only [mem_biUnion, id_eq]
  constructor
  · rintro ⟨s, hs, hy⟩
    exact ⟨s, (mem_filter.mp hs).1, hy⟩
  · rintro ⟨s, hs, hy⟩
    obtain ⟨u, hu, hmax⟩ := (B.filter fun t => y ∈ t).exists_maximal
      ⟨s, mem_filter.mpr ⟨hs, hy⟩⟩
    obtain ⟨hub, hyu⟩ := mem_filter.mp hu
    refine ⟨u, mem_filter.mpr ⟨hub, ?_⟩, hyu⟩
    intro t ht hut
    exact hmax t (mem_filter.mpr ⟨ht, hut.le hyu⟩) hut

theorem first_disjoint {B : Finset (Finset α)} (hB : B ⊆ T.nodes) :
    (↑(first B) : Set (Finset α)).PairwiseDisjoint id := by
  intro s hs t ht hne
  obtain ⟨hsB, hms⟩ := mem_filter.mp (show s ∈ first B from hs)
  obtain ⟨htB, hmt⟩ := mem_filter.mp (show t ∈ first B from ht)
  apply disjoint_left.mpr
  intro y hys hyt
  rcases T.nested s (hB hsB) t (hB htB) y hys hyt with h | h
  · exact hms t htB (lt_of_le_of_ne h hne)
  · exact hmt s hsB (lt_of_le_of_ne h hne.symm)

/-- Additivity over first hits, for *any* weights, including Q and Q times d. -/
theorem first_mass {B : Finset (Finset α)} (hB : B ⊆ T.nodes) :
    mass Q (B.biUnion id) = ∑ s ∈ first B, mass Q s := by
  rw [← first_cover B]
  exact sum_biUnion (first_disjoint T hB)

section Crossing

variable (P : ℝ → Prop) [DecidablePred P]

/-- Nodes passing an upper threshold test. Both strict and closed tests work. -/
def crossings : Finset (Finset α) := T.nodes.filter fun s => P (mean Q d s)

theorem peak_event (up : ∀ a b, a ≤ b → P a → P b) :
    (univ.filter fun y => P (peak T Q d y)) = (crossings T Q d P).biUnion id := by
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_biUnion, crossings, id_eq]
  constructor
  · intro hy
    obtain ⟨s, hs, he⟩ := exists_mem_eq_sup' (path_nonempty T y) (mean Q d)
    obtain ⟨hsT, hys⟩ := mem_filter.mp hs
    exact ⟨s, ⟨hsT, (show peak T Q d y = mean Q d s from he) ▸ hy⟩, hys⟩
  · rintro ⟨s, ⟨hs, hp⟩, hy⟩
    exact up _ _ (mean_le_peak T Q d hs hy) hp

/-- The weak inequality keeps the terminal mass on the hit event itself.
A signed terminal function also works here. -/
theorem weak_maximal (hQ : ∀ y, 0 ≤ Q y) {z : ℝ}
    (up : ∀ a b, a ≤ b → P a → P b) (lower : ∀ a, P a → z ≤ a) :
    z * mass Q (univ.filter fun y => P (peak T Q d y)) ≤
      mass (tilt Q d) (univ.filter fun y => P (peak T Q d y)) := by
  have hB : crossings T Q d P ⊆ T.nodes := filter_subset _ _
  rw [peak_event T Q d P up, first_mass T Q hB, first_mass T (tilt Q d) hB, mul_sum]
  refine sum_le_sum fun s hs => ?_
  have htest := (mem_filter.mp (mem_filter.mp hs).1).2
  rw [← mean_mass Q d hQ s]
  exact mul_le_mul_of_nonneg_right (lower _ htest) (sum_nonneg fun y _ => hQ y)

end Crossing

/-- The part below or at half the threshold costs at most half of the
left hand side. The remaining terminal mass may be extended to all leaves. -/
theorem truncate (hQ : ∀ y, 0 ≤ Q y) {z : ℝ} (hz : 0 ≤ z) (E : Finset α)
    (hw : z * mass Q E ≤ mass (tilt Q d) E) :
    z * mass Q E ≤ 2 * mass (tilt Q d) (univ.filter fun y => z / 2 < d y) := by
  have half : 0 ≤ z / 2 := div_nonneg hz zero_le_two
  have hsplit : mass (tilt Q d) E ≤
      z / 2 * mass Q E + mass (tilt Q d) (E.filter fun y => z / 2 < d y) := by
    unfold mass
    rw [mul_sum, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    split
    · exact le_add_of_nonneg_left (mul_nonneg half (hQ y))
    · rename_i h
      rw [add_zero, mul_comm (z / 2)]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (hQ y)
  have htail : mass (tilt Q d) (E.filter fun y => z / 2 < d y) ≤
      mass (tilt Q d) (univ.filter fun y => z / 2 < d y) := by
    refine sum_le_sum_of_subset_of_nonneg
      (fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩) ?_
    exact fun y hy _ => mul_nonneg (hQ y) (half.trans (mem_filter.mp hy).2.le)
  linarith only [hw, hsplit, htail]

/-- Strict tail bound used in the text of §4. -/
theorem strict_tail (hQ : ∀ y, 0 ≤ Q y) {z : ℝ} (hz : 0 ≤ z) :
    z * mass Q (univ.filter fun y => z < peak T Q d y) ≤
      2 * mass (tilt Q d) (univ.filter fun y => z / 2 < d y) :=
  truncate Q d hQ hz _ (weak_maximal T Q d (fun a => z < a) hQ
    (fun _ _ hab ha => ha.trans_le hab) (fun _ ha => ha.le))

/-- Closed on the left, still strict on the right. This version accounts
for an entire jump in the distribution of the peak at a single level. -/
theorem closed_tail (hQ : ∀ y, 0 ≤ Q y) {z : ℝ} (hz : 0 ≤ z) :
    z * mass Q (univ.filter fun y => z ≤ peak T Q d y) ≤
      2 * mass (tilt Q d) (univ.filter fun y => z / 2 < d y) :=
  truncate Q d hQ hz _ (weak_maximal T Q d (fun a => z ≤ a) hQ
    (fun _ _ hab ha => ha.trans hab) (fun _ ha => ha))

/-!
## Finite summation of the tail bound

Move a positive cutoff b up to the next attained peak t. The excess drops
by exactly (t - b) times the mass at or above t. Compare this with the drop
in a logarithmic sum. Thus jumps and ties need no measure-theoretic limit.
-/

open Real (log)

def excess (b : ℝ) : ℝ := ∑ y, Q y * (max b (peak T Q d y) - b)

def logSum (b : ℝ) : ℝ :=
  ∑ y, tilt Q d y * (log (max b (2 * d y)) - log b)

theorem excess_step {b t : ℝ} (hbt : b ≤ t)
    (gap : ∀ y, b < peak T Q d y → t ≤ peak T Q d y) :
    excess T Q d b - excess T Q d t =
      (t - b) * mass Q (univ.filter fun y => t ≤ peak T Q d y) := by
  unfold excess mass
  rw [← sum_sub_distrib, sum_filter, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : t ≤ peak T Q d y
  · rw [if_pos hy, max_eq_right hy, max_eq_right (hbt.trans hy)]
    ring
  · have hlow := le_of_not_gt (mt (gap y) hy)
    rw [if_neg hy, max_eq_left hlow, max_eq_left (hlow.trans hbt)]
    simp

theorem logSum_step (hQ : ∀ y, 0 ≤ Q y) (hd : ∀ y, 0 ≤ d y)
    {b t : ℝ} (hb : 0 < b) (hbt : b ≤ t) :
    (log t - log b) * mass (tilt Q d) (univ.filter fun y => t / 2 < d y) ≤
      logSum Q d b - logSum Q d t := by
  unfold logSum mass
  rw [← sum_sub_distrib, sum_filter, mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : t / 2 < d y
  · have ht : t ≤ 2 * d y := by linarith only [hy]
    rw [if_pos hy, max_eq_right ht, max_eq_right (hbt.trans ht)]
    exact le_of_eq (by ring)
  · have ht : 2 * d y ≤ t := by linarith only [hy]
    rw [if_neg hy, mul_zero, max_eq_left ht, sub_self, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg (hQ y) (hd y))
      (sub_nonneg.mpr (Real.log_le_log hb (le_max_left _ _)))

theorem width_le_log {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    t - b ≤ (log t - log b) * t := by
  have h := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hb ht)) ht.le
  rw [Real.log_div hb.ne' ht.ne', sub_mul (b / t), div_mul_cancel₀ _ ht.ne'] at h
  linarith only [h]

theorem layer_step (hQ : ∀ y, 0 ≤ Q y) (hd : ∀ y, 0 ≤ d y)
    {b t : ℝ} (hb : 0 < b) (hbt : b ≤ t)
    (gap : ∀ y, b < peak T Q d y → t ≤ peak T Q d y) :
    excess T Q d b - excess T Q d t ≤ 2 * (logSum Q d b - logSum Q d t) := by
  have ht := hb.trans_le hbt
  have hn : 0 ≤ mass Q (univ.filter fun y => t ≤ peak T Q d y) :=
    sum_nonneg fun y _ => hQ y
  have htail := mul_le_mul_of_nonneg_left (closed_tail T Q d hQ ht.le)
    (sub_nonneg.mpr (Real.log_le_log hb hbt))
  rw [excess_step T Q d hbt gap]
  linarith only [mul_le_mul_of_nonneg_right (width_le_log hb ht) hn,
    htail, logSum_step Q d hQ hd hb hbt]

/-- Discrete layer bound at every positive cutoff, without normalization. -/
theorem excess_le_logSum (hQ : ∀ y, 0 ≤ Q y) (hd : ∀ y, 0 ≤ d y)
    (b : ℝ) (hb : 0 < b) : excess T Q d b ≤ 2 * logSum Q d b := by
  suffices aux : ∀ L : Finset ℝ, ∀ a : ℝ, 0 < a →
      (∀ y, a < peak T Q d y → peak T Q d y ∈ L) →
      excess T Q d a ≤ 2 * logSum Q d a by
    exact aux (univ.image (peak T Q d)) b hb (fun y _ => mem_image_of_mem _ (mem_univ y))
  intro L
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    intro a ha cover
    by_cases live : ∃ y, a < peak T Q d y
    · obtain ⟨y, hy⟩ := live
      obtain ⟨t, ht, hmin⟩ := (L.filter fun u => a < u).exists_min_image id
        ⟨peak T Q d y, mem_filter.mpr ⟨cover y hy, hy⟩⟩
      obtain ⟨htL, hat⟩ := mem_filter.mp ht
      have gap : ∀ x, a < peak T Q d x → t ≤ peak T Q d x :=
        fun x hx => hmin _ (mem_filter.mpr ⟨cover x hx, hx⟩)
      have rest := ih (L.erase t) (erase_ssubset htL) t (ha.trans hat)
        (fun x hx => mem_erase.mpr ⟨hx.ne', cover x (hat.trans hx)⟩)
      linarith only [layer_step T Q d hQ hd ha hat.le gap, rest]
    · have empty : excess T Q d a = 0 := by
        refine sum_eq_zero fun y _ => ?_
        have hy : peak T Q d y ≤ a := le_of_not_gt (fun h => live ⟨y, h⟩)
        rw [max_eq_left hy, sub_self, mul_zero]
      rw [empty]
      exact mul_nonneg zero_le_two (sum_nonneg fun x _ =>
        mul_nonneg (mul_nonneg (hQ x) (hd x))
          (sub_nonneg.mpr (Real.log_le_log ha (le_max_left _ _))))

/-- Positive part of the natural logarithm on nonnegative densities,
with value zero at zero. -/
def logPlus (x : ℝ) : ℝ := log (max 1 x)

theorem logSum_two :
    logSum Q d 2 = ∑ y, Q y * d y * logPlus (d y) := by
  refine sum_congr rfl fun y _ => ?_
  have h : 0 < max 1 (d y) := zero_lt_one.trans_le (le_max_left _ _)
  have he : max 2 (2 * d y) = 2 * max 1 (d y) := by
    rw [mul_max_of_nonneg _ _ zero_le_two, mul_one]
  rw [he, Real.log_mul two_ne_zero h.ne', add_sub_cancel_left]
  rfl

/-- First inequality of (8), for an arbitrary probability law on the leaves.
There is no upper bound required on the total tilted mass. -/
theorem maximal_LlogL (hQ : ∀ y, 0 ≤ Q y) (hd : ∀ y, 0 ≤ d y)
    (prob : mass Q univ = 1) :
    (∑ y, Q y * peak T Q d y) ≤ 2 + 2 * ∑ y, Q y * d y * logPlus (d y) := by
  have h := excess_le_logSum T Q d hQ hd 2 zero_lt_two
  rw [logSum_two] at h
  calc
    _ ≤ ∑ y, (2 * Q y + Q y * (max 2 (peak T Q d y) - 2)) := by
      refine sum_le_sum fun y _ => ?_
      have hp := mul_le_mul_of_nonneg_left (le_max_right (2 : ℝ) (peak T Q d y)) (hQ y)
      linarith only [hp]
    _ = 2 * mass Q univ + excess T Q d 2 := by
      rw [sum_add_distrib, ← mul_sum]
      rfl
    _ ≤ _ := by rw [prob, mul_one]; exact add_le_add_left h _

/-!
## Binary stopped words

Prefix freedom alone suffices for the event tree. To obtain the fair
subtree formula we also use that the dyadic leaf weights sum to one.
-/

/-- Distinct leaves cannot have equal or comparable stopped words. -/
structure Code (α : Type*) where
  word : α → List Bool
  stopped : ∀ x y, word x <+: word y → x = y

namespace Code

variable (C : Code α)

def cyl (v : List Bool) : Finset α := univ.filter fun y => v <+: C.word y

theorem mem_cyl {y : α} {v : List Bool} : y ∈ C.cyl v ↔ v <+: C.word y := by
  simp [cyl]

theorem cyl_root : C.cyl [] = univ := by
  ext y
  simp [mem_cyl, List.nil_prefix]

theorem cyl_tip (y : α) : C.cyl (C.word y) = {y} := by
  ext x
  rw [mem_cyl, mem_singleton]
  exact ⟨fun h => (C.stopped y x h).symm, fun h => h ▸ List.prefix_refl _⟩

def prefixes : Finset (List Bool) :=
  univ.biUnion fun y => (C.word y).inits.toFinset

theorem mem_prefixes {v : List Bool} : v ∈ C.prefixes ↔ ∃ y, v <+: C.word y := by
  simp [prefixes, List.mem_inits]

theorem deeper {u v : List Bool} {y : α} (hu : y ∈ C.cyl u) (hv : y ∈ C.cyl v)
    (h : u.length ≤ v.length) : C.cyl v ⊆ C.cyl u := by
  have huv : u <+: v := by
    have he := List.prefix_iff_eq_take.mp (C.mem_cyl.mp hv)
    exact he.symm ▸ (List.prefix_take_iff.mpr ⟨C.mem_cyl.mp hu, h⟩)
  exact fun x hx => C.mem_cyl.mpr (huv.trans (C.mem_cyl.mp hx))

variable [Nonempty α]

def tree : Tree α where
  nodes := C.prefixes.image C.cyl
  root := by
    obtain ⟨y⟩ := ‹Nonempty α›
    exact mem_image.mpr ⟨[], C.mem_prefixes.mpr ⟨y, List.nil_prefix _⟩, C.cyl_root⟩
  tips := fun y =>
    mem_image.mpr ⟨C.word y, C.mem_prefixes.mpr ⟨y, List.prefix_refl _⟩, C.cyl_tip y⟩
  nested := by
    intro s hs t ht y hys hyt
    obtain ⟨u, _, rfl⟩ := mem_image.mp hs
    obtain ⟨v, _, rfl⟩ := mem_image.mp ht
    rcases le_total u.length v.length with h | h
    · exact Or.inr (C.deeper hys hyt h)
    · exact Or.inl (C.deeper hyt hys h)

def fair (y : α) : ℝ := ((2 : ℝ) ^ (C.word y).length)⁻¹

theorem fair_pos (y : α) : 0 < C.fair y := inv_pos.mpr (pow_pos zero_lt_two _)

/-- A normalized subtree mass, equal to one on a complete fair subtree. -/
def scaled (v : List Bool) : ℝ := 2 ^ v.length * mass C.fair (C.cyl v)

theorem scaled_tip (y : α) : C.scaled (C.word y) = 1 := by
  rw [scaled, cyl_tip, mass, sum_singleton, fair]
  exact mul_inv_cancel (pow_ne_zero _ two_ne_zero)

/-- At a nonterminal prefix the two extensions partition its leaves. -/
theorem scaled_split (v : List Bool) (h : ∀ y, v ≠ C.word y) :
    C.scaled (v ++ [false]) + C.scaled (v ++ [true]) = 2 * C.scaled v := by
  have part : mass C.fair (C.cyl v) =
      mass C.fair (C.cyl (v ++ [false])) + mass C.fair (C.cyl (v ++ [true])) := by
    unfold mass cyl
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : v <+: C.word y
    · rw [if_pos hy]
      obtain ⟨r, hr⟩ := hy
      cases r with
      | nil => exact (h y (by simpa using hr)).elim
      | cons b r =>
        rw [← hr]
        simp only [List.prefix_append_right_inj]
        cases b <;> simp [List.prefix_iff_eq_take]
    · have hn (b : Bool) : ¬ v ++ [b] <+: C.word y :=
        fun hb => hy ((List.prefix_append v [b]).trans hb)
      simp only [if_neg hy, if_neg (hn false), if_neg (hn true), add_zero]
  simp only [scaled, List.length_append, List.length_singleton, pow_succ, part]
  ring

/-- Subtree Kraft inequality. A deepest violation cannot occur at a tip.
At a split, at least one child would still violate the inequality. -/
theorem scaled_le_one (v : List Bool) : C.scaled v ≤ 1 := by
  let bad := C.prefixes.filter fun u => 1 < C.scaled u
  have mem_bad (u : List Bool) (hu : 1 < C.scaled u) : u ∈ bad := by
    refine mem_filter.mpr ⟨C.mem_prefixes.mpr ?_, hu⟩
    by_contra h
    have he : C.cyl u = ∅ := by
      ext x
      exact iff_of_false (fun hx => h ⟨x, C.mem_cyl.mp hx⟩) (not_mem_empty _)
    rw [scaled, he, mass, sum_empty, mul_zero] at hu
    exact (not_lt_of_ge zero_le_one) hu
  by_contra! hv
  obtain ⟨u, hu, deepest⟩ := bad.exists_max_image List.length ⟨v, mem_bad v hv⟩
  have h := (mem_filter.mp hu).2
  have nonterm : ∀ y, u ≠ C.word y := by
    intro y he
    rw [he, scaled_tip] at h
    exact (lt_irrefl _ h)
  have child (b : Bool) : C.scaled (u ++ [b]) ≤ 1 := by
    by_contra! hb
    have := deepest _ (mem_bad _ hb)
    simp at this
  linarith only [h, C.scaled_split u nonterm, child false, child true]

/-- Equality at the root propagates along every realized prefix. -/
theorem scaled_eq_one (full : mass C.fair univ = 1) {y : α} {v : List Bool}
    (hv : v <+: C.word y) : C.scaled v = 1 := by
  induction v using List.reverseRecOn with
  | nil => simp [scaled, C.cyl_root, full]
  | append_singleton u b ih =>
    have hu := (List.prefix_append _ _).trans hv
    have nonterm : ∀ x, u ≠ C.word x := by
      intro x hx
      have hxy : x = y := C.stopped _ _ (hx ▸ hu)
      have hlen := hv.length_le
      rw [← hxy, ← hx] at hlen
      simp at hlen
    have hs := C.scaled_split u nonterm
    rw [ih hu] at hs
    cases b <;> linarith only [hs, C.scaled_le_one (u ++ [false]), C.scaled_le_one (u ++ [true])]

theorem fair_prefix (full : mass C.fair univ = 1) {y : α} {v : List Bool}
    (hv : v <+: C.word y) : mass C.fair (C.cyl v) = ((2 : ℝ) ^ v.length)⁻¹ :=
  eq_inv_of_mul_eq_one_right (C.scaled_eq_one full hv)

variable (q : α → ℝ)

/-- Convert raw terminal masses to the density used in the maximal theorem. -/
def density (y : α) : ℝ := q y / C.fair y

theorem tilt_density : tilt C.fair (C.density q) = q := by
  funext y
  exact mul_div_cancel₀ _ (C.fair_pos y).ne'

theorem prefix_mean (full : mass C.fair univ = 1) {y : α} {v : List Bool}
    (hv : v <+: C.word y) :
    mean C.fair (C.density q) (C.cyl v) = 2 ^ v.length * mass q (C.cyl v) := by
  rw [mean, C.tilt_density q, C.fair_prefix full hv, div_inv_eq_mul, mul_comm]

/-- The binary specialization writes the entropy term directly with q. -/
theorem binary_LlogL (full : mass C.fair univ = 1) (hq : ∀ y, 0 ≤ q y) :
    (∑ y, C.fair y * peak C.tree C.fair (C.density q) y) ≤
      2 + 2 * ∑ y, q y * logPlus (C.density q y) := by
  have h := maximal_LlogL C.tree C.fair (C.density q)
    (fun y => (C.fair_pos y).le) (fun y => div_nonneg (hq y) (C.fair_pos y).le) full
  have he (y : α) : C.fair y * C.density q y = q y := congrFun (C.tilt_density q) y
  simpa only [he] using h

/-- The flipped bit and the following j bits are outside the prefix.
The addition test cannot create a spurious empty prefix for short words. -/
def ancestors (y : α) (j : ℕ) : Finset (List Bool) :=
  (C.word y).inits.toFinset.filter fun v => v.length + (j + 1) = (C.word y).length

theorem mem_ancestors {y : α} {j : ℕ} {v : List Bool} :
    v ∈ C.ancestors y j ↔ v <+: C.word y ∧ v.length + (j + 1) = (C.word y).length := by
  simp [ancestors, List.mem_inits]

theorem one_ancestor (y : α) (j : ℕ) : (C.ancestors y j).card ≤ 1 := by
  refine card_le_one.mpr fun u hu v hv => ?_
  obtain ⟨hu', lu⟩ := C.mem_ancestors.mp hu
  obtain ⟨hv', lv⟩ := C.mem_ancestors.mp hv
  have he := Nat.add_right_cancel (lu.trans lv.symm)
  exact (List.prefix_iff_eq_take.mp hu').trans
    ((congrArg (fun n => (C.word y).take n) he).trans (List.prefix_iff_eq_take.mp hv').symm)

theorem ancestor_mass (full : mass C.fair univ = 1) {y : α} {j : ℕ} {v : List Bool}
    (hv : v ∈ C.ancestors y j) :
    mass q (C.cyl v) ≤ 2 ^ (j + 1) * (C.fair y * peak C.tree C.fair (C.density q) y) := by
  obtain ⟨hp, hl⟩ := C.mem_ancestors.mp hv
  have hn : C.cyl v ∈ C.tree.nodes := mem_image_of_mem _ (C.mem_prefixes.mpr ⟨y, hp⟩)
  have hm := mean_le_peak C.tree C.fair (C.density q) hn (C.mem_cyl.mpr hp)
  rw [C.prefix_mean q full hp] at hm
  have scale : (2 : ℝ) ^ (j + 1) * C.fair y * 2 ^ v.length = 1 := by
    rw [fair, ← hl, pow_add (2 : ℝ) v.length (j + 1), mul_right_comm, mul_comm ((2 : ℝ) ^ (j + 1))]
    exact mul_inv_cancel (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero))
  rw [← mul_assoc]
  calc
    _ = (2 ^ (j + 1) * C.fair y) * (2 ^ v.length * mass q (C.cyl v)) := by
      rw [← mul_assoc, scale, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (mul_nonneg (pow_pos zero_lt_two _).le (C.fair_pos y).le)

/-- Sum the deterministic prefix charges at a fixed delay. This does not
assert that any channel event has probability at most such a charge. -/
theorem fixed_delay (full : mass C.fair univ = 1) (hq : ∀ y, 0 ≤ q y)
    (j : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (∑ y, ∑ v ∈ C.ancestors y j, p * mass q (C.cyl v)) ≤
      p * 2 ^ (j + 1) * ∑ y, C.fair y * peak C.tree C.fair (C.density q) y := by
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_assoc p]
  by_cases h : (C.ancestors y j).Nonempty
  · obtain ⟨v, hv⟩ := h
    have he := eq_singleton_iff_unique_mem.mpr
      ⟨hv, fun x hx => card_le_one.mp (C.one_ancestor y j) x hx v hv⟩
    rw [he, sum_singleton]
    exact mul_le_mul_of_nonneg_left (C.ancestor_mass q full hv) hp
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    have ht := mean_le_peak C.tree C.fair (C.density q) (C.tree.tips y) (mem_singleton_self y)
    rw [tip_mean _ _ y (C.fair_pos y)] at ht
    have hd : 0 ≤ C.density q y := div_nonneg (hq y) (C.fair_pos y).le
    exact mul_nonneg hp (mul_nonneg (pow_pos zero_lt_two _).le
      (mul_nonneg (C.fair_pos y).le (hd.trans ht)))

end Code

/-- The coefficient 2 in the strict tail bound cannot decrease for
general reference laws, even on two leaves with subprobability tilted mass.
The law below gives unequal weights to the two one-bit words. -/
theorem strict_tail_sharp (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 2) :
    ∃ (U : Tree Bool) (w f : Bool → ℝ),
      (∀ y, 0 < w y) ∧ mass w univ = 1 ∧ (∀ y, 0 ≤ f y) ∧ mass (tilt w f) univ ≤ 1 ∧
      c * mass (tilt w f) (univ.filter fun y => (1 / 2 : ℝ) / 2 < f y) <
        (1 / 2 : ℝ) * mass w (univ.filter fun y => (1 / 2 : ℝ) < peak U w f y) := by
  let C : Code Bool := ⟨fun x => [x], fun x y h => by
    simpa using (List.eq_of_prefix_of_length_eq h rfl)⟩
  let a := (2 - c) / 8
  have ha : 0 < a := by dsimp only [a]; linarith only [hc]
  have hsmall : a ≤ 1 / 4 := by dsimp only [a]; linarith only [hc0]
  let w : Bool → ℝ := fun x => if x then a else 1 - a
  let f : Bool → ℝ := fun x => if x then (1 / 4 + a / 2) / a else 1 / 4
  have hw : ∀ y, 0 < w y := by
    intro y
    cases y <;> simp [w] <;> linarith only [ha, hsmall]
  have prob : mass w univ = 1 := by rw [mass, Fintype.sum_bool]; simp [w]
  have hi : (1 / 2 : ℝ) / 2 < f true := by
    change (1 / 2 : ℝ) / 2 < (1 / 4 + a / 2) / a
    exact (lt_div_iff ha).mpr (by linarith only [ha])
  have hf : ∀ y, 0 ≤ f y := by
    intro y
    cases y
    · change (0 : ℝ) ≤ 1 / 4
      norm_num
    · linarith only [hi]
  have spike : tilt w f true = 1 / 4 + a / 2 := mul_div_cancel₀ _ ha.ne'
  have total : mass (tilt w f) univ = 1 / 2 + a / 4 := by
    rw [mass, Fintype.sum_bool, spike]
    change 1 / 4 + a / 2 + (1 - a) * (1 / 4) = _
    ring
  have all : (univ.filter fun y => (1 / 2 : ℝ) < peak C.tree w f y) = univ := by
    refine filter_true_of_mem fun y hy => ?_
    apply lt_of_lt_of_le _ (mean_le_peak C.tree w f C.tree.root hy)
    rw [mean, prob, div_one, total]
    linarith only [ha]
  have rare : (univ.filter fun y => (1 / 2 : ℝ) / 2 < f y) = {true} := by
    ext y
    cases y
    · norm_num [f]
    · simp only [mem_filter, mem_univ, hi, mem_singleton, and_self]
  refine ⟨C.tree, w, f, hw, prob, hf, by linarith only [total, hsmall], ?_⟩
  rw [rare, all, prob, mass, sum_singleton, spike]
  have hca := mul_le_mul_of_nonneg_right hc.le ha.le
  have he : 8 * a = 2 - c := by dsimp only [a]; ring
  linarith only [hca, he, ha]

end StopMass

#print axioms StopMass.mean_mass
#print axioms StopMass.first_cover
#print axioms StopMass.first_disjoint
#print axioms StopMass.first_mass
#print axioms StopMass.weak_maximal
#print axioms StopMass.strict_tail
#print axioms StopMass.closed_tail
#print axioms StopMass.excess_le_logSum
#print axioms StopMass.maximal_LlogL
#print axioms StopMass.Code.fair_prefix
#print axioms StopMass.Code.prefix_mean
#print axioms StopMass.Code.binary_LlogL
#print axioms StopMass.Code.one_ancestor
#print axioms StopMass.Code.ancestor_mass
#print axioms StopMass.Code.fixed_delay
#print axioms StopMass.strict_tail_sharp
