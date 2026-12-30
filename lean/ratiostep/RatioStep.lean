import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum common mass under column ratio bounds

Equations (6) and (7) in `review/structure/principal/spectrum.md`.
Rows are records. Each channel is stochastic across its own alphabet.
The lower bounds quantify over arbitrary finite output types. The upper
bounds build specific alphabets and channels.

* `one_lower` and `one_attained` prove (6), with `support_iff` as a certificate.
* `fixed_minimum` gives the exact cardinality constraint for a prescribed alphabet.
* `two_lower` and `two_attained` prove (7) by a cross-subset sum and cyclic shifts.
* `three_order` characterizes strict order sensitivity for three rows.
-/

open Finset
open scoped Classical

noncomputable section

namespace RatioStep

variable {I Y : Type*} {S R : ℝ}

/-- A finite-output channel. A zero column is allowed. -/
structure Channel (I Y : Type*) [Fintype Y] (S : ℝ) where
  p : I → Y → ℝ
  nonneg : ∀ i y, 0 ≤ p i y
  row : ∀ i, ∑ y, p i y = 1
  ratio : ∀ i k y, p i y ≤ S * p k y

/-- The normalizer of a row with one low entry and `j - 1` high entries. -/
def D (S : ℝ) (j : ℕ) : ℝ := 1 + ((j : ℝ) - 1) * S

theorem D_bounds (hS : 1 < S) {j : ℕ} (hj : 0 < j) :
    (j : ℝ) ≤ D S j ∧ D S j ≤ S * j := by
  have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
  unfold D
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hS.le)]
  · linarith only [hS]

theorem D_pos (hS : 1 < S) {j : ℕ} (hj : 0 < j) : 0 < D S j :=
  lt_of_lt_of_le (Nat.cast_pos.mpr hj) (D_bounds hS hj).1

section OneStep

variable [Fintype I] [Nonempty I] [Fintype Y]

/-- The actual sum of child minima, with incoming (possibly zero) masses. -/
def mass (w : I → ℝ) (P : Channel I Y S) : ℝ :=
  ∑ y, univ.inf' univ_nonempty (fun i => w i * P.p i y)

def cuts (I : Type*) [Fintype I] : Finset (Finset I) :=
  univ.filter Finset.Nonempty

@[simp] theorem mem_cuts {t : Finset I} : t ∈ cuts I ↔ t.Nonempty := by
  simp [cuts]

theorem cuts_nonempty (I : Type*) [Fintype I] [Nonempty I] : (cuts I).Nonempty :=
  ⟨univ, mem_cuts.mpr univ_nonempty⟩

/-- Equation (6), taking every nonempty subset instead of sorting the rows. -/
def oneValue (S : ℝ) (w : I → ℝ) : ℝ :=
  (cuts I).inf' (cuts_nonempty I) (fun t => (∑ i ∈ t, w i) / D S t.card)

theorem oneValue_le (S : ℝ) (w : I → ℝ) {t : Finset I} (ht : t.Nonempty) :
    oneValue S w ≤ (∑ i ∈ t, w i) / D S t.card :=
  inf'_le (fun u : Finset I => (∑ i ∈ u, w i) / D S u.card) (mem_cuts.mpr ht)

theorem oneValue_nonneg (hS : 1 < S) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ oneValue S w := by
  apply le_inf'
  intro t ht
  exact div_nonneg (sum_nonneg fun i _ => hw i)
    (D_pos hS (card_pos.mpr (mem_cuts.mp ht))).le

/-- The positive deficits must fit in the budget. Only their own support
needs to be tested among the subset inequalities. -/
theorem deficit_budget (hS : 1 < S) {w : I → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : b ≤ oneValue S w) :
    (∑ i, max (S * b - w i) 0) ≤ (S - 1) * b := by
  let t := univ.filter (fun i => 0 < S * b - w i)
  have he : (∑ i, max (S * b - w i) 0) = ∑ i ∈ t, (S * b - w i) := by
    dsimp only [t]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · next hi => exact max_eq_left hi.le
    · next hi => exact max_eq_right (le_of_not_gt hi)
  rw [he]
  by_cases ht : t.Nonempty
  · have hk := (le_div_iff (D_pos hS (card_pos.mpr ht))).mp
      (h.trans (oneValue_le S w ht))
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold D at hk
    linarith only [hk]
  · rw [not_nonempty_iff_eq_empty.mp ht, sum_empty]
    exact mul_nonneg (sub_nonneg.mpr hS.le) hb

/-- A single allocation works for every admissible column at this node. -/
structure Supports (S : ℝ) (w : I → ℝ) (b : ℝ) (a : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  total : ∑ i, a i = b
  covers : ∀ i, max (S * b - w i) 0 ≤ (S - 1) * a i

theorem exists_support (hS : 1 < S) {w : I → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : b ≤ oneValue S w) : ∃ a, Supports S w b a := by
  have hs : 0 < S - 1 := sub_pos.mpr hS
  let d := fun i => max (S * b - w i) 0 / (S - 1)
  have hd : ∑ i, d i ≤ b := by
    dsimp only [d]
    rw [← sum_div, div_le_iff hs, mul_comm b]
    exact deficit_budget hS hb h
  -- Put the entire slack on any one row, including when all deficits vanish.
  obtain ⟨k⟩ := ‹Nonempty I›
  let a := fun i => d i + if i = k then b - ∑ l, d l else 0
  have ha (i : I) : d i ≤ a i := by
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr hd
    · exact le_rfl
  refine ⟨a, fun i => le_trans (div_nonneg (le_max_right _ _) hs.le) (ha i), ?_, ?_⟩
  · dsimp only [a]
    rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ k)]
    ring
  · intro i
    rw [mul_comm (S - 1)]
    exact (div_le_iff hs).mp (ha i)

/-- Charge a column to any designated row. The diagonal correction is
exact because the ratio bound is only needed off the diagonal. -/
theorem Supports.column {w a z : I → ℝ} {b : ℝ} (ha : Supports S w b a)
    (hz : ∀ i, 0 ≤ z i) (hr : ∀ i k, z i ≤ S * z k) (i : I) :
    (∑ l, a l * z l) ≤ w i * z i := by
  have h : (∑ l, (a l * z l + if l = i then (S - 1) * a i * z i else 0))
      ≤ ∑ l, a l * (S * z i) := by
    apply sum_le_sum
    intro l _
    by_cases hl : l = i
    · subst l
      rw [if_pos rfl]
      exact le_of_eq (by ring)
    · rw [if_neg hl, add_zero]
      exact mul_le_mul_of_nonneg_left (hr l i) (ha.nonneg l)
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ i), ← sum_mul, ha.total] at h
  have hi := (le_max_left _ _).trans (ha.covers i)
  linarith only [h, mul_le_mul_of_nonneg_right hi (hz i)]

theorem Supports.lower {w a : I → ℝ} {b : ℝ} (ha : Supports S w b a)
    (P : Channel I Y S) : b ≤ mass w P := by
  calc
    b = ∑ i, a i := ha.total.symm
    _ = ∑ i, ∑ y, a i * P.p i y := by simp_rw [← mul_sum, P.row, mul_one]
    _ = ∑ y, ∑ i, a i * P.p i y := sum_comm
    _ ≤ mass w P := by
      apply sum_le_sum
      intro y _
      apply le_inf'
      intro i _
      exact ha.column (z := fun l => P.p l y) (fun l => P.nonneg l y)
        (fun l k => P.ratio l k y) i

theorem one_lower (hS : 1 < S) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P : Channel I Y S) : oneValue S w ≤ mass w P := by
  obtain ⟨a, ha⟩ := exists_support hS (oneValue_nonneg hS hw) le_rfl
  exact ha.lower P

/-- Use one letter for each row in `t`. Other rows are uniform. The
subtraction form makes the single low entry easy to sum. -/
def lowEntry (S : ℝ) (t : Finset I) (i : I) (y : ↥t) : ℝ :=
  if hi : i ∈ t then
    (S - if (⟨i, hi⟩ : ↥t) = y then S - 1 else 0) / D S t.card
  else 1 / t.card

theorem lowEntry_row (hS : 1 < S) {t : Finset I} (ht : t.Nonempty) (i : I) :
    ∑ y : ↥t, lowEntry S t i y = 1 := by
  have hj := card_pos.mpr ht
  by_cases hi : i ∈ t
  · simp only [lowEntry, dif_pos hi]
    rw [← sum_div, sum_sub_distrib, Fintype.sum_ite_eq, sum_const, card_univ,
      Fintype.card_coe, nsmul_eq_mul, div_eq_iff (D_pos hS hj).ne']
    unfold D
    ring
  · simp only [lowEntry, dif_neg hi]
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div,
      div_self (Nat.cast_pos.mpr hj : (0 : ℝ) < t.card).ne']

theorem lowEntry_bounds (hS : 1 < S) {t : Finset I} (ht : t.Nonempty)
    (i : I) (y : ↥t) :
    1 / D S t.card ≤ lowEntry S t i y ∧ lowEntry S t i y ≤ S / D S t.card := by
  have hj := card_pos.mpr ht
  have hd := D_pos hS hj
  have hn : (0 : ℝ) < t.card := Nat.cast_pos.mpr hj
  unfold lowEntry
  split
  · split <;> constructor <;> apply div_le_div_of_nonneg_right _ hd.le <;> linarith only [hS]
  · obtain ⟨h₁, h₂⟩ := D_bounds hS hj
    rw [div_le_div_iff hd hn, div_le_div_iff hn hd, one_mul, one_mul]
    exact ⟨h₁, h₂⟩

def lowChannel (hS : 1 < S) (t : Finset I) (ht : t.Nonempty) : Channel I (↥t) S where
  p := lowEntry S t
  nonneg i y := le_trans (div_nonneg zero_le_one (D_pos hS (card_pos.mpr ht)).le)
    (lowEntry_bounds hS ht i y).1
  row := lowEntry_row hS ht
  ratio i k y := by
    apply (lowEntry_bounds hS ht i y).2.trans
    rw [← mul_one_div S]
    exact mul_le_mul_of_nonneg_left (lowEntry_bounds hS ht k y).1 (zero_lt_one.trans hS).le

/-- Each letter has a designated row, which need not be a minimizer for
an arbitrary subset. This is why the intermediate result is an inequality. -/
theorem lowChannel_upper (hS : 1 < S) (w : I → ℝ) {t : Finset I} (ht : t.Nonempty) :
    mass w (lowChannel hS t ht) ≤ (∑ i ∈ t, w i) / D S t.card := by
  rw [sum_subtype t (p := fun i => i ∈ t) (fun _ => Iff.rfl) w, sum_div]
  apply sum_le_sum
  intro y _
  apply (inf'_le (fun i => w i * (lowChannel hS t ht).p i y) (mem_univ y.val)).trans
  simp only [lowChannel, lowEntry, dif_pos y.property, Subtype.coe_eta, if_true,
    sub_sub_cancel, mul_one_div, le_refl]

/-- A minimizing subset gives an actual optimal channel. -/
theorem one_attained (hS : 1 < S) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ (t : Finset I) (ht : t.Nonempty), mass w (lowChannel hS t ht) = oneValue S w := by
  obtain ⟨t, ht, he⟩ := exists_mem_eq_inf' (cuts_nonempty I)
    (fun u => (∑ i ∈ u, w i) / D S u.card)
  have h := mem_cuts.mp ht
  exact ⟨t, h, le_antisymm ((lowChannel_upper hS w h).trans_eq he.symm)
    (one_lower hS hw _)⟩

/-- The support allocation is an exact certificate for any nonnegative
lower bound, with no linear programming theorem needed. -/
theorem support_iff (hS : 1 < S) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {b : ℝ} :
    (∃ a, Supports S w b a) ↔ 0 ≤ b ∧ b ≤ oneValue S w := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨t, ht, he⟩ := one_attained hS hw
    exact ⟨(sum_nonneg fun i _ => ha.nonneg i).trans_eq ha.total,
      (ha.lower (lowChannel hS t ht)).trans_eq he⟩
  · exact fun h => exists_support hS h.1 h.2

end OneStep

section FixedAlphabet

variable {A : Type*} [Fintype A] [Fintype Y]

/-- Inject the old alphabet into a larger one and give unused letters
probability zero. -/
def Channel.pad (P : Channel I A S) (e : A ↪ Y) : Channel I Y S where
  p i := Function.extend e (P.p i) (fun _ => 0)
  nonneg i y := by
    dsimp only
    by_cases h : y ∈ Set.range e
    · obtain ⟨a, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact P.nonneg i a
    · rw [Function.extend_apply' _ _ _ h]
  row i := by
    rw [← P.row i]
    exact (Fintype.sum_of_injective e e.injective _ _
      (fun y hy => Function.extend_apply' _ _ y hy)
      (fun a => (e.injective.extend_apply _ _ a).symm)).symm
  ratio i k y := by
    dsimp only
    by_cases h : y ∈ Set.range e
    · obtain ⟨a, rfl⟩ := h
      rw [e.injective.extend_apply, e.injective.extend_apply]
      exact P.ratio i k a
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, mul_zero]

variable [Fintype I] [Nonempty I]

theorem mass_pad (w : I → ℝ) (P : Channel I A S) (e : A ↪ Y) :
    mass w (P.pad e) = mass w P := by
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro y hy
    simp only [Channel.pad, Function.extend_apply' _ _ y hy, mul_zero, inf'_const]
  · intro a
    simp only [Channel.pad, e.injective.extend_apply]

/-- A fixed alphabet can witness only as many distinct minimizing rows
as it has letters. Restrict to these rows before applying (6). -/
theorem fixed_lower [Nonempty Y] (hS : 1 < S) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P : Channel I Y S) :
    ∃ t : Finset I, t.Nonempty ∧ t.card ≤ Fintype.card Y ∧
      (∑ i ∈ t, w i) / D S t.card ≤ mass w P := by
  have hmin (y : Y) := exists_mem_eq_inf' univ_nonempty (fun i => w i * P.p i y)
  choose f _ hf using hmin
  let u := univ.image f
  letI : Nonempty (↥u) := (image_nonempty.mpr univ_nonempty).to_subtype
  let e : (↥u) ↪ I := Function.Embedding.subtype (fun i => i ∈ u)
  let Q : Channel (↥u) Y S :=
    ⟨fun i => P.p (e i), fun i => P.nonneg (e i), fun i => P.row (e i),
      fun i k => P.ratio (e i) (e k)⟩
  have hle : mass (w ∘ e) Q ≤ mass w P := by
    apply sum_le_sum
    intro y _
    rw [hf y]
    let i : ↥u := ⟨f y, mem_image_of_mem f (mem_univ y)⟩
    exact inf'_le (fun l => (w ∘ e) l * Q.p l y) (mem_univ i)
  obtain ⟨r, hr, he⟩ := exists_mem_eq_inf' (cuts_nonempty (↥u))
    (fun v => (∑ i ∈ v, (w ∘ e) i) / D S v.card)
  refine ⟨r.map e, (mem_cuts.mp hr).map, ?_, ?_⟩
  · rw [card_map]
    have hc := card_le_univ r
    rw [Fintype.card_coe] at hc
    exact hc.trans (card_image_le.trans_eq card_univ)
  · rw [sum_map, card_map]
    exact he.ge.trans ((one_lower hS (fun i => hw (e i)) Q).trans hle)

/-- With a prescribed nonempty alphabet, the exact optimum is (6)
restricted to subsets of cardinality at most the number of letters. -/
theorem fixed_minimum (Y : Type*) [Fintype Y] [Nonempty Y]
    (hS : 1 < S) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ P : Channel I Y S, (∀ Q : Channel I Y S, mass w P ≤ mass w Q) ∧
      IsLeast {v : ℝ | ∃ t : Finset I, t.Nonempty ∧ t.card ≤ Fintype.card Y ∧
        v = (∑ i ∈ t, w i) / D S t.card} (mass w P) := by
  let c := (cuts I).filter (fun t => t.card ≤ Fintype.card Y)
  have hc : c.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨{i}, mem_filter.mpr ⟨mem_cuts.mpr (singleton_nonempty i),
      by rw [card_singleton]; exact Fintype.card_pos⟩⟩
  obtain ⟨t, ht, he⟩ := exists_mem_eq_inf' hc
    (fun u => (∑ i ∈ u, w i) / D S u.card)
  obtain ⟨hn, hk⟩ := mem_filter.mp ht
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥t) ≤ Fintype.card Y by rw [Fintype.card_coe]; exact hk)
  let P := (lowChannel hS t (mem_cuts.mp hn)).pad e
  have hl (Q : Channel I Y S) :
      c.inf' hc (fun u => (∑ i ∈ u, w i) / D S u.card) ≤ mass w Q := by
    obtain ⟨u, hu, hcard, hle⟩ := fixed_lower hS hw Q
    exact le_trans (inf'_le _ (mem_filter.mpr ⟨mem_cuts.mpr hu, hcard⟩)) hle
  have hp : mass w P = c.inf' hc (fun u => (∑ i ∈ u, w i) / D S u.card) := by
    refine le_antisymm ?_ (hl P)
    dsimp only [P]
    rw [he, mass_pad]
    exact lowChannel_upper hS w _
  refine ⟨P, fun Q => hp.le.trans (hl Q), ⟨t, mem_cuts.mp hn, hk, hp.trans he⟩, ?_⟩
  rintro _ ⟨u, hu, hcard, rfl⟩
  exact hp.le.trans (inf'_le _ (mem_filter.mpr ⟨mem_cuts.mpr hu, hcard⟩))

/-- Sharp warning about the quantifiers in (6). With at least two rows
and unit weights, one answer is strictly insufficient. -/
theorem singleton_gap [Unique Y] (hS : 1 < S) (hm : 1 < Fintype.card I)
    (P : Channel I Y S) :
    oneValue S (fun _ : I => 1) < mass (fun _ => 1) P := by
  have hr (i : I) : P.p i default = 1 := by
    simpa only [Fintype.sum_unique] using P.row i
  refine lt_of_le_of_lt (oneValue_le S _ univ_nonempty) ?_
  simp only [mass, Fintype.sum_unique, hr, one_mul, inf'_const,
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [div_lt_iff (D_pos hS Fintype.card_pos)]
  have hc : (1 : ℝ) < Fintype.card I := by exact_mod_cast hm
  unfold D
  linarith only [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hS)]

end FixedAlphabet

section TwoSteps

/-- Total weight of a column with `j` ones and `m - j` copies of `R`. -/
def Z (R : ℝ) (m j : ℕ) : ℝ := j + ((m : ℝ) - j) * R

theorem Z_pos (hR : 1 < R) {j m : ℕ} (hj : 0 < j) (hjm : j ≤ m) :
    0 < Z R m j :=
  add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hj)
    (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjm)) (zero_lt_one.trans hR).le)

def sizes (m : ℕ) : Finset ℕ := (range (m + 1)).filter (fun j => 0 < j)

theorem mem_sizes {j m : ℕ} : j ∈ sizes m ↔ 0 < j ∧ j ≤ m := by
  simp [sizes, Nat.lt_succ_iff, and_comm]

theorem sizes_nonempty {m : ℕ} (hm : 0 < m) : (sizes m).Nonempty :=
  ⟨m, mem_sizes.mpr ⟨hm, le_rfl⟩⟩

def term (R S : ℝ) (m j : ℕ) : ℝ :=
  ((m : ℝ) * j) / (Z R m j * D S j)

/-- Equation (7), including both endpoints. -/
def twoValue (R S : ℝ) (m : ℕ) (hm : 0 < m) : ℝ :=
  (sizes m).inf' (sizes_nonempty hm) (term R S m)

theorem twoValue_le (R S : ℝ) {m j : ℕ} (hm : 0 < m) (hj : 0 < j) (hjm : j ≤ m) :
    twoValue R S m hm ≤ term R S m j :=
  inf'_le _ (mem_sizes.mpr ⟨hj, hjm⟩)

variable [Fintype I]

/-- Sum the ratio constraints between the complement and the subset.
This works on the original column, without any staircase reduction. -/
theorem subset_column {x : I → ℝ} (hr : ∀ i k, x i ≤ R * x k) (t : Finset I) :
    (t.card : ℝ) * (∑ i, x i) ≤ Z R (Fintype.card I) t.card * ∑ i ∈ t, x i := by
  have h : (∑ i ∈ tᶜ, ∑ _k ∈ t, x i) ≤ ∑ _i ∈ tᶜ, ∑ k ∈ t, R * x k :=
    sum_le_sum fun i _ => sum_le_sum fun k _ => hr i k
  simp only [sum_const, nsmul_eq_mul, ← mul_sum, card_compl,
    Nat.cast_sub (card_le_univ t)] at h
  rw [← sum_add_sum_compl t x]
  unfold Z
  linarith only [h]

variable [Nonempty I]

/-- Cost on one first-stage column. Scaling by the number of rows
avoids dividing by the column sum, which can be zero. -/
theorem branch_lower (hR : 1 < R) (hS : 1 < S) {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i k, x i ≤ R * x k) :
    twoValue R S (Fintype.card I) Fintype.card_pos * (∑ i, x i) ≤
      (Fintype.card I : ℝ) * oneValue S x := by
  obtain ⟨t, ht, he⟩ := exists_mem_eq_inf' (cuts_nonempty I)
    (fun u => (∑ i ∈ u, x i) / D S u.card)
  have hj := card_pos.mpr (mem_cuts.mp ht)
  have hz := Z_pos hR hj (card_le_univ t)
  have hd := D_pos hS hj
  apply (mul_le_mul_of_nonneg_right
    (twoValue_le R S Fintype.card_pos hj (card_le_univ t))
    (sum_nonneg fun i _ => hx i)).trans
  unfold term oneValue
  rw [he, div_mul_eq_mul_div, div_le_iff (mul_pos hz hd), ← mul_div_assoc,
    mul_comm (Z R _ _), ← mul_assoc (_ / _), div_mul_cancel₀ _ hd.ne']
  have hk := mul_le_mul_of_nonneg_left (subset_column hr t)
    (Nat.cast_nonneg (Fintype.card I) : (0 : ℝ) ≤ Fintype.card I)
  linarith only [hk]

variable [Fintype Y]

/-- With initial masses all one, the incoming mass vector after `y` is
the column `P.p · y`. The type and law of the next letter can depend on `y`. -/
def twoMass {B : Y → Type*} [∀ y, Fintype (B y)]
    (P : Channel I Y R) (Q : ∀ y, Channel I (B y) S) : ℝ :=
  ∑ y, mass (fun i => P.p i y) (Q y)

theorem two_lower (hR : 1 < R) (hS : 1 < S) {B : Y → Type*} [∀ y, Fintype (B y)]
    (P : Channel I Y R) (Q : ∀ y, Channel I (B y) S) :
    twoValue R S (Fintype.card I) Fintype.card_pos ≤ twoMass P Q := by
  have hm : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have ht : (∑ y, ∑ i, P.p i y) = (Fintype.card I : ℝ) := by
    rw [sum_comm]
    simp [P.row]
  let c := twoValue R S (Fintype.card I) Fintype.card_pos
  have h : c * (∑ y, ∑ i, P.p i y) ≤ (Fintype.card I : ℝ) * twoMass P Q := by
    unfold twoMass
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro y _
    exact (branch_lower hR hS (x := fun i => P.p i y)
      (fun i => P.nonneg i y) (fun i k => P.ratio i k y)).trans
        (mul_le_mul_of_nonneg_left (one_lower hS (fun i => P.nonneg i y) (Q y)) hm.le)
  rw [ht, mul_comm c] at h
  exact le_of_mul_le_mul_left h hm

/-- Cyclic translations transported to the record type. Each argument
permutes all rows when the other is fixed. -/
def shift (y : I) : Equiv.Perm I :=
  let e := Fintype.equivFin I
  (e.trans (Equiv.addRight (e y))).trans e.symm

theorem shift_comm (i y : I) : shift y i = shift i y := by
  let e := Fintype.equivFin I
  change e.symm (e i + e y) = e.symm (e y + e i)
  rw [add_comm]

def level (R : ℝ) (t : Finset I) (i : I) : ℝ := if i ∈ t then 1 else R

theorem level_sum (R : ℝ) (t : Finset I) :
    (∑ i, level R t i) = Z R (Fintype.card I) t.card := by
  rw [← sum_add_sum_compl t]
  have hl : ∑ i ∈ t, level R t i = ∑ _i ∈ t, (1 : ℝ) :=
    sum_congr rfl fun i hi => if_pos hi
  have hh : ∑ i ∈ tᶜ, level R t i = ∑ _i ∈ tᶜ, R :=
    sum_congr rfl fun i hi => if_neg (mem_compl.mp hi)
  rw [hl, hh, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    card_compl, Nat.cast_sub (card_le_univ t)]
  rfl

theorem level_bounds (hR : 1 < R) (t : Finset I) (i : I) :
    1 ≤ level R t i ∧ level R t i ≤ R := by
  unfold level
  split
  · exact ⟨le_rfl, hR.le⟩
  · exact ⟨hR.le, le_rfl⟩

/-- Symmetrize over only `m` translations. Each column uses the same
normalizer and each row visits every level exactly once by position. -/
def firstChannel (hR : 1 < R) (t : Finset I) (ht : t.Nonempty) : Channel I I R where
  p i y := level R t (shift y i) / Z R (Fintype.card I) t.card
  nonneg i y := div_nonneg (zero_le_one.trans (level_bounds hR t _).1)
    (Z_pos hR (card_pos.mpr ht) (card_le_univ t)).le
  row i := by
    rw [← sum_div]
    have he : (∑ y, level R t (shift y i)) = ∑ k, level R t k :=
      Fintype.sum_equiv (shift i) _ _ (fun y => congrArg (level R t) (shift_comm i y))
    rw [he, level_sum, div_self (Z_pos hR (card_pos.mpr ht) (card_le_univ t)).ne']
  ratio i k y := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Z_pos hR (card_pos.mpr ht) (card_le_univ t)).le
    apply (level_bounds hR t _).2.trans
    exact le_mul_of_one_le_right (zero_lt_one.trans hR).le (level_bounds hR t _).1

/-- Low rows in the column indexed by the first answer `y`. -/
def selected (t : Finset I) (y : I) : Finset I := t.map (shift y).symm.toEmbedding

theorem selected_nonempty {t : Finset I} (ht : t.Nonempty) (y : I) :
    (selected t y).Nonempty := ht.map

theorem selected_sum (hR : 1 < R) {t : Finset I} (ht : t.Nonempty) (y : I) :
    (∑ i ∈ selected t y, (firstChannel hR t ht).p i y) =
      t.card / Z R (Fintype.card I) t.card := by
  unfold selected
  rw [sum_map]
  have he : (∑ i ∈ t, (firstChannel hR t ht).p ((shift y).symm i) y) =
      ∑ _i ∈ t, (1 : ℝ) / Z R (Fintype.card I) t.card := by
    apply sum_congr rfl
    intro i hi
    simp only [firstChannel, Equiv.apply_symm_apply, level, if_pos hi]
  rw [← mul_one_div (t.card : ℝ), ← nsmul_eq_mul, ← sum_const]
  exact he

def secondChannel (hS : 1 < S) (t : Finset I) (ht : t.Nonempty) (y : I) :
    Channel I (↥(selected t y)) S :=
  lowChannel hS _ (selected_nonempty ht y)

theorem two_upper (hR : 1 < R) (hS : 1 < S) {t : Finset I} (ht : t.Nonempty) :
    twoMass (B := fun y => ↥(selected t y))
      (firstChannel hR t ht) (secondChannel hS t ht) ≤ term R S (Fintype.card I) t.card := by
  calc
    _ ≤ ∑ _y : I, ((t.card : ℝ) / Z R (Fintype.card I) t.card) / D S t.card := by
      apply sum_le_sum
      intro y _
      apply (lowChannel_upper hS (fun i => (firstChannel hR t ht).p i y)
        (selected_nonempty ht y)).trans
      rw [selected_sum, selected, card_map]
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, div_div, ← mul_div_assoc]
      rfl

/-- At a minimizing size, take any subset of that size. Both channels
and their finite alphabets are specified by this witness. -/
theorem two_attained (I : Type*) [Fintype I] [Nonempty I] (hR : 1 < R) (hS : 1 < S) :
    ∃ (t : Finset I) (ht : t.Nonempty),
      twoMass (B := fun y => ↥(selected t y))
        (firstChannel hR t ht) (secondChannel hS t ht) =
          twoValue R S (Fintype.card I) Fintype.card_pos := by
  obtain ⟨j, hj, he⟩ := exists_mem_eq_inf' (sizes_nonempty (Fintype.card_pos (α := I)))
    (term R S (Fintype.card I))
  obtain ⟨hj₁, hj₂⟩ := mem_sizes.mp hj
  obtain ⟨t, _, ht⟩ := exists_subset_card_eq (s := (univ : Finset I))
    (by rw [card_univ]; exact hj₂ : j ≤ (univ : Finset I).card)
  subst j
  have hn := card_pos.mp hj₁
  exact ⟨t, hn, le_antisymm ((two_upper hR hS hn).trans_eq he.symm)
    (two_lower hR hS (B := fun y => ↥(selected t y)) _ _)⟩

end TwoSteps

section ThreeRows

/-- Only the middle candidate can distinguish the two orders. -/
theorem three_formula (R S : ℝ) :
    twoValue R S 3 (by decide) =
      min (6 / ((2 + R) * (1 + S))) (min (3 / (1 + 2 * R)) (3 / (1 + 2 * S))) := by
  have ht : twoValue R S 3 (by decide) =
      min (term R S 3 2) (min (term R S 3 1) (term R S 3 3)) := by
    apply le_antisymm
    · exact le_min (twoValue_le _ _ _ (by decide) (by decide))
        (le_min (twoValue_le _ _ _ (by decide) (by decide))
          (twoValue_le _ _ _ (by decide) (by decide)))
    · apply le_inf'
      intro j hj
      have h := mem_sizes.mp hj
      have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_right _ _)
  have h₃ : term R S 3 3 = 3 / (1 + 2 * S) := by
    unfold term
    rw [show Z R 3 3 = ((3 : ℕ) : ℝ) by norm_num [Z],
      mul_div_mul_left _ _ (by norm_num : ((3 : ℕ) : ℝ) ≠ 0)]
    norm_num [D]
  rw [ht, h₃]
  norm_num [term, Z, D]

/-- For three rows the smaller ratio first weakly minimizes common
mass. The inequality can be strict or a tie even for distinct ratios. -/
theorem three_order (hR : 1 < R) (h : R < S) :
    twoValue R S 3 (by decide) ≤ twoValue S R 3 (by decide) ∧
      (twoValue R S 3 (by decide) < twoValue S R 3 (by decide) ↔
        2 * S < R * (1 + S)) := by
  have h₁ : 0 < 1 + 2 * S := by linarith
  have h₂ : 0 < (2 + R) * (1 + S) := mul_pos (by linarith) (by linarith)
  have h₃ : 0 < (2 + S) * (1 + R) := mul_pos (by linarith) (by linarith)
  have hi : 6 / ((2 + R) * (1 + S)) < 6 / ((2 + S) * (1 + R)) :=
    div_lt_div_of_pos_left (by norm_num) h₃ (by linarith only [h])
  have he : 3 / (1 + 2 * S) ≤ 3 / (1 + 2 * R) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  rw [three_formula, three_formula, min_eq_right he, min_eq_left he]
  refine ⟨min_le_min hi.le le_rfl, ?_⟩
  rw [lt_min_iff, and_iff_right ((min_le_left _ _).trans_lt hi), min_lt_iff,
    lt_self_iff_false, or_false, div_lt_div_iff h₂ h₁]
  constructor <;> intro hk <;> linarith only [hk]

theorem three_examples :
    twoValue 2 3 3 (by decide) = 3 / 8 ∧
    twoValue 3 2 3 (by decide) = 2 / 5 ∧
    twoValue (3/2) 3 3 (by decide) = twoValue 3 (3/2) 3 (by decide) := by
  norm_num [three_formula, min_def]

end ThreeRows

end RatioStep

end

#print axioms RatioStep.deficit_budget
#print axioms RatioStep.exists_support
#print axioms RatioStep.Supports.column
#print axioms RatioStep.Supports.lower
#print axioms RatioStep.one_lower
#print axioms RatioStep.lowChannel_upper
#print axioms RatioStep.one_attained
#print axioms RatioStep.support_iff
#print axioms RatioStep.mass_pad
#print axioms RatioStep.fixed_lower
#print axioms RatioStep.fixed_minimum
#print axioms RatioStep.singleton_gap
#print axioms RatioStep.subset_column
#print axioms RatioStep.branch_lower
#print axioms RatioStep.two_lower
#print axioms RatioStep.two_upper
#print axioms RatioStep.two_attained
#print axioms RatioStep.three_formula
#print axioms RatioStep.three_order
#print axioms RatioStep.three_examples
