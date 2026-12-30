import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous prefix dominance for a marked list

The algebra uses a single interpolation between the input charges and a point mass.
Index zero is the first position. All sums and ratios are over the reals.
-/

open Finset

noncomputable section
namespace PriorLists

/-- Fraction of each original charge to keep. Avoid division if no change is needed. -/
def retain (s b a : ℝ) : ℝ := if s = b then 1 else (a - b) / (a - s)

theorem retain_spec {s b a : ℝ} (hs : s ≤ b) (hb : b ≤ a) :
    0 ≤ retain s b a ∧ retain s b a ≤ 1 ∧
    retain s b a * s + (1 - retain s b a) * a = b := by
  unfold retain
  split
  · next h => simp [h]
  · next h =>
      have hp : 0 < a - s := sub_pos.mpr ((lt_of_le_of_ne hs h).trans_le hb)
      refine ⟨div_nonneg (sub_nonneg.mpr hb) hp.le, (div_le_one hp).mpr ?_, ?_⟩
      · exact sub_le_sub_left hs a
      · linarith only [div_mul_cancel₀ (a - b) hp.ne']

section Finite
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Move the discarded fraction to the distinguished position `o` of weight one. -/
def charges (o : ι) (x A B : ι → ℝ) (i : ι) : ℝ :=
  let a := ∑ k, A k
  let r := retain (∑ k, x k * A k) (∑ k, B k) a
  r * A i + if i = o then (1 - r) * a else 0

/-- With equal totals, a pointwise bound off `o` reverses on every set containing `o`. -/
theorem reverse_on_sets {o : ι} {f g : ι → ℝ}
    (ht : ∑ i, f i = ∑ i, g i) (hoff : ∀ i, i ≠ o → f i ≤ g i)
    (S : Finset ι) (ho : o ∈ S) : ∑ i ∈ S, g i ≤ ∑ i ∈ S, f i := by
  have hc : ∑ i ∈ Sᶜ, f i ≤ ∑ i ∈ Sᶜ, g i :=
    sum_le_sum fun i hi => hoff i (fun e => mem_compl.mp hi (e.symm ▸ ho))
  linarith only [hc, ht, sum_add_sum_compl S f, sum_add_sum_compl S g]

/-- The same explicit vector works for every set containing `o`. No order on ι is used. -/
theorem charges_dominate (o : ι) (x A B : ι → ℝ)
    (ho : x o = 1) (hx : ∀ i, 0 ≤ x i) (hA : ∀ i, 0 ≤ A i)
    (hAB : ∀ i, x i * A i ≤ B i) (hba : ∑ i, B i ≤ ∑ i, A i) :
    let d := charges o x A B
    (∀ i, 0 ≤ d i) ∧ (∑ i, d i) = ∑ i, A i ∧ (∑ i, x i * d i) = ∑ i, B i ∧
    ∀ S : Finset ι, o ∈ S →
      (∑ i ∈ S, A i) ≤ ∑ i ∈ S, d i ∧
      (∑ i ∈ S, B i) ≤ ∑ i ∈ S, x i * d i := by
  let a := ∑ i, A i
  let s := ∑ i, x i * A i
  let b := ∑ i, B i
  let r := retain s b a
  let c := (1 - r) * a
  let d := charges o x A B
  have hs : s ≤ b := sum_le_sum fun i _ => hAB i
  obtain ⟨hr, hr', hm⟩ := retain_spec hs hba
  have hc : 0 ≤ c :=
    mul_nonneg (sub_nonneg.mpr hr') (sum_nonneg fun i _ => hA i)
  have hd (i : ι) : d i = r * A i + if i = o then c else 0 := rfl
  have hn (i : ι) : 0 ≤ d i := by
    rw [hd]
    exact add_nonneg (mul_nonneg hr (hA i)) (by split <;> first | exact hc | exact le_rfl)
  have hoff (i : ι) (hi : i ≠ o) : d i ≤ A i := by
    rw [hd, if_neg hi, add_zero]
    exact mul_le_of_le_one_left (hA i) hr'
  have ha : ∑ i, d i = ∑ i, A i := by
    simp only [hd, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true]
    change r * a + (1 - r) * a = a
    ring
  have hb : ∑ i, x i * d i = ∑ i, B i := by
    have hw (i : ι) : x i * d i = r * (x i * A i) + if i = o then x i * c else 0 := by
      rw [hd, mul_add, mul_left_comm (x i) r, mul_ite, mul_zero]
    simp only [hw, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true, ho, one_mul]
    exact hm
  exact ⟨hn, ha, hb, fun S hS =>
    ⟨reverse_on_sets ha hoff S hS, reverse_on_sets hb
      (fun i hi => (mul_le_mul_of_nonneg_left (hoff i hi) (hx i)).trans (hAB i)) S hS⟩⟩

end Finite

/-- Equation (2), with a single witness outside the quantifier over all nonempty prefixes. -/
theorem prefix_dominance {n : ℕ} (x A B : Fin (n + 1) → ℝ)
    (h0 : x 0 = 1) (hx : ∀ i, 0 ≤ x i) (hA : ∀ i, 0 ≤ A i)
    (hAB : ∀ i, x i * A i ≤ B i) (hba : ∑ i, B i ≤ ∑ i, A i) :
    ∃ d : Fin (n + 1) → ℝ,
      (∀ i, 0 ≤ d i) ∧ (∑ i, d i) = ∑ i, A i ∧ (∑ i, x i * d i) = ∑ i, B i ∧
      ∀ j, (∑ i ∈ Iic j, A i) ≤ ∑ i ∈ Iic j, d i ∧
           (∑ i ∈ Iic j, B i) ≤ ∑ i ∈ Iic j, x i * d i := by
  obtain ⟨hn, ha, hb, hS⟩ := charges_dominate 0 x A B h0 hx hA hAB hba
  exact ⟨charges 0 x A B, hn, ha, hb, fun j => hS (Iic j) (mem_Iic.mpr (Fin.zero_le j))⟩

/-- There are n+1 actual positions and one extra level, the sentinel zero. -/
structure Levels (n : ℕ) where
  level : Fin (n + 2) → ℝ
  first : level 0 = 1
  last : level (Fin.last (n + 1)) = 0
  decreasing : StrictAnti level

variable {n : ℕ}

theorem through_last : Iic (Fin.last n) = univ :=
  eq_univ_of_forall fun i => mem_Iic.mpr (Fin.le_last i)

/-- The side-zero charge b and side-one charge a at prior q on side one. -/
def line (b a q : ℝ) : ℝ := (1 - q) * b + q * a

/-- Total variation of two mass functions on the same finite outcome space. -/
def tv {α : Type*} [Fintype α] (μ ν : α → ℝ) : ℝ := (∑ t, |μ t - ν t|) / 2

namespace Levels
variable (L : Levels n)

/-- Probability of reaching position i when the cutoff permits it. -/
def x (i : Fin (n + 1)) : ℝ := L.level i.castSucc

/-- Probability that the unique mark occurs at i. -/
def mark (i : Fin (n + 1)) : ℝ := L.x i - L.level i.succ

theorem x_first : L.x 0 = 1 := L.first

theorem x_pos (i : Fin (n + 1)) : 0 < L.x i := by
  rw [← L.last]
  exact L.decreasing ((Fin.castSucc_lt_succ i).trans_le (Fin.le_last _))

theorem mark_pos (i : Fin (n + 1)) : 0 < L.mark i :=
  sub_pos.mpr (L.decreasing (Fin.castSucc_lt_succ i))

theorem mark_prefix (j : Fin (n + 1)) :
    ∑ i ∈ Iic j, L.mark i = 1 - L.level j.succ := by
  induction j using Fin.induction with
  | zero =>
    have h : Iic (0 : Fin (n + 1)) = {0} := by
      ext i
      simp only [mem_Iic, mem_singleton]
      exact ⟨fun hi => le_antisymm hi (Fin.zero_le _), fun hi => hi.le⟩
    rw [h, sum_singleton, mark, x_first]
  | succ j ih =>
    have h : Iic j.succ = insert j.succ (Iic j.castSucc) := by
      ext i
      simp only [mem_Iic, mem_insert, Fin.le_castSucc_iff]
      exact le_iff_eq_or_lt
    rw [h, sum_insert (by simp [Fin.le_castSucc_iff]), ih, mark]
    change L.level j.castSucc.succ - _ + _ = _
    ring

theorem mark_total : ∑ i, L.mark i = 1 := by
  have h := L.mark_prefix (Fin.last n)
  rwa [through_last, Fin.succ_last, L.last, sub_zero] at h

theorem reach (i : Fin (n + 1)) :
    (∑ k, if i ≤ k then L.mark k else 0) = L.x i := by
  induction i using Fin.induction with
  | zero => simp [Fin.zero_le, L.mark_total, L.x_first]
  | succ j _ =>
    have h : univ.filter (fun k => j.succ ≤ k) = (Iic j.castSucc)ᶜ := by
      ext k
      simp [Fin.le_castSucc_iff]
    rw [← sum_filter, h]
    have ht := sum_add_sum_compl (Iic j.castSucc) L.mark
    rw [L.mark_prefix, L.mark_total] at ht
    change _ = L.level j.castSucc.succ
    linarith only [ht]

/-- If the mark is at k, the inspected positions end at min j k. -/
def markedCost (d : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  ∑ k, L.mark k * ∑ i ∈ Iic (min j k), d i

theorem markedCost_eq (d : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    L.markedCost d j = ∑ i ∈ Iic j, L.x i * d i := by
  have stops (k : Fin (n + 1)) :
      Iic (min j k) = (Iic j).filter (fun i => i ≤ k) := by
    ext i
    simp [le_min_iff]
  unfold markedCost
  simp only [stops, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← L.reach i, sum_mul]
  simp only [ite_mul, zero_mul]

/-- A transcript records the position of a detected mark, or none at the cutoff.
For fixed j these outcomes specify every observation in order. -/
def markedLaw (j : Fin (n + 1)) (t : Option (Fin (n + 1))) : ℝ :=
  ∑ k, if (if k ≤ j then some k else none) = t then L.mark k else 0

/-- On the all-zero side no mark can ever be seen. -/
def blankLaw (t : Option (Fin (n + 1))) : ℝ := if t = none then 1 else 0

theorem markedLaw_none (j : Fin (n + 1)) :
    L.markedLaw j none = 1 - ∑ k ∈ Iic j, L.mark k := by
  have h (k : Fin (n + 1)) :
      (if (if k ≤ j then some k else none) = none then L.mark k else 0) =
        L.mark k - if k ≤ j then L.mark k else 0 := by
    by_cases hk : k ≤ j <;> simp [hk]
  have f : univ.filter (fun k => k ≤ j) = Iic j := by ext k; simp
  simp only [markedLaw, h, sum_sub_distrib, ← sum_filter, f, L.mark_total]

theorem markedLaw_some (j i : Fin (n + 1)) :
    L.markedLaw j (some i) = if i ≤ j then L.mark i else 0 := by
  have h (k : Fin (n + 1)) :
      (if (if k ≤ j then some k else none) = some i then L.mark k else 0) =
        if k = i then (if i ≤ j then L.mark k else 0) else 0 := by
    by_cases e : k = i
    · subst k
      by_cases hi : i ≤ j <;> simp [hi]
    · by_cases hk : k ≤ j <;> simp [e, hk]
  simp only [markedLaw, h, sum_ite_eq', mem_univ, if_true]

theorem seen_mass (j : Fin (n + 1)) :
    ∑ i, L.markedLaw j (some i) = ∑ i ∈ Iic j, L.mark i := by
  have f : univ.filter (fun k => k ≤ j) = Iic j := by ext k; simp
  simp only [markedLaw_some, ← sum_filter, f]

theorem markedLaw_nonneg (j : Fin (n + 1)) (t : Option (Fin (n + 1))) :
    0 ≤ L.markedLaw j t := by
  refine sum_nonneg fun k _ => ?_
  split <;> split <;> first | exact (L.mark_pos k).le | exact le_rfl

theorem markedLaw_total (j : Fin (n + 1)) : ∑ t, L.markedLaw j t = 1 := by
  rw [Fintype.sum_option, L.markedLaw_none, L.seen_mass, sub_add_cancel]

theorem blankLaw_nonneg (t : Option (Fin (n + 1))) : 0 ≤ blankLaw t := by
  simp [blankLaw]
  split <;> simp

theorem blankLaw_total : ∑ t : Option (Fin (n + 1)), blankLaw t = 1 := by
  simp [blankLaw]

theorem variation (j : Fin (n + 1)) :
    tv (L.markedLaw j) blankLaw = 1 - L.level j.succ := by
  have ha : 0 ≤ ∑ i ∈ Iic j, L.mark i := sum_nonneg fun i _ => (L.mark_pos i).le
  have hn : |L.markedLaw j none - blankLaw (n := n) none| = ∑ i ∈ Iic j, L.mark i := by
    rw [L.markedLaw_none, blankLaw, if_pos rfl, sub_right_comm, sub_self, zero_sub,
      abs_neg, abs_of_nonneg ha]
  have hs (i : Fin (n + 1)) :
      |L.markedLaw j (some i) - blankLaw (some i)| = L.markedLaw j (some i) := by
    simp [blankLaw, abs_of_nonneg (L.markedLaw_nonneg j (some i))]
  unfold tv
  rw [Fintype.sum_option, hn]
  simp only [hs, L.seen_mass, L.mark_prefix]
  ring

theorem variation_pos (j : Fin (n + 1)) : 0 < tv (L.markedLaw j) blankLaw := by
  rw [L.variation, ← L.mark_prefix]
  exact sum_pos (fun i _ => L.mark_pos i) ⟨j, mem_Iic.mpr le_rfl⟩

/-- Ratio for a deterministic nonempty cutoff. The blank side pays the whole prefix. -/
def price (d : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (q : ℝ) : ℝ :=
  line (L.markedCost d j) (∑ i ∈ Iic j, d i) q / tv (L.markedLaw j) blankLaw

end Levels

/-- Oriented group data from a single tree after normalization by its variation. -/
structure Groups where
  n : ℕ
  L : Levels n
  A : Fin (n + 1) → ℝ
  B : Fin (n + 1) → ℝ
  nonneg : ∀ i, 0 ≤ A i
  major : ∀ i, L.x i * A i ≤ B i
  ordered : ∑ i, B i ≤ ∑ i, A i

namespace Groups
variable (G : Groups)

/-- The list is fixed before the prior or the cutoff is specified. -/
def d : Fin (G.n + 1) → ℝ := charges 0 G.L.x G.A G.B

theorem d_spec :
    (∀ i, 0 ≤ G.d i) ∧
    (∑ i, G.d i) = ∑ i, G.A i ∧ (∑ i, G.L.x i * G.d i) = ∑ i, G.B i ∧
    ∀ j, (∑ i ∈ Iic j, G.A i) ≤ ∑ i ∈ Iic j, G.d i ∧
         (∑ i ∈ Iic j, G.B i) ≤ ∑ i ∈ Iic j, G.L.x i * G.d i := by
  obtain ⟨hn, ha, hb, hS⟩ := charges_dominate 0 G.L.x G.A G.B G.L.x_first
    (fun i => (G.L.x_pos i).le) G.nonneg G.major G.ordered
  exact ⟨hn, ha, hb, fun j => hS (Iic j) (mem_Iic.mpr (Fin.zero_le j))⟩

/-- Equation (1) for this prior and cutoff implies the same lower bound on list price. -/
theorem price_floor {q v : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (j : Fin (G.n + 1))
    (h1 : (1 - G.L.level j.succ) * v ≤ ∑ i ∈ Iic j, line (G.B i) (G.A i) q) :
    v ≤ G.L.price G.d j q := by
  obtain ⟨_, _, _, hpref⟩ := G.d_spec
  obtain ⟨ha, hb⟩ := hpref j
  apply (le_div_iff (G.L.variation_pos j)).mpr
  rw [G.L.variation, mul_comm v, G.L.markedCost_eq]
  refine h1.trans ?_
  simp only [line, sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hq.2))
    (mul_le_mul_of_nonneg_left ha hq.1)

/-- At the last position the list realizes the exact oriented line. -/
theorem full_price (q : ℝ) :
    G.L.price G.d (Fin.last G.n) q = line (∑ i, G.B i) (∑ i, G.A i) q := by
  obtain ⟨_, ha, hb, _⟩ := G.d_spec
  rw [Levels.price, G.L.markedCost_eq, through_last, ha, hb, G.L.variation,
    Fin.succ_last, G.L.last, sub_zero, div_one]

end Groups

/-- The oriented prior on side one after an optional exchange of the two laws. -/
def orient (swap : Bool) (p : ℝ) : ℝ := if swap then 1 - p else p

theorem orient_mem (swap : Bool) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    orient swap p ∈ Set.Icc (0 : ℝ) 1 := by
  cases swap
  · exact hp
  · exact ⟨sub_nonneg.mpr hp.2, sub_le_self 1 hp.1⟩

/-- If pruning gives (1) and some original line attains V at each prior,
the same finite menu of lists has minimum ratio V throughout the unit interval.
Each row can have its own length and orientation. -/
theorem menu_envelope {m : ℕ} (G : Fin m → Groups) (swap : Fin m → Bool) (V : ℝ → ℝ)
    (pruning : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ t, ∀ j : Fin ((G t).n + 1),
      (1 - (G t).L.level j.succ) * V p ≤
        ∑ i ∈ Iic j, line ((G t).B i) ((G t).A i) (orient (swap t) p))
    (attains : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ t,
      line (∑ i, (G t).B i) (∑ i, (G t).A i) (orient (swap t) p) = V p)
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {z : ℝ | ∃ t, ∃ j : Fin ((G t).n + 1),
      (G t).L.price (G t).d j (orient (swap t) p) = z} (V p) := by
  constructor
  · obtain ⟨t, ht⟩ := attains p hp
    exact ⟨t, Fin.last (G t).n, ((G t).full_price _).trans ht⟩
  · rintro z ⟨t, j, rfl⟩
    exact (G t).price_floor (orient_mem _ hp) j (pruning p hp t j)

/-! ## Two failures of weaker hypotheses -/

/-- Signed A can force an unweighted prefix above the total even when every B is positive.
The contradiction uses only a subset of the demands in (2). -/
theorem signed_obstruction :
    let x : Fin 3 → ℝ := ![1, 1/2, 1/4]
    let A : Fin 3 → ℝ := ![1, 6, -1]
    let B : Fin 3 → ℝ := ![1, 3, 1]
    x 0 = 1 ∧ StrictAnti x ∧ (∀ i, 0 < x i) ∧ (∀ i, 0 < B i) ∧
    (∀ i, x i * A i ≤ B i) ∧ (∑ i, B i) < ∑ i, A i ∧
    ¬ ∃ d : Fin 3 → ℝ, (∀ i, 0 ≤ d i) ∧ (∑ i, d i) = ∑ i, A i ∧
        (∑ i ∈ Iic (1 : Fin 3), A i) ≤ ∑ i ∈ Iic (1 : Fin 3), d i := by
  dsimp only
  refine ⟨rfl, Fin.strictAnti_iff_succ_lt.mpr ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]
  · rintro ⟨d, hn, ht, hp⟩
    have h : Iic (1 : Fin 3) = {0, 1} := by decide
    norm_num [Fin.sum_univ_three, h] at ht hp
    linarith only [ht, hp, hn 2]

/-- Even strict aggregate slack on both sides cannot replace pointwise majorization.
The two totals already force a violation at the first weighted prefix. -/
theorem aggregate_obstruction :
    let x : Fin 2 → ℝ := ![1, 1/2]
    let A : Fin 2 → ℝ := ![1, 6]
    let B : Fin 2 → ℝ := ![4, 1]
    x 0 = 1 ∧ StrictAnti x ∧ (∀ i, 0 < x i) ∧ (∀ i, 0 < A i) ∧ (∀ i, 0 < B i) ∧
    (∑ i, x i * A i) < ∑ i, B i ∧ (∑ i, B i) < ∑ i, A i ∧
    ¬ ∃ d : Fin 2 → ℝ, (∑ i, d i) = ∑ i, A i ∧ (∑ i, x i * d i) = ∑ i, B i ∧
        (∑ i ∈ Iic (0 : Fin 2), B i) ≤ ∑ i ∈ Iic (0 : Fin 2), x i * d i := by
  dsimp only
  refine ⟨rfl, Fin.strictAnti_iff_succ_lt.mpr ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i; norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · rintro ⟨d, ha, hb, hp⟩
    have h : Iic (0 : Fin 2) = {0} := by decide
    norm_num [Fin.sum_univ_two, h] at ha hb hp
    linarith only [ha, hb, hp]

end PriorLists
end

#print axioms PriorLists.charges_dominate
#print axioms PriorLists.prefix_dominance
#print axioms PriorLists.Levels.mark_total
#print axioms PriorLists.Levels.reach
#print axioms PriorLists.Levels.markedCost_eq
#print axioms PriorLists.Levels.markedLaw_total
#print axioms PriorLists.Levels.blankLaw_total
#print axioms PriorLists.Levels.variation
#print axioms PriorLists.Levels.variation_pos
#print axioms PriorLists.Groups.d_spec
#print axioms PriorLists.Groups.price_floor
#print axioms PriorLists.Groups.full_price
#print axioms PriorLists.menu_envelope
#print axioms PriorLists.signed_obstruction
#print axioms PriorLists.aggregate_obstruction
