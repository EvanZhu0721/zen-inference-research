import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# The start of a successful reservation

Finite stages have an arbitrary linear order with a last stage. Their
conditional law is coupled to Lebesgue measure on the open unit interval.
The row, column, and analytic parameters enter only after the coupling.
-/

noncomputable section
open MeasureTheory Finset
open scoped BigOperators ENNReal

namespace StartRank

variable {J I C : Type*}

/-- Mass at or to the left of a stage, also used for unnormalised rows. -/
def cdf [Fintype J] [LinearOrder J] (m : J → ℝ) (j : J) : ℝ :=
  ∑ k ∈ univ.filter (· ≤ j), m k

structure Law (J : Type*) [Fintype J] where
  mass : J → ℝ
  nonneg : ∀ j, 0 ≤ mass j
  total : ∑ j, mass j = 1

section Staircase

variable [Fintype J] [LinearOrder J]

/-- Cumulative mass immediately before the next jump is zero at the left edge. -/
def lastValue (F : J → ℝ) (s : Finset J) : ℝ :=
  if h : s.Nonempty then F (s.max' h) else 0

def jump (F : J → ℝ) (j : J) : ℝ :=
  F j - lastValue F (univ.filter (· < j))

private theorem lastValue_at (F : J → ℝ) {s : Finset J} {j : J} (hj : j ∈ s)
    (hm : ∀ i ∈ s, i ≤ j) : lastValue F s = F j := by
  have hs : s.Nonempty := ⟨j, hj⟩
  rw [lastValue, dif_pos hs, le_antisymm (max'_le s hs j hm) (le_max' s j hj)]

private theorem sum_initial (F : J → ℝ) (s : Finset J) :
    (∀ i ∈ s, ∀ j < i, j ∈ s) → ∑ j ∈ s, jump F j = lastValue F s := by
  induction s using Finset.induction_on_max with
  | h0 => simp [lastValue]
  | step j s hj ih =>
    intro hd
    have hl : univ.filter (· < j) = s := by
      ext i
      constructor
      · intro hi
        have lt := (mem_filter.mp hi).2
        exact (mem_insert.mp (hd j (mem_insert_self _ _) i lt)).resolve_left lt.ne
      · exact fun hi => mem_filter.mpr ⟨mem_univ _, hj i hi⟩
    have hs : ∀ i ∈ s, ∀ k < i, k ∈ s := by
      intro i hi k hk
      rw [← hl]
      exact mem_filter.mpr ⟨mem_univ _, hk.trans (hj i hi)⟩
    have hmax : ∀ i ∈ insert j s, i ≤ j := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact (hj i hi).le
    rw [sum_insert (fun h => (hj j h).false), ih hs,
      lastValue_at F (mem_insert_self j s) hmax, jump, hl, sub_add_cancel]

theorem cdf_jump (F : J → ℝ) (j : J) : cdf (jump F) j = F j := by
  unfold cdf
  rw [sum_initial F _ (fun i hi k hk =>
    mem_filter.mpr ⟨mem_univ _, hk.le.trans (mem_filter.mp hi).2⟩)]
  exact lastValue_at F (mem_filter.mpr ⟨mem_univ _, le_rfl⟩)
    (fun _ hi => (mem_filter.mp hi).2)

/-- Conversely every monotone finite staircase with nonnegative values and
ending at one yields a probability law, including flat segments. -/
def ofCDF [OrderTop J] (F : J → ℝ) (hn : ∀ j, 0 ≤ F j)
    (hm : Monotone F) (ht : F ⊤ = 1) : Law J where
  mass := jump F
  nonneg := by
    intro j
    apply sub_nonneg.mpr
    unfold lastValue
    split
    · next h => exact hm (mem_filter.mp (max'_mem _ h)).2.le
    · exact hn j
  total := by simpa [cdf] using (cdf_jump F ⊤).trans ht

end Staircase

namespace Law
variable [Fintype J] [LinearOrder J] (p : Law J)

def prior (j : J) : ℝ := ∑ k ∈ univ.filter (· < j), p.mass k

theorem prior_nonneg (j : J) : 0 ≤ p.prior j :=
  sum_nonneg fun k _ => p.nonneg k

theorem cdf_sub_prior (j : J) : cdf p.mass j - p.prior j = p.mass j := by
  have h : univ.filter (· ≤ j) = insert j (univ.filter (· < j)) := by
    ext k
    simp [le_iff_eq_or_lt]
  unfold cdf prior
  rw [h, sum_insert (by simp), add_sub_cancel_right]

theorem prior_eq (j : J) : p.prior j = lastValue (cdf p.mass) (univ.filter (· < j)) := by
  let s := univ.filter (· < j)
  change (∑ i ∈ s, p.mass i) = lastValue (cdf p.mass) s
  by_cases hs : s.Nonempty
  · let k := s.max' hs
    have hkj : k < j := (mem_filter.mp (max'_mem s hs)).2
    have he : s = univ.filter (· ≤ k) := by
      ext x
      exact ⟨fun hx => mem_filter.mpr ⟨mem_univ _, le_max' s x hx⟩,
        fun hx => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hx).2).trans_lt hkj⟩⟩
    rw [lastValue, dif_pos hs]
    exact congrArg (fun t : Finset J => ∑ i ∈ t, p.mass i) he
  · rw [lastValue, dif_neg hs, not_nonempty_iff_eq_empty.mp hs, sum_empty]

theorem jump_cdf (j : J) : jump (cdf p.mass) j = p.mass j := by
  rw [jump, ← p.prior_eq, p.cdf_sub_prior]

theorem cdf_le_one (j : J) : cdf p.mass j ≤ 1 := by
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ univ)
    (fun k _ _ => p.nonneg k)).trans_eq p.total

theorem cdf_mono : Monotone (cdf p.mass) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hk => mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp hk).2 hij⟩)
    (fun k _ _ => p.nonneg k)

variable [OrderTop J]

theorem cdf_last : cdf p.mass ⊤ = 1 := by
  simpa [cdf] using p.total

private theorem hasHit {u : ℝ} (hu : u ≤ 1) :
    (univ.filter (fun j => u ≤ cdf p.mass j)).Nonempty :=
  ⟨⊤, mem_filter.mpr ⟨mem_univ _, hu.trans_eq p.cdf_last.symm⟩⟩

/-- First stage whose cumulative mass reaches u. The value above 1 is unused. -/
def rank (u : ℝ) : J :=
  if h : u ≤ 1 then (univ.filter (fun j => u ≤ cdf p.mass j)).min' (p.hasHit h)
  else ⊤

theorem rank_le_iff {u : ℝ} (hu : u ≤ 1) (j : J) :
    p.rank u ≤ j ↔ u ≤ cdf p.mass j := by
  rw [rank, dif_pos hu]
  constructor
  · intro h
    exact ((mem_filter.mp (min'_mem _ (p.hasHit hu))).2).trans (p.cdf_mono h)
  · intro h
    exact min'_le (univ.filter (fun i => u ≤ cdf p.mass i)) j (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- Right-closed cells handle jumps of size zero and ties at the endpoints. -/
def cell (j : J) : Set ℝ := Set.Ioc (p.prior j) (cdf p.mass j)

theorem cell_subset (j : J) : p.cell j ⊆ Set.Ioc 0 1 :=
  fun _ hu => ⟨(p.prior_nonneg j).trans_lt hu.1, hu.2.trans (p.cdf_le_one j)⟩

theorem rank_eq_iff {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) (j : J) :
    p.rank u = j ↔ u ∈ p.cell j := by
  constructor
  · intro h
    refine ⟨?_, (p.rank_le_iff hu.2 j).mp h.le⟩
    rw [p.prior_eq, lastValue]
    split
    · next hs =>
      have hkj := (mem_filter.mp (max'_mem _ hs)).2
      exact lt_of_not_ge fun hl => hkj.not_le (h.ge.trans ((p.rank_le_iff hu.2 _).mpr hl))
    · exact hu.1
  · intro h
    refine le_antisymm ((p.rank_le_iff hu.2 j).mpr h.2) (le_of_not_gt ?_)
    intro hlt
    have hle : cdf p.mass (p.rank u) ≤ p.prior j :=
      sum_le_sum_of_subset_of_nonneg (fun _ hk =>
        mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (mem_filter.mp hk).2 hlt⟩)
        (fun k _ _ => p.nonneg k)
    exact h.1.not_le (((p.rank_le_iff hu.2 _).mp le_rfl).trans hle)

/-- Zero-mass stages cannot be selected, even at a breakpoint. -/
theorem rank_positive {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) : 0 < p.mass (p.rank u) := by
  have h := (p.rank_eq_iff hu _).mp rfl
  rw [← p.cdf_sub_prior]
  exact sub_pos.mpr (h.1.trans_le h.2)

theorem volume_cell (j : J) : volume (p.cell j) = ENNReal.ofReal (p.mass j) := by
  rw [cell, Real.volume_Ioc, cdf_sub_prior]

private theorem expand (f : J → ℝ) :
    (Set.Ioc (0 : ℝ) 1).indicator (fun u => f (p.rank u)) =
      fun u => ∑ j, (p.cell j).indicator (fun _ => f j) u := by
  funext u
  by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hu, sum_eq_single (p.rank u)]
    · rw [Set.indicator_of_mem ((p.rank_eq_iff hu _).mp rfl)]
    · intro j _ hj
      exact Set.indicator_of_not_mem (fun h => hj ((p.rank_eq_iff hu j).mpr h).symm) _
    · simp
  · rw [Set.indicator_of_not_mem hu]
    exact (sum_eq_zero fun j _ =>
      Set.indicator_of_not_mem (fun h => hu (p.cell_subset j h)) _).symm

theorem cell_measurable (j : J) : MeasurableSet (p.cell j) := measurableSet_Ioc

private theorem integrable_cell (f : J → ℝ) (j : J) :
    Integrable ((p.cell j).indicator fun _ => f j) volume := by
  rw [integrable_indicator_iff (p.cell_measurable j), integrableOn_const, p.volume_cell]
  exact Or.inr ENNReal.ofReal_lt_top

theorem integrable_rank (f : J → ℝ) :
    IntegrableOn (fun u => f (p.rank u)) (Set.Ioo 0 1) volume := by
  unfold IntegrableOn
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  change IntegrableOn _ (Set.Ioc 0 1) volume
  rw [← integrable_indicator_iff measurableSet_Ioc, p.expand]
  exact integrable_finset_sum _ fun j _ => p.integrable_cell f j

/-- Exact transfer for every real test function on the finite stages. -/
theorem integral_rank (f : J → ℝ) :
    (∫ u in Set.Ioo (0 : ℝ) 1, f (p.rank u)) = ∑ j, p.mass j * f j := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioc, p.expand,
    integral_finset_sum _ (fun j _ => p.integrable_cell f j)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_indicator (p.cell_measurable j), setIntegral_const, p.volume_cell,
    ENNReal.toReal_ofReal (p.nonneg j), smul_eq_mul]

end Law


section Comparison

variable [Fintype J] [LinearOrder J] [OrderTop J]

/-- Probability of a finite event under the actual uniform parameter. -/
theorem Law.event_rank (p : Law J) (A : Set J) :
    (volume (Set.Ioo 0 1 ∩ p.rank ⁻¹' A)).toReal =
      ∑ j, p.mass j * A.indicator (fun _ => (1 : ℝ)) j := by
  have hs : Set.Ioo (0 : ℝ) 1 ∩ p.rank ⁻¹' A =
      Set.Ioo 0 1 ∩ ⋃ j ∈ A, p.cell j := by
    ext u
    constructor
    · rintro ⟨hu, hA⟩
      exact ⟨hu, Set.mem_iUnion₂.mpr
        ⟨p.rank u, hA, (p.rank_eq_iff ⟨hu.1, hu.2.le⟩ _).mp rfl⟩⟩
    · rintro ⟨hu, hm⟩
      obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp hm
      exact ⟨hu, show p.rank u ∈ A by rw [(p.rank_eq_iff ⟨hu.1, hu.2.le⟩ j).mpr h]; exact hj⟩
  have hm : MeasurableSet (Set.Ioo 0 1 ∩ p.rank ⁻¹' A) := by
    rw [hs]
    exact measurableSet_Ioo.inter (MeasurableSet.biUnion (Set.to_countable A)
      fun j _ => p.cell_measurable j)
  rw [← integral_indicator_one hm, ← p.integral_rank, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.eventually_of_forall fun u => ?_)
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hu]
    by_cases h : p.rank u ∈ A
    · rw [Set.indicator_of_mem (show u ∈ Set.Ioo 0 1 ∩ p.rank ⁻¹' A from ⟨hu, h⟩),
        Set.indicator_of_mem h]
      rfl
    · rw [Set.indicator_of_not_mem (show u ∉ Set.Ioo 0 1 ∩ p.rank ⁻¹' A from fun t => h t.2),
        Set.indicator_of_not_mem h]
  · rw [Set.indicator_of_not_mem hu, Set.indicator_of_not_mem
      (show u ∉ Set.Ioo 0 1 ∩ p.rank ⁻¹' A from fun t => hu t.1)]

/-- The comparison event really is measurable for a monotone parameter curve. -/
theorem upper_measurable {H : ℝ → I → ℕ} (hm : MonotoneOn H (Set.Ioo (0 : ℝ) 1))
    {A : Set (I → ℕ)} (hA : IsUpperSet A) :
    MeasurableSet (Set.Ioo 0 1 ∩ H ⁻¹' A) := by
  apply Set.OrdConnected.measurableSet
  refine ⟨?_⟩
  intro x hx y hy z hz
  have h := Set.ordConnected_Ioo.out hx.1 hy.1 hz
  exact ⟨h, hA (hm hx.1 h hz.1) hx.2⟩

/-- A staircase visits the curve up to a terminal level. No approximation
between the visited levels is implicit in this condition. -/
structure Schedule (J I : Type*) [LinearOrder J] [OrderTop J] (H : ℝ → I → ℕ) where
  level : J → I → ℕ
  ordered : Monotone level
  visits : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (∃ j, level j = H u) ∨ level ⊤ ≤ H u

variable {H : ℝ → I → ℕ} (s : Schedule J I H)

/-- The last boundary is filled even when its product is strictly below 1. -/
def Schedule.stepQ (q : (I → ℕ) → ℝ) (j : J) : ℝ :=
  if j = ⊤ then 1 else q (s.level j)

theorem Schedule.stepQ_mono {q : (I → ℕ) → ℝ} (hm : Monotone q) (hb : ∀ x, q x ≤ 1) :
    Monotone (s.stepQ q) := by
  intro j k hjk
  unfold stepQ
  by_cases hk : k = ⊤
  · rw [if_pos hk]
    split
    · exact le_rfl
    · exact hb _
  · have hj : j ≠ ⊤ := fun h => hk (top_unique (h ▸ hjk))
    rw [if_neg hk, if_neg hj]
    exact hm (s.ordered hjk)

variable (p : Law J) {q : (I → ℕ) → ℝ}

/-- A single uniform draw bounds all coordinates at once. -/
theorem Schedule.rank_le (hF : ∀ j, s.stepQ q j ≤ cdf p.mass j)
    (hq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≤ q (H u))
    (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    s.level (p.rank u) ≤ H u := by
  rcases s.visits u hu with ⟨j, hj⟩ | ht
  · rw [← hj]
    apply s.ordered
    apply (p.rank_le_iff hu.2.le j).mpr
    refine le_trans ?_ (hF j)
    unfold stepQ
    split
    · exact hu.2.le
    · rw [hj]
      exact hq u hu
  · exact (s.ordered le_top).trans ht

theorem Schedule.upper_of_rank
    (hr : ∀ u ∈ Set.Ioo (0 : ℝ) 1, s.level (p.rank u) ≤ H u)
    (A : Set (I → ℕ)) (hA : IsUpperSet A) :
    (∑ j, p.mass j * A.indicator (fun _ => (1 : ℝ)) (s.level j)) ≤
      (volume (Set.Ioo 0 1 ∩ H ⁻¹' A)).toReal := by
  have he := p.event_rank (s.level ⁻¹' A)
  simp only [Set.indicator, Set.mem_preimage] at he ⊢
  have hb : volume (Set.Ioo 0 1 ∩ H ⁻¹' A) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono Set.inter_subset_left) ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  refine he.ge.trans (ENNReal.toReal_mono hb.ne (measure_mono ?_))
  rintro u ⟨hu, h⟩
  exact ⟨hu, hA (hr u hu) h⟩

/-- First-order stochastic dominance for *every* upper event of vectors. -/
theorem Schedule.upper_le (hF : ∀ j, s.stepQ q j ≤ cdf p.mass j)
    (hq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≤ q (H u))
    (A : Set (I → ℕ)) (hA : IsUpperSet A) :
    (∑ j, p.mass j * A.indicator (fun _ => (1 : ℝ)) (s.level j)) ≤
      (volume (Set.Ioo 0 1 ∩ H ⁻¹' A)).toReal :=
  s.upper_of_rank p (s.rank_le p hF hq) A hA

/-- A falsification test. At a visited vector, even one undersized CDF
value contradicts dominance. The witnessing event is the complement of
the principal lower set of that vector. Distinct stages matter here. -/
theorem Schedule.upper_iff (hs : StrictMono s.level) (hm : MonotoneOn H (Set.Ioo 0 1)) :
    (∀ A : Set (I → ℕ), IsUpperSet A →
      (∑ j, p.mass j * A.indicator (fun _ => (1 : ℝ)) (s.level j)) ≤
        (volume (Set.Ioo 0 1 ∩ H ⁻¹' A)).toReal) ↔
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ j, s.level j = H u → u ≤ cdf p.mass j := by
  constructor
  · intro hd u hu j hj
    let A := {x | ¬ x ≤ s.level j}
    have ha : IsUpperSet A := fun _ _ h hx hy => hx (h.trans hy)
    have hsum : cdf p.mass j +
        (∑ k, p.mass k * A.indicator (fun _ => (1 : ℝ)) (s.level k)) = 1 := by
      refine Eq.trans ?_ p.total
      rw [cdf, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k ≤ j
      · have hn : s.level k ∉ A := fun h => h (hs.monotone hk)
        rw [if_pos hk, Set.indicator_of_not_mem hn, mul_zero, add_zero]
      · have hi : s.level k ∈ A := fun h => hk (hs.le_iff_le.mp h)
        rw [if_neg hk, Set.indicator_of_mem hi, mul_one, zero_add]
    have hsub : Set.Ioo 0 1 ∩ H ⁻¹' A ⊆ Set.Ioo u 1 := by
      rintro v ⟨hv, hvA⟩
      exact ⟨lt_of_not_ge fun h => hvA ((hm hv hu h).trans_eq hj.symm), hv.2⟩
    have hb : volume (Set.Ioo u 1) ≠ ⊤ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    have hprob := (hd A ha).trans (ENNReal.toReal_mono hb (measure_mono hsub))
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2.le)] at hprob
    linarith only [hsum, hprob]
  · intro hf
    apply s.upper_of_rank p
    intro u hu
    rcases s.visits u hu with ⟨j, hj⟩ | ht
    · exact (s.ordered ((p.rank_le_iff hu.2.le j).mpr (hf u hu j hj))).trans_eq hj
    · exact (s.ordered le_top).trans ht

theorem Schedule.test_le (hF : ∀ j, s.stepQ q j ≤ cdf p.mass j)
    (hq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≤ q (H u))
    (f : (I → ℕ) → ℝ) (hf : Monotone f)
    (hi : IntegrableOn (fun u => f (H u)) (Set.Ioo 0 1) volume) :
    (∑ j, p.mass j * f (s.level j)) ≤ ∫ u in Set.Ioo (0 : ℝ) 1, f (H u) := by
  rw [← p.integral_rank (fun j => f (s.level j))]
  exact setIntegral_mono_on (p.integrable_rank (fun j => f (s.level j))) hi measurableSet_Ioo
    fun u hu => hf (s.rank_le p hF hq u hu)

end Comparison


section Cost

variable [Fintype I]

/-- Equation (8), with a_i = 1/λ_i. Natural subtraction is truncated. -/
def excess (a : I → ℝ) (k x : I → ℕ) : ℝ :=
  ∑ i, a i * ((x i - k i : ℕ) : ℝ)

theorem excess_eq (a : I → ℝ) (k x : I → ℕ) :
    excess a k x = ∑ i, a i * max ((x i : ℝ) - k i) 0 := by
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (k i) (x i) with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]

theorem excess_mono {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (k : I → ℕ) :
    Monotone (excess a k) :=
  fun _ _ h => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le_sub_right (h i) _)) (ha i)

theorem reduce_goal {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) {k' k : I → ℕ}
    (hk : k' ≤ k) (x : I → ℕ) : excess a k x ≤ excess a k' x :=
  sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le_sub_left (hk i) _)) (ha i)

def budget (a : I → ℝ) (H : ℝ → I → ℕ) : ℝ :=
  ∑ i, a i * ∫ u in Set.Ioo (0 : ℝ) 1, (H u i : ℝ)

/-- Free coordinates impose no integrability condition. -/
def FiniteMean (a : I → ℝ) (H : ℝ → I → ℕ) : Prop :=
  ∀ i, a i ≠ 0 → IntegrableOn (fun u => (H u i : ℝ)) (Set.Ioo 0 1) volume

theorem FiniteMean.integrable_excess {a : I → ℝ} {H : ℝ → I → ℕ}
    (hi : FiniteMean a H) (k : I → ℕ) :
    IntegrableOn (fun u => excess a k (H u)) (Set.Ioo 0 1) volume := by
  simp only [excess_eq]
  unfold IntegrableOn
  refine integrable_finset_sum _ fun i _ => ?_
  by_cases hz : a i = 0
  · simp only [hz, zero_mul]
    exact integrable_zero _ _ _
  have hc : IntegrableOn (fun _ => (k i : ℝ)) (Set.Ioo (0 : ℝ) 1) volume := by
    rw [integrableOn_const, Real.volume_Ioo]
    exact Or.inr ENNReal.ofReal_lt_top
  exact ((hi i hz).integrable.sub hc.integrable).pos_part.const_mul _

/-- Interchange the finite cost sum with the uniform integral. -/
theorem FiniteMean.integral_zero_goal {a : I → ℝ} {H : ℝ → I → ℕ} (hi : FiniteMean a H) :
    (∫ u in Set.Ioo (0 : ℝ) 1, excess a 0 (H u)) = budget a H := by
  simp only [excess, Pi.zero_apply, Nat.sub_zero]
  rw [integral_finset_sum]
  · exact sum_congr rfl fun i _ => integral_mul_left _ _
  · intro i _
    by_cases hz : a i = 0
    · simp only [hz, zero_mul]
      exact integrable_zero _ _ _
    exact (hi i hz).integrable.const_mul _

variable [Fintype J] [LinearOrder J] [OrderTop J] {H : ℝ → I → ℕ}
  (s : Schedule J I H) (p : Law J) {q : (I → ℕ) → ℝ}

/-- Retain the goals inside the integral, with no new moment condition. -/
theorem Schedule.goal_bound (hF : ∀ j, s.stepQ q j ≤ cdf p.mass j)
    (hq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≤ q (H u))
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (k : I → ℕ)
    (hi : FiniteMean a H) :
    (∑ j, p.mass j * excess a k (s.level j)) ≤
      ∫ u in Set.Ioo (0 : ℝ) 1, excess a k (H u) :=
  s.test_le p hF hq _ (excess_mono ha k) (hi.integrable_excess k)

/-- Drop all goals, then compare each charged coordinate under the same law. -/
theorem Schedule.cost_le (hF : ∀ j, s.stepQ q j ≤ cdf p.mass j)
    (hq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≤ q (H u))
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (k : I → ℕ) (hi : FiniteMean a H) :
    (∑ j, p.mass j * excess a k (s.level j)) ≤ budget a H := by
  calc
    _ ≤ ∑ j, p.mass j * excess a 0 (s.level j) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (reduce_goal ha (fun i => Nat.zero_le (k i)) _) (p.nonneg j)
    _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, excess a 0 (H u) := s.goal_bound p hF hq ha 0 hi
    _ = budget a H := hi.integral_zero_goal

end Cost


section Columns

variable [Fintype C] [Fintype J] (m : Law (C × J))

/-- The fixed input is implicit. A point of the law records the output
column and the start of the winning reservation, not its finishing stage. -/
def Law.column (c : C) : ℝ := ∑ j, m.mass (c, j)

theorem Law.column_total : ∑ c, m.column c = 1 := by
  simpa only [column, Fintype.sum_prod_type] using m.total

theorem Law.column_nonneg (c : C) : 0 ≤ m.column c :=
  sum_nonneg fun j _ => m.nonneg (c, j)

theorem Law.null_column {c : C} (hc : m.column c = 0) (j : J) : m.mass (c, j) = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun i _ => m.nonneg (c, i))).mp hc j (mem_univ j)

/-- Conditioning is defined only for columns of positive mass. -/
def Law.given (c : C) (hc : 0 < m.column c) : Law J where
  mass := fun j => m.mass (c, j) / m.column c
  nonneg := fun j => div_nonneg (m.nonneg _) hc.le
  total := by rw [← sum_div]; exact div_self hc.ne'

variable [LinearOrder J] [OrderTop J] {H : ℝ → I → ℕ}
  (s : Schedule J I H) {q : (I → ℕ) → ℝ}

/-- Boundary equations (4) and (7), and the allocation used in §3.
The factors may depend on the fixed row. The identity does not divide by
a sign probability, a success probability, or a column mass. -/
theorem joint_cdf {U : Type*} [Fintype U] (c : C) (j : J)
    (success : ℝ) (channel demand reserved : U → ℝ)
    (h4 : (∑ v, channel v * demand v) * success = m.column c)
    (h7 : cdf (fun i => m.mass (c, i)) j = success * ∑ v, channel v * reserved v)
    (halloc : ∀ v, reserved v = s.stepQ q j * demand v) :
    cdf (fun i => m.mass (c, i)) j = m.column c * s.stepQ q j := by
  rw [h7, ← h4]
  have he : (∑ v, channel v * reserved v) =
      s.stepQ q j * ∑ v, channel v * demand v := by
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by rw [halloc, mul_left_comm]
  rw [he]
  ac_rfl

theorem given_cdf (c : C) (hc : 0 < m.column c)
    (h : ∀ j, cdf (fun i => m.mass (c, i)) j = m.column c * s.stepQ q j) (j : J) :
    cdf (m.given c hc).mass j = s.stepQ q j := by
  simp only [cdf, Law.given, ← sum_div]
  rw [show (∑ i ∈ univ.filter (· ≤ j), m.mass (c, i)) = _ from h j,
    mul_comm, mul_div_cancel_right₀ _ hc.ne']

theorem given_jump (c : C) (hc : 0 < m.column c)
    (h : ∀ j, cdf (fun i => m.mass (c, i)) j = m.column c * s.stepQ q j) (j : J) :
    m.mass (c, j) / m.column c = jump (s.stepQ q) j := by
  rw [← funext (given_cdf m s c hc h)]
  exact ((m.given c hc).jump_cdf j).symm

theorem conditional_upper (c : C) (hc : 0 < m.column c)
    (h : ∀ j, cdf (fun i => m.mass (c, i)) j = m.column c * s.stepQ q j)
    (hq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≤ q (H u))
    (A : Set (I → ℕ)) (hA : IsUpperSet A) :
    (∑ j, (m.mass (c, j) / m.column c) * A.indicator (fun _ => (1 : ℝ)) (s.level j)) ≤
      (volume (Set.Ioo 0 1 ∩ H ⁻¹' A)).toReal :=
  s.upper_le (m.given c hc) (fun j => (given_cdf m s c hc h j).ge) hq A hA

variable [Fintype I] {a : I → ℝ}

theorem conditional_cost (c : C) (hc : 0 < m.column c)
    (h : ∀ j, cdf (fun i => m.mass (c, i)) j = m.column c * s.stepQ q j)
    (hq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≤ q (H u))
    (ha : ∀ i, 0 ≤ a i) (k : I → ℕ) (hi : FiniteMean a H) :
    (∑ j, (m.mass (c, j) / m.column c) * excess a k (s.level j)) ≤ budget a H :=
  s.cost_le (m.given c hc) (fun j => (given_cdf m s c hc h j).ge) hq ha k hi

/-- Null columns vanish without any boundary identities or conditional law. -/
theorem column_cost (c : C)
    (h : 0 < m.column c → ∀ j, cdf (fun i => m.mass (c, i)) j = m.column c * s.stepQ q j)
    (hq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≤ q (H u))
    (ha : ∀ i, 0 ≤ a i) (k : I → ℕ) (hi : FiniteMean a H) :
    (∑ j, m.mass (c, j) * excess a k (s.level j)) ≤ m.column c * budget a H := by
  rcases (m.column_nonneg c).eq_or_lt with hz | hp
  · simp [m.null_column hz.symm, hz.symm]
  have hb := mul_le_mul_of_nonneg_left
    (conditional_cost m s c hp (h hp) hq ha k hi) hp.le
  rw [mul_sum] at hb
  simpa only [← mul_assoc, mul_div_cancel₀ _ hp.ne'] using hb

theorem row_cost
    (h : ∀ c, 0 < m.column c → ∀ j,
      cdf (fun i => m.mass (c, i)) j = m.column c * s.stepQ q j)
    (hq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≤ q (H u))
    (ha : ∀ i, 0 ≤ a i) (k : C → I → ℕ) (hi : FiniteMean a H) :
    (∑ c, ∑ j, m.mass (c, j) * excess a (k c) (s.level j)) ≤ budget a H := by
  have hb := sum_le_sum (s := univ) fun c _ => column_cost m s c (h c) hq ha (k c) hi
  rwa [← sum_mul, m.column_total, one_mul] at hb

end Columns


section Universal

/-- Local factor of q, evaluated at an integer threshold. -/
def factor (e : ℝ) (k : ℕ) : ℝ :=
  (1 - Real.exp (-(e * k))) / (1 + Real.exp (-(e * k)))

def threshold (e v : ℝ) : ℕ :=
  ⌈Real.log ((1 + v) / (1 - v)) / e⌉₊

theorem factor_nonneg {e : ℝ} (he : 0 < e) (k : ℕ) : 0 ≤ factor e k :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg he.le (Nat.cast_nonneg _)))))
    (add_pos one_pos (Real.exp_pos _)).le

theorem factor_lt_one (e : ℝ) (k : ℕ) : factor e k < 1 := by
  rw [factor, div_lt_iff (add_pos one_pos (Real.exp_pos _)), one_mul]
  exact sub_lt_self _ (Real.exp_pos _) |>.trans (lt_add_of_pos_right _ (Real.exp_pos _))

theorem factor_mono {e : ℝ} (he : 0 < e) : Monotone (factor e) := by
  intro k l h
  have hr := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h) he.le))
  rw [factor, factor, div_le_div_iff (add_pos one_pos (Real.exp_pos _))
    (add_pos one_pos (Real.exp_pos _))]
  linarith only [hr]

/-- Exact inverse relation, including equality at a jump of the ceiling. -/
theorem threshold_le_iff {e v : ℝ} (he : 0 < e) (hv : v ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    threshold e v ≤ k ↔ v ≤ factor e k := by
  have hd := sub_pos.mpr hv.2
  have hp := div_pos (add_pos one_pos hv.1) hd
  rw [threshold, Nat.ceil_le, div_le_iff he, mul_comm, Real.log_le_iff_le_exp hp,
    ← inv_inv (Real.exp (e * k)), ← Real.exp_neg, ← one_div,
    div_le_div_iff hd (Real.exp_pos _), factor, le_div_iff (add_pos one_pos (Real.exp_pos _))]
  constructor <;> intro h <;> linarith only [h]

variable [Fintype I]

/-- A zero exponent makes the written ceiling singular. With Lean's
totalised division and logarithm, its factor becomes zero, so the desired
product inequality actually reverses for every positive parameter. -/
theorem zero_share_obstruction (e π : I → ℝ) (i : I) (hz : π i = 0)
    {u : ℝ} (hu : 0 < u) :
    (∏ j, factor (e j) (threshold (e j) (u ^ π j))) < u := by
  have h : factor (e i) (threshold (e i) (u ^ π i)) = 0 := by
    simp [factor, threshold, hz]
  exact (prod_eq_zero (mem_univ i) h).trans_lt hu

/-- The analytic shares π_i are positive. Cost multipliers a_i are separate. -/
structure Parameters (I : Type*) [Fintype I] where
  ell : I → ℝ
  share : I → ℝ
  ell_pos : ∀ i, 0 < ell i
  share_pos : ∀ i, 0 < share i
  total : ∑ i, share i = 1

namespace Parameters
variable (b : Parameters I)

def curve (u : ℝ) (i : I) : ℕ := threshold (b.ell i) (u ^ b.share i)

def product (x : I → ℕ) : ℝ := ∏ i, factor (b.ell i) (x i)

theorem product_mono : Monotone b.product :=
  fun _ _ h => prod_le_prod (fun i _ => factor_nonneg (b.ell_pos i) _)
    (fun i _ => factor_mono (b.ell_pos i) (h i))

theorem product_bounds (x : I → ℕ) : b.product x ∈ Set.Icc (0 : ℝ) 1 := by
  have hp : ∀ i ∈ (univ : Finset I), 0 ≤ factor (b.ell i) (x i) :=
    fun i _ => factor_nonneg (b.ell_pos i) _
  exact ⟨prod_nonneg hp, prod_le_one hp fun i _ => (factor_lt_one _ _).le⟩

theorem power_mem {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (i : I) :
    u ^ b.share i ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (b.share_pos i)⟩

theorem curve_pos {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (i : I) : 0 < b.curve u i := by
  have hp := b.power_mem hu i
  apply lt_of_not_ge
  intro h
  have hl := (threshold_le_iff (b.ell_pos i) hp 0).mp h
  exact hp.1.not_le (by simpa [factor] using hl)

theorem curve_mono : MonotoneOn b.curve (Set.Ioo (0 : ℝ) 1) := by
  intro u hu v hv h i
  apply (threshold_le_iff (b.ell_pos i) (b.power_mem hu i) _).mpr
  exact (Real.rpow_le_rpow hu.1.le h (b.share_pos i).le).trans
    ((threshold_le_iff (b.ell_pos i) (b.power_mem hv i) _).mp le_rfl)

theorem product_curve (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) : u ≤ b.product (b.curve u) := by
  calc
    u = ∏ i, u ^ b.share i := by
      rw [← Real.rpow_sum_of_nonneg hu.1.le (fun i _ => (b.share_pos i).le),
        b.total, Real.rpow_one]
    _ ≤ b.product (b.curve u) :=
      prod_le_prod (fun i _ => (b.power_mem hu i).1.le)
        fun i _ => (threshold_le_iff (b.ell_pos i) (b.power_mem hu i) _).mp le_rfl

/-- One parameter covers any finite vector of goals. -/
theorem covers (k : I → ℕ) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1, k ≤ b.curve u := by
  classical
  let t := fun i => (factor (b.ell i) (k i)) ^ (b.share i)⁻¹
  let r := insert 0 (univ.image t)
  have h0 : (0 : ℝ) ∈ r := mem_insert_self _ _
  have hr : r.Nonempty := ⟨0, h0⟩
  have hlt : r.max' hr < 1 := by
    rcases mem_insert.mp (max'_mem r hr) with h | h
    · rw [h]; exact zero_lt_one
    · obtain ⟨i, _, hi⟩ := mem_image.mp h
      rw [← hi]
      exact Real.rpow_lt_one (factor_nonneg (b.ell_pos i) _) (factor_lt_one _ _)
        (inv_pos.mpr (b.share_pos i))
  obtain ⟨u, hu, hu'⟩ := exists_between hlt
  have hmem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨(le_max' r 0 h0).trans_lt hu, hu'⟩
  refine ⟨u, hmem, fun i => le_of_lt (lt_of_not_ge ?_)⟩
  intro h
  have ht : t i < u :=
    (le_max' r _ (mem_insert_of_mem (mem_image_of_mem t (mem_univ i)))).trans_lt hu
  have hh := Real.rpow_lt_rpow (Real.rpow_nonneg (factor_nonneg (b.ell_pos i) _) _)
    ht (b.share_pos i)
  rw [Real.rpow_inv_rpow (factor_nonneg (b.ell_pos i) _) (b.share_pos i).ne'] at hh
  exact hh.not_le ((threshold_le_iff (b.ell_pos i) (b.power_mem hmem i) _).mp h)

end Parameters
end Universal


section Enumeration

variable [Fintype I] {H : ℝ → I → ℕ}

/-- One representative parameter per distinct vector before a fixed cut.
The finite box is dependent, with side length H(w)_i + 1 at coordinate i. -/
private theorem representatives (hm : MonotoneOn H (Set.Ioo (0 : ℝ) 1))
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r : Finset ℝ, (∀ t ∈ r, t ∈ Set.Ioc 0 w) ∧ Set.InjOn H ↑r ∧
      ∀ u ∈ Set.Ioc 0 w, ∃ t ∈ r, H t = H u := by
  classical
  let X := H '' Set.Ioc (0 : ℝ) w
  let val : ((i : I) → Fin (H w i + 1)) → I → ℕ := fun x i => (x i).val
  have hfin : X.Finite := by
    apply (Set.finite_range val).subset
    rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_lt hw.2⟩
    exact ⟨fun i => ⟨H u i, Nat.lt_succ_of_le (hm hu' hw hu.2 i)⟩, rfl⟩
  letI := hfin.fintype
  have hp : ∀ x : X, ∃ u ∈ Set.Ioc 0 w, H u = x.val := fun x => x.property
  choose pick hmem heq using hp
  refine ⟨univ.image pick, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    exact hmem x
  · intro u hu v hv h
    obtain ⟨x, _, rfl⟩ := mem_image.mp hu
    obtain ⟨y, _, rfl⟩ := mem_image.mp hv
    exact congrArg pick (Subtype.ext ((heq x).symm.trans (h.trans (heq y))))
  · intro u hu
    let x : X := ⟨H u, u, hu, rfl⟩
    exact ⟨pick x, mem_image_of_mem _ (mem_univ x), heq x⟩

/-- Distinct stages, ending exactly at the first vector covering k. -/
theorem finite_schedule (hm : MonotoneOn H (Set.Ioo (0 : ℝ) 1)) (k : I → ℕ)
    (hc : ∃ w ∈ Set.Ioo (0 : ℝ) 1, k ≤ H w) :
    ∃ n : ℕ, ∃ s : Schedule (Fin (n + 1)) I H, StrictMono s.level ∧ k ≤ s.level ⊤ ∧
      (∀ j, j ≠ ⊤ → ¬ k ≤ s.level j) ∧ (∀ j, ∃ u ∈ Set.Ioo (0 : ℝ) 1, H u = s.level j) := by
  classical
  obtain ⟨w, hw, hkw⟩ := hc
  obtain ⟨r, hr, hinj, hrep⟩ := representatives hm hw
  have hdom : ∀ t ∈ r, t ∈ Set.Ioo (0 : ℝ) 1 :=
    fun t ht => ⟨(hr t ht).1, (hr t ht).2.trans_lt hw.2⟩
  let good := r.filter (fun t => k ≤ H t)
  have hg : good.Nonempty := by
    obtain ⟨v, hv, he⟩ := hrep w ⟨hw.1, le_rfl⟩
    exact ⟨v, mem_filter.mpr ⟨hv, he.symm ▸ hkw⟩⟩
  let t := good.min' hg
  have ht : t ∈ r ∧ k ≤ H t := mem_filter.mp (min'_mem good hg)
  let prefixSet := r.filter (· ≤ t)
  have htp : t ∈ prefixSet := mem_filter.mpr ⟨ht.1, le_rfl⟩
  have hpos : 0 < prefixSet.card := card_pos.mpr ⟨t, htp⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e := prefixSet.orderIsoOfFin hn
  let a : Fin (n + 1) → ℝ := fun j => (e j).val
  have ha (j) : a j ∈ r ∧ a j ≤ t := mem_filter.mp (e j).property
  have hall (v) (hv : v ∈ prefixSet) : ∃ j, a j = v := by
    obtain ⟨j, hj⟩ := e.surjective ⟨v, hv⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  have hstrict : StrictMono a := fun _ _ hj => e.strictMono hj
  have htop : a ⊤ = t := by
    obtain ⟨j, hj⟩ := hall t htp
    exact le_antisymm (ha _).2 (hj ▸ hstrict.monotone (show j ≤ ⊤ from le_top))
  have hmem (j) := hdom _ (ha j).1
  have hlevels : StrictMono (fun j => H (a j)) := by
    intro i j hij
    refine lt_of_le_of_ne (hm (hmem i) (hmem j) (hstrict hij).le) ?_
    exact fun he => (hstrict hij).ne (hinj (ha i).1 (ha j).1 he)
  have hvis : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (∃ j, H (a j) = H u) ∨ H (a ⊤) ≤ H u := by
    intro u hu
    rw [htop]
    rcases le_total t u with h | h
    · exact Or.inr (hm (hdom _ ht.1) hu h)
    obtain ⟨v, hv, he⟩ := hrep u ⟨hu.1, h.trans (hr t ht.1).2⟩
    rcases le_total t v with hv' | hv'
    · exact Or.inr ((hm (hdom _ ht.1) (hdom _ hv) hv').trans_eq he)
    obtain ⟨j, hj⟩ := hall v (mem_filter.mpr ⟨hv, hv'⟩)
    exact Or.inl ⟨j, (congrArg H hj).trans he⟩
  refine ⟨n, ⟨_, hlevels.monotone, hvis⟩, hlevels, ?_, ?_, fun j => ⟨a j, hmem j, rfl⟩⟩
  · exact ht.2.trans_eq (congrArg H htop.symm)
  · intro j hj hk
    have hlt := hstrict (lt_top_iff_ne_top.mpr hj)
    rw [htop] at hlt
    exact hlt.not_le (min'_le good (a j) (mem_filter.mpr ⟨(ha j).1, hk⟩))

end Enumeration


section Application

variable [Fintype I] (b : Parameters I)

theorem Parameters.share_le_one (i : I) : b.share i ≤ 1 :=
  (single_le_sum (fun j _ => (b.share_pos j).le) (mem_univ i)).trans_eq b.total

/-- Existence on a finite chain, including a genuine probability law.
Every point of the open interval is coupled, including interior breakpoints. -/
theorem Parameters.staircase (k : I → ℕ) :
    ∃ n : ℕ, ∃ s : Schedule (Fin (n + 1)) I b.curve, ∃ p : Law (Fin (n + 1)),
      StrictMono s.level ∧ k ≤ s.level ⊤ ∧ (∀ j, j ≠ ⊤ → ¬ k ≤ s.level j) ∧
      (∀ j i, 0 < s.level j i) ∧
      (∀ j, cdf p.mass j = s.stepQ b.product j) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, s.level (p.rank u) ≤ b.curve u) := by
  obtain ⟨n, s, hs, ht, hf, hv⟩ := finite_schedule b.curve_mono k (b.covers k)
  have hn : ∀ j, 0 ≤ s.stepQ b.product j := by
    intro j
    unfold Schedule.stepQ
    split
    · exact zero_le_one
    · exact (b.product_bounds _).1
  have hm := s.stepQ_mono b.product_mono (fun x => (b.product_bounds x).2)
  let p := ofCDF (s.stepQ b.product) hn hm (by simp [Schedule.stepQ])
  have hp : ∀ j, cdf p.mass j = s.stepQ b.product j := cdf_jump _
  refine ⟨n, s, p, hs, ht, hf, ?_, hp, s.rank_le p (fun j => (hp j).ge) b.product_curve⟩
  intro j i
  obtain ⟨u, hu, he⟩ := hv j
  rw [← he]
  exact b.curve_pos hu i

variable [Fintype J] [LinearOrder J] [OrderTop J] [Fintype C]

/-- Full row inequality with the actual analytic product. At the last
boundary the joint law already gives its full marginal. Earlier boundaries
use only (4), (7) and the allocation, and only on positive columns. -/
theorem Parameters.row_from_boundaries {U : Type*} [Fintype U]
    (m : Law (C × J)) (s : Schedule J I b.curve)
    (channel : J → U → ℝ) (success : C → J → ℝ)
    (demand reserved : C → J → U → ℝ)
    (h4 : ∀ c, 0 < m.column c → ∀ j, j ≠ ⊤ →
      (∑ v, channel j v * demand c j v) * success c j = m.column c)
    (h7 : ∀ c, 0 < m.column c → ∀ j, j ≠ ⊤ →
      cdf (fun i => m.mass (c, i)) j = success c j * ∑ v, channel j v * reserved c j v)
    (halloc : ∀ c, 0 < m.column c → ∀ j, j ≠ ⊤ → ∀ v,
      reserved c j v = b.product (s.level j) * demand c j v)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (k : C → I → ℕ) (hi : FiniteMean a b.curve) :
    (∑ c, ∑ j, m.mass (c, j) * excess a (k c) (s.level j)) ≤ budget a b.curve := by
  refine row_cost m s ?_ b.product_curve ha k hi
  intro c hc j
  by_cases hj : j = ⊤
  · simp [hj, cdf, Schedule.stepQ, Law.column]
  · refine joint_cdf m s c j (success c j) (channel j) (demand c j) (reserved c j)
      (h4 c hc j hj) (h7 c hc j hj) ?_
    intro v
    simpa [Schedule.stepQ, hj] using halloc c hc j hj v

end Application


-- Kernel dependency audit for both directions, the conditioning step,
-- analytic staircase construction, and the final cost theorems.
#print axioms Law.rank_positive
#print axioms zero_share_obstruction
#print axioms Law.integral_rank
#print axioms Law.event_rank
#print axioms Schedule.rank_le
#print axioms Schedule.upper_iff
#print axioms Schedule.goal_bound
#print axioms FiniteMean.integral_zero_goal
#print axioms given_jump
#print axioms conditional_upper
#print axioms conditional_cost
#print axioms column_cost
#print axioms row_cost
#print axioms Parameters.product_curve
#print axioms Parameters.staircase
#print axioms Parameters.row_from_boundaries

end StartRank
end
