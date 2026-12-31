import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite test with one weighted cap

The weight of an accepted cell is measured under the opened law.
First solve the optimization for arbitrary nonnegative weights B, real
gains g bounded above by B, and a nonnegative cap q. Then specialize to
g = B - 2 A, q = 1/2, including the two endpoint characterizations.
-/

noncomputable section
open Finset

namespace RptCap

variable {ι : Type*} [Fintype ι]

/-- Weighted total, with no implicit normalization. -/
def dot (w t : ι → ℝ) : ℝ := ∑ i, w i * t i

def Feasible (B : ι → ℝ) (q : ℝ) (t : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ dot B t ≤ q

/-- Lagrange upper bound at a fixed multiplier. -/
def upper (B g : ι → ℝ) (q τ : ℝ) : ℝ :=
  τ * q + ∑ i, max (g i - τ * B i) 0

/-- The contribution at zero weight is immaterial for ordering.
Lean has x / 0 = 0. Such cells will be explicitly rejected. -/
def score (B g : ι → ℝ) (i : ι) : ℝ := g i / B i

/-- All cells on the boundary use the same fraction p. -/
def threshold (s : ι → ℝ) (τ p : ℝ) (i : ι) : ℝ :=
  if τ < s i then 1 else if s i = τ then p else 0

def above (B s : ι → ℝ) (τ : ℝ) : ℝ :=
  ∑ i, if τ < s i then B i else 0

def tied (B s : ι → ℝ) (τ : ℝ) : ℝ :=
  ∑ i, if s i = τ then B i else 0

section Cut

variable {B s : ι → ℝ} {q τ p : ℝ}

/-- The smallest admissible breakpoint. If it is positive, the strict
tail fits but adding its entire tie would exceed the cap. -/
theorem exists_cut (hB : ∀ i, 0 ≤ B i) (hs : ∀ i, s i ≤ 1) (hq : 0 ≤ q) :
    ∃ τ ∈ Set.Icc (0 : ℝ) 1, above B s τ ≤ q ∧
      (0 < τ → q < above B s τ + tied B s τ) := by
  let points := insert (0 : ℝ) (insert 1 (univ.image s))
  let good := points.filter (fun u => 0 ≤ u ∧ above B s u ≤ q)
  have atOne : above B s 1 = 0 := by
    unfold above
    exact sum_eq_zero fun i _ => if_neg (not_lt.mpr (hs i))
  have oneGood : 1 ∈ good :=
    mem_filter.mpr ⟨by simp [points], zero_le_one, atOne.le.trans hq⟩
  obtain ⟨τ, hτ, least⟩ := exists_min_image good id ⟨1, oneGood⟩
  obtain ⟨_, h0, hfit⟩ := mem_filter.mp hτ
  refine ⟨τ, ⟨h0, least 1 oneGood⟩, hfit, ?_⟩
  intro hpos
  let below := points.filter (fun u => u < τ)
  have hz : 0 ∈ below := mem_filter.mpr ⟨by simp [points], hpos⟩
  obtain ⟨σ, hσ, prev⟩ := exists_max_image below id ⟨0, hz⟩
  obtain ⟨hpt, hlt⟩ := mem_filter.mp hσ
  have hover : q < above B s σ := by
    apply lt_of_not_ge
    intro h
    exact hlt.not_le (least σ (mem_filter.mpr ⟨hpt, prev 0 hz, h⟩))
  apply lt_of_lt_of_le hover
  unfold above tied
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : σ < s i
  · have hge : τ ≤ s i := by
      apply le_of_not_gt
      intro h
      have hmem : s i ∈ points := by
        exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem s (mem_univ i)))
      exact hi.not_le (prev (s i) (mem_filter.mpr ⟨hmem, h⟩))
    rcases hge.eq_or_lt with he | h
    · simp [hi, he]
    · simp [hi, h, h.ne']
  · rw [if_neg hi]
    exact add_nonneg (ite_nonneg (hB i) le_rfl) (ite_nonneg (hB i) le_rfl)

/-- A tie is divisible even when its cells have different weights. -/
theorem threshold_mass (B s : ι → ℝ) (τ p : ℝ) :
    dot B (threshold s τ p) = above B s τ + p * tied B s τ := by
  unfold dot above tied threshold
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy τ (s i) with h | h | h
  · simp [h, h.ne']
  · simp [h, mul_comm]
  · simp [not_lt.mpr h.le, h.ne]

/-- The multiplier pays only for a binding cap. A zero cutoff takes
no tie, even when the remaining budget would allow it. -/
theorem fill_cut (hB : ∀ i, 0 ≤ B i) (hs : ∀ i, s i ≤ 1) (hq : 0 ≤ q) :
    ∃ τ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1,
      (τ = 0 → p = 0) ∧ dot B (threshold s τ p) ≤ q ∧
      τ * dot B (threshold s τ p) = τ * q := by
  obtain ⟨τ, hτ, hfit, hover⟩ := exists_cut hB hs hq
  refine ⟨τ, hτ, ?_⟩
  rcases hτ.1.eq_or_lt with he | hp
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl, ?_, ?_⟩
    · simpa [threshold_mass] using hfit
    · rw [← he, zero_mul, zero_mul]
  have hfull := hover hp
  have ht : 0 < tied B s τ := by linarith
  let p := (q - above B s τ) / tied B s τ
  have hmass : dot B (threshold s τ p) = q := by
    rw [threshold_mass, show p * tied B s τ = q - above B s τ from
      div_mul_cancel₀ _ ht.ne']
    exact add_sub_cancel _ _
  refine ⟨p, ⟨div_nonneg (sub_nonneg.mpr hfit) ht.le, ?_⟩,
    fun h => (hp.ne' h).elim, hmass.le, by rw [hmass]⟩
  exact (div_le_iff ht).mpr (by linarith)

end Cut

section Duality

variable {B g t : ι → ℝ} {q τ p : ℝ}

theorem dot_split (B g t : ι → ℝ) (τ : ℝ) :
    dot g t = τ * dot B t + ∑ i, (g i - τ * B i) * t i := by
  unfold dot
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Every nonnegative multiplier gives a bound, regardless of the sign of g. -/
theorem weak_duality (g : ι → ℝ) (ht : Feasible B q t) (hτ : 0 ≤ τ) :
    dot g t ≤ upper B g q τ := by
  rw [dot_split B g t τ]
  apply add_le_add (mul_le_mul_of_nonneg_left ht.2 hτ)
  refine sum_le_sum fun i _ => ?_
  obtain ⟨hl, hu⟩ := ht.1 i
  rcases le_total (g i - τ * B i) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hl).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_right h hu).trans (le_max_left _ _)

/-- A zero weight or nonpositive gain never calls for acceptance. -/
theorem threshold_reject (hB : ∀ i, 0 ≤ B i)
    (hτ : 0 ≤ τ) (hz : τ = 0 → p = 0) (i : ι) (hi : g i ≤ 0) :
    threshold (score B g) τ p i = 0 := by
  have hs : score B g i ≤ 0 := div_nonpos_of_nonpos_of_nonneg hi (hB i)
  unfold threshold
  rw [if_neg (not_lt.mpr (hs.trans hτ))]
  split
  · next he => exact hz (le_antisymm (he ▸ hs) hτ)
  · rfl

/-- At a tie the residual is exactly zero, so any fraction is tight. -/
theorem threshold_residual (hB : ∀ i, 0 ≤ B i) (hg : ∀ i, g i ≤ B i)
    (hτ : 0 ≤ τ) (hz : τ = 0 → p = 0) (i : ι) :
    (g i - τ * B i) * threshold (score B g) τ p i = max (g i - τ * B i) 0 := by
  rcases (hB i).eq_or_lt with h | h
  · have hn := (hg i).trans h.ge
    rw [threshold_reject hB hτ hz i hn, ← h, mul_zero, mul_zero, sub_zero,
      max_eq_right hn]
  unfold threshold score
  rcases lt_trichotomy τ (g i / B i) with hl | he | hr
  · rw [if_pos hl, mul_one, max_eq_left (sub_nonneg.mpr ((lt_div_iff h).mp hl).le)]
  · rw [he, div_mul_cancel₀ _ h.ne', sub_self, zero_mul, max_self]
  · have hn := (div_le_iff h).mp hr.le
    rw [if_neg (not_lt.mpr hr.le), if_neg hr.ne, mul_zero, max_eq_right (sub_nonpos.mpr hn)]

/-- A primal and a dual witness for every finite alphabet. The common
fraction is zero at cutoff zero, including on all zero-weight cells. -/
theorem tight_threshold (hB : ∀ i, 0 ≤ B i) (hg : ∀ i, g i ≤ B i) (hq : 0 ≤ q) :
    ∃ τ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1,
      let t := threshold (score B g) τ p
      Feasible B q t ∧ (∀ i, g i ≤ 0 → t i = 0) ∧
      τ * dot B t = τ * q ∧ dot g t = upper B g q τ := by
  have hs : ∀ i, score B g i ≤ 1 := by
    intro i
    rcases (hB i).eq_or_lt with h | h
    · simp [score, ← h]
    · exact (div_le_iff h).mpr (by simpa using hg i)
  obtain ⟨τ, hτ, p, hp, hz, hfit, hbind⟩ := fill_cut hB hs hq
  refine ⟨τ, hτ, p, hp, ⟨?_, hfit⟩, threshold_reject hB hτ.1 hz, hbind, ?_⟩
  · intro i
    unfold threshold
    split
    · exact ⟨zero_le_one, le_rfl⟩
    · split
      · exact hp
      · exact ⟨le_rfl, zero_le_one⟩
  · rw [dot_split B g _ τ, hbind]
    exact congrArg (τ * q + ·) (sum_congr rfl fun i _ => threshold_residual hB hg hτ.1 hz i)

/-- Values of all tests, independent of the threshold construction. -/
def gains (B g : ι → ℝ) (q : ℝ) : Set ℝ :=
  {x | ∃ t, Feasible B q t ∧ dot g t = x}

/-- The optimum is attained on both sides with the same value. -/
theorem finite_cap_duality (hB : ∀ i, 0 ≤ B i) (hg : ∀ i, g i ≤ B i) (hq : 0 ≤ q) :
    IsGreatest (gains B g q) (sSup (gains B g q)) ∧
    IsLeast (upper B g q '' Set.Icc 0 1) (sSup (gains B g q)) := by
  obtain ⟨τ, hτ, p, _, ht, _, _, he⟩ := tight_threshold hB hg hq
  let t := threshold (score B g) τ p
  have hmax : IsGreatest (gains B g q) (dot g t) := by
    refine ⟨⟨t, ht, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (weak_duality g hu hτ.1).trans he.ge
  rw [hmax.csSup_eq]
  refine ⟨hmax, ⟨τ, hτ, he.symm⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact weak_duality g ht hu.1

end Duality

/-! ## The two report laws -/

/-- Gain per cell when folded acceptances are charged twice. -/
def gain (A B : ι → ℝ) (i : ι) : ℝ := B i - 2 * A i

/-- The supremum is taken over all randomized tests. -/
def J (A B : ι → ℝ) : ℝ := sSup (gains B (gain A B) (1 / 2))

def alpha (A B : ι → ℝ) : ℝ := 2 + 2 * J A B

/-- Price in the one-draw upper bound. -/
def price (A B : ι → ℝ) (τ : ℝ) : ℝ :=
  2 + τ + 2 * ∑ i, max ((1 - τ) * B i - 2 * A i) 0

section Report

variable {A B t : ι → ℝ} {τ : ℝ}

theorem gain_le_weight (B : ι → ℝ) (hA : ∀ i, 0 ≤ A i) :
    ∀ i, gain A B i ≤ B i :=
  fun i => sub_le_self _ (by linarith [hA i])

theorem score_formula (A B : ι → ℝ) (i : ι) (hi : 0 < B i) :
    score B (gain A B) i = 1 - 2 * A i / B i := by
  rw [score, gain, sub_div, div_self hi.ne']

theorem price_eq_upper (A B : ι → ℝ) (τ : ℝ) :
    price A B τ = 2 + 2 * upper B (gain A B) (1 / 2) τ := by
  have h : ∀ i, (1 - τ) * B i - 2 * A i = gain A B i - τ * B i :=
    fun i => by unfold gain; ring
  simp only [price, upper, h]
  ring

theorem report_weak (A : ι → ℝ) (ht : Feasible B (1 / 2) t) (hτ : 0 ≤ τ) :
    2 + 2 * dot (gain A B) t ≤ price A B τ := by
  rw [price_eq_upper]
  linarith only [weak_duality (gain A B) ht hτ]

/-- Both extrema are attained. No probability normalization is needed
for this identity, only entrywise nonnegativity. -/
theorem report_duality (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    IsGreatest (gains B (gain A B) (1 / 2)) (J A B) ∧
    IsLeast (price A B '' Set.Icc 0 1) (alpha A B) := by
  obtain ⟨hmax, hmin⟩ := finite_cap_duality hB (gain_le_weight B hA)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  obtain ⟨τ, hτ, he⟩ := hmin.1
  refine ⟨hmax, ⟨τ, hτ, ?_⟩, ?_⟩
  · rw [price_eq_upper, he]
    rfl
  · rintro _ ⟨u, hu, rfl⟩
    have h : J A B ≤ upper B (gain A B) (1 / 2) u := hmin.2 ⟨u, hu, rfl⟩
    rw [price_eq_upper, alpha]
    linarith only [h]

/-- The report formula with independent definitions on the two sides. -/
theorem report_minmax (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    2 + 2 * sSup {x | ∃ t : ι → ℝ,
      ((∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ (∑ i, B i * t i) ≤ 1 / 2) ∧
      (∑ i, (B i - 2 * A i) * t i) = x}
      = sInf ((fun τ : ℝ => 2 + τ + 2 * ∑ i, max ((1 - τ) * B i - 2 * A i) 0)
          '' Set.Icc 0 1) :=
  (report_duality hA hB).2.csInf_eq.symm

/-- The lower bound can use a maximizer supported on B > 2 A.
The associated threshold realizes the price on the upper side. -/
theorem report_witness (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    ∃ τ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1,
      let t := threshold (score B (gain A B)) τ p
      Feasible B (1 / 2) t ∧ (∀ i, B i ≤ 2 * A i → t i = 0) ∧
      τ * dot B t = τ * (1 / 2) ∧
      dot (gain A B) t = J A B ∧ price A B τ = alpha A B := by
  obtain ⟨τ, hτ, p, hp, ht, hz, hbind, he⟩ :=
    tight_threshold hB (gain_le_weight B hA) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  let t := threshold (score B (gain A B)) τ p
  obtain ⟨hmax, hmin⟩ := report_duality hA hB
  have hlow : dot (gain A B) t ≤ J A B := hmax.2 ⟨t, ht, rfl⟩
  have hhigh : alpha A B ≤ price A B τ := hmin.2 ⟨τ, hτ, rfl⟩
  have htight : price A B τ = 2 + 2 * dot (gain A B) t := by rw [price_eq_upper, he]
  unfold alpha at hhigh
  have hj : dot (gain A B) t = J A B := by linarith only [hlow, hhigh, htight]
  exact ⟨τ, hτ, p, hp, ht, fun i hi => hz i (sub_nonpos.mpr hi), hbind, hj,
    by rw [htight, hj]; rfl⟩

end Report

/-! ## Sharp endpoints -/

/-- Opened mass carried by reports impossible when folded. -/
def exclusive (A B : ι → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => A i = 0), B i

section Endpoints

variable {A B : ι → ℝ}

theorem gain_total (A B t : ι → ℝ) :
    dot (gain A B) t = dot B t - 2 * dot A t := by
  unfold dot gain
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem alpha_bounds (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    alpha A B ∈ Set.Icc (2 : ℝ) 3 := by
  have hmax := (report_duality hA hB).1
  have hzero : 0 ≤ J A B := by
    apply hmax.2
    exact ⟨fun _ => 0, ⟨fun _ => ⟨le_rfl, zero_le_one⟩, by simp [dot]⟩, by simp [dot]⟩
  obtain ⟨t, ht, he⟩ := hmax.1
  have hn : 0 ≤ dot A t := sum_nonneg fun i _ => mul_nonneg (hA i) (ht.1 i).1
  rw [gain_total] at he
  unfold alpha
  constructor <;> linarith only [hzero, ht.2, hn, he]

/-- Any cell with strictly positive gain raises the price, however
small its opened mass. The cap is positive. -/
theorem alpha_eq_two_iff (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    alpha A B = 2 ↔ ∀ i, B i ≤ 2 * A i := by
  have hmin := (report_duality hA hB).2
  constructor
  · intro he
    obtain ⟨τ, hτ, hprice⟩ := hmin.1
    rw [price, he] at hprice
    let f := fun i => max ((1 - τ) * B i - 2 * A i) 0
    have hf : ∀ i ∈ univ, 0 ≤ f i := fun _ _ => le_max_right _ _
    have hn : 0 ≤ ∑ i, f i := sum_nonneg hf
    change 2 + τ + 2 * (∑ i, f i) = 2 at hprice
    have hz : τ = 0 := by linarith only [hτ.1, hn, hprice]
    have hsum : ∑ i, f i = 0 := by linarith only [hz, hprice]
    intro i
    have hcell := (sum_eq_zero_iff_of_nonneg hf).mp hsum i (mem_univ i)
    have hle : (1 - τ) * B i - 2 * A i ≤ 0 := (le_max_left _ _).trans hcell.le
    rw [hz, sub_zero, one_mul] at hle
    exact sub_nonpos.mp hle
  · intro h
    have hp : price A B 0 = 2 := by
      simp [price, fun i => max_eq_right (sub_nonpos.mpr (h i))]
    exact le_antisymm (hmin.2 ⟨0, ⟨le_rfl, zero_le_one⟩, hp⟩) (alpha_bounds hA hB).1

/-- At the upper endpoint every accepted unit must be free of folded mass.
Conversely, the exclusive cells alone force every dual price to be at least 3. -/
theorem alpha_eq_three_iff (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    alpha A B = 3 ↔ 1 / 2 ≤ exclusive A B := by
  obtain ⟨hmax, hmin⟩ := report_duality hA hB
  constructor
  · intro he
    obtain ⟨t, ht, hj⟩ := hmax.1
    rw [gain_total] at hj
    unfold alpha at he
    have hp : ∀ i ∈ univ, 0 ≤ A i * t i := fun i _ => mul_nonneg (hA i) (ht.1 i).1
    have hn : 0 ≤ dot A t := sum_nonneg hp
    have hz : dot A t = 0 := by linarith only [he, ht.2, hj, hn]
    have hfull : 1 / 2 ≤ dot B t := by linarith only [he, hj, hz]
    apply hfull.trans
    rw [exclusive, sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : A i = 0
    · rw [if_pos hi]
      exact mul_le_of_le_one_right (hB i) (ht.1 i).2
    · have hi0 := (sum_eq_zero_iff_of_nonneg hp).mp hz i (mem_univ i)
      rw [if_neg hi, (mul_eq_zero.mp hi0).resolve_left hi, mul_zero]
  · intro hmass
    obtain ⟨τ, hτ, he⟩ := hmin.1
    have hl : (1 - τ) * exclusive A B ≤ ∑ i, max ((1 - τ) * B i - 2 * A i) 0 := by
      rw [exclusive, sum_filter, mul_sum]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : A i = 0
      · rw [if_pos hi, hi, mul_zero, sub_zero]
        exact le_max_left _ _
      · rw [if_neg hi, mul_zero]
        exact le_max_right _ _
    have hb := mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hτ.2)
    apply le_antisymm (alpha_bounds hA hB).2
    rw [← he, price]
    linarith only [hl, hb]

end Endpoints

/-! ## Substitution in the two price calculations -/

/-- The factor multiplying l d in the cell switch mass. -/
def kappa (A B : ι → ℝ) (i : ι) : ℝ :=
  if 0 < B i then max (1 - A i / B i) 0 else 0

section Substitution

variable {A B t : ι → ℝ} {τ : ℝ}

theorem kappa_mass (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (i : ι) :
    B i * kappa A B i = max (B i - A i) 0 := by
  unfold kappa
  rcases (hB i).eq_or_lt with h | h
  · rw [← h, zero_mul, max_eq_right (sub_nonpos.mpr (hA i))]
  · rw [if_pos h, mul_max_of_nonneg _ _ h.le, mul_zero, mul_sub, mul_one,
      mul_div_cancel₀ _ h.ne']

theorem cell_price (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hτ : 0 ≤ τ) (i : ι) :
    B i * max (2 + τ) (4 * kappa A B i - τ) =
      (2 + τ) * B i + 2 * max ((1 - τ) * B i - 2 * A i) 0 := by
  have h := kappa_mass hA hB i
  rw [mul_max_of_nonneg _ _ (hB i)]
  rcases le_total (B i) (A i) with hba | hab
  · rw [max_eq_right (sub_nonpos.mpr hba)] at h
    have hprod := mul_nonneg hτ (hB i)
    rw [max_eq_left (by linarith only [h, hprod, hB i]),
        max_eq_right (by linarith only [hprod, hba, hB i])]
    ring
  · rw [max_eq_left (sub_nonneg.mpr hab)] at h
    rcases le_total ((1 - τ) * B i - 2 * A i) 0 with hn | hp
    · rw [max_eq_right hn, max_eq_left (by linarith only [hn, h])]
      ring
    · rw [max_eq_left hp, max_eq_right (by linarith only [hp, h])]
      linarith only [h]

/-- Normalization of B enters precisely when summing the constant term. -/
theorem opened_price (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hunit : ∑ i, B i = 1) (hτ : 0 ≤ τ) :
    (∑ i, B i * max (2 + τ) (4 * kappa A B i - τ)) = price A B τ := by
  simp only [cell_price hA hB hτ, sum_add_distrib, ← mul_sum, hunit, mul_one, price]

/-- In the lower bound the supported test removes the positive part
from every cell that actually contributes to L. -/
theorem selected_mass (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hs : ∀ i, B i ≤ 2 * A i → t i = 0) (l d : ℝ) :
    (∑ i, t i * B i * (l * d * kappa A B i)) =
      l * d * dot (fun i => B i - A i) t := by
  unfold dot
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : B i ≤ 2 * A i
  · simp [hs i hi]
  · have hba : A i ≤ B i := by linarith only [hi, hA i]
    have h := kappa_mass hA hB i
    rw [max_eq_left (sub_nonneg.mpr hba)] at h
    calc
      _ = l * d * ((B i * kappa A B i) * t i) := by ring
      _ = _ := by rw [h]

/-- With r = B t and e = (B - A) t, the same coefficient is 2 - 2 r + 4 e. -/
theorem selected_price (hj : dot (gain A B) t = J A B) :
    alpha A B = 2 - 2 * dot B t + 4 * dot (fun i => B i - A i) t := by
  have h : dot (fun i => B i - A i) t = dot B t - dot A t := by
    simp only [dot, sub_mul, sum_sub_distrib]
  rw [alpha, ← hj, gain_total, h]
  ring

end Substitution

/-! ## Prices selected using an earlier history

Here the *same* weights w average the two report laws, and A and B
are fixed at each history. The cap is imposed only in the aggregate.
-/

section Histories

variable {H : Type*} [Fintype H] {w : H → ℝ} {A B : ι → ℝ}

theorem dot_const (hw : ∑ h, w h = 1) (c : ℝ) : dot w (fun _ => c) = c := by
  rw [dot, ← sum_mul, hw, one_mul]

theorem dot_average (w : H → ℝ) (g : ι → ℝ) (T : H → ι → ℝ) :
    dot w (fun h => dot g (T h)) = dot g (fun i => dot w (fun h => T h i)) := by
  simp only [dot, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- With common history weights, even the pooled cap suffices. Allowing
the dual price to vary by history cannot lower its average either. -/
theorem history_duality (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hw : ∀ h, 0 ≤ w h) (hu : ∑ h, w h = 1) :
    IsGreatest {x | ∃ T : H → ι → ℝ, (∀ h i, 0 ≤ T h i ∧ T h i ≤ 1) ∧
      dot w (fun h => dot B (T h)) ≤ 1 / 2 ∧
      dot w (fun h => dot (gain A B) (T h)) = x} (J A B) ∧
    IsLeast {x | ∃ u : H → ℝ, (∀ h, u h ∈ Set.Icc (0 : ℝ) 1) ∧
      dot w (fun h => price A B (u h)) = x} (alpha A B) := by
  obtain ⟨hmax, hmin⟩ := report_duality hA hB
  constructor
  · constructor
    · obtain ⟨t, ht, he⟩ := hmax.1
      exact ⟨fun _ => t, fun _ => ht.1, (dot_const hu _).le.trans ht.2,
        (dot_const hu _).trans he⟩
    · rintro _ ⟨T, hT, hcap, rfl⟩
      rw [dot_average] at hcap ⊢
      apply hmax.2
      refine ⟨fun i => dot w (fun h => T h i), ⟨?_, hcap⟩, rfl⟩
      intro i
      constructor
      · exact sum_nonneg fun h _ => mul_nonneg (hw h) (hT h i).1
      · exact (sum_le_sum fun h _ => mul_le_of_le_one_right (hw h) (hT h i).2).trans hu.le
  · constructor
    · obtain ⟨τ, hτ, he⟩ := hmin.1
      exact ⟨fun _ => τ, fun _ => hτ, (dot_const hu _).trans he⟩
    · rintro _ ⟨u, hu', rfl⟩
      apply (dot_const hu (alpha A B)).ge.trans
      exact sum_le_sum fun h _ =>
        mul_le_mul_of_nonneg_left (hmin.2 ⟨u h, hu' h, rfl⟩) (hw h)

/-- A counterexample to pooling different history laws. A bit recording
the flag makes the joint laws disjoint even with an identical fresh report. -/
theorem revealing_history (W : ι → ℝ) (hn : ∀ i, 0 ≤ W i) (hu : ∑ i, W i = 1) :
    alpha W W = 2 ∧
    alpha (fun z : Bool × ι => if z.1 then 0 else W z.2)
          (fun z : Bool × ι => if z.1 then W z.2 else 0) = 3 := by
  refine ⟨(alpha_eq_two_iff hn hn).mpr fun i => by linarith [hn i], ?_⟩
  refine (alpha_eq_three_iff ?_ ?_).mpr ?_
  · exact fun z => ite_nonneg le_rfl (hn z.2)
  · exact fun z => ite_nonneg (hn z.2) le_rfl
  simp [exclusive, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, hu]
  norm_num

end Histories

/-! ## A deterministic test misses the optimum on the binary light -/

/-- In the report's first example every maximizer has to randomize
on the cell of opened mass 3/4. True denotes that cell. -/
theorem binary_light :
    let A := fun i : Bool => if i then (1 : ℝ) / 4 else 3 / 4
    let B := fun i : Bool => if i then (3 : ℝ) / 4 else 1 / 4
    alpha A B = 7 / 3 ∧
      ∀ t, Feasible B (1 / 2) t →
        (dot (gain A B) t = J A B ↔ t true = 2 / 3 ∧ t false = 0) := by
  intro A B
  have hA : ∀ i, 0 ≤ A i := by intro i; cases i <;> norm_num [A]
  have hB : ∀ i, 0 ≤ B i := by intro i; cases i <;> norm_num [B]
  obtain ⟨hmax, hmin⟩ := report_duality hA hB
  let s := fun i : Bool => if i then (2 : ℝ) / 3 else 0
  have hlow : 1 / 6 ≤ J A B := by
    apply hmax.2
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · intro i
      cases i <;> norm_num [s]
    · norm_num [dot, Fintype.sum_bool, s, B]
    · norm_num [dot, gain, Fintype.sum_bool, s, A, B]
  have hhigh : alpha A B ≤ 7 / 3 := by
    apply hmin.2
    refine ⟨1 / 3, by norm_num [Set.mem_Icc], ?_⟩
    norm_num [price, A, B, Fintype.sum_bool, max_def]
  unfold alpha at hhigh ⊢
  have hj : J A B = 1 / 6 := by linarith only [hlow, hhigh]
  refine ⟨by linarith only [hj], ?_⟩
  intro t ht
  have hcap := ht.2
  have hn := (ht.1 false).1
  rw [hj]
  norm_num [dot, gain, A, B, Fintype.sum_bool] at hcap ⊢
  constructor
  · intro he
    constructor <;> linarith only [he, hn, hcap]
  · rintro ⟨he, hz⟩
    rw [he, hz]
    norm_num

end RptCap

#print axioms RptCap.exists_cut
#print axioms RptCap.fill_cut
#print axioms RptCap.tight_threshold
#print axioms RptCap.finite_cap_duality
#print axioms RptCap.report_weak
#print axioms RptCap.report_duality
#print axioms RptCap.report_minmax
#print axioms RptCap.report_witness
#print axioms RptCap.alpha_bounds
#print axioms RptCap.alpha_eq_two_iff
#print axioms RptCap.alpha_eq_three_iff
#print axioms RptCap.opened_price
#print axioms RptCap.selected_mass
#print axioms RptCap.selected_price
#print axioms RptCap.history_duality
#print axioms RptCap.revealing_history
#print axioms RptCap.binary_light
