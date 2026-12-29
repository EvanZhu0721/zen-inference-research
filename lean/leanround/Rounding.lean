import Mathlib.MeasureTheory.Integral.Periodic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith

/-!
# One shift for a preferred-first depth-first order

The two endpoint conventions differ on ties. All pointwise claims below specify
which convention they use. Coordinates, shifts and masses are real.
-/

noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal

namespace Zen.Rounding

/-- The endpoint owned by each interval. -/
inductive Side where
  | left
  | right

namespace Side

/-- Has the coordinate crossed a cut? -/
def past : Side → ℝ → ℝ → Prop
  | left, a, x => a ≤ x
  | right, a, x => a < x

def band (d : Side) (a n : ℝ) : Set ℝ :=
  {x | d.past a x ∧ ¬ d.past (a + n) x}

variable (d : Side) {a b c n x u : ℝ}

theorem left_band (a n : ℝ) : left.band a n = Ico a (a + n) := by
  ext x
  simp [band, past]

theorem right_band (a n : ℝ) : right.band a n = Ioc a (a + n) := by
  ext x
  simp [band, past]

theorem past_mono (hab : a ≤ b) (h : d.past b x) : d.past a x := by
  cases d
  · exact le_trans hab h
  · exact lt_of_le_of_lt hab h

theorem band_subset (ha : a ≤ b) (hc : b + c ≤ a + n) :
    d.band b c ⊆ d.band a n :=
  fun _ h => ⟨d.past_mono ha h.1, fun he => h.2 (d.past_mono hc he)⟩

/-- Choose the unique representative modulo one in the specified unit interval. -/
def wrap : Side → ℝ → ℝ
  | left, x => Int.fract x
  | right, x => 1 - Int.fract (-x)

def phase (a u : ℝ) := d.wrap (u - a)

theorem wrap_mem (x : ℝ) : d.wrap x ∈ d.band 0 1 := by
  cases d
  · simpa [left_band, wrap] using And.intro (Int.fract_nonneg x) (Int.fract_lt_one x)
  · simp only [right_band, wrap, mem_Ioc, zero_add]
    constructor <;> linarith [Int.fract_nonneg (-x), Int.fract_lt_one (-x)]

theorem wrap_id (h : x ∈ d.band 0 1) : d.wrap x = x := by
  cases d
  · exact Int.fract_eq_self.mpr (by simpa [left_band] using h)
  · simp [right_band] at h
    have he : Int.fract (-x) = 1 - x := by
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith, by linarith, -1, ?_⟩
      push_cast
      linarith
    simp [wrap, he]

theorem wrap_periodic : Function.Periodic d.wrap 1 := by
  intro y
  cases d
  · exact Int.fract_add_one y
  · simp only [wrap, show -(y + 1) = -y - 1 by linarith, Int.fract_sub_one]

theorem measurable_wrap : Measurable d.wrap := by
  cases d
  · exact measurable_fract
  · exact measurable_const.sub measurable_id.neg.fract

theorem phase_mem (a u : ℝ) : d.phase a u ∈ d.band 0 1 := d.wrap_mem _

/-- Integer number of steps from the global origin of the grid to the first
local point, including the extension of the grid beyond the root. -/
def base : Side → ℝ → ℝ → ℤ
  | left, a, u => -⌊u - a⌋
  | right, a, u => ⌊-(u - a)⌋ + 1

theorem first_eq (a u : ℝ) : a + d.phase a u = u + d.base a u := by
  cases d <;> simp only [phase, wrap, base, Int.fract] <;> push_cast <;> linarith


/-- The continuous uniform law. Its mass is one. -/
def uniform : Measure ℝ := volume.restrict (Ioo 0 1)

theorem uniform_total : uniform univ = 1 := by
  simp [uniform, Real.volume_Ioo]

private theorem periodic_measure {S : Set ℝ} (hs : MeasurableSet S)
    (hp : Function.Periodic (S.indicator (1 : ℝ → ℝ≥0∞)) 1) (b : ℝ) :
    volume (S ∩ Ioc b (b + 1)) = volume (S ∩ Ioc 0 1) := by
  haveI : VAddInvariantMeasure (AddSubgroup.zmultiples (1 : ℝ)) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  have h := (isAddFundamentalDomain_Ioc (T := 1) zero_lt_one b volume).setLIntegral_eq
    (isAddFundamentalDomain_Ioc zero_lt_one 0 volume) _ hp.map_vadd_zmultiples
  simpa only [lintegral_indicator_one hs, Measure.restrict_apply hs, zero_add] using h

/-- A chain's local phase is uniform. No joint independence claim is needed. -/
theorem phase_uniform (a : ℝ) : MeasurePreserving (d.phase a) uniform uniform := by
  have hm : Measurable (d.phase a) :=
    d.measurable_wrap.comp (measurable_id.sub measurable_const)
  refine ⟨hm, ?_⟩
  ext S hs
  have pre : (fun x => x + a) ⁻¹' (d.phase a ⁻¹' S ∩ Ioc 0 1) =
      d.wrap ⁻¹' S ∩ Ioc (-a) (-a + 1) := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_Ioc, phase, add_sub_cancel_right]
    exact and_congr_right fun _ => and_congr (by constructor <;> intro <;> linarith)
      (by constructor <;> intro <;> linarith)
  have per : Function.Periodic ((d.wrap ⁻¹' S).indicator (1 : ℝ → ℝ≥0∞)) 1 := by
    intro x
    have hx : x + 1 ∈ d.wrap ⁻¹' S ↔ x ∈ d.wrap ⁻¹' S := by
      simp only [mem_preimage, d.wrap_periodic x]
    by_cases h : x ∈ d.wrap ⁻¹' S
    · rw [indicator_of_mem (hx.mpr h), indicator_of_mem h]
      rfl
    · rw [indicator_of_not_mem (mt hx.mp h), indicator_of_not_mem h]
  rw [Measure.map_apply hm hs, uniform, restrict_Ioo_eq_restrict_Ioc,
    Measure.restrict_apply (hm hs), ← measure_preimage_add_right volume a, pre,
    periodic_measure (d.measurable_wrap hs) per, ← Measure.restrict_apply (d.measurable_wrap hs),
    ← restrict_Ioo_eq_restrict_Ioc, Measure.restrict_apply (d.measurable_wrap hs),
    Measure.restrict_apply hs]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage]
  refine and_congr_left fun hx => ?_
  have hmem : x ∈ d.band 0 1 := by
    cases d
    · simpa [left_band] using And.intro hx.1.le hx.2
    · simpa [right_band] using And.intro hx.1 hx.2.le
  rw [d.wrap_id hmem]

theorem phase_ne_ae (a b : ℝ) : ∀ᵐ u ∂uniform, d.phase a u ≠ b := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  change uniform (d.phase a ⁻¹' {b}) = 0
  rw [(d.phase_uniform a).measure_preimage (measurableSet_singleton b).nullMeasurableSet]
  unfold uniform
  exact measure_singleton b

open scoped Classical

/-- Finite positions of the m labelled marks. -/
def grid (m : ℕ) (origin : ℝ) : Finset ℝ :=
  Finset.univ.image fun k : Fin m => origin + (k.val : ℝ)

theorem point_injective (m : ℕ) (origin : ℝ) :
    Function.Injective (fun k : Fin m => origin + (k.val : ℝ)) := by
  intro j k h
  exact Fin.ext (Nat.cast_injective (add_left_cancel h))

theorem grid_card (m : ℕ) (origin : ℝ) : (grid m origin).card = m := by
  rw [grid, Finset.card_image_of_injective _ (point_injective m origin)]
  simp

theorem grid_mem {m : ℕ} {o x : ℝ} :
    x ∈ grid m o ↔ ∃ k : Fin m, o + (k.val : ℝ) = x := by
  simp [grid]

def hits (m : ℕ) (u a n : ℝ) : Finset ℝ :=
  (grid m u).filter (· ∈ d.band a n)

variable {m : ℕ}

theorem mem_hits : x ∈ d.hits m u a n ↔ x ∈ grid m u ∧ x ∈ d.band a n :=
  Finset.mem_filter

private theorem int_cut (hu : u ∈ d.band 0 1) (a : ℝ) (z k : ℤ) :
    d.past (a + k) (a + u + z) ↔ k ≤ z := by
  by_cases h : k ≤ z
  · have h' : (k : ℝ) ≤ z := by exact_mod_cast h
    rw [iff_true_intro h, iff_true]
    cases d <;> simp [past, band] at hu ⊢ <;> linarith
  · have h' : (z : ℝ) + 1 ≤ k := by exact_mod_cast (show z + 1 ≤ k by omega)
    rw [iff_false_intro h, iff_false]
    cases d <;> simp [past, band] at hu ⊢ <;> linarith

/-- A unit phase puts exactly the integer translates indexed 0 through m−1
inside a length-m band, for either boundary rule. -/
theorem int_mem (hu : u ∈ d.band 0 1) (a : ℝ) (m : ℕ) (z : ℤ) :
    a + u + z ∈ d.band a m ↔ 0 ≤ z ∧ z < (m : ℤ) := by
  have h₀ := d.int_cut hu a z 0
  have h₁ := d.int_cut hu a z (m : ℤ)
  simp only [Int.cast_zero, add_zero, Int.cast_natCast] at h₀ h₁
  simp only [band, mem_setOf_eq, h₀, h₁, not_le]

theorem grid_iff (hu : u ∈ d.band 0 1) (a : ℝ) :
    x ∈ grid m (a + u) ↔ x ∈ d.band a m ∧ ∃ z : ℤ, a + u + z = x := by
  rw [grid_mem]
  constructor
  · rintro ⟨k, rfl⟩
    have hk := (d.int_mem hu a m k.val).mpr
      ⟨Int.ofNat_nonneg _, by exact_mod_cast k.isLt⟩
    exact ⟨by simpa using hk, k.val, by simp⟩
  · rintro ⟨h, z, rfl⟩
    obtain ⟨h₀, h₁⟩ := (d.int_mem hu a m z).mp h
    refine ⟨⟨z.toNat, (Int.toNat_lt h₀).mpr h₁⟩, ?_⟩
    simp only
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h₀]

theorem grid_in_root (hu : u ∈ d.band 0 1) (hx : x ∈ grid m u) :
    x ∈ d.band 0 m := by
  rw [← zero_add u] at hx
  exact ((d.grid_iff hu 0).mp hx).1

theorem hits_root (hu : u ∈ d.band 0 1) (m : ℕ) : d.hits m u 0 m = grid m u := by
  ext x
  rw [d.mem_hits]
  exact and_iff_left_of_imp (d.grid_in_root hu)

/-- For *any* nested band, recomputing its hits from the local phase gives
the very same finite set of points, even at a tie or beyond the last point. -/
theorem hits_local (hu : u ∈ d.band 0 1) (ha : 0 ≤ a) (he : a + n ≤ m) :
    d.hits m u a n = d.hits m (a + d.phase a u) a n := by
  ext x
  rw [d.mem_hits, d.mem_hits]
  refine and_congr_left fun hx => ?_
  have hroot : x ∈ d.band 0 m :=
    d.band_subset ha (by simpa using he) hx
  have hlocal : x ∈ d.band a m :=
    d.band_subset le_rfl (by linarith) hx
  conv_lhs => rw [← zero_add u, d.grid_iff hu 0]
  rw [d.grid_iff (d.phase_mem a u) a, and_iff_right hlocal,
    and_iff_right hroot, zero_add, d.first_eq]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z - d.base a u, by push_cast; linarith⟩
  · rintro ⟨z, rfl⟩
    exact ⟨d.base a u + z, by push_cast; linarith⟩

/-- A split means at least one marked point inside and at least one outside. -/
def split (m : ℕ) (u a n : ℝ) : Prop :=
  0 < (d.hits m u a n).card ∧ (d.hits m u a n).card < m

theorem hits_mono (h : d.band a n ⊆ d.band b c) :
    d.hits m u a n ⊆ d.hits m u b c := by
  intro x hx
  rw [d.mem_hits] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

/-- Splits are order-convex in every nested family, independently of preference. -/
theorem split_between {a₁ n₁ a₂ n₂ : ℝ}
    (h₁ : d.band a n ⊆ d.band a₁ n₁) (h₂ : d.band a₂ n₂ ⊆ d.band a n)
    (s₁ : d.split m u a₁ n₁) (s₂ : d.split m u a₂ n₂) : d.split m u a n :=
  ⟨lt_of_lt_of_le s₂.1 (Finset.card_le_card (d.hits_mono h₂)),
   lt_of_le_of_lt (Finset.card_le_card (d.hits_mono h₁)) s₁.2⟩

variable {t : ℝ}

theorem local_hit_iff (ht : t ∈ d.band 0 1) (k : Fin m) :
    a + t + (k.val : ℝ) ∈ d.hits m (a + t) a n ↔ ¬ d.past n (t + k.val) := by
  have hg : a + t + (k.val : ℝ) ∈ grid m (a + t) := grid_mem.mpr ⟨k, rfl⟩
  have hs := ((d.grid_iff ht a).mp hg).1.1
  rw [d.mem_hits, and_iff_right hg]
  simp only [band, mem_setOf_eq, and_iff_right hs]
  cases d <;> simp [past, add_assoc]

private theorem local_split_iff (ht : t ∈ d.band 0 1) (hm : 0 < m) :
    d.split m (a + t) a n ↔ ¬d.past n t ∧ d.past n (t + (m : ℝ) - 1) := by
  let first : Fin m := ⟨0, hm⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  have hlast : t + (last.val : ℝ) = t + m - 1 := by
    simp [last, Nat.cast_sub hm, ← add_sub_assoc]
  have hf := d.local_hit_iff (a := a) (n := n) ht first
  have hl := d.local_hit_iff (a := a) (n := n) ht last
  rw [hlast] at hl
  simp only [first, Nat.cast_zero, add_zero] at hf
  constructor
  · rintro ⟨hp, hc⟩
    constructor
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp hp
      obtain ⟨k, rfl⟩ := grid_mem.mp ((d.mem_hits.mp hy).1)
      have hk := (d.local_hit_iff ht k).mp hy
      cases d <;> simp only [past, not_le, not_lt] at hk ⊢ <;> linarith
    · by_contra he
      have hall : grid m (a + t) ⊆ d.hits m (a + t) a n := by
        intro y hy
        obtain ⟨k, rfl⟩ := grid_mem.mp hy
        apply (d.local_hit_iff ht k).mpr
        have hc' : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
        cases d <;> simp only [past, not_le, not_lt] at he ⊢ <;> linarith
      have hg := Finset.card_le_card hall
      rw [grid_card] at hg
      exact (not_le.mpr hc) hg
  · rintro ⟨hp, he⟩
    refine ⟨Finset.card_pos.mpr ⟨_, hf.mpr hp⟩, ?_⟩
    have hproper : d.hits m (a + t) a n ⊂ grid m (a + t) := by
      refine ⟨fun _ hy => (d.mem_hits.mp hy).1, fun hall => ?_⟩
      exact hl.mp (hall (grid_mem.mpr ⟨last, rfl⟩)) he
    simpa only [grid_card] using Finset.card_lt_card hproper

theorem split_iff (hu : u ∈ d.band 0 1) (hm : 0 < m) (ha : 0 ≤ a) (he : a + n ≤ m) :
    d.split m u a n ↔ ¬d.past n (d.phase a u) ∧ d.past n (d.phase a u + m - 1) := by
  unfold split
  rw [d.hits_local hu ha he]
  exact d.local_split_iff (d.phase_mem a u) hm

theorem left_split_iff (hu : u ∈ left.band 0 1) (hm : 0 < m) (ha : 0 ≤ a) (he : a + n ≤ m) :
    left.split m u a n ↔ left.phase a u < n ∧ n ≤ m - 1 + left.phase a u := by
  rw [left.split_iff hu hm ha he]
  simp only [past, not_le]
  exact and_congr_right fun _ => by constructor <;> intro <;> linarith

theorem right_split_iff (hu : u ∈ right.band 0 1) (hm : 0 < m) (ha : 0 ≤ a) (he : a + n ≤ m) :
    right.split m u a n ↔ right.phase a u ≤ n ∧ n < m - 1 + right.phase a u := by
  rw [right.split_iff hu hm ha he]
  simp only [past, not_lt]
  exact and_congr_right fun _ => by constructor <;> intro <;> linarith

theorem unit_ae : ∀ᵐ u ∂uniform, u ∈ d.band 0 1 := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with u hu
  cases d
  · simpa [left_band] using And.intro hu.1.le hu.2
  · simpa [right_band] using And.intro hu.1 hu.2.le

/-- The strict inequalities of the manuscript hold almost surely. -/
theorem split_ae (hm : 0 < m) (ha : 0 ≤ a) (he : a + n ≤ m) :
    ∀ᵐ u ∂uniform, d.split m u a n ↔
      d.phase a u < n ∧ n < m - 1 + d.phase a u := by
  filter_upwards [d.unit_ae, d.phase_ne_ae a n, d.phase_ne_ae a (n - (m - 1))]
    with u hu h₁ h₂
  rw [d.split_iff hu hm ha he]
  cases d
  · simp only [past, not_le]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by linarith⟩
    exact lt_of_le_of_ne (by linarith) (fun h => h₂ (by linarith))
  · simp only [past, not_lt]
    exact and_congr ⟨fun h => lt_of_le_of_ne h h₁, fun h => h.le⟩ (by constructor <;> intro <;> linarith)

end Side

open Side

variable {ι : Type*} [Fintype ι] {p q r : ι → ℝ} {a t u : ℝ}

def mass (p : ι → ℝ) := ∑ i, p i

/-- The two witnesses express min p < t ≤ max p without choosing extrema. -/
def active (p : ι → ℝ) (t : ℝ) : Prop :=
  (∃ i, p i < t) ∧ ∃ j, t ≤ p j

theorem mass_ge (hp : ∀ i, 0 ≤ p i) (j : ι) : p j ≤ mass p :=
  Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ j)

theorem mass_le (hp : ∀ i, p i ≤ 1) (i : ι) :
    mass p ≤ (Fintype.card ι : ℝ) - 1 + p i := by
  classical
  have hb := Finset.sum_le_card_nsmul (Finset.univ.erase i) p 1 (fun j _ => hp j)
  have hc : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
    mul_one, Nat.cast_sub hc, Nat.cast_one] at hb
  unfold mass
  rw [← Finset.sum_erase_add _ p (Finset.mem_univ i)]
  linarith

theorem active_bounds (h₀ : ∀ i, 0 ≤ p i) (h₁ : ∀ i, p i ≤ 1) (h : active p t) :
    t ≤ mass p ∧ mass p < (Fintype.card ι : ℝ) - 1 + t := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h
  exact ⟨hj.trans (mass_ge h₀ j), lt_of_le_of_lt (mass_le h₁ i) (by linarith)⟩

theorem active_between (hpq : ∀ i, q i ≤ p i) (hqr : ∀ i, r i ≤ q i)
    (hp : active p t) (hr : active r t) : active q t := by
  obtain ⟨i, hi⟩ := hp.1
  obtain ⟨j, hj⟩ := hr.2
  exact ⟨⟨i, lt_of_le_of_lt (hpq i) hi⟩, j, hj.trans (hqr j)⟩

theorem active_split (d : Side) (hu : u ∈ d.band 0 1) (ha : 0 ≤ a)
    (he : a + mass p ≤ Fintype.card ι)
    (h₀ : ∀ i, 0 ≤ p i) (h₁ : ∀ i, p i ≤ 1)
    (h : active p (d.phase a u)) (tie : d = right ∨ d.phase a u ≠ mass p) :
    d.split (Fintype.card ι) u a (mass p) := by
  obtain ⟨i, _⟩ := h.1
  have hm := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  obtain ⟨hl, hr⟩ := active_bounds h₀ h₁ h
  cases d
  · rw [left_split_iff hu hm ha he]
    exact ⟨lt_of_le_of_ne hl (tie.resolve_left (by intro heq; cases heq)), hr.le⟩
  · exact (right_split_iff hu hm ha he).mpr ⟨hl, hr⟩

theorem strict_active_split (d : Side) (hu : u ∈ d.band 0 1) (ha : 0 ≤ a)
    (he : a + mass p ≤ Fintype.card ι)
    (h₀ : ∀ i, 0 ≤ p i) (h₁ : ∀ i, p i ≤ 1)
    (lo : ∃ i, p i < d.phase a u) (hi : ∃ j, d.phase a u < p j) :
    d.split (Fintype.card ι) u a (mass p) := by
  obtain ⟨j, hj⟩ := hi
  exact active_split d hu ha he h₀ h₁ ⟨lo, j, hj.le⟩
    (.inr (ne_of_lt (lt_of_lt_of_le hj (mass_ge h₀ j))))

/-- The non-strict threshold at the maximum cannot be used pointwise with [a,b). -/
theorem left_tie_counterexample :
    ∃ (p : Bool → ℝ) (u : ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ u ∈ Ioo 0 1 ∧
      active p (left.phase 0 u) ∧ ¬ left.split (Fintype.card Bool) u 0 (mass p) := by
  let p : Bool → ℝ := fun b => if b then 1 / 2 else 0
  have hu : (1 / 2 : ℝ) ∈ left.band 0 1 := by norm_num [left_band]
  have ht : left.phase 0 (1 / 2) = 1 / 2 := by simpa [phase] using left.wrap_id hu
  have hn : mass p = 1 / 2 := by norm_num [mass, Fintype.sum_bool, p]
  refine ⟨p, 1 / 2, ?_, by norm_num, ?_, ?_⟩
  · intro i
    cases i <;> norm_num [p]
  · rw [ht]
    exact ⟨⟨false, by norm_num [p]⟩, true, by norm_num [p]⟩
  · rw [hn, left_split_iff hu (by simp) (by norm_num) (by norm_num), ht]
    exact fun h => lt_irrefl _ h.1

/-! ## An ordered tree with no bound on depth or arity

The first child is preferred. A leaf stores its mass for every input.
Only nonnegativity is required until the root is normalized.
-/

inductive Tree (ι : Type*) where
  | leaf (weights : ι → ℝ)
  | fork {k : ℕ} (child : Fin (k + 1) → Tree ι)

namespace Tree

def good : Tree ι → Prop
  | leaf w => ∀ i, 0 ≤ w i
  | fork f => ∀ j, (f j).good

def profile : Tree ι → ι → ℝ
  | leaf w => w
  | fork f => fun i => ∑ j, (f j).profile i

/-- Compute DFS length from the leaves, independently of internal profiles. -/
def width : Tree ι → ℝ
  | leaf w => mass w
  | fork f => ∑ j, (f j).width

variable {T S V : Tree ι} {k : ℕ} {f : Fin (k + 1) → Tree ι}
  {b c x : ℝ} {path tail : List ℕ}

theorem width_eq (T : Tree ι) : T.width = mass T.profile := by
  induction T with
  | leaf _ => rfl
  | fork f ih =>
    simp only [width, ih, profile, mass]
    exact Finset.sum_comm

theorem width_root (h : ∀ i, T.profile i = 1) : T.width = Fintype.card ι := by
  simp [width_eq, mass, h]

theorem profile_nonneg (h : T.good) (i : ι) : 0 ≤ T.profile i := by
  induction T with
  | leaf _ => exact h i
  | fork f ih => exact Finset.sum_nonneg fun j _ => ih j (h j)

theorem width_nonneg (h : T.good) : 0 ≤ T.width := by
  rw [width_eq]
  exact Finset.sum_nonneg fun i _ => profile_nonneg h i

/-- DFS enters child j after all earlier child subtrees have finished. -/
def start (a : ℝ) (f : Fin (k + 1) → Tree ι) (j : Fin (k + 1)) :=
  a + ∑ l ∈ Finset.Iio j, (f l).width

theorem start_first (a : ℝ) (f : Fin (k + 1) → Tree ι) : start a f 0 = a := by
  have h : Finset.Iio (0 : Fin (k + 1)) = ∅ := by
    ext i
    simp [Fin.not_lt_zero]
  simp [start, h]

theorem child_end (a : ℝ) (f : Fin (k + 1) → Tree ι) (j : Fin (k + 1)) :
    start a f j + (f j).width = a + ∑ l ∈ Finset.Iic j, (f l).width := by
  rw [start, add_assoc, Finset.sum_Iio_add_eq_sum_Iic]

theorem child_bounds (h : (fork f).good) (a : ℝ) (j : Fin (k + 1)) :
    a ≤ start a f j ∧ start a f j + (f j).width ≤ a + (fork f).width := by
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => width_nonneg (h l))
  · rw [child_end, width]
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun l _ _ => width_nonneg (h l)))

theorem child_order (h : (fork f).good) (a : ℝ) {i j : Fin (k + 1)} (hij : i < j) :
    start a f i + (f i).width ≤ start a f j := by
  rw [child_end, start]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun l _ _ => width_nonneg (h l))
  exact fun _ hl => Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hl) hij)

/-- Adjacent children meet with no gap. The final child ends at the parent cut. -/
theorem child_next (a : ℝ) (f : Fin (k + 1) → Tree ι) (i : Fin (k + 1)) :
    start a f i + (f i).width = a + (fork f).width ∨
      ∃ j, i < j ∧ start a f i + (f i).width = start a f j := by
  rw [child_end]
  by_cases h : i.val + 1 < k + 1
  · let j : Fin (k + 1) := ⟨i.val + 1, h⟩
    have hset : Finset.Iic i = Finset.Iio j := by
      ext l
      rw [Finset.mem_Iic, Finset.mem_Iio]
      change l.val ≤ i.val ↔ l.val < i.val + 1
      omega
    exact .inr ⟨j, show i.val < i.val + 1 by omega, by rw [start, hset]⟩
  · have hset : Finset.Iic i = Finset.univ := by
      ext l
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      change l.val ≤ i.val
      omega
    exact .inl (by rw [width, hset])

theorem unique_child (d : Side) (h : (fork f).good) (hx : x ∈ d.band a (fork f).width) :
    ∃! j, x ∈ d.band (start a f j) (f j).width := by
  classical
  let s := Finset.univ.filter fun j => d.past (start a f j) x
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [start_first]; exact hx.1⟩⟩
  let i := s.max' hs
  have hi : d.past (start a f i) x := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have he : ¬d.past (start a f i + (f i).width) x := by
    rcases child_next a f i with hlast | ⟨j, hij, hj⟩
    · rw [hlast]
      exact hx.2
    · rw [hj]
      intro hj'
      exact (not_le.mpr hij) (s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩))
  refine ⟨i, ⟨hi, he⟩, fun j hj => ?_⟩
  rcases lt_trichotomy j i with hji | hji | hij
  · exact (hj.2 (d.past_mono (child_order h a hji) hi)).elim
  · exact hji
  · exact (he (d.past_mono (child_order h a hij) hj.1)).elim

/-- Paths disambiguate equal subtrees. Start coordinates are computed at each edge. -/
inductive Visit : Tree ι → ℝ → List ℕ → Tree ι → ℝ → Prop
  | here (T : Tree ι) (a : ℝ) : Visit T a [] T a
  | down {k : ℕ} {f : Fin (k + 1) → Tree ι} {a b : ℝ} {path : List ℕ} {S : Tree ι}
      (j : Fin (k + 1)) (sub : Visit (f j) (start a f j) path S b) :
      Visit (fork f) a (j.val :: path) S b

theorem Visit.bounds (v : Visit T a path S b) (h : T.good) :
    S.good ∧ a ≤ b ∧ b + S.width ≤ a + T.width ∧ ∀ i, S.profile i ≤ T.profile i := by
  induction v with
  | here => exact ⟨h, le_rfl, le_rfl, fun _ => le_rfl⟩
  | @down k f a b _path S j _v ih =>
    obtain ⟨hs, hl, hr, hp⟩ := ih (h j)
    obtain ⟨hl', hr'⟩ := child_bounds h a j
    refine ⟨hs, hl'.trans hl, hr.trans hr', fun i => (hp i).trans ?_⟩
    exact Finset.single_le_sum (fun l _ => profile_nonneg (h l) i) (Finset.mem_univ j)

theorem Visit.nested (v : Visit T a path S b) (h : T.good) (d : Side) :
    d.band b S.width ⊆ d.band a T.width :=
  d.band_subset (v.bounds h).2.1 (v.bounds h).2.2.1

theorem Visit.preferred_start (v : Visit T a path S b) (pref : ∀ j ∈ path, j = 0) :
    b = a := by
  induction v with
  | here => rfl
  | @down k f a b _path _S j _v ih =>
    have hj : j = 0 := Fin.ext (pref _ (List.mem_cons_self _ _))
    rw [ih (fun i hi => pref i (List.mem_cons_of_mem _ hi)), hj, start_first]

theorem Visit.shared_phase (v : Visit T a path S b) (pref : ∀ j ∈ path, j = 0)
    (d : Side) (u : ℝ) : d.phase b u = d.phase a u := by
  rw [v.preferred_start pref]

/-- Membership refers to a leaf occurrence, even when two leaves carry
identical vectors or several empty subtrees share the same cut. -/
def destination (d : Side) (T : Tree ι) (a x : ℝ) (path : List ℕ) : Prop :=
  ∃ w b, Visit T a path (leaf w) b ∧ x ∈ d.band b (mass w)

variable {d : Side}

theorem destination_exists (h : T.good) (hx : x ∈ d.band a T.width) :
    ∃ path, destination d T a x path := by
  induction T generalizing a with
  | leaf w => exact ⟨[], w, a, .here _ _, hx⟩
  | fork f ih =>
    obtain ⟨j, hj, _⟩ := unique_child d h hx
    obtain ⟨path, w, b, v, h'⟩ := ih j (h j) hj
    exact ⟨j.val :: path, w, b, .down j v, h'⟩

/-- A point is in the subtree interval exactly when its destination has
the subtree's address as prefix. -/
theorem Visit.mem_iff_prefix (v : Visit T a path S b) (h : T.good)
    (dest : destination d T a x tail) :
    x ∈ d.band b S.width ↔ path <+: tail := by
  induction v generalizing tail with
  | here =>
    obtain ⟨w, c, vl, hx⟩ := dest
    exact iff_of_true (vl.nested h d hx) (List.nil_prefix _)
  | @down k f a b path S j _v ih =>
    obtain ⟨w, c, vl, hx⟩ := dest
    cases vl with
    | down l sub =>
      have hl := sub.nested (h l) d hx
      have hx' := (Visit.down l sub).nested h d hx
      rw [List.cons_prefix_iff]
      by_cases he : j = l
      · subst l
        rw [and_iff_right rfl]
        exact ih (h j) ⟨w, c, sub, hx⟩
      · constructor
        · intro hs
          have hj := _v.nested (h j) d hs
          exact (he ((unique_child d h hx').unique hj hl)).elim
        · exact fun h' => (he (Fin.ext h'.1)).elim

theorem unique_destination (h : T.good) (hx : x ∈ d.band a T.width) :
    ∃! path, destination d T a x path := by
  obtain ⟨p₀, hp⟩ := destination_exists h hx
  refine ⟨p₀, hp, fun p₁ hq => ?_⟩
  obtain ⟨_, _, v₀, h₀⟩ := hp
  obtain ⟨_, _, v₁, h₁⟩ := hq
  have h₁₀ := (v₁.mem_iff_prefix h ⟨_, _, v₀, h₀⟩).mp h₁
  have h₀₁ := (v₀.mem_iff_prefix h ⟨_, _, v₁, h₁⟩).mp h₀
  exact h₁₀.eq_of_length (h₁₀.length_le.antisymm h₀₁.length_le)

open scoped Classical

/-- One destination per labelled mark. Repeated destinations are allowed. -/
def routes (d : Side) (T : Tree ι) (u : ℝ) (r : Fin (Fintype.card ι) → List ℕ) : Prop :=
  ∀ j, destination d T 0 (u + (j.val : ℝ)) (r j)

theorem unique_routes (h : T.good) (norm : ∀ i, T.profile i = 1) (hu : u ∈ d.band 0 1) :
    ∃! r, routes d T u r := by
  have each (j : Fin (Fintype.card ι)) : ∃! path, destination d T 0 (u + j.val) path := by
    apply unique_destination h
    rw [width_root norm]
    exact d.grid_in_root hu (grid_mem.mpr ⟨j, rfl⟩)
  choose r hr using fun j => (each j).exists
  exact ⟨r, hr, fun s hs => funext fun j => (each j).unique (hs j) (hr j)⟩

def marksBelow {m : ℕ} (r : Fin m → List ℕ) (path : List ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j => path <+: r j

def markedSplit {m : ℕ} (r : Fin m → List ℕ) (path : List ℕ) : Prop :=
  0 < (marksBelow r path).card ∧ (marksBelow r path).card < m

theorem marksBelow_root {m : ℕ} (r : Fin m → List ℕ) : (marksBelow r []).card = m := by
  simp [marksBelow, List.nil_prefix]

variable {route : Fin (Fintype.card ι) → List ℕ}

theorem Visit.count (v : Visit T 0 path S b) (h : T.good) (hr : routes d T u route) :
    (marksBelow route path).card = (d.hits (Fintype.card ι) u b S.width).card := by
  rw [hits, grid, Finset.filter_image,
    Finset.card_image_of_injective _ (point_injective _ u)]
  congr 1
  ext j
  simp only [marksBelow, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (v.mem_iff_prefix h (hr j)).symm

theorem Visit.marked_iff (v : Visit T 0 path S b) (h : T.good) (hr : routes d T u route) :
    markedSplit route path ↔ d.split (Fintype.card ι) u b S.width := by
  rw [markedSplit, v.count h hr, split]

theorem Visit.root_bounds (v : Visit T 0 path S b) (h : T.good)
    (norm : ∀ i, T.profile i = 1) :
    0 ≤ b ∧ b + mass S.profile ≤ Fintype.card ι ∧
      (∀ i, 0 ≤ S.profile i) ∧ (∀ i, S.profile i ≤ 1) := by
  obtain ⟨hg, hl, hr, hp⟩ := v.bounds h
  rw [width_root norm, zero_add, width_eq] at hr
  exact ⟨hl, hr, profile_nonneg hg, fun i => (hp i).trans (norm i).le⟩

/-- With the right endpoint convention there is no exceptional shift. -/
theorem right_rounding (h : T.good) (norm : ∀ i, T.profile i = 1)
    (hu : u ∈ right.band 0 1) :
    ∃! r, routes right T u r ∧
      ∀ path S b, Visit T 0 path S b →
        active S.profile (right.phase b u) → markedSplit r path := by
  obtain ⟨r, hr, hun⟩ := unique_routes h norm hu
  refine ⟨r, ⟨hr, ?_⟩, fun s hs => hun s hs.1⟩
  intro path S b v hact
  obtain ⟨hl, he, h₀, h₁⟩ := v.root_bounds h norm
  rw [v.marked_iff h hr, width_eq]
  exact active_split right hu hl he h₀ h₁ hact (.inl rfl)

/-- Intersect null-set exceptions over occurrences by tree induction.
The space of all possible real-labelled trees need not be countable. -/
theorem visits_ae (P : Tree ι → ℝ → ℝ → Prop) (hp : ∀ S b, ∀ᵐ u ∂uniform, P S b u)
    (T : Tree ι) (a : ℝ) :
    ∀ᵐ u ∂uniform, ∀ path S b, Visit T a path S b → P S b u := by
  induction T generalizing a with
  | leaf w =>
    filter_upwards [hp (leaf w) a] with u hu
    intro path S b v
    cases v
    exact hu
  | fork f ih =>
    have hc := ae_all_iff.mpr fun j => ih j (start a f j)
    filter_upwards [hp (fork f) a, hc] with u hu hu'
    intro path S b v
    cases v with
    | here => exact hu
    | down j sub => exact hu' j _ _ _ sub

/-- A single global shift gives simultaneous strict split tests and covers
all active nodes by actual leaf marks. Applies in particular to [a,b). -/
theorem rounding_ae [Nonempty ι] (d : Side) (h : T.good) (norm : ∀ i, T.profile i = 1) :
    ∀ᵐ u ∂uniform, ∃! r, routes d T u r ∧
      ∀ path S b, Visit T 0 path S b →
        (markedSplit r path ↔ d.phase b u < S.width ∧
          S.width < (Fintype.card ι : ℝ) - 1 + d.phase b u) ∧
        (active S.profile (d.phase b u) → markedSplit r path) := by
  let P := fun (S : Tree ι) (b u : ℝ) =>
    d.phase b u ≠ S.width ∧ (0 ≤ b → b + S.width ≤ Fintype.card ι →
      (d.split (Fintype.card ι) u b S.width ↔ d.phase b u < S.width ∧
        S.width < (Fintype.card ι : ℝ) - 1 + d.phase b u))
  have hp : ∀ S b, ∀ᵐ u ∂uniform, P S b u := by
    intro S b
    by_cases hfit : 0 ≤ b ∧ b + S.width ≤ Fintype.card ι
    · filter_upwards [d.phase_ne_ae b S.width, d.split_ae Fintype.card_pos hfit.1 hfit.2]
        with u hn hs
      exact ⟨hn, fun _ _ => hs⟩
    · filter_upwards [d.phase_ne_ae b S.width] with u hn
      exact ⟨hn, fun hl hr => (hfit ⟨hl, hr⟩).elim⟩
  filter_upwards [d.unit_ae, visits_ae P hp T 0] with u hu hv
  obtain ⟨r, hr, hun⟩ := unique_routes h norm hu
  refine ⟨r, ⟨hr, ?_⟩, fun s hs => hun s hs.1⟩
  intro path S b v
  obtain ⟨hl, he, h₀, h₁⟩ := v.root_bounds h norm
  obtain ⟨hn, hs⟩ := hv path S b v
  rw [v.marked_iff h hr]
  refine ⟨hs hl (by rwa [width_eq]), fun hact => ?_⟩
  rw [width_eq] at hn ⊢
  exact active_split d hu hl he h₀ h₁ hact (.inr hn)

/-- The active and the rounded sets are both segments along a path.
No condition on the intermediate degrees is needed. -/
theorem segments (d : Side) (h : T.good) (v : Visit T a path S b)
    (w : Visit S b tail V c) (m : ℕ) (u t : ℝ) :
    (active T.profile t → active V.profile t → active S.profile t) ∧
    (d.split m u a T.width → d.split m u c V.width → d.split m u b S.width) := by
  have hs := (v.bounds h).1
  exact ⟨active_between (v.bounds h).2.2.2 (w.bounds hs).2.2.2,
    d.split_between (v.nested h d) (w.nested hs d)⟩

/-! ## Canonical preferred suffixes -/

theorem Visit.append (v : Visit T a path S b) (w : Visit S b tail V c) :
    Visit T a (path ++ tail) V c := by
  induction v with
  | here => exact w
  | down j _ ih => exact .down j (ih w)

theorem Visit.unique (v : Visit T a path S b) (w : Visit T a tail V c)
    (eq : path = tail) : S = V ∧ b = c := by
  induction v generalizing V c tail with
  | here =>
    cases w with
    | here => exact ⟨rfl, rfl⟩
    | down => cases eq
  | down j _ ih =>
    cases w with
    | here => cases eq
    | down l sub =>
      obtain ⟨he, ht⟩ := List.cons.inj eq
      have hj : j = l := Fin.ext he
      subst l
      exact ih sub ht

/-- The preferred continuation, stopping only at a leaf. -/
def tip : Tree ι → List ℕ
  | leaf _ => []
  | fork f => 0 :: (f 0).tip

theorem tip_preferred (T : Tree ι) : ∀ j ∈ T.tip, j = 0 := by
  induction T with
  | leaf _ => simp [tip]
  | fork f ih =>
    intro j hj
    rcases List.mem_cons.mp hj with h | h
    · exact h
    · exact ih 0 j h

theorem tip_visit (T : Tree ι) (a : ℝ) : ∃ w, Visit T a T.tip (leaf w) a := by
  induction T with
  | leaf w => exact ⟨w, .here _ _⟩
  | fork f ih =>
    obtain ⟨w, v⟩ := ih 0
    refine ⟨w, .down 0 ?_⟩
    rw [start_first]
    exact v

theorem Visit.tip_eq (v : Visit T a path S b) (pref : ∀ j ∈ path, j = 0) :
    T.tip = path ++ S.tip := by
  induction v with
  | here => rfl
  | @down k f a b path S j _ ih =>
    have hj : j = 0 := Fin.ext (pref _ (List.mem_cons_self _ _))
    have hi := ih (fun i hi => pref i (List.mem_cons_of_mem _ hi))
    subst j
    rw [tip, hi]
    rfl

/-- Every occurrence belongs to a unique terminal path via preferred edges.
The terminal coordinate equals the entry cut of the occurrence. -/
theorem Visit.terminal (v : Visit T a path S b) :
    ∃ w, Visit T a (path ++ S.tip) (leaf w) b := by
  obtain ⟨w, hw⟩ := tip_visit S b
  exact ⟨w, v.append hw⟩

theorem Visit.chain_start (v : Visit T a path S b) (w : Visit T a tail V c)
    (same : path ++ S.tip = tail ++ V.tip) : b = c := by
  obtain ⟨_, vp⟩ := v.terminal
  obtain ⟨_, wp⟩ := w.terminal
  rw [same] at vp
  exact (vp.unique wp rfl).2

def leaves : Tree ι → Finset (List ℕ)
  | leaf _ => {[]}
  | fork f => Finset.univ.biUnion fun j =>
      (f j).leaves.image (fun ys => j.val :: ys)

theorem mem_leaves (T : Tree ι) (a : ℝ) (y : List ℕ) :
    y ∈ T.leaves ↔ ∃ w b, Visit T a y (leaf w) b := by
  induction T generalizing a y with
  | leaf w =>
    constructor
    · intro h
      have hy : y = [] := by simpa [leaves] using h
      rw [hy]
      exact ⟨w, a, .here _ _⟩
    · rintro ⟨_, _, v⟩
      cases v
      simp [leaves]
  | fork f ih =>
    simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨j, ys, hy, rfl⟩
      obtain ⟨w, b, v⟩ := (ih j (start a f j) ys).mp hy
      exact ⟨w, b, .down j v⟩
    · rintro ⟨_, _, v⟩
      cases v with
      | down j sub => exact ⟨j, _, (ih j _ _).mpr ⟨_, _, sub⟩, rfl⟩

/-- At depth j on the path to y, report only after a nonroot internal prefix
whose entire remaining path is preferred. Fin y.length excludes the leaf. -/
def onSuffix (T : Tree ι) (y : List ℕ) (j : Fin y.length) (S : Tree ι) (b : ℝ) : Prop :=
  0 < j.val ∧ Visit T 0 (y.take j.val) S b ∧ y.take j.val ++ S.tip = y

def activeDepths (T : Tree ι) (y : List ℕ) (t : ℝ) : Set (Fin y.length) :=
  {j | ∃ S b, onSuffix T y j S b ∧ active S.profile t}

def splitDepths (T : Tree ι) (y : List ℕ) (r : Fin (Fintype.card ι) → List ℕ) :
    Set (Fin y.length) :=
  {j | ∃ S b, onSuffix T y j S b ∧ markedSplit r (y.take j.val)}

theorem onSuffix.start_eq {y : List ℕ} {j : Fin y.length} (hj : onSuffix T y j S b)
    {w : ι → ℝ} (vy : Visit T 0 y (leaf w) a) : b = a := by
  exact hj.2.1.chain_start vy (by simpa [tip] using hj.2.2)

/-- Every nonroot internal occurrence appears at its own depth on the suffix
indexed by its preferred terminal leaf. This also identifies its unique index. -/
theorem Visit.reporting_depth (v : Visit T 0 path S b) (nr : path ≠ []) (hi : S.tip ≠ []) :
    (path ++ S.tip) ∈ T.leaves ∧
      ∃! j : Fin (path ++ S.tip).length, j.val = path.length ∧
        onSuffix T (path ++ S.tip) j S b := by
  obtain ⟨w, hw⟩ := v.terminal
  refine ⟨(mem_leaves T 0 _).mpr ⟨w, b, hw⟩, ?_⟩
  have hlen : path.length < (path ++ S.tip).length := by
    simp [List.length_append, List.length_pos.mpr hi]
  let j : Fin (path ++ S.tip).length := ⟨path.length, hlen⟩
  have he : (path ++ S.tip).take j.val = path := List.take_left _ _
  refine ⟨j, ⟨rfl, List.length_pos.mpr nr, ?_, ?_⟩, fun _ h => Fin.ext h.1⟩
  · rwa [he]
  · rw [he]

theorem Visit.suffix_unique (v : Visit T 0 path S b) {y : List ℕ} {j : Fin y.length}
    (eq : path = y.take j.val) (hj : onSuffix T y j V c) :
    y = path ++ S.tip ∧ j.val = path.length := by
  obtain ⟨rfl, _⟩ := v.unique hj.2.1 eq
  rw [eq, List.length_take, min_eq_left j.isLt.le]
  exact ⟨hj.2.2.symm, rfl⟩

theorem tip_prefix (T : Tree ι) (a : ℝ) (hp : path <+: T.tip) :
    ∃ V, Visit T a path V a ∧ T.tip = path ++ V.tip := by
  induction T generalizing path with
  | leaf w =>
    have he : path = [] := by simpa [tip] using hp
    subst path
    exact ⟨_, .here _ _, rfl⟩
  | fork f ih =>
    cases path with
    | nil => exact ⟨_, .here _ _, rfl⟩
    | cons j rest =>
      obtain ⟨rfl, hrest⟩ := List.cons_prefix_iff.mp hp
      obtain ⟨V, hv, he⟩ := ih 0 hrest
      refine ⟨V, .down 0 ?_, ?_⟩
      · rwa [start_first]
      · rw [tip, he]
        rfl

theorem depth_prefix (y : List ℕ) {i j : Fin y.length} (hij : i ≤ j) :
    y.take i.val <+: y.take j.val := by
  rw [List.prefix_take_iff, List.length_take, min_eq_left i.isLt.le]
  exact ⟨List.take_prefix _ _, hij⟩

/-- No later reporting depth can leave the preferred suffix. -/
theorem onSuffix.later {y : List ℕ} {i j : Fin y.length} (hi : onSuffix T y i S b)
    (hij : i ≤ j) : ∃ V p, onSuffix T y j V b ∧ Visit S b p V b := by
  obtain ⟨p, he⟩ := depth_prefix y hij
  have hp : p <+: S.tip := by
    obtain ⟨s, hs⟩ := List.take_prefix j.val y
    refine ⟨s, List.append_cancel_left (as := y.take i.val) ?_⟩
    rw [← List.append_assoc, he, hs, hi.2.2]
  obtain ⟨V, hv, ht⟩ := tip_prefix S b hp
  refine ⟨V, p, ⟨lt_of_lt_of_le hi.1 hij, ?_, ?_⟩, hv⟩
  · rw [← he]
    exact hi.2.1.append hv
  · rw [← he, List.append_assoc, ← ht, hi.2.2]

/-- Within the suffix, each input crossing the threshold at a later depth
already crossed it at every earlier suffix depth. -/
theorem input_prefix (h : T.good) {y : List ℕ} {i j : Fin y.length}
    (hi : onSuffix T y i S b) (hj : onSuffix T y j V c)
    (hij : i ≤ j) (z : ι) (hz : t ≤ V.profile z) : t ≤ S.profile z := by
  obtain ⟨W, _, hw, v⟩ := hi.later hij
  obtain ⟨rfl, _⟩ := hj.2.1.unique hw.2.1 rfl
  exact hz.trans ((v.bounds (hi.2.1.bounds h).1).2.2.2 z)

theorem active_segment (h : T.good) (y : List ℕ) (t : ℝ) :
    OrdConnected (activeDepths T y t) := by
  constructor
  rintro i ⟨S, b, hi, hai⟩ k ⟨V, c, hk, hak⟩ j ⟨hij, hjk⟩
  obtain ⟨W, _, hj, v⟩ := hi.later hij
  obtain ⟨U, _, hu, w⟩ := hj.later hjk
  obtain ⟨rfl, _⟩ := hk.2.1.unique hu.2.1 rfl
  have hs := (hi.2.1.bounds h).1
  exact ⟨W, b, hj, active_between (v.bounds hs).2.2.2
    (w.bounds (v.bounds hs).1).2.2.2 hai hak⟩

theorem marksBelow_anti {m : ℕ} (r : Fin m → List ℕ) (hp : path <+: tail) :
    marksBelow r tail ⊆ marksBelow r path := by
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.trans (Finset.mem_filter.mp hj).2⟩

theorem split_segment (T : Tree ι) (y : List ℕ) (r : Fin (Fintype.card ι) → List ℕ) :
    OrdConnected (splitDepths T y r) := by
  constructor
  rintro i ⟨S, b, hi, hsi⟩ k ⟨_, _, _, hsk⟩ j ⟨hij, hjk⟩
  obtain ⟨W, _, hj, _⟩ := hi.later hij
  have h₁ := Finset.card_le_card (marksBelow_anti r (depth_prefix y hij))
  have h₂ := Finset.card_le_card (marksBelow_anti r (depth_prefix y hjk))
  exact ⟨W, b, hj, lt_of_lt_of_le hsk.1 h₂, lt_of_le_of_lt h₁ hsi.2⟩

/-! ## From the continuous threshold to a single finite marking -/

local instance : IsProbabilityMeasure uniform := ⟨uniform_total⟩

theorem measurable_active (p : ι → ℝ) : MeasurableSet {t | active p t} := by
  change MeasurableSet ({t | ∃ i, p i < t} ∩ {t | ∃ i, t ≤ p i})
  rw [setOf_exists, setOf_exists]
  exact (MeasurableSet.iUnion fun _ => measurableSet_Ioi).inter
    (MeasurableSet.iUnion fun _ => measurableSet_Iic)

theorem depth_measurable (T : Tree ι) (y : List ℕ) (j : Fin y.length) :
    MeasurableSet {t | j ∈ activeDepths T y t} := by
  by_cases h : ∃ S b, onSuffix T y j S b
  · obtain ⟨S, b, hj⟩ := h
    have he : {t | j ∈ activeDepths T y t} = {t | active S.profile t} := by
      ext t
      constructor
      · rintro ⟨V, c, hv, hact⟩
        obtain ⟨rfl, _⟩ := hj.2.1.unique hv.2.1 rfl
        exact hact
      · exact fun hact => ⟨S, b, hj, hact⟩
    rw [he]
    exact measurable_active _
  · have he : {t | j ∈ activeDepths T y t} = ∅ := by
      apply Set.eq_empty_of_forall_not_mem
      rintro t ⟨S, b, hj, _⟩
      exact h ⟨S, b, hj⟩
    rw [he]
    exact MeasurableSet.empty

/-- Every real score on finite masks is integrable when membership at each
index is measurable. No regularity of the score is assumed. -/
theorem finite_score_integrable {β : Type*} [Fintype β] (mask : ℝ → Set β)
    (hm : ∀ j, MeasurableSet {t | j ∈ mask t}) (score : Set β → ℝ) :
    Integrable (fun t => score (mask t)) uniform := by
  have hs (s : Set β) : MeasurableSet {t | mask t = s} := by
    simp only [Set.ext_iff, setOf_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j ∈ s
    · simpa only [hj, iff_true] using hm j
    · simp only [hj, iff_false]
      exact (hm j).compl
  have he : (fun t => score (mask t)) = fun t =>
      ∑ s : Set β, {x | mask x = s}.indicator (fun _ => score s) t := by
    funext t
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
    exact (Fintype.sum_ite_eq (mask t) score).symm
  rw [he]
  exact integrable_finset_sum _ fun s _ => (integrable_const _).indicator (hs s)

abbrev Score := (y : List ℕ) → Set (Fin y.length) → ℝ

def thresholdScore (T : Tree ι) (score : Score) (y : List ℕ) (t : ℝ) :=
  score y (activeDepths T y t)

def markedScore (T : Tree ι) (score : Score) (r : Fin (Fintype.card ι) → List ℕ) :=
  ∑ y ∈ T.leaves, score y (splitDepths T y r)

theorem threshold_integrable (T : Tree ι) (score : Score) (y : List ℕ) :
    Integrable (thresholdScore T score y) uniform :=
  finite_score_integrable (activeDepths T y) (depth_measurable T y) (score y)

theorem shifted_integrable (d : Side) (T : Tree ι) (score : Score) (cut : List ℕ → ℝ)
    (y : List ℕ) : Integrable (fun u => thresholdScore T score y (d.phase (cut y) u)) uniform :=
  ((d.phase_uniform (cut y)).integrable_comp
    (threshold_integrable T score y).aestronglyMeasurable).mpr (threshold_integrable T score y)

/-- The same random shift may appear in every term. Only the pushforward
of each individual phase is used. -/
theorem phase_expectation (d : Side) (T : Tree ι) (score : Score) (cut : List ℕ → ℝ) :
    (∫ u, ∑ y ∈ T.leaves, thresholdScore T score y (d.phase (cut y) u) ∂uniform) =
      ∑ y ∈ T.leaves, ∫ t, thresholdScore T score y t ∂uniform := by
  rw [integral_finset_sum _ (fun y _ => shifted_integrable d T score cut y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hp := d.phase_uniform (cut y)
  have hm : AEStronglyMeasurable (thresholdScore T score y) (Measure.map (d.phase (cut y)) uniform) :=
    hp.map_eq.symm ▸ (threshold_integrable T score y).aestronglyMeasurable
  rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]

/-- A single realized shift achieves at least the sum of the continuous
threshold expectations. Monotonicity is required only between segments.
This includes scores which differ from leaf to leaf. -/
theorem one_shift [Nonempty ι] (d : Side) (h : T.good) (norm : ∀ i, T.profile i = 1)
    (score : Score) (mono : ∀ y ∈ T.leaves, MonotoneOn (score y) {s | OrdConnected s}) :
    ∃ u ∈ Ioo (0 : ℝ) 1, ∃ r, routes d T u r ∧
      (∑ y ∈ T.leaves, ∫ t, thresholdScore T score y t ∂uniform) ≤ markedScore T score r := by
  have cuts (y : List ℕ) : ∃ b, y ∈ T.leaves → ∃ w, Visit T 0 y (leaf w) b := by
    by_cases hy : y ∈ T.leaves
    · obtain ⟨w, b, v⟩ := (mem_leaves T 0 y).mp hy
      exact ⟨b, fun _ => ⟨w, v⟩⟩
    · exact ⟨0, fun h' => (hy h').elim⟩
  choose cut hc using cuts
  have hu : ∀ᵐ u ∂uniform, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hgood := hu.and (rounding_ae d h norm)
  have hint := integrable_finset_sum T.leaves
    (fun y _ => shifted_integrable d T score cut y)
  obtain ⟨u, hex, hle⟩ := exists_not_mem_null_integral_le hint (ae_iff.mp hgood)
  obtain ⟨hu', r, ⟨hr, hall⟩, _⟩ := not_not.mp hex
  refine ⟨u, hu', r, hr, ?_⟩
  rw [← phase_expectation d T score cut]
  refine hle.trans (Finset.sum_le_sum fun y hy =>
    mono y hy (active_segment h y _) (split_segment T y r) ?_)
  obtain ⟨w, vy⟩ := hc y hy
  rintro j ⟨S, b, hj, hact⟩
  refine ⟨S, b, hj, (hall _ _ _ hj.2.1).2 ?_⟩
  rwa [hj.start_eq vy]

theorem routes.leaves (hr : routes d T u route) (j : Fin (Fintype.card ι)) :
    route j ∈ T.leaves := by
  obtain ⟨w, b, v, _⟩ := hr j
  exact (mem_leaves T 0 _).mpr ⟨w, b, v⟩

/-- A constant marking cannot split any path. -/
theorem no_split_constant {m : ℕ} {r : Fin m → List ℕ} (hc : ∀ i j, r i = r j)
    (path : List ℕ) : ¬markedSplit r path := by
  rintro ⟨hp, hl⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
  have hi' := (Finset.mem_filter.mp hi).2
  have hall : marksBelow r path = Finset.univ := by
    ext j
    simp only [marksBelow, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rwa [hc j i]
  rw [hall, Finset.card_univ, Fintype.card_fin] at hl
  exact lt_irrefl _ hl

/-- With at least two inputs and leaves, a nonconstant marking attains the
bound. If the grid collapsed, replace it by any two-leaf assignment. -/
theorem distinct_marking (h : T.good) (norm : ∀ i, T.profile i = 1)
    (hm : 2 ≤ Fintype.card ι) (hy : ∃ y ∈ T.leaves, ∃ z ∈ T.leaves, y ≠ z)
    (score : Score) (mono : ∀ y ∈ T.leaves, MonotoneOn (score y) {s | OrdConnected s}) :
    ∃ r : Fin (Fintype.card ι) → List ℕ,
      (∀ j, r j ∈ T.leaves) ∧ (∃ i j, r i ≠ r j) ∧
      (∑ y ∈ T.leaves, ∫ t, thresholdScore T score y t ∂uniform) ≤ markedScore T score r := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨_, _, r, hr, hle⟩ := one_shift left h norm score mono
  by_cases hd : ∃ i j, r i ≠ r j
  · exact ⟨r, hr.leaves, hd, hle⟩
  push_neg at hd
  obtain ⟨y, hy, z, hz, hne⟩ := hy
  let s : Fin (Fintype.card ι) → List ℕ := fun j => if j.val = 0 then y else z
  refine ⟨s, fun j => ?_, ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩, hle.trans ?_⟩
  · dsimp [s]
    split <;> assumption
  · simpa [s] using hne
  · refine Finset.sum_le_sum fun w hw =>
      mono w hw (split_segment T w r) (split_segment T w s) ?_
    rintro j ⟨S, b, _, hsplit⟩
    exact (no_split_constant hd _ hsplit).elim

/-! ## The switch-time score

A report at depth j contributes both adjacent switch times. For a nonempty
segment of reports this gives exactly the candidate list in the manuscript.
-/

variable {n : ℕ} {A B : Set (Fin n)}

def switchTimes (A : Set (Fin n)) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => ∃ j ∈ A, k = j.val ∨ k = j.val + 1

theorem mem_switchTimes {k : ℕ} :
    k ∈ switchTimes A ↔ ∃ j ∈ A, k = j.val ∨ k = j.val + 1 := by
  rw [switchTimes, Finset.mem_filter, Finset.mem_range]
  refine and_iff_right_of_imp ?_
  rintro ⟨j, _, hk⟩
  omega

theorem switchTimes_Icc {l r : Fin n} (hlr : l ≤ r) :
    switchTimes (Icc l r) = Finset.Icc l.val (r.val + 1) := by
  ext k
  rw [mem_switchTimes, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨hl, hr⟩, hk⟩
    omega
  · rintro ⟨hl, hr⟩
    by_cases h : k ≤ r.val
    · exact ⟨⟨k, by omega⟩, ⟨hl, h⟩, .inl rfl⟩
    · exact ⟨r, ⟨hlr, le_rfl⟩, .inr (by omega)⟩

theorem switchTimes_mono (h : A ⊆ B) : switchTimes A ⊆ switchTimes B := by
  intro k hk
  obtain ⟨j, hj, he⟩ := mem_switchTimes.mp hk
  exact mem_switchTimes.mpr ⟨j, h hj, he⟩

variable {ζ : Type*} [Fintype ζ]

/-- L z k is the likelihood of record z for switch time k. -/
def shtarkov (L : ζ → ℕ → ℝ) (A : Set (Fin n)) : ℝ :=
  if h : (switchTimes A).Nonempty then
    (∑ z, (switchTimes A).sup' h (L z)) - 1
  else 0

theorem shtarkov_empty (L : ζ → ℕ → ℝ) : shtarkov L (∅ : Set (Fin n)) = 0 := by
  simp [shtarkov, switchTimes]

/-- Recover the inclusive interval formula for any nonempty segment, in
particular for the two depth sets that occur in the final theorem. -/
theorem shtarkov_segment (L : ζ → ℕ → ℝ) (ha : OrdConnected A) (hne : A.Nonempty) :
    ∃ l r : Fin n, l ≤ r ∧ A = Icc l r ∧
      ∃ hc : (Finset.Icc l.val (r.val + 1)).Nonempty,
        shtarkov L A = (∑ z, (Finset.Icc l.val (r.val + 1)).sup' hc (L z)) - 1 := by
  have hn := Set.toFinset_nonempty.mpr hne
  let l := A.toFinset.min' hn
  let r := A.toFinset.max' hn
  have hl : l ∈ A := Set.mem_toFinset.mp (Finset.min'_mem _ _)
  have hr : r ∈ A := Set.mem_toFinset.mp (Finset.max'_mem _ _)
  have he : A = Icc l r := by
    refine Set.Subset.antisymm (fun j hj => ?_) (ha.out hl hr)
    have hj' := Set.mem_toFinset.mpr hj
    exact ⟨Finset.min'_le _ j hj', Finset.le_max' _ j hj'⟩
  have hlr : l ≤ r := Finset.min'_le _ r (Set.mem_toFinset.mpr hr)
  have hc : (Finset.Icc l.val (r.val + 1)).Nonempty :=
    ⟨l.val, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  refine ⟨l, r, hlr, he, hc, ?_⟩
  simp only [shtarkov, he, switchTimes_Icc hlr, dif_pos hc]

/-- Normalization is needed only for the empty-to-nonempty comparison.
For a nonempty smaller segment this is monotonicity of a finite maximum. -/
theorem shtarkov_mono (L : ζ → ℕ → ℝ)
    (hn : ∀ k, 0 < k → k ≤ n → ∑ z, L z k = 1) :
    Monotone (shtarkov (n := n) L) := by
  intro A B hab
  have hs := switchTimes_mono hab
  unfold shtarkov
  split
  next ha =>
    rw [dif_pos (ha.mono hs)]
    exact sub_le_sub_right (Finset.sum_le_sum fun z _ => Finset.sup'_mono (L z) hs ha) _
  next =>
    split
    next hb =>
      obtain ⟨k, hk⟩ := hb
      obtain ⟨j, hj, _⟩ := mem_switchTimes.mp hk
      have hmem : j.val + 1 ∈ switchTimes B := mem_switchTimes.mpr ⟨j, hj, .inr rfl⟩
      apply sub_nonneg.mpr
      rw [← hn (j.val + 1) (by omega) j.isLt]
      exact Finset.sum_le_sum fun z _ => Finset.le_sup' (L z) hmem
    next => exact le_rfl

/-- Rounding with the actual finite maxima. No route or global bound is an
assumption. Record types may vary by terminal leaf. -/
theorem shtarkov_rounding (h : T.good) (norm : ∀ i, T.profile i = 1)
    (hm : 2 ≤ Fintype.card ι) (hy : ∃ y ∈ T.leaves, ∃ z ∈ T.leaves, y ≠ z)
    {Z : List ℕ → Type*} [∀ y, Fintype (Z y)] (L : (y : List ℕ) → Z y → ℕ → ℝ)
    (hn : ∀ y ∈ T.leaves, ∀ k, 0 < k → k ≤ y.length → ∑ z, L y z k = 1) :
    ∃ r : Fin (Fintype.card ι) → List ℕ,
      (∀ j, r j ∈ T.leaves) ∧ (∃ i j, r i ≠ r j) ∧
      (∑ y ∈ T.leaves, ∫ t, shtarkov (L y) (activeDepths T y t) ∂uniform) ≤
        ∑ y ∈ T.leaves, shtarkov (L y) (splitDepths T y r) := by
  exact distinct_marking h norm hm hy (fun y => shtarkov (L y))
    (fun y hmem => (shtarkov_mono (L y) (hn y hmem)).monotoneOn _)

end Tree

/-! ## Kernel dependency checks -/

#print axioms Side.phase_uniform
#print axioms Side.grid_card
#print axioms Side.hits_local
#print axioms Side.left_split_iff
#print axioms Side.right_split_iff
#print axioms Side.split_ae
#print axioms active_bounds
#print axioms active_split
#print axioms strict_active_split
#print axioms left_tie_counterexample
#print axioms Tree.width_eq
#print axioms Tree.unique_child
#print axioms Tree.Visit.nested
#print axioms Tree.Visit.shared_phase
#print axioms Tree.unique_routes
#print axioms Tree.Visit.count
#print axioms Tree.right_rounding
#print axioms Tree.rounding_ae
#print axioms Tree.Visit.reporting_depth
#print axioms Tree.Visit.suffix_unique
#print axioms Tree.input_prefix
#print axioms Tree.active_segment
#print axioms Tree.split_segment
#print axioms Tree.phase_expectation
#print axioms Tree.one_shift
#print axioms Tree.distinct_marking
#print axioms Tree.switchTimes_Icc
#print axioms Tree.shtarkov_segment
#print axioms Tree.shtarkov_mono
#print axioms Tree.shtarkov_rounding

end Zen.Rounding
