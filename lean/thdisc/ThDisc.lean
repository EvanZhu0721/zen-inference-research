import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite separation by the binary threshold tariffs

The signed coordinates in a table may repeat. The target is equality of the
mass at every coordinate, with no requirement on row labels or splittings.
A single rational strike in each gap before a positive radius suffices on
both sides. At zero the remaining datum is the total mass.
-/

namespace ThDisc
open Finset
noncomputable section

variable {ι κ : Type*}

/-- The positive sign is `true`, the negative sign is `false`. -/
def side (s : Bool) (x : ℝ) : ℝ := if s then x else -x

theorem side_le (s : Bool) (x : ℝ) : side s x ≤ |x| := by
  cases s
  · exact neg_le_abs x
  · exact le_abs_self x

theorem side_abs (s : Bool) (x : ℝ) : |side s x| = |x| := by
  cases s
  · exact abs_neg x
  · rfl

theorem side_injective (s : Bool) : Function.Injective (side s) := by
  cases s
  · exact neg_injective
  · exact fun _ _ h => h

theorem choose_side (x : ℝ) : ∃ s, side s x = |x| := by
  rcases le_total 0 x with hx | hx
  · exact ⟨true, (abs_of_nonneg hx).symm⟩
  · exact ⟨false, (abs_of_nonpos hx).symm⟩

/-- Exactly h_{t,s} of §1. In Lean division by zero is zero. -/
def h (t : ℝ) (s : Bool) (x : ℝ) : ℝ :=
  t * max (side s x - t) 0 / |x|

@[simp] theorem h_zero (t : ℝ) (s : Bool) : h t s 0 = 0 := by
  simp [h]

theorem h_inactive {t x : ℝ} {s : Bool} (hx : side s x ≤ t) : h t s x = 0 := by
  rw [h, max_eq_right (sub_nonpos.mpr hx), mul_zero, zero_div]

theorem h_active {t x : ℝ} {s : Bool} (ht : 0 < t) (hx : t < side s x) :
    0 < h t s x := by
  have hp := sub_pos.mpr hx
  rw [h, max_eq_left hp.le]
  exact div_pos (mul_pos ht hp) (ht.trans_le (hx.le.trans (side_le s x)))

/-- Row sets can be empty. Weights are arbitrary real numbers. -/
structure Table (ι : Type*) where
  rows : Finset ι
  coord : ι → ℝ
  weight : ι → ℝ

namespace Table
variable (A : Table ι)

def OnGrid (S : Finset ℝ) : Prop := ∀ i ∈ A.rows, A.coord i ∈ S

def mass (x : ℝ) : ℝ := ∑ i ∈ A.rows, if A.coord i = x then A.weight i else 0

def total : ℝ := ∑ i ∈ A.rows, A.weight i

def test (t : ℝ) (s : Bool) : ℝ := ∑ i ∈ A.rows, A.weight i * h t s (A.coord i)

variable {S : Finset ℝ}

/-- Regroup the original sum, including all multiplicities and any zero rows. -/
theorem regroup (ha : A.OnGrid S) (f : ℝ → ℝ) :
    ∑ i ∈ A.rows, A.weight i * f (A.coord i) = ∑ x ∈ S, A.mass x * f x := by
  unfold mass
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_ite_eq, if_pos (ha i hi)]

theorem test_eq (ha : A.OnGrid S) (t : ℝ) (s : Bool) :
    A.test t s = ∑ x ∈ S, A.mass x * h t s x :=
  A.regroup ha (h t s)

theorem total_eq (ha : A.OnGrid S) : A.total = ∑ x ∈ S, A.mass x := by
  simpa only [total, mul_one] using A.regroup ha (fun _ => 1)

theorem mass_outside (ha : A.OnGrid S) {x : ℝ} (hx : x ∉ S) : A.mass x = 0 := by
  unfold mass
  refine sum_eq_zero fun i hi => ?_
  exact if_neg fun he : A.coord i = x => hx (he ▸ ha i hi)

end Table

/-- Distinct positive magnitudes. Opposite signs share one strike. -/
def radii (S : Finset ℝ) : Finset ℝ := (S.image (fun x => |x|)).erase 0

variable {S : Finset ℝ} {G : Finset ℚ} {A : Table ι} {B : Table κ}

theorem radius_mem {x : ℝ} (hx : x ∈ S) (hne : x ≠ 0) : |x| ∈ radii S :=
  mem_erase.mpr ⟨(abs_pos.mpr hne).ne', mem_image.mpr ⟨x, hx, rfl⟩⟩

def Legal (G : Finset ℚ) : Prop := ∀ q ∈ G, 0 < (q : ℝ) ∧ (q : ℝ) < 1

/-- There is a positive strike below r that shuts off every smaller radius.
A strike at the preceding positive radius is also sufficient. -/
def Covers (S : Finset ℝ) (G : Finset ℚ) : Prop :=
  ∀ r ∈ radii S, ∃ q ∈ G, 0 < (q : ℝ) ∧ (q : ℝ) < r ∧
    ∀ u ∈ radii S, u < r → u ≤ (q : ℝ)

theorem gap_strike (hs : ∀ x ∈ S, |x| ≤ 1) {r : ℝ} (hr : r ∈ radii S) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < r ∧ (q : ℝ) < 1 ∧
      ∀ u ∈ radii S, u < r → u ≤ (q : ℝ) := by
  obtain ⟨hne, him⟩ := mem_erase.mp hr
  obtain ⟨x, hx, rfl⟩ := mem_image.mp him
  let L := insert (0 : ℝ) ((radii S).filter (fun u => u < |x|))
  have h0 : 0 ∈ L := mem_insert_self _ _
  have hL : L.Nonempty := ⟨0, h0⟩
  have hlt : L.max' hL < |x| := by
    rcases mem_insert.mp (L.max'_mem hL) with hz | hu
    · rw [hz]
      exact lt_of_le_of_ne (abs_nonneg x) (Ne.symm hne)
    · exact (mem_filter.mp hu).2
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hlt
  refine ⟨q, lt_of_le_of_lt (L.le_max' _ h0) hq, hqr, hqr.trans_le (hs x hx), ?_⟩
  intro u hu hur
  have huL : u ∈ L := mem_insert_of_mem (mem_filter.mpr ⟨hu, hur⟩)
  exact (L.le_max' u huL).trans hq.le

/-- The choice depends only on the coordinate grid, before either set of
weights is known. There are at most two signed tests per distinct radius. -/
theorem rational_grid (S : Finset ℝ) (hs : ∀ x ∈ S, |x| ≤ 1) :
    ∃ G : Finset ℚ, Legal G ∧ G.card ≤ (radii S).card ∧ Covers S G := by
  let pick (r : ↥(radii S)) : ℚ := Classical.choose (gap_strike hs r.property)
  have spec (r : ↥(radii S)) := Classical.choose_spec (gap_strike hs r.property)
  refine ⟨(radii S).attach.image pick, ?_, card_image_le.trans_eq card_attach, ?_⟩
  · intro q hq
    obtain ⟨r, _, rfl⟩ := mem_image.mp hq
    exact ⟨(spec r).1, (spec r).2.2.1⟩
  · intro r hr
    let u : ↥(radii S) := ⟨r, hr⟩
    exact ⟨pick u, mem_image_of_mem pick (mem_attach _ u),
      (spec u).1, (spec u).2.1, (spec u).2.2.2⟩

def Samples (G : Finset ℚ) (A : Table ι) (B : Table κ) : Prop :=
  ∀ q ∈ G, ∀ s, A.test q s = B.test q s

/-- If the outer masses agree, this one measurement isolates x exactly.
At the same radius the other sign cannot contribute. -/
theorem isolate (ha : A.OnGrid S) (hb : B.OnGrid S)
    {x t : ℝ} {s : Bool} (hx : x ∈ S) (hs : side s x = |x|) (ht : 0 < t)
    (hgap : ∀ u ∈ radii S, u < |x| → u ≤ t)
    (hout : ∀ y ∈ S, |x| < |y| → A.mass y = B.mass y) :
    A.test t s - B.test t s = (A.mass x - B.mass x) * h t s x := by
  rw [A.test_eq ha, B.test_eq hb, ← sum_sub_distrib]
  rw [sum_eq_single_of_mem x hx, sub_mul]
  intro y hy hne
  by_cases hxy : |x| < |y|
  · rw [hout y hy hxy, sub_self]
  have hin : side s y ≤ t := by
    by_contra! hactive
    have habs : |y| = side s y :=
      (side_abs s y).symm.trans (abs_of_pos (ht.trans hactive))
    have hy0 : y ≠ 0 := abs_pos.mp (habs.symm ▸ ht.trans hactive)
    have hlt : |y| < |x| := by
      apply lt_of_le_of_ne (le_of_not_gt hxy)
      intro he
      exact hne (side_injective s (habs.symm.trans (he.trans hs.symm)))
    exact (not_le.mpr hactive) (habs ▸ hgap _ (radius_mem hy hy0) hlt)
  rw [h_inactive hin, mul_zero, mul_zero, sub_self]

/-- The weights need no sign or normalization hypothesis. Without the
total mass, agreement of these tests recovers precisely the nonzero atoms. -/
theorem samples_iff_off_zero (ha : A.OnGrid S) (hb : B.OnGrid S) (hc : Covers S G) :
    Samples G A B ↔ ∀ x, x ≠ 0 → A.mass x = B.mass x := by
  constructor
  · intro he x hx
    by_cases hxs : x ∈ S
    · by_contra hne
      let D := S.filter (fun y => y ≠ 0 ∧ A.mass y ≠ B.mass y)
      have hd : D.Nonempty := ⟨x, mem_filter.mpr ⟨hxs, hx, hne⟩⟩
      obtain ⟨z, hz, hmax⟩ := D.exists_max_image (fun y => |y|) hd
      obtain ⟨hzs, hz0, hdiff⟩ := mem_filter.mp hz
      have hout : ∀ y ∈ S, |z| < |y| → A.mass y = B.mass y := by
        intro y hy hyz
        by_contra h
        have hy0 := abs_pos.mp ((abs_nonneg z).trans_lt hyz)
        exact (not_le.mpr hyz) (hmax y (mem_filter.mpr ⟨hy, hy0, h⟩))
      obtain ⟨q, hq, hq0, hqz, hgap⟩ := hc _ (radius_mem hzs hz0)
      obtain ⟨s, hs⟩ := choose_side z
      have hp : 0 < h q s z := h_active hq0 (by rw [hs]; exact hqz)
      have hid := isolate ha hb hzs hs hq0 hgap hout
      rw [he q hq s, sub_self] at hid
      exact mul_ne_zero (sub_ne_zero.mpr hdiff) hp.ne' hid.symm
    · rw [A.mass_outside ha hxs, B.mass_outside hb hxs]
  · intro he q _ s
    rw [A.test_eq ha, B.test_eq hb]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · rw [hx, h_zero, mul_zero, mul_zero]
    · rw [he x hx]

/-- The mass at zero is recovered by subtraction, even if zero was
absent from the grid. -/
theorem mass_iff_total_and_samples (ha : A.OnGrid S) (hb : B.OnGrid S) (hc : Covers S G) :
    (∀ x, A.mass x = B.mass x) ↔ A.total = B.total ∧ Samples G A B := by
  rw [samples_iff_off_zero ha hb hc, A.total_eq ha, B.total_eq hb]
  constructor
  · intro he
    exact ⟨sum_congr rfl fun x _ => he x, fun x _ => he x⟩
  · rintro ⟨ht, he⟩ x
    by_cases hx : x = 0
    · subst x
      by_cases hz : 0 ∈ S
      · have hrest : ∑ y ∈ S.erase 0, A.mass y = ∑ y ∈ S.erase 0, B.mass y :=
          sum_congr rfl fun y hy => he y (mem_erase.mp hy).1
        rw [← sum_erase_add S A.mass hz, ← sum_erase_add S B.mass hz, hrest] at ht
        exact add_left_cancel ht
      · rw [A.mass_outside ha hz, B.mass_outside hb hz]
    · exact he x hx

/-- Uniform over all tables on S. The cardinality counts strikes, each
evaluated with two signs. -/
theorem finite_separation (S : Finset ℝ) (hs : ∀ x ∈ S, |x| ≤ 1) :
    ∃ G : Finset ℚ, Legal G ∧ G.card ≤ (radii S).card ∧
      ∀ (A : Table ι) (B : Table κ), A.OnGrid S → B.OnGrid S → A.total = B.total →
        (Samples G A B ↔ ∀ x, A.mass x = B.mass x) := by
  obtain ⟨G, hl, hcard, hc⟩ := rational_grid S hs
  refine ⟨G, hl, hcard, ?_⟩
  intro A B ha hb ht
  rw [mass_iff_total_and_samples ha hb hc, and_iff_right ht]

/-! ## Explicit strikes on the mesh of step 1/N -/

def midpoints (N : ℕ) : Finset ℚ :=
  (range N).image (fun k : ℕ => ((k : ℚ) + 1/2) / N)

def OnMesh (S : Finset ℝ) (N : ℕ) : Prop :=
  ∀ r ∈ radii S, ∃ k : ℕ, k < N ∧ r = ((k : ℝ) + 1) / N

theorem midpoint_grid {N : ℕ} (hn : 0 < N) (hs : OnMesh S N) :
    Legal (midpoints N) ∧ (midpoints N).card ≤ N ∧ Covers S (midpoints N) := by
  have hn' : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  have hpos (k : ℕ) : 0 < ((k : ℝ) + 1/2) / N :=
    div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (half_pos zero_lt_one)) hn'
  have hstep {i j : ℕ} (hij : i < j) : (i : ℝ) + 1 ≤ j := by
    rw [← Nat.cast_succ]
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt hij)
  refine ⟨?_, card_image_le.trans_eq (card_range N), ?_⟩
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hq
    push_cast
    exact ⟨hpos k, (div_lt_one hn').mpr
      ((add_lt_add_left (half_lt_self zero_lt_one) _).trans_le (hstep (mem_range.mp hk)))⟩
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := hs r hr
    refine ⟨((k : ℚ) + 1/2) / N, mem_image_of_mem _ (mem_range.mpr hk), ?_⟩
    push_cast
    refine ⟨hpos k, (div_lt_div_right hn').mpr
      (add_lt_add_left (half_lt_self zero_lt_one) _), ?_⟩
    intro u hu hlt
    obtain ⟨j, _, rfl⟩ := hs u hu
    have hjk : j < k :=
      Nat.cast_lt.mp (lt_of_add_lt_add_right ((div_lt_div_right hn').mp hlt))
    exact (div_le_div_right hn').mpr
      ((hstep hjk).trans (le_add_of_nonneg_right (half_pos zero_lt_one).le))

theorem midpoint_separation {N : ℕ} (hn : 0 < N) (hs : OnMesh S N)
    (ha : A.OnGrid S) (hb : B.OnGrid S) (ht : A.total = B.total) :
    Samples (midpoints N) A B ↔ ∀ x, A.mass x = B.mass x := by
  rw [mass_iff_total_and_samples ha hb (midpoint_grid hn hs).2.2, and_iff_right ht]

/-- A single finite grid for tables with different row types and supports. -/
theorem common_grid (A : Table ι) (B : Table κ)
    (ha : ∀ i ∈ A.rows, |A.coord i| ≤ 1) (hb : ∀ i ∈ B.rows, |B.coord i| ≤ 1) :
    ∃ S : Finset ℝ, (∀ x ∈ S, |x| ≤ 1) ∧ A.OnGrid S ∧ B.OnGrid S := by
  refine ⟨A.rows.image A.coord ∪ B.rows.image B.coord, ?_,
    fun i hi => mem_union_left _ (mem_image_of_mem _ hi),
    fun i hi => mem_union_right _ (mem_image_of_mem _ hi)⟩
  intro x hx
  rcases mem_union.mp hx with ha' | hb'
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha'
    exact ha i hi
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hb'
    exact hb i hi

theorem test_congr (ha : A.OnGrid S) (hb : B.OnGrid S)
    (he : ∀ x, A.mass x = B.mass x) (t : ℝ) (s : Bool) :
    A.test t s = B.test t s := by
  rw [A.test_eq ha, B.test_eq hb]
  exact sum_congr rfl fun x _ => congrArg (· * h t s x) (he x)

theorem rational_separation (ha : ∀ i ∈ A.rows, |A.coord i| ≤ 1)
    (hb : ∀ i ∈ B.rows, |B.coord i| ≤ 1) (ht : A.total = B.total) :
    (∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 → ∀ s, A.test q s = B.test q s) ↔
    ∀ x, A.mass x = B.mass x := by
  obtain ⟨S, hs, ha', hb'⟩ := common_grid A B ha hb
  obtain ⟨G, hl, _, hc⟩ := rational_grid S hs
  constructor
  · intro he
    exact (mass_iff_total_and_samples ha' hb' hc).mpr
      ⟨ht, fun q hq => he q (hl q hq).1 (hl q hq).2⟩
  · exact fun he q _ _ => test_congr ha' hb' he q

theorem real_separation (ha : ∀ i ∈ A.rows, |A.coord i| ≤ 1)
    (hb : ∀ i ∈ B.rows, |B.coord i| ≤ 1) (ht : A.total = B.total) :
    (∀ t : ℝ, 0 < t → t < 1 → ∀ s, A.test t s = B.test t s) ↔
    ∀ x, A.mass x = B.mass x := by
  constructor
  · exact fun he => (rational_separation ha hb ht).mp fun q => he q
  · obtain ⟨_, _, ha', hb'⟩ := common_grid A B ha hb
    exact fun he t _ _ => test_congr ha' hb' he t

/-! ## A finite certificate for the inequalities on a fixed grid

After removing the strike multiplier, the tests are affine between radii.
The one-sided value at t = 0 is the mass of the corresponding open side.
The value at t = 1 vanishes for tables on the signed unit interval.
-/

namespace Table

def sideMass (A : Table ι) (s : Bool) : ℝ :=
  ∑ i ∈ A.rows, if 0 < side s (A.coord i) then A.weight i else 0

/-- This formula also defines the extension of I(t,s)/t at t = 0. -/
def curve (A : Table ι) (s : Bool) (t : ℝ) : ℝ :=
  ∑ i ∈ A.rows, A.weight i * (max (side s (A.coord i) - t) 0 / |A.coord i|)

theorem test_curve (A : Table ι) (s : Bool) (t : ℝ) :
    A.test t s = t * A.curve s t := by
  unfold test curve h
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_div_assoc, mul_left_comm]

theorem curve_zero (A : Table ι) (s : Bool) : A.curve s 0 = A.sideMass s := by
  unfold curve sideMass
  refine sum_congr rfl fun i _ => ?_
  rw [sub_zero]
  by_cases hp : 0 < side s (A.coord i)
  · have he := (abs_of_pos hp).symm.trans (side_abs s _)
    rw [if_pos hp, max_eq_left hp.le, he, div_self (hp.trans_eq he).ne', mul_one]
  · rw [if_neg hp, max_eq_right (le_of_not_gt hp), zero_div, mul_zero]

theorem curve_one (ha : A.OnGrid S) (hs : ∀ x ∈ S, |x| ≤ 1) (s : Bool) :
    A.curve s 1 = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have hle := (side_le s (A.coord i)).trans (hs _ (ha i hi))
  rw [max_eq_right (sub_nonpos.mpr hle), zero_div, mul_zero]

theorem chord (ha : A.OnGrid S) (s : Bool) {l t r : ℝ}
    (hl : 0 ≤ l) (hlt : l ≤ t) (htr : t ≤ r)
    (hgap : ∀ u ∈ radii S, u ≤ l ∨ r ≤ u) :
    (r - l) * A.curve s t =
      (r - t) * A.curve s l + (t - l) * A.curve s r := by
  simp only [curve, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rcases le_or_gt (side s (A.coord i)) l with hlow | hhigh
  · rw [max_eq_right (sub_nonpos.mpr (hlow.trans hlt)),
        max_eq_right (sub_nonpos.mpr hlow),
        max_eq_right (sub_nonpos.mpr (hlow.trans (hlt.trans htr)))]
    simp
  · have hp := hl.trans_lt hhigh
    have he := (abs_of_pos hp).symm.trans (side_abs s _)
    have hu := hgap _ (radius_mem (ha i hi) (abs_pos.mp (hp.trans_eq he)))
    rw [← he] at hu
    have hr := hu.resolve_left (not_le.mpr hhigh)
    rw [max_eq_left (sub_nonneg.mpr (htr.trans hr)),
        max_eq_left (sub_nonneg.mpr hhigh.le),
        max_eq_left (sub_nonneg.mpr hr)]
    ring

end Table

/-- The adjacent knots around t, including the two boundary knots. -/
theorem bracket (R : Finset ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ l r : ℝ, 0 ≤ l ∧ l ≤ t ∧ t < r ∧ r ≤ 1 ∧ (l = 0 ∨ l ∈ R) ∧
      (r = 1 ∨ r ∈ R) ∧ ∀ u ∈ R, u ≤ l ∨ r ≤ u := by
  let L := insert (0 : ℝ) (R.filter (fun u => u ≤ t))
  let U := insert (1 : ℝ) (R.filter (fun u => t < u))
  have hz : 0 ∈ L := mem_insert_self _ _
  have ho : 1 ∈ U := mem_insert_self _ _
  let l := L.max' ⟨0, hz⟩
  let r := U.min' ⟨1, ho⟩
  have hl : l = 0 ∨ l ∈ R ∧ l ≤ t :=
    (mem_insert.mp (L.max'_mem _)).imp_right mem_filter.mp
  have hr : r = 1 ∨ r ∈ R ∧ t < r :=
    (mem_insert.mp (U.min'_mem _)).imp_right mem_filter.mp
  refine ⟨l, r, L.le_max' _ hz, ?_, ?_, U.min'_le _ ho,
    hl.imp_right And.left, hr.imp_right And.left, ?_⟩
  · exact hl.elim (fun h => h.symm ▸ ht0) And.right
  · exact hr.elim (fun h => h.symm ▸ ht1) And.right
  · intro u hu
    rcases le_or_gt u t with hut | hut
    · exact Or.inl (L.le_max' _ (mem_insert_of_mem (mem_filter.mpr ⟨hu, hut⟩)))
    · exact Or.inr (U.min'_le _ (mem_insert_of_mem (mem_filter.mpr ⟨hu, hut⟩)))

/-- If the left values were in the wrong order, an interior point
sufficiently close to zero would have the same strict discrepancy. -/
theorem left_endpoint_le {r x y z w : ℝ} (hr : 0 < r)
    (h : ∀ t : ℝ, 0 < t → t < r → (r - t) * x + t * z ≤ (r - t) * y + t * w) :
    x ≤ y := by
  by_contra! hd
  let M := max ((x - y) - (z - w)) 1
  have hm : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hpos := div_pos (mul_pos hr (sub_pos.mpr hd)) hm
  obtain ⟨t, ht, hsmall⟩ := exists_between (lt_min hr hpos)
  obtain ⟨htr, htm⟩ := lt_min_iff.mp hsmall
  have hb : (x - y) - (z - w) ≤ M := le_max_left _ _
  have hlt := (mul_le_mul_of_nonneg_left hb ht.le).trans_lt ((lt_div_iff hm).mp htm)
  linarith only [hlt, h t ht htr]

theorem curve_le_at_zero (ha : A.OnGrid S) (hb : B.OnGrid S) {s : Bool}
    (h : ∀ t : ℝ, 0 < t → t < 1 → A.curve s t ≤ B.curve s t) :
    A.curve s 0 ≤ B.curve s 0 := by
  obtain ⟨l, r, hl, hl0, hr, hr1, _, _, hgap⟩ :=
    bracket (radii S) le_rfl zero_lt_one
  have he : l = 0 := le_antisymm hl0 hl
  subst l
  apply left_endpoint_le (z := A.curve s r) (w := B.curve s r) hr
  intro t ht htr
  have hi := mul_le_mul_of_nonneg_left (h t ht (htr.trans_le hr1)) (sub_nonneg.mpr hr.le)
  rw [Table.chord ha s le_rfl ht.le htr.le hgap,
      Table.chord hb s le_rfl ht.le htr.le hgap, sub_zero] at hi
  exact hi

theorem radius_pos {r : ℝ} (hr : r ∈ radii S) : 0 < r := by
  obtain ⟨hne, him⟩ := mem_erase.mp hr
  obtain ⟨x, _, rfl⟩ := mem_image.mp him
  exact lt_of_le_of_ne (abs_nonneg x) (Ne.symm hne)

/-- A certificate for one sign. The checks at interior radii are the
original tests. Only the boundary at zero needs a different statistic. -/
def Certificate (S : Finset ℝ) (A : Table ι) (B : Table κ) (s : Bool) : Prop :=
  A.sideMass s ≤ B.sideMass s ∧
  ∀ r ∈ radii S, r < 1 → A.test r s ≤ B.test r s

theorem test_le_iff_curve_le {t : ℝ} (ht : 0 < t) (s : Bool) :
    A.test t s ≤ B.test t s ↔ A.curve s t ≤ B.curve s t := by
  rw [Table.test_curve, Table.test_curve, mul_le_mul_left ht]

/-- Checking one open-side mass and finitely many interior knots
decides the entire continuum of threshold inequalities for this sign. -/
theorem order_iff_certificate (ha : A.OnGrid S) (hb : B.OnGrid S)
    (hs : ∀ x ∈ S, |x| ≤ 1) (s : Bool) :
    (∀ t : ℝ, 0 < t → t < 1 → A.test t s ≤ B.test t s) ↔ Certificate S A B s := by
  constructor
  · intro h
    refine ⟨?_, fun r hr hr1 => h r (radius_pos hr) hr1⟩
    rw [← A.curve_zero, ← B.curve_zero]
    exact curve_le_at_zero ha hb fun t ht ht1 => (test_le_iff_curve_le ht s).mp (h t ht ht1)
  · rintro ⟨hzero, hk⟩ t ht ht1
    obtain ⟨l, r, hl, hlt, htr, hr, hlk, hrk, hgap⟩ := bracket (radii S) ht.le ht1
    have hleft : A.curve s l ≤ B.curve s l := by
      rcases hlk with rfl | he
      · rwa [Table.curve_zero, Table.curve_zero]
      · exact (test_le_iff_curve_le (radius_pos he) s).mp (hk l he (hlt.trans_lt ht1))
    have hright : A.curve s r ≤ B.curve s r := by
      rcases hr.lt_or_eq with hr1 | hr1
      · have he := hrk.resolve_left hr1.ne
        exact (test_le_iff_curve_le (radius_pos he) s).mp (hk r he hr1)
      · rw [hr1, Table.curve_one ha hs, Table.curve_one hb hs]
    apply (test_le_iff_curve_le ht s).mpr
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (hlt.trans_lt htr))
    rw [Table.chord ha s hl hlt htr.le hgap, Table.chord hb s hl hlt htr.le hgap]
    exact add_le_add (mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr htr.le))
      (mul_le_mul_of_nonneg_left hright (sub_nonneg.mpr hlt))

/-! ## Limits of finite testing -/

/-- Mass p/2 at each of ±r, and 1-p at zero. -/
def symmetric (r p : ℝ) : Table (Option Bool) where
  rows := {none, some true, some false}
  coord := fun i => i.elim 0 (fun s => side s r)
  weight := fun i => i.elim (1 - p) (fun _ => p / 2)

/-- Finite normalized laws, allowing an atom at zero. -/
def Normalized (A : Table ι) : Prop :=
  (∀ i ∈ A.rows, |A.coord i| ≤ 1 ∧ 0 ≤ A.weight i) ∧
  A.total = 1 ∧ ∀ s, A.sideMass s ≤ 1 / 2

theorem symmetric_side {r : ℝ} (hr : 0 < r) (p : ℝ) (s : Bool) :
    (symmetric r p).sideMass s = p / 2 := by
  cases s <;> simp [Table.sideMass, symmetric, side, hr, not_lt.mpr hr.le]

theorem symmetric_normalized {r p : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) : Normalized (symmetric r p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    cases i with
    | none => exact ⟨by simp [symmetric], sub_nonneg.mpr hp1⟩
    | some s =>
      change |side s r| ≤ 1 ∧ 0 ≤ p / 2
      rw [side_abs, abs_of_pos hr]
      exact ⟨hr1, div_nonneg hp (zero_le_two)⟩
  · simp [Table.total, symmetric]
  · intro s
    rw [symmetric_side hr]
    linarith only [hp1]

theorem symmetric_test {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (p : ℝ) (s : Bool) :
    (symmetric r p).test t s = p / 2 * (t * max (r - t) 0 / r) := by
  have hz : -r - t ≤ 0 := sub_nonpos.mpr ((neg_lt_zero.mpr hr).le.trans ht.le)
  cases s <;> simp [Table.test, symmetric, h, side, abs_of_pos hr, max_eq_right hz]

theorem positive_floor (T : Finset ℝ) (ht : ∀ t ∈ T, 0 < t) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ t ∈ T, d ≤ t := by
  let U := insert 1 T
  have ho : 1 ∈ U := mem_insert_self _ _
  refine ⟨U.min' ⟨1, ho⟩, ?_, U.min'_le _ ho, fun t h => U.min'_le t (mem_insert_of_mem h)⟩
  rcases mem_insert.mp (U.min'_mem ⟨1, ho⟩) with he | hm
  · rw [he]
    exact zero_lt_one
  · exact ht _ hm

/-- Even among symmetric two-point laws, no finite list of positive real
strikes works without a restriction on the coordinates. -/
theorem no_universal_finite_strikes (T : Finset ℝ) (ht : ∀ t ∈ T, 0 < t) :
    ∃ A B : Table (Option Bool), Normalized A ∧ Normalized B ∧
      (∀ s, A.sideMass s = 1 / 2 ∧ B.sideMass s = 1 / 2) ∧
      (∀ t ∈ T, ∀ s, A.test t s = B.test t s) ∧ ∃ x, A.mass x ≠ B.mass x := by
  obtain ⟨d, hd, hd1, hmin⟩ := positive_floor T ht
  have hd2 := half_pos hd
  have hlt := half_lt_self hd
  refine ⟨symmetric (d / 2) 1, symmetric d 1,
    symmetric_normalized hd2 (hlt.le.trans hd1) zero_le_one le_rfl,
    symmetric_normalized hd hd1 zero_le_one le_rfl, ?_, ?_, d, ?_⟩
  · intro s
    exact ⟨symmetric_side hd2 _ s, symmetric_side hd _ s⟩
  · intro t hmem s
    have hdt := hmin t hmem
    rw [symmetric_test hd2 (ht t hmem), symmetric_test hd (ht t hmem),
      max_eq_right (sub_nonpos.mpr hdt), max_eq_right (sub_nonpos.mpr (hlt.le.trans hdt))]
    simp
  · have hn : -(d / 2) ≠ d := (lt_trans (neg_lt_zero.mpr hd2) hd).ne
    have hm : -d ≠ d := (lt_trans (neg_lt_zero.mpr hd) hd).ne
    simp [Table.mass, symmetric, side, hd.ne, hlt.ne, hm, hn]

/-- A fixed grid including both endpoints and zero. -/
def fivePoints : Finset ℝ := {0, 1/2, -(1/2), 1, -1}

theorem half_le_mixture {t d : ℝ} (ht : 0 < t) (hd : 0 < d) (hd1 : d ≤ 1)
    (hdt : d ≤ t) (s : Bool) :
    (symmetric (1/2) 1).test t s ≤ (symmetric 1 (1-d)).test t s := by
  rw [symmetric_test (half_pos zero_lt_one) ht, symmetric_test zero_lt_one ht]
  rcases le_or_gt (1/2 : ℝ) t with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, zero_div, mul_zero, div_one]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hd1) zero_le_two)
      (mul_nonneg ht.le (le_max_right _ _))
  · rw [max_eq_left (sub_nonneg.mpr h.le),
        max_eq_left (sub_nonneg.mpr (h.le.trans (half_lt_self zero_lt_one).le))]
    have hdiff := add_nonneg (sub_nonneg.mpr hdt) (mul_nonneg hd.le ht.le)
    linarith only [mul_nonneg ht.le hdiff]

/-- Even with the support grid fixed, a finite list of positive strikes
alone need not certify order when the mass at zero can vary. -/
theorem no_finite_order_reduction (T : Finset ℝ) (ht : ∀ t ∈ T, 0 < t) :
    ∃ A B : Table (Option Bool), Normalized A ∧ Normalized B ∧
      A.OnGrid fivePoints ∧ B.OnGrid fivePoints ∧
      (∀ t ∈ T, ∀ s, A.test t s ≤ B.test t s) ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ B.test t true < A.test t true := by
  obtain ⟨d, hd, hd1, hmin⟩ := positive_floor T ht
  have ha : (symmetric (1/2) 1).OnGrid fivePoints := by
    rintro (_ | (_ | _)) _ <;> simp [symmetric, side, fivePoints]
  have hb : (symmetric 1 (1-d)).OnGrid fivePoints := by
    rintro (_ | (_ | _)) _ <;> simp [symmetric, side, fivePoints]
  refine ⟨symmetric (1/2) 1, symmetric 1 (1-d),
    symmetric_normalized (half_pos zero_lt_one) (half_lt_self zero_lt_one).le zero_le_one le_rfl,
    symmetric_normalized zero_lt_one le_rfl (sub_nonneg.mpr hd1) (sub_le_self _ hd.le),
    ha, hb, fun t hmem => half_le_mixture (ht t hmem) hd hd1 (hmin t hmem), ?_⟩
  by_contra! h
  have hzero := curve_le_at_zero ha hb (s := true)
    (fun t ht0 ht1 => (test_le_iff_curve_le ht0 true).mp (h t ht0 ht1))
  rw [Table.curve_zero, Table.curve_zero, symmetric_side (half_pos zero_lt_one),
    symmetric_side zero_lt_one] at hzero
  linarith only [hzero, hd]

end
end ThDisc

#print axioms ThDisc.rational_grid
#print axioms ThDisc.isolate
#print axioms ThDisc.samples_iff_off_zero
#print axioms ThDisc.mass_iff_total_and_samples
#print axioms ThDisc.finite_separation
#print axioms ThDisc.midpoint_grid
#print axioms ThDisc.midpoint_separation
#print axioms ThDisc.rational_separation
#print axioms ThDisc.real_separation
#print axioms ThDisc.order_iff_certificate
#print axioms ThDisc.no_universal_finite_strikes
#print axioms ThDisc.no_finite_order_reduction
