import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
noncomputable section
namespace ShHinge

/-!
# Preserving convex rewards with a bounded number of intervals

We work with real masses and real posterior values. No probability normalization
or centering is needed. Finite affine envelopes are decomposed on the whole
real line, so their values at merged posteriors are the original dual values.
-/

variable {ι : Type*}

/-- A finite sum of nonnegative multiples of one-sided hinges vanishing
at the origin. The two orientations can both have a knot at zero. -/
inductive HingeSum : (ℝ → ℝ) → Prop
  | zero : HingeSum (fun _ => 0)
  | right (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
      HingeSum (fun x => a * max (x - t) 0)
  | left (a t : ℝ) (ha : 0 ≤ a) (ht : t ≤ 0) :
      HingeSum (fun x => a * max (t - x) 0)
  | add {f g : ℝ → ℝ} (hf : HingeSum f) (hg : HingeSum g) :
      HingeSum (fun x => f x + g x)

theorem HingeSum.reflect {f : ℝ → ℝ} (hf : HingeSum f) : HingeSum (fun x => f (-x)) := by
  induction hf with
  | zero => exact .zero
  | right a t ha ht =>
    simpa only [sub_eq_add_neg, add_comm] using HingeSum.left a (-t) ha (neg_nonpos.mpr ht)
  | left a t ha ht =>
    simpa only [sub_neg_eq_add, add_comm] using HingeSum.right a (-t) ha (neg_nonneg.mpr ht)
  | add _ _ ih jh => exact .add ih jh

/-- The order characterization of the maximum of zero and finitely many
affine functions. The zero column is the failure option in the price dual. -/
def Envelope (s : Finset ι) (a c : ι → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y, f x ≤ y ↔ 0 ≤ y ∧ ∀ i ∈ s, a i * x + c i ≤ y

/-- Peel off a line with the earliest zero crossing. At and beyond that
crossing, lines of smaller slope can never win. The steeper lines, after
subtracting the pivot, are again nonpositive up to the crossing. -/
theorem right_envelope (s : Finset ι) (a c : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hc : ∀ i ∈ s, c i ≤ 0) :
    ∃ f, HingeSum f ∧ Envelope s a c f := by
  induction s using Finset.strongInductionOn generalizing a c with
  | _ s ih =>
    by_cases hs : s.Nonempty
    case neg =>
      refine ⟨_, .zero, ?_⟩
      simp [Envelope, not_nonempty_iff_eq_empty.mp hs]
    obtain ⟨j, hj, hfirst⟩ := s.exists_min_image (fun i => -c i / a i) hs
    let t := -c j / a j
    have aj := ha j hj
    have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr (hc j hj)) aj.le
    have pivot : a j * t + c j = 0 := by
      rw [show a j * t = -c j from mul_div_cancel₀ _ aj.ne', add_left_neg]
    have before (i) (hi : i ∈ s) : a i * t + c i ≤ 0 := by
      have h : t * a i ≤ -c i := (le_div_iff (ha i hi)).mp (hfirst i hi)
      linarith
    let u := s.filter (fun i => a j < a i)
    have hu : u ⊂ s := (ssubset_iff_of_subset (filter_subset _ s)).mpr
      ⟨j, hj, by simp⟩
    have residual (i) (hi : i ∈ u) (x : ℝ) (hx : x ≤ t) :
        (a i - a j) * x + (c i - c j) ≤ 0 := by
      obtain ⟨his, hi'⟩ := mem_filter.mp hi
      have h := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hi'.le)
      linarith [before i his]
    obtain ⟨r, hr, henv⟩ := ih u hu (fun i => a i - a j) (fun i => c i - c j)
      (fun i hi => sub_pos.mpr (mem_filter.mp hi).2)
      (fun i hi => by simpa using residual i hi 0 ht)
    refine ⟨_, .add (.right (a j) t aj.le ht) hr, ?_⟩
    intro x y
    change a j * max (x - t) 0 + r x ≤ y ↔ _
    rw [add_comm, ← le_sub_iff_add_le, henv]
    dsimp only
    rcases le_total x t with hx | hx
    · rw [max_eq_right (sub_nonpos.mpr hx), mul_zero, sub_zero]
      constructor
      · rintro ⟨hy, _⟩
        refine ⟨hy, fun i hi => le_trans ?_ hy⟩
        linarith [before i hi, mul_le_mul_of_nonneg_left hx (ha i hi).le]
      · exact fun h => ⟨h.1, fun i hi => (residual i hi x hx).trans h.1⟩
    · rw [max_eq_left (sub_nonneg.mpr hx)]
      have hp : 0 ≤ a j * (x - t) := mul_nonneg aj.le (sub_nonneg.mpr hx)
      constructor
      · rintro ⟨hy, hw⟩
        refine ⟨by linarith, fun i hi => ?_⟩
        rcases le_or_lt (a i) (a j) with hle | hgt
        · linarith [before i hi, mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hx)]
        · have h := hw i (mem_filter.mpr ⟨hi, hgt⟩)
          linarith
      · rintro ⟨_, hw⟩
        refine ⟨by linarith [hw j hj], fun i hi => ?_⟩
        linarith [hw i (mem_filter.mp hi).1]

/-- The positive-slope part agrees with the envelope on the positive ray
and vanishes on the opposite ray. -/
theorem Envelope.rightPart {s : Finset ι} {a c : ι → ℝ} {f : ℝ → ℝ}
    (h : Envelope s a c f) (h0 : f 0 = 0) :
    ∃ r, HingeSum r ∧ (∀ x, 0 ≤ x → f x = r x) ∧ (∀ x, x ≤ 0 → r x = 0) := by
  have hc (i) (hi : i ∈ s) : c i ≤ 0 := by
    simpa using ((h 0 0).mp h0.le).2 i hi
  obtain ⟨r, hr, e⟩ := right_envelope (s.filter (fun i => 0 < a i)) a c
    (fun _ hi => (mem_filter.mp hi).2) (fun i hi => hc i (mem_filter.mp hi).1)
  refine ⟨r, hr, fun x hx => ?_, fun x hx => ?_⟩
  · have er := (e x _).mp le_rfl
    have ef := (h x _).mp le_rfl
    refine le_antisymm ((h x _).mpr ⟨er.1, fun i hi => ?_⟩)
      ((e x _).mpr ⟨ef.1, fun i hi => ef.2 i (mem_filter.mp hi).1⟩)
    rcases le_or_lt (a i) 0 with hn | hp
    · exact (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hn hx) (hc i hi)).trans er.1
    · exact er.2 i (mem_filter.mpr ⟨hi, hp⟩)
  · refine le_antisymm ((e x 0).mpr ⟨le_rfl, fun i hi => ?_⟩) ((e x _).mp le_rfl).1
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le hx) (hc i hi)

/-- Every finite affine upper envelope with a zero option and value zero
at the origin has an exact nonnegative left/right hinge decomposition. -/
theorem Envelope.hingeSum {s : Finset ι} {a c : ι → ℝ} {f : ℝ → ℝ}
    (h : Envelope s a c f) (h0 : f 0 = 0) : HingeSum f := by
  have hneg : Envelope s (fun i => -a i) c (fun x => f (-x)) := by
    intro x y
    simpa only [mul_neg, neg_mul] using h (-x) y
  obtain ⟨r, hr, er, zr⟩ := h.rightPart h0
  obtain ⟨l, hl, el, zl⟩ := hneg.rightPart (by simpa using h0)
  have heq : f = fun x => r x + l (-x) := by
    funext x
    rcases le_total 0 x with hx | hx
    · rw [zl (-x) (neg_nonpos.mpr hx), add_zero, er x hx]
    · rw [zr x hx, zero_add]
      simpa using el (-x) (neg_nonneg.mpr hx)
  rw [heq]
  exact .add hr hl.reflect

section Selection

variable [DecidableEq ι]

/-- Keep the largest weights, allowing arbitrary ties. -/
theorem heaviest (s : Finset ι) (w : ι → ℝ) (n : ℕ) (hn : n ≤ s.card) :
    ∃ c ⊆ s, c.card = n ∧ ∀ i ∈ c, ∀ j ∈ s, j ∉ c → w j ≤ w i := by
  induction n generalizing s with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image w (card_pos.mp (by omega))
    obtain ⟨c, hsub, hcard, htop⟩ := ih (s.erase a) (by rw [card_erase_of_mem ha]; omega)
    have han : a ∉ c := fun h => (not_mem_erase a s) (hsub h)
    refine ⟨insert a c, insert_subset ha (hsub.trans (erase_subset _ _)), ?_, ?_⟩
    · rw [card_insert_of_not_mem han, hcard]
    · intro i hi j hj hj'
      rcases mem_insert.mp hi with rfl | hi
      · exact hmax j hj
      · simp only [mem_insert, not_or] at hj'
        exact htop i hi j (mem_erase.mpr ⟨hj'.1, hj⟩) hj'.2

/-- Cross-multiply the two means by summing the ordering inequality over
all retained/omitted pairs. No division by the size of either part. -/
theorem heaviest_bound {s c : Finset ι} {w : ι → ℝ} (hsub : c ⊆ s)
    (htop : ∀ i ∈ c, ∀ j ∈ s, j ∉ c → w j ≤ w i) :
    (c.card : ℝ) * (∑ i ∈ s, w i) ≤ (s.card : ℝ) * (∑ i ∈ c, w i) := by
  have h : (∑ _i ∈ c, ∑ j ∈ s \ c, w j) ≤ ∑ i ∈ c, ∑ _j ∈ s \ c, w i := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    exact htop i hi j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
  simp only [sum_const, nsmul_eq_mul, ← mul_sum] at h
  have hcard : ((s \ c).card : ℝ) + c.card = s.card := by
    rw [← Nat.cast_add, card_sdiff_add_card_eq_card hsub]
  rw [← sum_sdiff hsub, ← hcard, mul_add, add_mul]
  exact add_le_add_right h _

/-- From at most M candidate cuts, take at most K, retaining at least
K/M of their total weight. This includes the empty set of candidates. -/
theorem select_weights (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {K M : ℕ} (hKM : K ≤ M) (hs : s.card ≤ M) :
    ∃ c ⊆ s, c.card = min K s.card ∧ (K : ℝ) * (∑ i ∈ s, w i) ≤ (M : ℝ) * (∑ i ∈ c, w i) := by
  rcases le_total s.card K with h | h
  · exact ⟨s, Subset.rfl, (min_eq_right h).symm, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hKM)
      (sum_nonneg fun i _ => hw i)⟩
  obtain ⟨c, hcs, hcard, htop⟩ := heaviest s w K h
  have hb := heaviest_bound hcs htop
  rw [hcard] at hb
  exact ⟨c, hcs, hcard.trans (min_eq_left h).symm,
    hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (sum_nonneg fun i _ => hw i))⟩

end Selection

section Cuts

/-- A gap is named by its lower endpoint. Duplicate values contribute
only once, and no cut is placed after the greatest value. -/
def gaps (v : Finset ℝ) : Finset ℝ := v.filter fun x => ∃ y ∈ v, x < y

theorem card_gaps (v : Finset ℝ) : (gaps v).card = v.card - 1 := by
  by_cases hv : v.Nonempty
  · obtain ⟨z, hz, hm⟩ := v.exists_max_image id hv
    have h : gaps v = v.erase z := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxv, y, hy, hxy⟩ := mem_filter.mp hx
        exact mem_erase.mpr ⟨(hxy.trans_le (hm y hy)).ne, hxv⟩
      · intro hx
        obtain ⟨hne, hxv⟩ := mem_erase.mp hx
        exact mem_filter.mpr ⟨hxv, z, hz, lt_of_le_of_ne (hm x hxv) hne⟩
    rw [h, card_erase_of_mem hz]
  · simp [not_nonempty_iff_eq_empty.mp hv, gaps]

/-- The interval index counts selected gaps strictly to the left of x. -/
def label (c : Finset ℝ) (x : ℝ) : ℕ := (c.filter (· < x)).card

theorem label_mono (c : Finset ℝ) : Monotone (label c) := by
  intro x y hxy
  exact card_le_card (fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp h).1, lt_of_lt_of_le (mem_filter.mp h).2 hxy⟩)

theorem label_separates {c : Finset ℝ} {x y z : ℝ} (hz : z ∈ c)
    (hx : x ≤ z) (hy : z < y) : label c x < label c y := by
  apply card_lt_card
  have h : c.filter (· < x) ⊆ c.filter (· < y) :=
    fun _ ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,
      lt_trans (mem_filter.mp ht).2 (lt_of_le_of_lt hx hy)⟩
  exact (ssubset_iff_of_subset h).mpr
    ⟨z, mem_filter.mpr ⟨hz, hy⟩, fun h' => (not_lt_of_ge hx) (mem_filter.mp h').2⟩

/-- The image consists precisely of the labels with a nonempty fiber. -/
theorem card_labels (s : Finset ι) (b : ι → ℝ) (c : Finset ℝ) :
    (s.image (label c ∘ b)).card ≤ c.card + 1 := by
  have sub : s.image (label c ∘ b) ⊆ range (c.card + 1) := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))
  exact (card_le_card sub).trans_eq (card_range _)

/-- When both sides of a threshold occur, choose the last value at or below it.
The next distinct value is strictly above it, even at a tied threshold. -/
theorem locate_gap {v : Finset ℝ} {t : ℝ} (hl : ∃ x ∈ v, x < t)
    (hr : ∃ y ∈ v, t < y) :
    ∃ z ∈ gaps v, z ≤ t ∧ ∀ x ∈ v, x ≤ t → x ≤ z := by
  obtain ⟨x, hx, hxt⟩ := hl
  obtain ⟨y, hy, hty⟩ := hr
  obtain ⟨z, hz, hm⟩ := (v.filter (· ≤ t)).exists_max_image id
    ⟨x, mem_filter.mpr ⟨hx, hxt.le⟩⟩
  obtain ⟨hzv, hzt⟩ := mem_filter.mp hz
  exact ⟨z, mem_filter.mpr ⟨hzv, y, hy, lt_of_le_of_lt hzt hty⟩, hzt,
    fun u hu hut => hm u (mem_filter.mpr ⟨hu, hut⟩)⟩

end Cuts

section Grouping

/-- Unnormalized reward of the original letters. -/
def reward (s : Finset ι) (p b : ι → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ s, p i * f (b i)

def mass (s : Finset ι) (p : ι → ℝ) : ℝ := ∑ i ∈ s, p i

def mean (s : Finset ι) (p b : ι → ℝ) : ℝ :=
  (∑ i ∈ s, p i * b i) / mass s p

def cell (s : Finset ι) (b : ι → ℝ) (c : Finset ℝ) (j : ℕ) : Finset ι :=
  s.filter fun i => label c (b i) = j

/-- Merging replaces each occupied cell by its mass and weighted mean. -/
def grouped (s : Finset ι) (p b : ι → ℝ) (c : Finset ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ j ∈ s.image (label c ∘ b),
    mass (cell s b c j) p * f (mean (cell s b c j) p b)

variable {s : Finset ι} {p b : ι → ℝ} {c : Finset ℝ} {j : ℕ} {f : ℝ → ℝ}

theorem mass_pos (hp : ∀ i ∈ s, 0 < p i) (hs : s.Nonempty) : 0 < mass s p :=
  sum_pos hp hs

theorem cell_nonempty (hj : j ∈ s.image (label c ∘ b)) : (cell s b c j).Nonempty := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  exact ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩

theorem cell_pos (hp : ∀ i ∈ s, 0 < p i) (hj : j ∈ s.image (label c ∘ b)) :
    0 < mass (cell s b c j) p :=
  mass_pos (fun i hi => hp i (mem_filter.mp hi).1) (cell_nonempty hj)

theorem grouped_nonneg (hp : ∀ i ∈ s, 0 < p i) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ grouped s p b c f :=
  sum_nonneg fun _ hj => mul_nonneg (cell_pos hp hj).le (hf _)

theorem mean_le {t : ℝ} (hp : ∀ i ∈ s, 0 < p i) (hs : s.Nonempty)
    (hb : ∀ i ∈ s, b i ≤ t) : mean s p b ≤ t := by
  apply (div_le_iff (mass_pos hp hs)).mpr
  rw [mul_comm, mass, sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (hp i hi).le

theorem le_mean {t : ℝ} (hp : ∀ i ∈ s, 0 < p i) (hs : s.Nonempty)
    (hb : ∀ i ∈ s, t ≤ b i) : t ≤ mean s p b := by
  apply (le_div_iff (mass_pos hp hs)).mpr
  rw [mul_comm, mass, sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (hp i hi).le

/-- Exact preservation on a cell where a single affine formula applies
both at its samples and at its mean. -/
theorem affine_cell (hp : ∀ i ∈ s, 0 < p i) (hs : s.Nonempty) (a d : ℝ)
    (hmean : f (mean s p b) = a * mean s p b + d)
    (hf : ∀ i ∈ s, f (b i) = a * b i + d) :
    mass s p * f (mean s p b) = reward s p b f := by
  have hm : mass s p * mean s p b = ∑ i ∈ s, p i * b i :=
    mul_div_cancel₀ _ (mass_pos hp hs).ne'
  calc
    _ = a * (mass s p * mean s p b) + mass s p * d := by rw [hmean]; ring
    _ = _ := by
      rw [hm, mass, mul_sum, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i hi => by rw [hf i hi]; ring

/-- Merging a row of the form pᵢ(1 + σ bᵢ) agrees with the posterior
formula in the book, for either sign σ. -/
theorem merge_row (hp : ∀ i ∈ s, 0 < p i) (hs : s.Nonempty) (b : ι → ℝ) (σ : ℝ) :
    mass s p * (1 + σ * mean s p b) = ∑ i ∈ s, p i * (1 + σ * b i) :=
  affine_cell (f := fun x => 1 + σ * x) (b := b) hp hs σ 1 (add_comm _ _)
    (fun _ _ => add_comm _ _)

/-- The formulas include the knot on both sides. -/
def TwoPieces (t : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a d u v : ℝ, (∀ x, x ≤ t → f x = a * x + d) ∧ (∀ x, t ≤ x → f x = u * x + v)

def OneSide (s : Finset ι) (b : ι → ℝ) (t : ℝ) : Prop :=
  (∀ i ∈ s, b i ≤ t) ∨ (∀ i ∈ s, t ≤ b i)

theorem TwoPieces.preserve {t : ℝ} (hf : TwoPieces t f) (hp : ∀ i ∈ s, 0 < p i)
    (hs : s.Nonempty) (side : OneSide s b t) :
    mass s p * f (mean s p b) = reward s p b f := by
  obtain ⟨a, d, u, v, hl, hr⟩ := hf
  rcases side with h | h
  · exact affine_cell hp hs a d (hl _ (mean_le hp hs h)) (fun i hi => hl _ (h i hi))
  · exact affine_cell hp hs u v (hr _ (le_mean hp hs h)) (fun i hi => hr _ (h i hi))

theorem TwoPieces.grouped_eq {t : ℝ} (hf : TwoPieces t f) (hp : ∀ i ∈ s, 0 < p i)
    (side : ∀ j, OneSide (cell s b c j) b t) :
    grouped s p b c f = reward s p b f := by
  apply sum_image' (fun i => p i * f (b i))
  intro i hi
  exact hf.preserve (fun i hi => hp i (mem_filter.mp hi).1)
    (cell_nonempty (mem_image_of_mem (label c ∘ b) hi)) (side _)

end Grouping

section Allocation

variable {s : Finset ι} {p b : ι → ℝ} {f : ℝ → ℝ} {t : ℝ}

/-- Failure to lie on one closed side requires two *strict* witnesses. -/
theorem straddles (h : ¬ OneSide s b t) :
    (∃ i ∈ s, b i < t) ∧ (∃ i ∈ s, t < b i) := by
  obtain ⟨hl, hr⟩ := not_or.mp h
  obtain ⟨i, hi⟩ := not_forall.mp hr
  obtain ⟨j, hj⟩ := not_forall.mp hl
  exact ⟨⟨i, (Classical.not_imp.mp hi).1, lt_of_not_ge (Classical.not_imp.mp hi).2⟩,
    ⟨j, (Classical.not_imp.mp hj).1, lt_of_not_ge (Classical.not_imp.mp hj).2⟩⟩

/-- One cut suffices for every cell and for every refinement containing it. -/
theorem assign_gap (h : ¬ OneSide s b t) :
    ∃ z ∈ gaps (s.image b), ∀ c : Finset ℝ, z ∈ c → ∀ j, OneSide (cell s b c j) b t := by
  obtain ⟨⟨i, hi, hit⟩, ⟨l, hl, htl⟩⟩ := straddles h
  obtain ⟨z, hz, hzt, hm⟩ := locate_gap (v := s.image b)
    ⟨_, mem_image_of_mem b hi, hit⟩ ⟨_, mem_image_of_mem b hl, htl⟩
  refine ⟨z, hz, fun c hzc j => ?_⟩
  by_contra hcross
  obtain ⟨⟨x, hx, hxt⟩, ⟨y, hy, hty⟩⟩ := straddles hcross
  obtain ⟨hxs, hxj⟩ := mem_filter.mp hx
  have hyj : label c (b y) = j := (mem_filter.mp hy).2
  have hlt := label_separates hzc (hm _ (mem_image_of_mem b hxs) hxt.le) (hzt.trans_lt hty)
  exact (ne_of_lt hlt) (hxj.trans hyj.symm)

/-- The constant part d is preserved for free. Each w z records the
original contributions credited to a single gap z. Bounds hold
simultaneously for every choice of cuts, including the empty set. -/
def Allocation (s : Finset ι) (p b : ι → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (d : ℝ) (w : ℝ → ℝ), 0 ≤ d ∧ (∀ z, 0 ≤ w z) ∧
    reward s p b f = d + ∑ z ∈ gaps (s.image b), w z ∧
    ∀ c : Finset ℝ, d + (∑ z ∈ c, w z) ≤ grouped s p b c f

theorem TwoPieces.allocate (hf : TwoPieces t f) (hn : ∀ x, 0 ≤ f x)
    (hp : ∀ i ∈ s, 0 < p i) (b : ι → ℝ) : Allocation s p b f := by
  have he : 0 ≤ reward s p b f :=
    sum_nonneg fun i hi => mul_nonneg (hp i hi).le (hn _)
  by_cases h : OneSide s b t
  · refine ⟨reward s p b f, fun _ => 0, he, fun _ => le_rfl, by simp, fun c => ?_⟩
    have hcell (j) : OneSide (cell s b c j) b t := by
      rcases h with hl | hr
      · exact Or.inl fun i hi => hl i (mem_filter.mp hi).1
      · exact Or.inr fun i hi => hr i (mem_filter.mp hi).1
    rw [hf.grouped_eq hp hcell]
    simp
  obtain ⟨z, hz, hcut⟩ := assign_gap h
  refine ⟨0, fun x => if x = z then reward s p b f else 0, le_rfl, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    split
    · exact he
    · exact le_rfl
  · rw [zero_add, sum_ite_eq', if_pos hz]
  · intro c
    rw [zero_add, sum_ite_eq']
    by_cases hzc : z ∈ c
    · rw [if_pos hzc, hf.grouped_eq hp (hcut c hzc)]
    · rw [if_neg hzc]
      exact grouped_nonneg hp hn

theorem Allocation.add {g : ℝ → ℝ} (hf : Allocation s p b f) (hg : Allocation s p b g) :
    Allocation s p b (fun x => f x + g x) := by
  obtain ⟨d, w, hd, hw, he, hlow⟩ := hf
  obtain ⟨e, v, he', hv, heq, hlow'⟩ := hg
  refine ⟨d + e, fun z => w z + v z, add_nonneg hd he', fun z => add_nonneg (hw z) (hv z),
    ?_, fun c => ?_⟩
  · have h : reward s p b (fun x => f x + g x) = reward s p b f + reward s p b g := by
      simp only [reward, mul_add, sum_add_distrib]
    rw [h, he, heq, sum_add_distrib]
    ring
  · have h : grouped s p b c (fun x => f x + g x) = grouped s p b c f + grouped s p b c g := by
      simp only [grouped, mul_add, sum_add_distrib]
    rw [h, sum_add_distrib]
    linarith only [hlow c, hlow' c]

theorem HingeSum.allocate (hf : HingeSum f) (hp : ∀ i ∈ s, 0 < p i) (b : ι → ℝ) :
    Allocation s p b f := by
  induction hf with
  | zero =>
    exact ⟨0, fun _ => 0, le_rfl, fun _ => le_rfl, by simp [reward], by simp [grouped]⟩
  | right a t ha _ =>
    have h : TwoPieces t (fun x => a * max (x - t) 0) := by
      refine ⟨0, 0, a, -(a * t), fun x hx => ?_, fun x hx => ?_⟩
      · simp [max_eq_right (sub_nonpos.mpr hx)]
      · simp only [max_eq_left (sub_nonneg.mpr hx)]
        ring
    exact h.allocate (fun _ => mul_nonneg ha (le_max_right _ _)) hp b
  | left a t ha _ =>
    have h : TwoPieces t (fun x => a * max (t - x) 0) := by
      refine ⟨-a, a * t, 0, 0, fun x hx => ?_, fun x hx => ?_⟩
      · simp only [max_eq_left (sub_nonneg.mpr hx)]
        ring
      · simp [max_eq_right (sub_nonpos.mpr hx)]
    exact h.allocate (fun _ => mul_nonneg ha (le_max_right _ _)) hp b
  | add _ _ ih jh => exact ih.add jh

end Allocation

section Bounds

variable {s : Finset ι} {p b : ι → ℝ} {f : ℝ → ℝ} {k m : ℕ}

/-- The baseline needs no cut. Count only the cuts in the support,
using an upper bound on the number of *distinct* posterior values. -/
theorem Allocation.split (ha : Allocation s p b f)
    (hk : 2 ≤ k) (hkm : k ≤ m) (hm : (s.image b).card ≤ m) :
    ∃ c ⊆ gaps (s.image b), c.card = min (k - 1) ((s.image b).card - 1) ∧
      (s.image (label c ∘ b)).card ≤ k ∧
      ((k : ℝ) - 1) / ((m : ℝ) - 1) * reward s p b f ≤ grouped s p b c f := by
  obtain ⟨d, w, hd, hw, he, hlow⟩ := ha
  have hg : (gaps (s.image b)).card ≤ m - 1 :=
    (card_gaps _).trans_le (Nat.sub_le_sub_right hm 1)
  obtain ⟨c, hc, hn, hkeep⟩ :=
    select_weights _ w hw (Nat.sub_le_sub_right hkm 1) hg
  rw [card_gaps] at hn
  refine ⟨c, hc, hn, (card_labels s b c).trans (by omega), ?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ m),
    Nat.cast_one] at hkeep
  have hkm' : (k : ℝ) ≤ m := Nat.cast_le.mpr hkm
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hp := sub_pos.mpr hm'
  rw [he, div_mul_eq_mul_div, div_le_iff hp, mul_add, mul_comm (grouped _ _ _ _ _)]
  calc
    _ ≤ ((m : ℝ) - 1) * d + ((m : ℝ) - 1) * (∑ z ∈ c, w z) :=
      add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_right hkm' 1) hd) hkeep
    _ ≤ _ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hlow c) hp.le

theorem HingeSum.split (hf : HingeSum f) (hp : ∀ i ∈ s, 0 < p i)
    (hk : 2 ≤ k) (hkm : k ≤ m) (hm : (s.image b).card ≤ m) :
    ∃ c ⊆ gaps (s.image b), c.card = min (k - 1) ((s.image b).card - 1) ∧
      (s.image (label c ∘ b)).card ≤ k ∧
      ((k : ℝ) - 1) / ((m : ℝ) - 1) * reward s p b f ≤ grouped s p b c f :=
  (hf.allocate hp b).split hk hkm hm

/-- Main theorem for the dual in the book. The index set of affine
columns is independent of the alphabet, and the same f is used twice. -/
theorem Envelope.split {α : Type*} {u : Finset α} {a d : α → ℝ}
    (h : Envelope u a d f) (h0 : f 0 = 0) (hp : ∀ i ∈ s, 0 < p i)
    (hk : 2 ≤ k) (hkm : k ≤ m) (hm : (s.image b).card ≤ m) :
    ∃ c ⊆ gaps (s.image b), c.card = min (k - 1) ((s.image b).card - 1) ∧
      (s.image (label c ∘ b)).card ≤ k ∧
      ((k : ℝ) - 1) / ((m : ℝ) - 1) * reward s p b f ≤ grouped s p b c f :=
  (h.hingeSum h0).split hp hk hkm hm

end Bounds

section Dual

variable {α : Type*} (X : Finset ι) (J : Finset α) (σ : ι → ℝ) (u : ι → α → ℝ)

/-- Dual rewards in the notation of the finite price program. The inserted
zero is the failure column. Only the constant-tree inequalities are needed
to derive the hinge structure. -/
def dual (z : ℝ) : ℝ :=
  (insert 0 (J.image (fun j => ∑ x ∈ X, (1 + σ x * z) * u x j))).max'
    (insert_nonempty _ _)

theorem dual_hingeSum (hu : ∀ j ∈ J, ∑ x ∈ X, u x j ≤ 0) : HingeSum (dual X J σ u) := by
  let a := fun j => ∑ x ∈ X, σ x * u x j
  let d := fun j => ∑ x ∈ X, u x j
  have h : Envelope J a d (dual X J σ u) := by
    intro z y
    have line (j : α) : (∑ x ∈ X, (1 + σ x * z) * u x j) = a j * z + d j := by
      dsimp only [a, d]
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    simp [dual, max'_le_iff, line]
  apply h.hingeSum
  exact le_antisymm ((h 0 0).mpr ⟨le_rfl, fun j hj => by simpa [d] using hu j hj⟩)
    ((h 0 _).mp le_rfl).1

theorem dual_split {β : Type*} {s : Finset β} {p b : β → ℝ} {k m : ℕ}
    (hu : ∀ j ∈ J, ∑ x ∈ X, u x j ≤ 0) (hp : ∀ i ∈ s, 0 < p i)
    (hk : 2 ≤ k) (hkm : k ≤ m) (hm : (s.image b).card ≤ m) :
    ∃ c ⊆ gaps (s.image b), c.card = min (k - 1) ((s.image b).card - 1) ∧
      (s.image (label c ∘ b)).card ≤ k ∧
      ((k : ℝ) - 1) / ((m : ℝ) - 1) * reward s p b (dual X J σ u) ≤
        grouped s p b c (dual X J σ u) :=
  (dual_hingeSum X J σ u hu).split hp hk hkm hm

end Dual

/-- Explicit finite maximum including the zero column. -/
def payoff (u : Finset ι) (a d : ι → ℝ) (x : ℝ) : ℝ :=
  (insert 0 (u.image fun i => a i * x + d i)).max' (insert_nonempty _ _)

theorem payoff_envelope (u : Finset ι) (a d : ι → ℝ) : Envelope u a d (payoff u a d) := by
  intro x y
  simp [payoff, max'_le_iff]

section Convex

variable {l r : ℝ} {f : ℝ → ℝ}

/-- A supporting line on a finite set, including at either endpoint.
When there are no points on the left, take the least right secant. -/
theorem finite_support (hf : ConvexOn ℝ (Set.Icc l r) f) (v : Finset ℝ)
    (hv : ∀ x ∈ v, x ∈ Set.Icc l r) (x : ℝ) :
    ∃ a : ℝ, ∀ y ∈ v, a * y + (f x - a * x) ≤ f y := by
  by_cases hl : (v.filter (· < x)).Nonempty
  · obtain ⟨z, hz, hm⟩ := (v.filter (· < x)).exists_max_image
      (fun z => (f x - f z) / (x - z)) hl
    obtain ⟨hzv, hzx⟩ := mem_filter.mp hz
    refine ⟨(f x - f z) / (x - z), fun y hy => ?_⟩
    rcases lt_trichotomy y x with h | rfl | h
    · have hsec := (div_le_iff (sub_pos.mpr h)).mp (hm y (mem_filter.mpr ⟨hy, h⟩))
      linarith only [hsec]
    · exact le_of_eq (by ring)
    · have hsec := (le_div_iff (sub_pos.mpr h)).mp
        (hf.slope_mono_adjacent (hv z hzv) (hv y hy) hzx h)
      linarith only [hsec]
  by_cases hr : (v.filter (x < ·)).Nonempty
  · obtain ⟨z, _, hm⟩ := (v.filter (x < ·)).exists_min_image
      (fun z => (f z - f x) / (z - x)) hr
    refine ⟨(f z - f x) / (z - x), fun y hy => ?_⟩
    rcases lt_trichotomy y x with h | rfl | h
    · exact (hl ⟨y, mem_filter.mpr ⟨hy, h⟩⟩).elim
    · exact le_of_eq (by ring)
    · have hsec := (le_div_iff (sub_pos.mpr h)).mp (hm y (mem_filter.mpr ⟨hy, h⟩))
      linarith only [hsec]
  refine ⟨0, fun y hy => ?_⟩
  rcases lt_trichotomy y x with h | rfl | h
  · exact (hl ⟨y, mem_filter.mpr ⟨hy, h⟩⟩).elim
  · simp
  · exact (hr ⟨y, mem_filter.mpr ⟨hy, h⟩⟩).elim

/-- Exact agreement on any specified finite set of points. The envelope
need not agree with the given function between these points. -/
theorem finite_envelope (hf : ConvexOn ℝ (Set.Icc l r) f)
    (hn : ∀ x ∈ Set.Icc l r, 0 ≤ f x) (v : Finset ℝ)
    (hv : ∀ x ∈ v, x ∈ Set.Icc l r) :
    ∃ a d : ℝ → ℝ, ∀ x ∈ v, payoff v a d x = f x := by
  let a := fun x => Classical.choose (finite_support hf v hv x)
  let d := fun x => f x - a x * x
  have he := payoff_envelope v a d
  refine ⟨a, d, fun x hx => le_antisymm ?_ ?_⟩
  · exact (he x _).mpr ⟨hn x (hv x hx), fun z _ =>
      Classical.choose_spec (finite_support hf v hv z) x hx⟩
  · have h := ((he x _).mp le_rfl).2 x hx
    change a x * x + (f x - a x * x) ≤ payoff v a d x at h
    linarith only [h]

/-- Extension to arbitrary nonnegative convex functions on a closed
interval. The finite set includes *every possible cell mean*. It only
occurs in the existence proof and is not a proposed search procedure. -/
theorem convex_split {s : Finset ι} {p b : ι → ℝ} {k m : ℕ}
    (hf : ConvexOn ℝ (Set.Icc l r) f) (hn : ∀ x ∈ Set.Icc l r, 0 ≤ f x)
    (h0 : f 0 = 0) (hz : (0 : ℝ) ∈ Set.Icc l r) (hb : ∀ i ∈ s, b i ∈ Set.Icc l r)
    (hp : ∀ i ∈ s, 0 < p i) (hk : 2 ≤ k) (hkm : k ≤ m) (hm : (s.image b).card ≤ m) :
    ∃ c ⊆ gaps (s.image b), c.card = min (k - 1) ((s.image b).card - 1) ∧
      (s.image (label c ∘ b)).card ≤ k ∧
      ((k : ℝ) - 1) / ((m : ℝ) - 1) * reward s p b f ≤ grouped s p b c f := by
  classical
  let v := insert 0 (s.image b ∪ s.powerset.image (fun u => mean u p b))
  have hv (x) (hx : x ∈ v) : x ∈ Set.Icc l r := by
    rcases mem_insert.mp hx with rfl | h
    · exact hz
    rcases mem_union.mp h with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact hb i hi
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    have sub := mem_powerset.mp hu
    by_cases ne : u.Nonempty
    · have hu' : ∀ i ∈ u, 0 < p i := fun i hi => hp i (sub hi)
      exact ⟨le_mean hu' ne (fun i hi => (hb i (sub hi)).1),
        mean_le hu' ne (fun i hi => (hb i (sub hi)).2)⟩
    · simpa [not_nonempty_iff_eq_empty.mp ne, mean] using hz
  obtain ⟨a, d, hagree⟩ := finite_envelope hf hn v hv
  have hg0 := (hagree 0 (mem_insert_self _ _)).trans h0
  obtain ⟨c, hc, hn', hj, hkeep⟩ := (payoff_envelope v a d).split hg0 hp hk hkm hm
  have orig : reward s p b (payoff v a d) = reward s p b f := by
    refine sum_congr rfl fun i hi => congrArg (p i * ·) (hagree _ ?_)
    exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem b hi))
  have merged : grouped s p b c (payoff v a d) = grouped s p b c f := by
    refine sum_congr rfl fun j _ => congrArg (mass (cell s b c j) p * ·) (hagree _ ?_)
    have sub : cell s b c j ⊆ s := filter_subset _ _
    exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem (fun u => mean u p b)
      (mem_powerset.mpr sub)))
  rw [orig, merged] at hkeep
  exact ⟨c, hc, hn', hj, hkeep⟩

end Convex

/-- A chord through the original points can reward a merge too much.
Take samples -t, t-h, t+h, with equal weights on the last two. The
functions even agree on the entire ray up to t-h. -/
theorem chord_overestimates {t h : ℝ} (hh : 0 < h) (ht : h ≤ t) :
    ∃ f g : ℝ → ℝ, HingeSum f ∧ HingeSum g ∧
      (∀ x, x ≤ t - h ∨ x = t + h → f x = g x) ∧
      g ((t - h + (t + h)) / 2) = (f (t - h) + f (t + h)) / 2 ∧
      f ((t - h + (t + h)) / 2) < g ((t - h + (t + h)) / 2) := by
  have ht' := sub_nonneg.mpr ht
  refine ⟨_, _, .right 1 t zero_le_one (hh.le.trans ht),
    .right (1 / 2) (t - h) (by norm_num) ht', ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with hx | rfl
    · have hxt : x ≤ t := by linarith
      simp [max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr hxt)]
    · simp only [max_eq_left (show 0 ≤ t + h - t by linarith),
        max_eq_left (show 0 ≤ t + h - (t - h) by linarith)]
      ring
  · simp only [show (t - h + (t + h)) / 2 = t by ring,
      max_eq_left (show 0 ≤ t - (t - h) by linarith),
      max_eq_right (show t - h - t ≤ 0 by linarith),
      max_eq_left (show 0 ≤ t + h - t by linarith)]
    ring
  · simp only [show (t - h + (t + h)) / 2 = t by ring, sub_self, max_self,
      max_eq_left (show 0 ≤ t - (t - h) by linarith)]
    linarith

#print axioms Envelope.hingeSum
#print axioms select_weights
#print axioms label_mono
#print axioms assign_gap
#print axioms HingeSum.allocate
#print axioms HingeSum.split
#print axioms Envelope.split
#print axioms merge_row
#print axioms dual_split
#print axioms convex_split
#print axioms chord_overestimates

end ShHinge
