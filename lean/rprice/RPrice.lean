import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layering private prices in Chapter 10

The only statistical estimate used in the main proof is (20), stated in
`ThresholdBound`. All thresholds use one law of the read set and one vector
of counts stopped at the respective addresses. No independence of reads
or additivity of the private bill is assumed.
-/

noncomputable section
open Finset
namespace RPrice

/-! ## Finite integration on (0, ∞)

A grid contains distinct positive right endpoints. The left neighbor is
zero at the first endpoint. Prove the interval formula by removing the
largest endpoint, then restrict it to initial segments of any refinement.
-/

def peak (E : Finset ℝ) : ℝ :=
  (insert 0 E).max' (insert_nonempty _ _)

lemma peak_mem (E : Finset ℝ) : peak E ∈ insert 0 E :=
  max'_mem _ _

lemma le_peak {E : Finset ℝ} {t : ℝ} (ht : t ∈ E) : t ≤ peak E :=
  le_max' _ _ (mem_insert_of_mem ht)

lemma peak_le {E : Finset ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x ∈ E, x ≤ t) : peak E ≤ t := by
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact ht
  · exact h x hx

def Positive (E : Finset ℝ) := ∀ t ∈ E, 0 < t

def width (E : Finset ℝ) (t : ℝ) : ℝ :=
  t - peak (E.filter (· < t))

def layers (E : Finset ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ t ∈ E, width E t * g t

variable {E : Finset ℝ} {a b : ℝ}

/-- The segment with right endpoint t. -/
def Cell (E : Finset ℝ) (u t : ℝ) : Prop :=
  t ∈ E ∧ peak (E.filter (· < t)) < u ∧ u ≤ t

lemma cell_compare {u t : ℝ} (h : Cell E u t) (ha : a ∈ E) : u ≤ a ↔ t ≤ a := by
  refine ⟨fun hu => le_of_not_gt fun hlt => ?_, h.2.2.trans⟩
  exact h.2.1.not_le (hu.trans (le_peak (mem_filter.mpr ⟨ha, hlt⟩)))

theorem unique_cell {u : ℝ} (hu : 0 < u) (hmax : u ≤ peak E) :
    ∃! t, Cell E u t := by
  let F := E.filter (u ≤ ·)
  have hF : F.Nonempty := by
    rcases mem_insert.mp (peak_mem E) with he | he
    · exact (hu.not_le (hmax.trans_eq he)).elim
    · exact ⟨_, mem_filter.mpr ⟨he, hmax⟩⟩
  let t := F.min' hF
  have ht : t ∈ E ∧ u ≤ t := mem_filter.mp (min'_mem _ hF)
  have hcell : Cell E u t := by
    refine ⟨ht.1, ?_, ht.2⟩
    rcases mem_insert.mp (peak_mem (E.filter (· < t))) with he | he
    · exact he.trans_lt hu
    · have hx := mem_filter.mp he
      exact lt_of_not_ge fun h => hx.2.not_le (min'_le F _ (mem_filter.mpr ⟨hx.1, h⟩))
  exact ⟨t, hcell, fun _ h => le_antisymm ((cell_compare h ht.1).mp ht.2)
    ((cell_compare hcell h.1).mp h.2.2)⟩

lemma width_pos (hE : Positive E) {t : ℝ} (ht : t ∈ E) : 0 < width E t := by
  apply sub_pos.mpr
  rcases mem_insert.mp (peak_mem (E.filter (· < t))) with h | h
  · rw [h]
    exact hE t ht
  · exact (mem_filter.mp h).2

lemma sum_width (hE : Positive E) : ∑ t ∈ E, width E t = peak E := by
  induction E using Finset.induction_on_max with
  | h0 =>
    rw [sum_empty]
    symm
    simpa using peak_mem ∅
  | step a S ha ih =>
    have ha0 := hE a (mem_insert_self _ _)
    have has : a ∉ S := fun h => (lt_irrefl a) (ha a h)
    have htop : peak (insert a S) = a := by
      refine le_antisymm (peak_le ha0.le ?_) (le_peak (mem_insert_self _ _))
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact le_rfl
      · exact (ha t ht).le
    have hprev : (insert a S).filter (· < a) = S := by
      rw [filter_insert, if_neg (lt_irrefl _), filter_true_of_mem ha]
    have old : ∑ t ∈ S, width (insert a S) t = ∑ t ∈ S, width S t := by
      refine sum_congr rfl fun t ht => ?_
      unfold width
      rw [filter_insert, if_neg (not_lt.mpr (ha t ht).le)]
    rw [sum_insert has, old, ih (fun t ht => hE t (mem_insert_of_mem ht)), htop]
    unfold width
    rw [hprev, sub_add_cancel]


lemma width_prefix (hE : Positive E) (ha : a ∈ insert 0 E) :
    ∑ t ∈ E.filter (· ≤ a), width E t = a := by
  let P := E.filter (· ≤ a)
  have hp : Positive P := fun t ht => hE t (mem_filter.mp ht).1
  have htop : peak P = a := by
    rcases mem_insert.mp ha with rfl | ha
    · exact le_antisymm (peak_le le_rfl (fun _ h => (mem_filter.mp h).2))
        (le_max' _ _ (mem_insert_self 0 P))
    · exact le_antisymm (peak_le (hE a ha).le (fun _ h => (mem_filter.mp h).2))
        (le_peak (mem_filter.mpr ⟨ha, le_rfl⟩))
  refine Eq.trans ?_ ((sum_width hp).trans htop)
  refine sum_congr rfl fun t ht => ?_
  have h : P.filter (· < t) = E.filter (· < t) := by
    ext x
    simp only [P, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, h.2.le.trans (mem_filter.mp ht).2⟩, h.2⟩⟩
  unfold width
  rw [h]

lemma layers_mono (hE : Positive E) {g h : ℝ → ℝ}
    (hle : ∀ t ∈ E, g t ≤ h t) : layers E g ≤ layers E h :=
  sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hle t ht) (width_pos hE ht).le

lemma layers_add (E : Finset ℝ) (g h : ℝ → ℝ) :
    layers E (fun t => g t + h t) = layers E g + layers E h := by
  simp only [layers, mul_add, sum_add_distrib]

lemma layers_sub (E : Finset ℝ) (g h : ℝ → ℝ) :
    layers E (fun t => g t - h t) = layers E g - layers E h := by
  simp only [layers, mul_sub, sum_sub_distrib]

lemma layers_mul (E : Finset ℝ) (c : ℝ) (g : ℝ → ℝ) :
    layers E (fun t => c * g t) = c * layers E g := by
  unfold layers
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {ι : Type*} [Fintype ι]

lemma layers_sum (E : Finset ℝ) (g : ι → ℝ → ℝ) :
    layers E (fun t => ∑ i, g i t) = ∑ i, layers E (g i) := by
  simp only [layers, mul_sum]
  exact sum_comm

lemma layers_prefix (hE : Positive E) (ha : a ∈ insert 0 E) (x : ℝ) :
    layers E (fun t => if t ≤ a then x else 0) = a * x := by
  unfold layers
  simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul, width_prefix hE ha]

lemma layers_interval (hE : Positive E) (ha : a ∈ insert 0 E) (hb : b ∈ insert 0 E)
    (hab : a ≤ b) (x : ℝ) :
    layers E (fun t => if a < t ∧ t ≤ b then x else 0) = (b - a) * x := by
  have eq : (fun t => if a < t ∧ t ≤ b then x else 0) =
      fun t => (if t ≤ b then x else 0) - (if t ≤ a then x else 0) := by
    funext t
    rcases le_or_lt t a with h | h
    · simp [h, h.trans hab, not_lt.mpr h]
    · simp [h, not_le.mpr h]
  rw [eq, layers_sub, layers_prefix hE hb, layers_prefix hE ha, sub_mul]

/-! ## What a private read pays

The probability space can be pushed forward to the finite set of read
sets. An outcome is counted once if *any* of its addresses reaches t.
-/

def hit (w : ι → ℝ) (D : Finset ι) (t : ℝ) : ℝ :=
  if ∃ i ∈ D, t ≤ w i then 1 else 0

def readTail (w : ι → ℝ) (p : Finset ι → ℝ) (t : ℝ) : ℝ :=
  ∑ D, p D * hit w D t

def largest (w : ι → ℝ) (D : Finset ι) : ℝ := peak (D.image w)

variable {w : ι → ℝ}

lemma largest_empty (w : ι → ℝ) : largest w ∅ = 0 := by
  simpa [largest] using peak_mem (∅ : Finset ℝ)

lemma largest_singleton {i : ι} (hi : 0 ≤ w i) : largest w {i} = w i := by
  apply le_antisymm
  · apply peak_le hi
    simp
  · exact le_peak (mem_image_of_mem w (mem_singleton_self _))

lemma largest_mono (w : ι → ℝ) : Monotone (largest w) := by
  intro D D' h
  apply peak_le (le_max' _ _ (mem_insert_self 0 (D'.image w)))
  exact fun _ ht => le_peak (image_mono w h ht)

lemma largest_subadditive [DecidableEq ι] (w : ι → ℝ) (D D' : Finset ι) :
    largest w (D ∪ D') ≤ largest w D + largest w D' := by
  have hn : ∀ A, 0 ≤ largest w A :=
    fun A => (largest_empty w).symm.le.trans (largest_mono w (empty_subset A))
  apply peak_le (add_nonneg (hn D) (hn D'))
  intro t ht
  rw [image_union] at ht
  rcases mem_union.mp ht with h | h
  · exact (le_peak h).trans (le_add_of_nonneg_right (hn D'))
  · exact (le_peak h).trans (le_add_of_nonneg_left (hn D))

lemma hit_iff (D : Finset ι) {t : ℝ} (ht : 0 < t) :
    (∃ i ∈ D, t ≤ w i) ↔ t ≤ largest w D := by
  constructor
  · rintro ⟨i, hi, h⟩
    exact h.trans (le_peak (mem_image_of_mem w hi))
  · intro h
    rcases mem_insert.mp (peak_mem (D.image w)) with h0 | hm
    · exact (ht.not_le (h.trans_eq h0)).elim
    · obtain ⟨i, hi, he⟩ := mem_image.mp hm
      exact ⟨i, hi, h.trans_eq he.symm⟩

lemma layers_hit (hE : Positive E) (hw : ∀ i, w i ∈ E) (D : Finset ι) :
    layers E (hit w D) = largest w D := by
  have hm : largest w D ∈ insert 0 E := by
    rcases mem_insert.mp (peak_mem (D.image w)) with h | h
    · exact mem_insert.mpr (.inl h)
    · obtain ⟨i, _, hi⟩ := mem_image.mp h
      exact mem_insert_of_mem (show peak (D.image w) ∈ E by rw [← hi]; exact hw i)
  refine Eq.trans ?_ ((layers_prefix hE hm 1).trans (mul_one _))
  apply sum_congr rfl
  intro t ht
  simp only [hit, hit_iff D (hE t ht)]

theorem layers_readTail (hE : Positive E) (hw : ∀ i, w i ∈ E) (p : Finset ι → ℝ) :
    layers E (readTail w p) = ∑ D, p D * largest w D := by
  unfold readTail
  rw [layers_sum]
  exact sum_congr rfl fun D _ => by rw [layers_mul, layers_hit hE hw]

lemma largest_le_bill {f : Finset ι → ℝ} (hf : Monotone f) (hf0 : f ∅ = 0)
    (hw : ∀ i, w i = f {i}) (D : Finset ι) : largest w D ≤ f D := by
  refine peak_le (hf0.symm.le.trans (hf (empty_subset D))) ?_
  intro t ht
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
  rw [hw i]
  exact hf (singleton_subset_iff.mpr hi)

theorem layers_le_bill (hE : Positive E) (hw : ∀ i, w i ∈ E)
    {f p : Finset ι → ℝ} (hf : Monotone f) (hf0 : f ∅ = 0)
    (hs : ∀ i, w i = f {i}) (hp : ∀ D, 0 ≤ p D) :
    layers E (readTail w p) ≤ ∑ D, p D * f D := by
  rw [layers_readTail hE hw]
  exact sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (largest_le_bill hf hf0 hs D) (hp D)

/-! ## One interval per address

Private prices use left-closed buckets. Thresholds use right-closed
intervals. A tie at a power of two must go to opposite sides of these
two partitions.
-/

def level (j : ℤ) : ℝ := (2 : ℝ) ^ j

lemma level_pos (j : ℤ) : 0 < level j :=
  zpow_pos_of_pos (by norm_num) j

lemma level_succ (j : ℤ) : level (j + 1) = level j * 2 :=
  zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) _

lemma level_gap {j k : ℤ} (h : j < k) : level j * 2 ≤ level k := by
  rw [← level_succ]
  exact (zpow_le_iff_le (by norm_num : (1 : ℝ) < 2)).mpr (Int.add_one_le_of_lt h)

lemma price_level {x : ℝ} (hx : 0 < x) :
    ∃ j : ℤ, level j ≤ x ∧ x < level j * 2 := by
  obtain ⟨j, hl, hr⟩ := exists_mem_Ico_zpow hx (by norm_num : (1 : ℝ) < 2)
  exact ⟨j, hl, hr.trans_eq (level_succ j)⟩

lemma threshold_level {t : ℝ} (ht : 0 < t) :
    ∃ j : ℤ, level j / 2 < t ∧ t ≤ level j := by
  obtain ⟨k, hl, hr⟩ := exists_mem_Ioc_zpow ht (by norm_num : (1 : ℝ) < 2)
  refine ⟨k + 1, ?_, hr⟩
  rw [level_succ, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact hl

lemma bucket_iff_band {j k : ℤ} {x t : ℝ}
    (hx : level k ≤ x ∧ x < level k * 2)
    (ht : level j / 2 < t ∧ t ≤ level j) :
    (level j ≤ x ∧ x < level j * 2) ↔ (level k / 2 < t ∧ t ≤ level k) := by
  rcases lt_trichotomy j k with h | rfl | h
  · have hg := level_gap h
    exact iff_of_false (fun b => b.2.not_le (hg.trans hx.1)) (fun b => by linarith only [ht.2, hg, b.1])
  · exact iff_of_true hx ht
  · have hg := level_gap h
    exact iff_of_false (fun b => hx.2.not_le (hg.trans b.1)) (fun b => by linarith only [ht.1, hg, b.2])

def bucket (w v : ι → ℝ) (j : ℤ) : ℝ :=
  ∑ i, if level j ≤ w i ∧ w i < level j * 2 then v i else 0

def band (d v : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if d i / 2 < t ∧ t ≤ d i then v i else 0

def tail (w v : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if t ≤ w i then v i else 0

/-- The three kinds of integrand used in (20) are constant on each cell.
This also covers a cell crossing arbitrarily many empty dyadic buckets. -/
theorem cell_values {d : ι → ℝ} (hw : ∀ i, w i ∈ E)
    (hd : ∀ i, d i ∈ E) (hh : ∀ i, d i / 2 ∈ E)
    {u t : ℝ} (h : Cell E u t) (p : Finset ι → ℝ) (v : ι → ℝ) :
    readTail w p u = readTail w p t ∧ tail w v u = tail w v t ∧ band d v u = band d v t := by
  have hprice := fun i => cell_compare h (hw i)
  have hlow : ∀ i, d i / 2 < u ↔ d i / 2 < t := fun i => by
    rw [← not_le, ← not_le, cell_compare h (hh i)]
  have hhigh := fun i => cell_compare h (hd i)
  simp only [readTail, hit, tail, band, hprice, hlow, hhigh, and_self]

theorem above_grid {d : ι → ℝ} (hw : ∀ i, w i ∈ E) (hd : ∀ i, d i ∈ E)
    {u : ℝ} (h : peak E < u) (p : Finset ι → ℝ) (v : ι → ℝ) :
    readTail w p u = 0 ∧ tail w v u = 0 ∧ band d v u = 0 := by
  have hprice := fun i => ((le_peak (hw i)).trans_lt h).not_le
  have hhigh := fun i => ((le_peak (hd i)).trans_lt h).not_le
  simp [readTail, hit, tail, band, hprice, hhigh]

lemma bucket_eq_band {j : ℤ} {t : ℝ} {g : ι → ℤ}
    (hg : ∀ i, level (g i) ≤ w i ∧ w i < level (g i) * 2)
    (ht : level j / 2 < t ∧ t ≤ level j) (v : ι → ℝ) :
    bucket w v j = band (fun i => level (g i)) v t := by
  apply sum_congr rfl
  intro i _
  simp only [bucket_iff_band (hg i) ht]

/-- Any refinement containing all prices and band endpoints works. -/
theorem layers_band {d : ι → ℝ} (hE : Positive E)
    (hd : ∀ i, d i ∈ E) (hh : ∀ i, d i / 2 ∈ E) (v : ι → ℝ) :
    layers E (band d v) = ∑ i, d i / 2 * v i := by
  unfold band
  rw [layers_sum]
  apply sum_congr rfl
  intro i _
  have hi := hE _ (hd i)
  rw [layers_interval hE (mem_insert_of_mem (hh i)) (mem_insert_of_mem (hd i))
    (by linarith only [hi])]
  ring

theorem layers_tail (hE : Positive E) (hw : ∀ i, w i ∈ E) (v : ι → ℝ) :
    layers E (tail w v) = ∑ i, w i * v i := by
  unfold tail
  rw [layers_sum]
  exact sum_congr rfl fun i _ => layers_prefix hE (mem_insert_of_mem (hw i)) (v i)

lemma grid_exists {d : ι → ℝ} (hw : ∀ i, 0 < w i) (hd : ∀ i, 0 < d i) :
    ∃ E : Finset ℝ, Positive E ∧ (∀ i, w i ∈ E) ∧ (∀ i, d i ∈ E) ∧ (∀ i, d i / 2 ∈ E) := by
  refine ⟨univ.image w ∪ (univ.image d ∪ univ.image (fun i => d i / 2)), ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [mem_union, mem_image, mem_univ, true_and] at ht
    rcases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hw i
    · exact hd i
    · exact half_pos (hd i)
  · exact fun i => mem_union_left _ (mem_image_of_mem w (mem_univ i))
  · exact fun i => mem_union_right _ (mem_union_left _ (mem_image_of_mem d (mem_univ i)))
  · exact fun i => mem_union_right _ (mem_union_right _
      (mem_image_of_mem (fun i => d i / 2) (mem_univ i)))

/-! ## From the pointwise statistical estimate to the integrated inequality -/

/-- The pointwise inequality in (20) for bucket j and threshold t. -/
def ThresholdAt (w μ ell l q : ι → ℝ) (p : Finset ι → ℝ) (n r : ℝ) (j : ℤ) (t : ℝ) : Prop :=
    tail w ell t + (2 * r / (3 * √3)) * bucket w (fun i => μ i * l i) j -
        (3 / 2 * r ^ 2) * tail w (fun i => μ i * l i) t ≤
      readTail w p t + (1 / n) * bucket w (fun i => l i ^ 2 * q i) j

/-- Chapter 10, (20), including empty buckets. The sign-table prior, address
strengths `l`, read-set law `p`, own-stop expected counts `q` and baseline
`ell` do not depend on the threshold. The factor 1/n uses real division. -/
def ThresholdBound (w μ ell l q : ι → ℝ) (p : Finset ι → ℝ) (n r : ℝ) : Prop :=
  ∀ (j : ℤ) (t : ℝ), level j / 2 < t → t ≤ level j →
    ThresholdAt w μ ell l q p n r j t

variable {μ ell l q : ι → ℝ} {p f : Finset ι → ℝ} {n r τ : ℝ}

/-- Exact accounting before using monotonicity of the bill or rounding
the length of a tested interval. The two bucket terms have the *same*
per-address coefficient, and the private term is a maximum. -/
theorem integrated20 {g : ι → ℤ} (hw : ∀ i, 0 < w i)
    (hg : ∀ i, level (g i) ≤ w i ∧ w i < level (g i) * 2)
    (h20 : ThresholdBound w μ ell l q p n r) :
    (∑ i, w i * ell i) +
        (2 * r / (3 * √3)) * (∑ i, level (g i) / 2 * (μ i * l i)) -
        (3 / 2 * r ^ 2) * (∑ i, w i * (μ i * l i)) ≤
      (∑ D, p D * largest w D) +
        (1 / n) * (∑ i, level (g i) / 2 * (l i ^ 2 * q i)) := by
  let d := fun i => level (g i)
  let v := fun i => μ i * l i
  let z := fun i => l i ^ 2 * q i
  obtain ⟨E, hE, hew, hed, heh⟩ := grid_exists hw (fun i => level_pos (g i))
  have h : layers E (fun t => tail w ell t + (2 * r / (3 * √3)) * band d v t -
        (3 / 2 * r ^ 2) * tail w v t) ≤
      layers E (fun t => readTail w p t + (1 / n) * band d z t) := by
    apply layers_mono hE
    intro t ht
    obtain ⟨j, hl, hu⟩ := threshold_level (hE t ht)
    have he := h20 j t hl hu
    unfold ThresholdAt at he
    rw [bucket_eq_band hg ⟨hl, hu⟩, bucket_eq_band hg ⟨hl, hu⟩] at he
    exact he
  rw [layers_sub, layers_add, layers_mul, layers_mul, layers_add, layers_mul,
    layers_tail hE hew, layers_tail hE hew, layers_band hE hed heh,
    layers_band hE hed heh, layers_readTail hE hew] at h
  exact h

/-- The factor two in the count term is a consequence of interval
length, even when the same address is queried many times. -/
lemma test_cost_le {d z : ι → ℝ} (hd : ∀ i, d i ≤ w i)
    (hz : ∀ i, 0 ≤ z i) (hn : 0 < n) :
    (1 / n) * (∑ i, d i / 2 * z i) ≤ (1 / (2 * n)) * (∑ i, w i * z i) := by
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ (1 / n) * (w i / 2 * z i) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hd i) (by norm_num)) (hz i))
        (by positivity)
    _ = _ := by ring

lemma test_gain_le {d v : ι → ℝ} (hd : ∀ i, w i < d i * 2)
    (hv : ∀ i, 0 ≤ v i) (hr : 0 ≤ r) :
    (1 / (6 * √3)) * r * (∑ i, w i * v i) ≤
      (2 * r / (3 * √3)) * (∑ i, d i / 2 * v i) := by
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ (1 / (6 * √3)) * r * (d i * 2 * v i) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hd i).le (hv i)) (by positivity)
    _ = _ := by ring

/-- Equation (21). The baseline is arbitrary because it cancels against
the same weighted baseline in the budget (15). -/
theorem eq21 (hw : ∀ i, 0 < w i) (hμ : ∀ i, 0 ≤ μ i) (hl : ∀ i, 0 ≤ l i)
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ D, 0 ≤ p D)
    (hf : Monotone f) (hf0 : f ∅ = 0) (hs : ∀ i, w i = f {i})
    (hn : 0 < n) (hr : 0 ≤ r)
    (h15 : ∑ D, p D * f D ≤ (∑ i, w i * ell i) + τ)
    (h20 : ThresholdBound w μ ell l q p n r) :
    (1 / (6 * √3) - 3 / 2 * r) * r * (∑ i, w i * (μ i * l i)) ≤
      τ + (1 / (2 * n)) * (∑ i, w i * (l i ^ 2 * q i)) := by
  let g := fun i => Classical.choose (price_level (hw i))
  have hg : ∀ i, level (g i) ≤ w i ∧ w i < level (g i) * 2 :=
    fun i => Classical.choose_spec (price_level (hw i))
  have h := integrated20 hw hg h20
  have bill : ∑ D, p D * largest w D ≤ ∑ D, p D * f D :=
    sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (largest_le_bill hf hf0 hs D) (hp D)
  have hcost := test_cost_le (fun i => (hg i).1)
    (fun i => mul_nonneg (sq_nonneg (l i)) (hq i)) hn
  have hgain := test_gain_le (fun i => (hg i).2)
    (fun i => mul_nonneg (hμ i) (hl i)) hr
  linarith only [h, bill, h15, hcost, hgain]

/-! ## Choosing strengths, with no change of law within an integral -/

variable {c : ι → ℝ} {s B : ℝ}

def strength (w c : ι → ℝ) (s : ℝ) (i : ι) : ℝ :=
  min 1 (s * √(c i / w i))

def clipped (w μ c : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i, μ i * min (w i) (s * √(w i * c i))

def S (w μ c : ι → ℝ) : ℝ := ∑ i, μ i * √(w i * c i)

def meanCost (μ c : ι → ℝ) : ℝ := ∑ i, μ i * c i

lemma strength_valid (hw : ∀ i, 0 < w i) (hc : ∀ i, 0 < c i) (hs : 0 < s) (i : ι) :
    0 < strength w c s i ∧ strength w c s i ≤ 1 :=
  ⟨lt_min zero_lt_one (mul_pos hs (Real.sqrt_pos_of_pos (div_pos (hc i) (hw i)))),
    min_le_left _ _⟩

lemma coefficient_gt (hr : r ≤ 1 / 64) :
    (1 : ℝ) / 16 < 1 / (6 * √3) - 3 / 2 * r := by
  have hs : √(3 : ℝ) < 7 / 4 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [lt_sub_iff_add_lt, lt_div_iff (by positivity : (0 : ℝ) < 6 * √3)]
  have h := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg 3)
  linarith only [h, hs]

lemma price_sqrt {x y : ℝ} (hx : 0 < x) : x * √(y / x) = √(x * y) := by
  calc
    _ = √(x ^ 2 * (y / x)) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx.le]
    _ = _ := by congr 1; field_simp; ring

lemma clipped_eq (hw : ∀ i, 0 < w i) :
    (∑ i, w i * (μ i * strength w c s i)) = clipped w μ c s := by
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm, strength, mul_min_of_nonneg _ _ (hw i).le, mul_one,
    mul_left_comm (w i) s, price_sqrt (hw i)]

lemma strength_cost (hw : ∀ i, 0 < w i) (hc : ∀ i, 0 < c i)
    (hs : 0 < s) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, w i * (strength w c s i ^ 2 * q i)) ≤ s ^ 2 * ∑ i, c i * q i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hl := (strength_valid hw hc hs i).1
  have hu : strength w c s i ≤ s * √(c i / w i) := min_le_right _ _
  calc
    _ ≤ w i * ((s * √(c i / w i)) ^ 2 * q i) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left hl.le hu 2) (hq i)) (hw i).le
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (div_pos (hc i) (hw i)).le]
      have hw' := (hw i).ne'
      field_simp
      ring

/-- Equation (22) at a single positive scale, derived directly from
(15), (20) and a bound on the weighted own-stop counts. -/
theorem eq22 (hw : ∀ i, 0 < w i) (hμ : ∀ i, 0 ≤ μ i) (hc : ∀ i, 0 < c i)
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ D, 0 ≤ p D)
    (hf : Monotone f) (hf0 : f ∅ = 0) (hprice : ∀ i, w i = f {i})
    (hn : 0 < n) (hr : 0 < r) (hr64 : r ≤ 1 / 64) (hs : 0 < s)
    (h15 : ∑ D, p D * f D ≤ (∑ i, w i * ell i) + τ)
    (h20 : ThresholdBound w μ ell (strength w c s) q p n r)
    (hB : ∑ i, c i * q i ≤ B) :
    r / 16 * clipped w μ c s ≤ τ + s ^ 2 * B / (2 * n) := by
  have hl := fun i => (strength_valid hw hc hs i).1.le
  have h := eq21 hw hμ hl hq hp hf hf0 hprice hn hr.le h15 h20
  have gain := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (coefficient_gt hr64).le hr.le)
    (show 0 ≤ ∑ i, w i * (μ i * strength w c s i) from
      sum_nonneg fun i _ => mul_nonneg (hw i).le (mul_nonneg (hμ i) (hl i)))
  have cost := mul_le_mul_of_nonneg_left
    ((strength_cost hw hc hs hq).trans (mul_le_mul_of_nonneg_left hB (sq_nonneg s)))
    (show (0 : ℝ) ≤ 1 / (2 * n) by positivity)
  rw [← clipped_eq hw, show r / 16 = 1 / 16 * r by ring,
    show s ^ 2 * B / (2 * n) = 1 / (2 * n) * (s ^ 2 * B) by ring]
  exact (gain.trans h).trans (add_le_add le_rfl cost)

/-! ## Extracting the explicit constant -/

/-- Price-weighted clipping inequality by completing the square.
The bound holds even when the scale makes the quadratic negative. -/
lemma clip_quadratic {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (s : ℝ) :
    s * √(x * y) - s ^ 2 * y / 4 ≤ min x (s * √(x * y)) := by
  apply le_min
  · rw [Real.sqrt_mul hx]
    have h := sq_nonneg (2 * √x - s * √y)
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy] at h
    linarith only [h]
  · exact sub_le_self _ (by positivity)

theorem clipped_lower (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    (hμ : ∀ i, 0 ≤ μ i) (s : ℝ) :
    s * S w μ c - s ^ 2 * meanCost μ c / 4 ≤ clipped w μ c s := by
  unfold S meanCost clipped
  rw [mul_sum, mul_sum, Finset.sum_div, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  calc
    _ = μ i * (s * √(w i * c i) - s ^ 2 * c i / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (clip_quadratic (hw i) (hc i) s) (hμ i)

def scale (r τ X : ℝ) : ℝ := 32 * τ / (r * X)

lemma scale_balance {X : ℝ} (hr : 0 < r) (hX : 0 < X) (τ : ℝ) :
    r * scale r τ X * X = 32 * τ := by
  unfold scale
  field_simp
  ring

lemma scale_clip {X C : ℝ} (hr : 0 < r) (hX : 0 < X) (hC : 0 < C)
    (h16 : τ ≤ r * X ^ 2 / (32 * C)) : scale r τ X * C ≤ X := by
  rw [scale, div_mul_eq_mul_div, div_le_iff (mul_pos hr hX)]
  linarith only [(le_div_iff (by positivity : (0 : ℝ) < 32 * C)).mp h16]

/-- The clipping loss removes at most one quarter of the linear term.
Only the upper endpoint in (16) enters here. -/
lemma three_halves (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    (hμ : ∀ i, 0 ≤ μ i) (hr : 0 < r) (hs : 0 < s)
    (hbalance : r * s * S w μ c = 32 * τ)
    (hclip : s * meanCost μ c ≤ S w μ c) :
    3 * τ / 2 ≤ r / 16 * clipped w μ c s := by
  have h := mul_le_mul_of_nonneg_left hclip hs.le
  have hk : 3 / 4 * (s * S w μ c) ≤ clipped w μ c s := by
    linarith only [h, clipped_lower hw hc hμ s]
  linarith only [hbalance, mul_le_mul_of_nonneg_left hk hr.le]

/-- A reusable cancellation lemma. It also applies when a single term
of the clipped sum supplies the required gain. -/
lemma cancel_scale {X : ℝ} (hn : 0 < n) (hτ : 0 < τ)
    (hbalance : r * s * X = 32 * τ)
    (h : 3 * τ / 2 ≤ τ + s ^ 2 * B / (2 * n)) :
    n * r ^ 2 * X ^ 2 / (1024 * τ) ≤ B := by
  have h' : τ / 2 ≤ s ^ 2 * B / (2 * n) := by linarith only [h]
  have h'' : n * τ ≤ s ^ 2 * B := by
    linarith only [(le_div_iff (by positivity : (0 : ℝ) < 2 * n)).mp h']
  rw [div_le_iff (by positivity : (0 : ℝ) < 1024 * τ)]
  apply (mul_le_mul_right hτ).mp
  calc
    _ = (n * τ) * (r * X) ^ 2 := by ring
    _ ≤ (s ^ 2 * B) * (r * X) ^ 2 := mul_le_mul_of_nonneg_right h'' (sq_nonneg _)
    _ = B * (r * s * X) ^ 2 := by ring
    _ = _ := by rw [hbalance]; ring

/-- The last step needs (22) only at the specified scale. -/
theorem bound1024 (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) (hμ : ∀ i, 0 ≤ μ i)
    (hn : 0 < n) (hr : 0 < r) (hτ : 0 < τ)
    (hS : 0 < S w μ c) (hC : 0 < meanCost μ c)
    (h16 : τ ≤ r * S w μ c ^ 2 / (32 * meanCost μ c))
    (h22 : r / 16 * clipped w μ c (scale r τ (S w μ c)) ≤
      τ + scale r τ (S w μ c) ^ 2 * B / (2 * n)) :
    n * r ^ 2 * S w μ c ^ 2 / (1024 * τ) ≤ B := by
  have hs : 0 < scale r τ (S w μ c) := by unfold scale; positivity
  have hb := scale_balance hr hS τ
  have hk := scale_clip hr hS hC h16
  exact cancel_scale hn hτ hb ((three_halves hw hc hμ hr hs hb hk).trans h22)

/-- Full lower-bound calculation, with (20) as the external statistical input.
There is a single experiment at the chosen scale. The lower endpoint in (16)
and subadditivity of f are unnecessary for this implication. -/
theorem theorem2_lower [Nonempty ι]
    (hw : ∀ i, 0 < w i) (hμ : ∀ i, 0 < μ i) (hc : ∀ i, 0 < c i)
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ D, 0 ≤ p D)
    (hf : Monotone f) (hf0 : f ∅ = 0) (hprice : ∀ i, w i = f {i})
    (hn : 0 < n) (hr : 0 < r) (hr64 : r ≤ 1 / 64) (hτ : 0 < τ)
    (h16 : τ ≤ r * S w μ c ^ 2 / (32 * meanCost μ c))
    (h15 : ∑ D, p D * f D ≤ (∑ i, w i * ell i) + τ)
    (h20 : ThresholdBound w μ ell (strength w c (scale r τ (S w μ c))) q p n r)
    (hB : ∑ i, c i * q i ≤ B) :
    n * r ^ 2 * S w μ c ^ 2 / (1024 * τ) ≤ B := by
  have hS : 0 < S w μ c :=
    sum_pos (fun i _ => mul_pos (hμ i) (Real.sqrt_pos_of_pos (mul_pos (hw i) (hc i))))
      univ_nonempty
  have hC : 0 < meanCost μ c :=
    sum_pos (fun i _ => mul_pos (hμ i) (hc i)) univ_nonempty
  have hs : 0 < scale r τ (S w μ c) := by unfold scale; positivity
  apply bound1024 (fun i => (hw i).le) (fun i => (hc i).le) (fun i => (hμ i).le)
    hn hr hτ hS hC h16
  exact eq22 hw (fun i => (hμ i).le) hc hq hp hf hf0 hprice hn hr hr64 hs h15 h20 hB

/-! ## Outside (16), retaining part of the address mass

The experiment still uses the original address law. Only the nonnegative
terms on the gain side of (22) are reduced. This permits a separate range
test for any subset of addresses, or even a fractional selection.
-/

theorem retained_lower {ν : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) (hν : ∀ i, 0 ≤ ν i)
    (hle : ∀ i, ν i ≤ μ i) (hn : 0 < n) (hr : 0 < r) (hτ : 0 < τ)
    (hS : 0 < S w ν c) (hC : 0 < meanCost ν c)
    (hrange : τ ≤ r * S w ν c ^ 2 / (32 * meanCost ν c))
    (h22 : r / 16 * clipped w μ c (scale r τ (S w ν c)) ≤
      τ + scale r τ (S w ν c) ^ 2 * B / (2 * n)) :
    n * r ^ 2 * S w ν c ^ 2 / (1024 * τ) ≤ B := by
  have hs : 0 < scale r τ (S w ν c) := by unfold scale; positivity
  apply bound1024 hw hc hν hn hr hτ hS hC hrange
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h22
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (hle i)
    (le_min (hw i) (mul_nonneg hs.le (Real.sqrt_nonneg _)))

/-- Single unit-price address in the separation example. Neither the
mean public price nor the private prices of other addresses limit τ. -/
theorem unit_address_lower (a : ι) (hwa : w a = 1) (hca : c a = 1)
    (hw : ∀ i, 0 ≤ w i) (hμ : ∀ i, 0 ≤ μ i) (hma : 0 < μ a)
    (hn : 0 < n) (hr : 0 < r) (hτ : 0 < τ) (hrange : 32 * τ ≤ r * μ a)
    (h22 : r / 16 * clipped w μ c (scale r τ (μ a)) ≤
      τ + scale r τ (μ a) ^ 2 * B / (2 * n)) :
    n * r ^ 2 * μ a ^ 2 / (1024 * τ) ≤ B := by
  let s := scale r τ (μ a)
  have hs : 0 < s := div_pos (by positivity) (mul_pos hr hma)
  have hs1 : s ≤ 1 := (div_le_iff (mul_pos hr hma)).mpr (by simpa using hrange)
  have hg : μ a * s ≤ clipped w μ c s := by
    have h := single_le_sum (s := univ)
      (f := fun i => μ i * min (w i) (s * √(w i * c i)))
      (fun i _ => mul_nonneg (hμ i) (le_min (hw i) (mul_nonneg hs.le (Real.sqrt_nonneg _))))
      (mem_univ a)
    simpa only [hwa, hca, mul_one, Real.sqrt_one, min_eq_right hs1, clipped] using h
  have hb : r * s * μ a = 32 * τ := scale_balance hr hma τ
  apply cancel_scale hn hτ hb
  refine le_trans ?_ h22
  change 3 * τ / 2 ≤ r / 16 * clipped w μ c s
  linarith only [hτ, hb, mul_le_mul_of_nonneg_left hg hr.le]

/-- Put z = √e. The hypotheses allow a whole punctured neighborhood of
zero, and the conclusion is the claimed Ω(√e) own-stop bound. -/
theorem separation_stopped {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1 / 64)
    (a : ι) (hwa : w a = 1) (hca : c a = 1) (hma : μ a = 1 - z ^ 2)
    (hw : ∀ i, 0 ≤ w i) (hμ : ∀ i, 0 ≤ μ i)
    (h22 : z ^ 2 / 16 * clipped w μ c (scale (z ^ 2) (z ^ 3) (μ a)) ≤
      z ^ 3 + scale (z ^ 2) (z ^ 3) (μ a) ^ 2 * B / (2 * 2)) :
    z / 2048 ≤ B := by
  have hm : 1 / 2 ≤ μ a := by nlinarith only [hma, hz, hz']
  have range : 32 * z ^ 3 ≤ z ^ 2 * μ a := by
    have h : 32 * z ≤ μ a := by linarith only [hm, hz']
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg z)]
  refine le_trans ?_ (unit_address_lower a hwa hca hw hμ (by linarith only [hm])
    (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hz) (pow_pos hz 3) range h22)
  rw [le_div_iff (by positivity : 0 < 1024 * z ^ 3)]
  have hs : 1 / 4 ≤ μ a ^ 2 := by nlinarith only [hm]
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ z ^ 4)]

/-! ## Counting all calls, even those after a private read

Fix the random tape. Between two sign replies all other computation can
be folded into a deterministic decision from the reply history. The query
label records only the time and address. Prefix and proposed letter may
be recovered from that history and the tape. At termination retain just
the output bit under test. No uniform upper bound on run length is used.
-/

namespace AllCalls

variable {Q : Type*}

inductive Run (next : List Bool → Q ⊕ Bool) (reply : List Bool → Q → Bool) :
    List Bool → List Q → Bool → Prop
  | done {h y} (stop : next h = Sum.inr y) : Run next reply h [] y
  | ask {h a qs y} (step : next h = Sum.inl a)
      (rest : Run next reply (reply h a :: h) qs y) :
      Run next reply h (a :: qs) y

lemma miss_same {next : List Bool → Q ⊕ Bool} {o o' : List Bool → Q → Bool}
    {a : Q} {h : List Bool} {qs qs' : List Q} {y y' : Bool}
    (agree : ∀ h b, b ≠ a → o h b = o' h b)
    (base : Run next o h qs y) (alt : Run next o' h qs' y') (miss : a ∉ qs) :
    y = y' := by
  induction base generalizing qs' with
  | done stop =>
    cases alt with
    | done stop' => exact Sum.inr.inj (stop.symm.trans stop')
    | ask step _ => cases stop.symm.trans step
  | @ask h b qs y step _ ih =>
    cases alt with
    | done stop => cases step.symm.trans stop
    | @ask _ b' _ _ step' rest' =>
      obtain rfl := Sum.inl.inj (step.symm.trans step')
      have hb : b ≠ a := fun he => miss (List.mem_cons.mpr (.inl he.symm))
      rw [← agree h b hb] at rest'
      exact ih rest' (fun hm => miss (List.mem_cons.mpr (.inr hm)))

variable [DecidableEq Q]

/-- A witness for three coupled runs, projected to the set of query labels
in the base run and the two alternative output bits. Only the responses
at the target label are allowed to change. -/
def Coupled (a : Q) (D : Finset Q) (plus minus : Bool) : Prop :=
  ∃ (next : List Bool → Q ⊕ Bool) (o op om : List Bool → Q → Bool)
      (qs qp qm : List Q) (y : Bool),
    Run next o [] qs y ∧ Run next op [] qp plus ∧ Run next om [] qm minus ∧
    qs.toFinset = D ∧ (∀ h b, b ≠ a → o h b = op h b) ∧
    (∀ h b, b ≠ a → o h b = om h b)

def bit (x : Bool) : ℝ := if x then 1 else 0

def seen (a : Q) (D : Finset Q) : ℝ := if a ∈ D then 1 else 0

lemma bit_gap {a : Q} {D : Finset Q} {plus minus : Bool} (h : Coupled a D plus minus) :
    bit plus - bit minus ≤ seen a D := by
  by_cases ha : a ∈ D
  · cases plus <;> cases minus <;> norm_num [bit, seen, ha]
  · obtain ⟨_, _, _, _, qs, _, _, _, base, rp, rm, he, hp, hm⟩ := h
    have miss : a ∉ qs := fun hx => ha (he ▸ List.mem_toFinset.mpr hx)
    have eq := (miss_same hp base rp miss).symm.trans (miss_same hm base rm miss)
    simp [eq, seen, ha]

variable {Ω : Type*} [Fintype Ω]

/-- Exactness on the two perturbed rows fixes the two output probabilities.
No total-variation or first-touch estimate is assumed. -/
lemma hit_lower {a : Q} {D : Ω → Finset Q} {plus minus : Ω → Bool}
    {P : Ω → ℝ} {x : ℝ} (hp : ∀ ω, 0 ≤ P ω)
    (hc : ∀ ω, Coupled a (D ω) (plus ω) (minus ω))
    (hplus : ∑ ω, P ω * bit (plus ω) = (1 + x) / 2)
    (hminus : ∑ ω, P ω * bit (minus ω) = (1 - x) / 2) :
    x ≤ ∑ ω, P ω * seen a (D ω) := by
  have h := sum_le_sum (s := univ) fun ω _ =>
    mul_le_mul_of_nonneg_left (bit_gap (hc ω)) (hp ω)
  simp only [mul_sub, sum_sub_distrib, hplus, hminus] at h
  linarith only [h]

lemma distinct_le_calls (cost : Q → ℝ) (hc : ∀ a, 0 ≤ cost a) (qs : List Q) :
    ∑ a ∈ qs.toFinset, cost a ≤ (qs.map cost).sum := by
  induction qs with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [insert_eq_of_mem ha]
      exact ih.trans (le_add_of_nonneg_left (hc a))
    · rw [sum_insert ha]
      exact add_le_add le_rfl ih

lemma expected_distinct (cost : Q → ℝ) (P : Ω → ℝ) (D : Ω → Finset Q) [Fintype Q] :
    (∑ ω, P ω * ∑ a ∈ D ω, cost a) =
      ∑ a, cost a * ∑ ω, P ω * seen a (D ω) := by
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun a ω => cost a * (P ω * seen a (D ω)))]
  apply sum_congr rfl
  intro ω _
  rw [← Finset.sum_filter_of_ne (s := univ) (p := fun a => a ∈ D ω)
    (fun a _ h => by by_contra ha; simp [seen, ha] at h)]
  simp only [filter_mem_eq_inter, univ_inter]
  apply sum_congr rfl
  intro a ha
  simp [seen, ha, mul_comm]

variable {T : Type*} [Fintype T] [DecidableEq T] [DecidableEq ι]

/-- Chapter 10, paragraph after (22). The finite outcomes need only
record the set of visited pairs and the tested bits for each perturbation.
Their joint law may be the projection of an infinite random tape.
The result already holds for the price of the distinct pairs visited. -/
theorem all_call_floor {d : ℝ} {P : Ω → ℝ} {D : Ω → Finset (T × ι)}
    {plus minus : T × ι → Ω → Bool}
    (hp : ∀ ω, 0 ≤ P ω) (hc : ∀ i, 0 ≤ c i)
    (hr : r = d * √(Fintype.card T : ℝ))
    (hrun : ∀ a ω, Coupled a (D ω) (plus a ω) (minus a ω))
    (hplus : ∀ a, ∑ ω, P ω * bit (plus a ω) = (1 + d * μ a.2) / 2)
    (hminus : ∀ a, ∑ ω, P ω * bit (minus a ω) = (1 - d * μ a.2) / 2) :
    √(Fintype.card T : ℝ) * r * meanCost μ c ≤ ∑ ω, P ω * ∑ a ∈ D ω, c a.2 := by
  rw [expected_distinct (fun a : T × ι => c a.2)]
  calc
    _ = (Fintype.card T : ℝ) * (d * meanCost μ c) := by
      rw [hr, mul_left_comm _ d, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    _ = ∑ a : T × ι, c a.2 * (d * μ a.2) := by
      rw [Fintype.sum_prod_type]
      change _ = ∑ _ : T, ∑ i, c i * (d * μ i)
      rw [sum_const, card_univ, nsmul_eq_mul]
      unfold meanCost
      rw [mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (hit_lower hp (hrun a) (hplus a) (hminus a)) (hc a.2)

/-- For n = 2, μ₂ = r = e and c₂ = e⁻⁴, the second address alone
gives an all-call lower bound of √2/e². -/
theorem separation_all {e : ℝ} (he : 0 < e) (b : ι)
    (hμ : ∀ i, 0 ≤ μ i) (hc : ∀ i, 0 ≤ c i)
    (hmb : μ b = e) (hcb : c b = 1 / e ^ 4)
    (hfloor : √2 * e * meanCost μ c ≤ B) : √2 / e ^ 2 ≤ B := by
  have h : μ b * c b ≤ meanCost μ c :=
    single_le_sum (f := fun i => μ i * c i) (fun i _ => mul_nonneg (hμ i) (hc i)) (mem_univ b)
  calc
    _ = √2 * e * (μ b * c b) := by rw [hmb, hcb]; field_simp; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ √2 * e)).trans hfloor

end AllCalls

/-! ## Failure test for a tempting weakening of (20)

Both prices belong to the same bucket. Its tests only see thresholds at
most one. A payment on the cheaper address can then hide the absence of
all expensive reads. This is a counterexample to a weakened *implication*,
not a proposed exact sampler. We use the n = 2 baseline with unit strengths.
-/
namespace EmptyBuckets

def price (i : Bool) : ℝ := if i then 15 / 8 else 1
def mass (i : Bool) : ℝ := if i then 3 / 4 else 1 / 4
def baseline (r : ℝ) (i : Bool) : ℝ := r * mass i * (1 / √2)
def law (r : ℝ) (D : Finset Bool) : ℝ :=
  (if D = ∅ then 1 - 9 * r / 8 else 0) + (if D = {false} then 9 * r / 8 else 0)

lemma law_sum (r : ℝ) (F : Finset Bool → ℝ) :
    ∑ D, law r D * F D = (1 - 9 * r / 8) * F ∅ + (9 * r / 8) * F {false} := by
  simp [law, add_mul, ite_mul, sum_add_distrib]

lemma law_valid (hr : 0 < r) (hu : r ≤ 1 / 64) :
    (∀ D, 0 ≤ law r D) ∧ (∑ D, law r D = 1) := by
  constructor
  · intro D
    unfold law
    split_ifs <;> linarith only [hr, hu]
  · simpa using law_sum r (fun _ => 1)

lemma constants :
    (7 : ℝ) / 10 ≤ 1 / √2 ∧ 1 / √2 ≤ 18 / 25 ∧ 2 / (3 * √3) ≤ 2 / 5 := by
  have two := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have three := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [le_div_iff (by positivity : (0 : ℝ) < √2), div_le_iff (by positivity : (0 : ℝ) < √2),
    div_le_iff (by positivity : (0 : ℝ) < 3 * √3)]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [two]
  · nlinarith only [two, Real.sqrt_nonneg 2]
  · nlinarith only [three, Real.sqrt_nonneg 3]

lemma price_range (i : Bool) : 1 ≤ price i ∧ price i < 2 := by
  cases i <;> norm_num [price]

lemma mass_valid : (∀ i, 0 < mass i) ∧ (∑ i, mass i = 1) := by
  constructor
  · intro i
    cases i <;> norm_num [mass]
  · norm_num [mass, Fintype.sum_bool]

lemma occupied_zero {j : ℤ} (h : ∃ i, level j ≤ price i ∧ price i < level j * 2) :
    j = 0 := by
  obtain ⟨i, hl, hu⟩ := h
  have hz : level 0 = 1 := by norm_num [level]
  rcases lt_trichotomy j 0 with hj | hj | hj
  · linarith only [hu, level_gap hj, hz, (price_range i).1]
  · exact hj
  · linarith only [hl, level_gap hj, hz, (price_range i).2]

theorem occupied_tests (hr : 0 < r) (j : ℤ) (t : ℝ)
    (occupied : ∃ i, level j ≤ price i ∧ price i < level j * 2)
    (_hl : level j / 2 < t) (ht : t ≤ level j) :
    ThresholdAt price mass (baseline r) (fun _ => 1) (fun _ => 0) (law r) 2 r j t := by
  obtain rfl := occupied_zero occupied
  norm_num [level] at ht
  have ht' : t ≤ 15 / 8 := by linarith only [ht]
  unfold ThresholdAt readTail
  rw [law_sum]
  norm_num [tail, bucket, level, price, mass, baseline, hit, ht, ht', Fintype.sum_bool]
  have h2 := mul_le_mul_of_nonneg_left constants.2.1 hr.le
  have h3 := mul_le_mul_of_nonneg_left constants.2.2 hr.le
  rw [one_div] at h2
  rw [show 2 * r / (3 * √3) = r * (2 / (3 * √3)) by ring]
  linarith only [hr, h2, h3, sq_nonneg r]

theorem budget (hr : 0 < r) :
    ∑ D, law r D * largest price D ≤ (∑ i, price i * baseline r i) + r / 1024 := by
  rw [law_sum, largest_empty, largest_singleton (by norm_num [price] : 0 ≤ price false)]
  norm_num [Fintype.sum_bool, price, baseline, mass]
  have h2 := mul_le_mul_of_nonneg_left constants.1 hr.le
  rw [one_div] at h2
  linarith only [hr, h2]

/-- The budget holds and every occupied test passes, yet (21) fails
strictly for every r in the chapter's range. -/
theorem violates21 (hr : 0 < r) (hu : r ≤ 1 / 64) :
    r / 1024 + 1 / (2 * 2) * (∑ i, price i * ((1 : ℝ) ^ 2 * 0)) <
      (1 / (6 * √3) - 3 / 2 * r) * r * (∑ i, price i * (mass i * 1)) := by
  have hx : (∑ i, price i * (mass i * 1)) = 53 / 32 := by
    norm_num [Fintype.sum_bool, price, mass]
  rw [hx]
  simp only [mul_zero, sum_const_zero, add_zero]
  linarith only [hr, mul_lt_mul_of_pos_right (coefficient_gt hu) hr]

/-- The missing test can be pinned down to a single threshold above
the cheaper address. At that threshold the tested bucket is empty. -/
theorem missed_test (hr : 0 < r) (hu : r ≤ 1 / 64) :
    (¬ ∃ i, level 1 ≤ price i ∧ price i < level 1 * 2) ∧
    level 1 / 2 < 3 / 2 ∧ (3 : ℝ) / 2 ≤ level 1 ∧
    ¬ ThresholdAt price mass (baseline r) (fun _ => 1) (fun _ => 0) (law r) 2 r 1 (3 / 2) := by
  refine ⟨fun h => (by norm_num : (1 : ℤ) ≠ 0) (occupied_zero h),
    by norm_num [level], by norm_num [level], ?_⟩
  unfold ThresholdAt readTail
  rw [law_sum]
  norm_num [tail, bucket, level, price, mass, baseline, hit, Fintype.sum_bool]
  have h2 := mul_le_mul_of_nonneg_left constants.1 hr.le
  rw [one_div] at h2
  linarith only [hr, h2, mul_le_mul_of_nonneg_left hu hr.le]

end EmptyBuckets

#print axioms unique_cell
#print axioms layers_readTail
#print axioms layers_band
#print axioms integrated20
#print axioms eq21
#print axioms eq22
#print axioms bound1024
#print axioms theorem2_lower
#print axioms retained_lower
#print axioms separation_stopped
#print axioms AllCalls.all_call_floor
#print axioms AllCalls.separation_all
#print axioms EmptyBuckets.occupied_tests
#print axioms EmptyBuckets.budget
#print axioms EmptyBuckets.violates21
#print axioms EmptyBuckets.missed_test

end RPrice
