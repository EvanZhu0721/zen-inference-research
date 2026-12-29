import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-mass tree counting and the crossing charge

Section 6 of *How many inputs certify the cost of a second read?*
The component argument works with unrooted cuts. Each unpaid part travels
back to the unique exit facing its source. Empty Steiner nodes need no mass.
-/

noncomputable section
open Finset

namespace ClusterBudget

/-- The coefficient of the local bound after division by the label count. -/
def beta (k m : ℝ) : ℝ := (k - 2 + 4 / m) / k

/-- The fraction sent back to the other end of a branch of weight b. -/
def gap (r : ℝ) (b : ℕ) : ℝ := max (1 - r * b) 0

def debt (k m r : ℝ) (b : ℕ) : ℝ := gap r b * min k (m - b)

/-! ## Integer branch budget (11) -/

section Arithmetic

variable {k m : ℝ}

lemma beta_scale (hk : 3 ≤ k) (hm : 0 < m) :
    m * beta k m * k = (k - 2) * m + 4 := by
  have hk' : k ≠ 0 := by linarith
  unfold beta
  field_simp [hk']
  ring

lemma beta_lower (hk : 3 ≤ k) (hm : 2 ≤ m) : m + 4 ≤ 3 * (m * beta k m) := by
  have hk' : 0 < k := by linarith
  apply le_of_mul_le_mul_right _ hk'
  linarith only [beta_scale hk (show 0 < m by linarith),
    mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hm)]

lemma beta_third (hk : 3 ≤ k) (hm : 2 ≤ m) : (1 : ℝ) / 3 ≤ beta k m := by
  apply le_of_mul_le_mul_left _ (show 0 < m by linarith)
  linarith only [beta_lower hk hm]

lemma gap_nonneg (r : ℝ) (b : ℕ) : 0 ≤ gap r b := le_max_right _ _

lemma gap_short {b : ℕ} (hk : 3 ≤ k) (hm : 2 ≤ m) (h : 0 < gap (beta k m) b) :
    b ≤ 2 ∧ 2 * (b : ℝ) < m := by
  have hr := beta_third hk hm
  have hlt : beta k m * b < 1 := by
    unfold gap at h
    by_contra! hge
    exact (not_le.mpr h) (max_le (by linarith) le_rfl)
  constructor
  · by_contra! hb
    have hb' : (3 : ℝ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
    linarith [mul_le_mul hr hb' (by norm_num) (by linarith)]
  · by_contra! hb
    linarith [beta_lower hk hm, mul_le_mul_of_nonneg_left hb
      (show 0 ≤ beta k m by linarith)]

private lemma debt_scaled {b : ℕ} {u : ℝ} (hm : 2 ≤ m)
    (hu : 0 ≤ u) (hc : m * (1 - beta k m * b) * k ≤ u) :
    m * debt k m (beta k m) b ≤ u := by
  unfold debt gap
  rw [← mul_assoc]
  by_cases h : 1 - beta k m * b ≤ 0
  · rw [max_eq_right h, mul_zero, zero_mul]
    exact hu
  · rw [max_eq_left (le_of_not_ge h)]
    exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (mul_nonneg (by linarith) (by linarith))) hc

private lemma debt_one (hk : 3 ≤ k) (hm : 2 ≤ m) :
    m * debt k m (beta k m) 1 ≤ 2 * m - 4 := by
  apply debt_scaled hm (by linarith)
  push_cast
  linarith only [beta_scale hk (show 0 < m by linarith)]

private lemma debt_two (hk : 3 ≤ k) (hm : 2 ≤ m) :
    m * debt k m (beta k m) 2 ≤ max (m - 8) 0 := by
  apply debt_scaled hm (le_max_right _ _)
  push_cast
  apply le_trans _ (le_max_left _ _)
  linarith only [beta_scale hk (show 0 < m by linarith),
    mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ m by linarith)]

private lemma small_one (hk : 3 ≤ k) (hm : 2 ≤ m) (hm' : m ≤ 3) :
    1 + debt k m (beta k m) 1 ≤ beta k m * (m - 1) := by
  have low := beta_lower hk hm
  have hr := beta_third hk hm
  unfold debt gap
  push_cast
  rw [mul_one, min_eq_right (show m - 1 ≤ k by linarith)]
  rcases le_total 1 (beta k m) with h | h
  · rw [max_eq_right (by linarith : 1 - beta k m ≤ 0), zero_mul, add_zero]
    nlinarith
  · rw [max_eq_left (by linarith : 0 ≤ 1 - beta k m)]
    apply le_of_mul_le_mul_left _ (show 0 < m by linarith)
    linarith only [mul_le_mul_of_nonneg_right low (show 0 ≤ m - 1 by linarith),
      mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 4 - m by linarith)]

private lemma interval_one : Icc 1 2 = ({1, 2} : Finset ℕ) := by
  ext i
  simp only [mem_Icc, mem_insert, mem_singleton]
  omega

private lemma interval_two : Icc 2 2 = ({2} : Finset ℕ) := by
  ext i
  simp only [mem_Icc, mem_singleton]
  omega

private lemma large_one (hk : 3 ≤ k) (hm : 4 ≤ m) :
    1 + (debt k m (beta k m) 1 + debt k m (beta k m) 2) ≤
    beta k m * (m - 1) := by
  have h2 : 2 ≤ m := by linarith
  have low := mul_le_mul_of_nonneg_right (beta_lower hk h2)
    (show 0 ≤ m - 1 by linarith)
  have h := debt_two hk h2
  apply le_of_mul_le_mul_left _ (show 0 < m by linarith)
  rcases le_total (m - 8) 0 with h8 | h8
  · rw [max_eq_right h8] at h
    linarith only [h, low, debt_one hk h2,
      mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hm)]
  · rw [max_eq_left h8] at h
    linarith only [h, low, debt_one hk h2, sq_nonneg (2 * m - 9)]

private lemma large_two (hk : 3 ≤ k) (hm : 4 ≤ m) :
    1 + 2 * debt k m (beta k m) 2 ≤ beta k m * (m - 2) := by
  have h2 : 2 ≤ m := by linarith
  have low := mul_le_mul_of_nonneg_right (beta_lower hk h2) (sub_nonneg.mpr h2)
  have h := debt_two hk h2
  apply le_of_mul_le_mul_left _ (show 0 < m by linarith)
  rcases le_total (m - 8) 0 with h8 | h8
  · rw [max_eq_right h8] at h
    linarith only [h, low, hm, mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hm)]
  · rw [max_eq_left h8] at h
    linarith only [h, low, sq_nonneg (2 * m - 7)]

/-- Equation (11). Integer branch sizes and total weight, real label bound. -/
theorem branch_budget {M d : ℕ} (hk : 3 ≤ k) (hd : 1 ≤ d) (half : 2 * d ≤ M) :
    1 + (d : ℝ) * ∑ b ∈ Icc d 2, debt k M (beta k M) b ≤
      beta k M * ((M : ℝ) - d) := by
  have h2 : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  by_cases h1 : d = 1
  · subst d
    rw [interval_one, sum_insert (by simp), sum_singleton, Nat.cast_one, one_mul]
    by_cases h4 : 4 ≤ M
    · exact large_one hk (by exact_mod_cast h4)
    · have h3 : (M : ℝ) ≤ 3 := by exact_mod_cast (show M ≤ 3 by omega)
      have hz : gap (beta k M) 2 = 0 := by
        apply le_antisymm _ (gap_nonneg _ _)
        by_contra! h
        have ht := (gap_short hk h2 h).2
        norm_num at ht
        linarith
      rw [show debt k M (beta k M) 2 = 0 by unfold debt; rw [hz, zero_mul], add_zero]
      exact small_one hk h2 h3
  · have h4 : (4 : ℝ) ≤ M := by exact_mod_cast (show 4 ≤ M by omega)
    by_cases h : d = 2
    · subst d
      rw [interval_two, sum_singleton, Nat.cast_ofNat]
      exact large_two hk h4
    · have hempty : Icc d 2 = ∅ := by
        ext i
        simp only [mem_Icc, not_mem_empty, iff_false]
        omega
      rw [hempty, sum_empty, mul_zero, add_zero]
      have hhalf : 2 * (d : ℝ) ≤ M := by exact_mod_cast half
      linarith only [mul_le_mul_of_nonneg_left hhalf
        (show 0 ≤ beta k M by linarith [beta_third hk h2]), beta_lower hk h2, h4]

end Arithmetic

/-! ## Cross-component transfers on unrooted cuts -/

/-- Traces of the first-edge cuts of an unrooted component tree on its
positive nodes. The index type omits empty nodes. For distinct x,y, the
trace from x to y and the reverse trace cover every occupied node. They
can overlap when there are intermediate vertices. -/
structure Cuts (ι : Type*) where
  size : ι → ℕ
  positive : ∀ x, 0 < size x
  side : ι → ι → Finset ι
  target : ∀ {x y}, x ≠ y → y ∈ side x y
  exclude : ∀ x y, x ∉ side x y
  same : ∀ {x y z}, z ∈ side x y → side x z = side x y
  cover : ∀ {x y z}, x ≠ y → z ∉ side x y → z ∈ side y x

namespace Cuts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Cuts ι)

def wt (s : Finset ι) : ℕ := ∑ x ∈ s, T.size x
def total : ℕ := T.wt univ
def exits (x : ι) : Finset (Finset ι) := (univ.erase x).image (T.side x)

lemma exit_of_mem {x y : ι} {s : Finset ι} (hs : s ∈ T.exits x) (hy : y ∈ s) :
    x ≠ y ∧ T.side x y = s := by
  obtain ⟨z, _, rfl⟩ := mem_image.mp hs
  exact ⟨fun h => T.exclude x z (h.symm ▸ hy), T.same hy⟩

/-- Count each destination once, even if many of them use one exit. -/
lemma sum_exits {R : Type*} [AddCommMonoid R] (x : ι) (f : ι → R) :
    ∑ s ∈ T.exits x, ∑ y ∈ s, f y = ∑ y ∈ univ.erase x, f y := by
  have maps : ∀ y ∈ univ.erase x, T.side x y ∈ T.exits x :=
    fun y hy => mem_image_of_mem _ hy
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to maps f)
  refine sum_congr rfl fun s hs => ?_
  have e : s = (univ.erase x).filter (fun y => T.side x y = s) := by
    ext y
    rw [mem_filter, mem_erase]
    constructor
    · intro hy
      obtain ⟨hne, he⟩ := T.exit_of_mem hs hy
      exact ⟨⟨hne.symm, mem_univ _⟩, he⟩
    · rintro ⟨⟨hne, _⟩, he⟩
      rw [← he]
      exact T.target hne.symm
  rw [← e]

lemma wt_mono {s t : Finset ι} (h : s ⊆ t) : T.wt s ≤ T.wt t :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

lemma size_le {s : Finset ι} {x : ι} (hx : x ∈ s) : T.size x ≤ T.wt s := by
  have h := T.wt_mono (singleton_subset_iff.mpr hx)
  simpa only [wt, sum_singleton] using h

lemma outside {s : Finset ι} {x : ι} (hx : x ∉ s) : T.size x + T.wt s ≤ T.total := by
  have h := T.wt_mono (subset_univ (insert x s))
  rwa [wt, sum_insert hx] at h

lemma two {x y : ι} (h : x ≠ y) : 2 ≤ T.total := by
  have h₁ := T.size_le (T.target h)
  have h₂ := T.outside (T.exclude x y)
  have h₃ := T.positive x
  have h₄ := T.positive y
  omega

lemma reverse_cover {x y : ι} (h : x ≠ y) :
    T.total ≤ T.wt (T.side x y) + T.wt (T.side y x) := by
  have sub : univ \ T.side x y ⊆ T.side y x :=
    fun _ hz => T.cover h (mem_sdiff.mp hz).2
  have eq : T.wt (univ \ T.side x y) + T.wt (T.side x y) = T.total :=
    sum_sdiff (subset_univ _)
  have := T.wt_mono sub
  omega

/-- On the path towards d, passing a positive source strictly changes
the branch weight. This is why a debt at each integer is paid only once. -/
lemma nested_lt {x y d : ι} (h : x ≠ y) (hx : x ≠ d) (hy : y ∉ T.side x d) :
    T.wt (T.side x d) < T.wt (T.side y d) := by
  have disj : ∀ z ∈ T.side x d, z ∉ T.side x y := by
    intro z hz hz'
    apply hy
    rw [← T.same hz, T.same hz']
    exact T.target h
  have hd := T.cover h (disj _ (T.target hx))
  have sub : insert x (T.side x d) ⊆ T.side y d := by
    rw [T.same hd]
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact T.target h.symm
    · exact T.cover h (disj _ hz)
  have hle := T.wt_mono sub
  rw [wt, sum_insert (T.exclude x d)] at hle
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_left (T.positive x)) hle

lemma unique_small {x y d : ι} (hx : x ≠ d) (hy : y ≠ d)
    (hs : 2 * T.wt (T.side x d) < T.total)
    (he : T.wt (T.side x d) = T.wt (T.side y d)) : x = y := by
  by_contra h
  by_cases hxy : y ∈ T.side x d
  · by_cases hyx : x ∈ T.side y d
    · have le := T.reverse_cover h
      rw [T.same hxy, T.same hyx] at le
      omega
    · exact (T.nested_lt (Ne.symm h) hy hyx).ne he.symm
  · exact (T.nested_lt h hx hxy).ne he

variable {k : ℝ}

/-- The part of a directed mark charged to the return exit. -/
def due (k : ℝ) (z : ι → ι → ℝ) (x y : ι) : ℝ :=
  gap (beta k T.total) (T.wt (T.side x y)) * z x y

private lemma small {x y : ι} (hk : 3 ≤ k) (hne : x ≠ y)
    (ha : 0 < gap (beta k T.total) (T.wt (T.side x y))) :
    T.wt (T.side x y) ≤ 2 ∧ 2 * T.wt (T.side x y) < T.total := by
  have hM : (2 : ℝ) ≤ T.total := by exact_mod_cast T.two hne
  obtain ⟨h1,h2⟩ := gap_short hk hM ha
  exact ⟨h1, by exact_mod_cast h2⟩

/-- For any fixed return exit, the claimants inject into {d,...,2}.
Here d is the weight on the receiver's side of that exit. -/
lemma incoming {x : ι} {s : Finset ι} (hs : s ∈ T.exits x) (hk : 3 ≤ k)
    (z : ι → ι → ℝ) {W : ℝ} (hw : 0 ≤ W)
    (cap : ∀ y ∈ s, z y x ≤ min k (T.size y : ℝ) * W) :
    ∑ y ∈ s, T.due k z y x ≤
      (∑ b ∈ Icc (T.total - T.wt s) 2, debt k T.total (beta k T.total) b) * W := by
  let b := fun y => T.wt (T.side y x)
  let r := beta k T.total
  let a := s.filter (fun y => 0 < gap r (b y))
  have h₂ : (2 : ℝ) ≤ T.total := by
    obtain ⟨y,hy,_⟩ := mem_image.mp hs
    exact_mod_cast T.two (mem_erase.mp hy).1
  have sub : a.image b ⊆ Icc (T.total - T.wt s) 2 := by
    intro n hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
    obtain ⟨hys,hg⟩ := mem_filter.mp hy
    obtain ⟨hne,he⟩ := T.exit_of_mem hs hys
    have h := T.reverse_cover hne
    rw [he] at h
    exact mem_Icc.mpr ⟨Nat.sub_le_iff_le_add'.mpr h, (T.small hk hne.symm hg).1⟩
  have inj : ∀ y ∈ a, ∀ v ∈ a, b y = b v → y = v := by
    intro y hy v hv eq
    obtain ⟨hys,hg⟩ := mem_filter.mp hy
    have hne := (T.exit_of_mem hs hys).1.symm
    have hne' := (T.exit_of_mem hs (mem_filter.mp hv).1).1.symm
    exact T.unique_small hne hne' (T.small hk hne hg).2 eq
  calc
    _ = ∑ y ∈ a, T.due k z y x := by
      symm
      apply sum_subset (filter_subset _ _)
      intro y hy hya
      have he : gap r (b y) = 0 := le_antisymm
        (le_of_not_gt fun hg => hya (mem_filter.mpr ⟨hy,hg⟩)) (gap_nonneg _ _)
      exact show gap r (b y) * z y x = 0 by rw [he, zero_mul]
    _ ≤ ∑ y ∈ a, debt k T.total r (b y) * W := by
      refine sum_le_sum fun y hy => ?_
      have ho : (T.size y : ℝ) + b y ≤ T.total := by
        exact_mod_cast T.outside (T.exclude y x)
      unfold debt
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((cap y (mem_filter.mp hy).1).trans
        (mul_le_mul_of_nonneg_right (min_le_min_left k (by linarith)) hw)) (gap_nonneg _ _)
    _ = (∑ n ∈ a.image b, debt k T.total r n) * W := by rw [sum_image inj, sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hw
      apply sum_le_sum_of_subset_of_nonneg sub
      intro n hn _
      have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast (mem_Icc.mp hn).2
      exact mul_nonneg (gap_nonneg _ _) (le_min (by linarith) (by linarith))

/-- A source pays its retained marks plus claims travelling the other way.
This is one exit, irrespective of how many labels or partners use it. -/
lemma exit_budget {x : ι} {s : Finset ι} (hs : s ∈ T.exits x) (hk : 3 ≤ k)
    (z : ι → ι → ℝ) {C W : ℝ} (hc : 0 ≤ C) (hw : 0 ≤ W)
    (hwc : W ≤ T.size x * C)
    (hz : ∀ y ∈ s, 0 ≤ z x y) (out : ∑ y ∈ s, z x y ≤ C)
    (cap : ∀ y ∈ s, z y x ≤ min k (T.size y : ℝ) * W) :
    ∑ y ∈ s, (z x y - T.due k z x y + T.due k z y x) ≤
      beta k T.total * T.wt s * C := by
  let r := beta k T.total
  let d := T.total - T.wt s
  have h₂ : (2 : ℝ) ≤ T.total := by
    obtain ⟨y,hy,_⟩ := mem_image.mp hs
    exact_mod_cast T.two (mem_erase.mp hy).1
  have ho : T.size x + T.wt s ≤ T.total := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hs
    exact T.outside (T.exclude x y)
  have hsize : T.size x ≤ d := Nat.le_sub_of_add_le ho
  have hd : 1 ≤ d := (T.positive x).trans_le hsize
  rw [sum_add_distrib]
  by_cases half : 2 * d ≤ T.total
  · let u := ∑ b ∈ Icc d 2, debt k T.total r b
    have hu : 0 ≤ u := by
      apply sum_nonneg
      intro b hb
      have hb' : (b : ℝ) ≤ 2 := by exact_mod_cast (mem_Icc.mp hb).2
      exact mul_nonneg (gap_nonneg _ _) (le_min (by linarith) (by linarith))
    have hd' : (T.size x : ℝ) ≤ d := by exact_mod_cast hsize
    have hsub : (T.total : ℝ) - d = T.wt s := by
      rw [show (d : ℝ) = T.total - (T.wt s : ℝ) from Nat.cast_sub (by omega)]
      ring
    have h11 : 1 + (d : ℝ) * u ≤ r * T.wt s := by
      rw [← hsub]
      exact branch_budget hk hd half
    calc
      _ ≤ C + u * W := by
        refine add_le_add (le_trans (sum_le_sum ?_) out) (T.incoming hs hk z hw cap)
        intro y hy
        exact sub_le_self _ (mul_nonneg (gap_nonneg _ _) (hz y hy))
      _ ≤ C + u * (d * C) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hwc.trans (mul_le_mul_of_nonneg_right hd' hc)) hu)
      _ = (1 + d * u) * C := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h11 hc
  · have zero : ∑ y ∈ s, T.due k z y x = 0 := by
      apply sum_eq_zero
      intro y hy
      obtain ⟨hne,he⟩ := T.exit_of_mem hs hy
      have hg : gap r (T.wt (T.side y x)) = 0 := by
        apply le_antisymm _ (gap_nonneg _ _)
        by_contra! hp
        have lt := (T.small hk hne.symm hp).2
        have le := T.reverse_cover hne
        rw [he] at le
        omega
      exact show gap r (T.wt (T.side y x)) * z y x = 0 by rw [hg, zero_mul]
    rw [zero, add_zero]
    calc
      _ ≤ ∑ y ∈ s, r * T.wt s * z x y := by
        refine sum_le_sum fun y hy => ?_
        unfold due
        rw [(T.exit_of_mem hs hy).2]
        have hg : 1 - r * T.wt s ≤ gap r (T.wt s) := le_max_left _ _
        change z x y - gap r (T.wt s) * z x y ≤ _
        linarith only [mul_le_mul_of_nonneg_right hg (hz y hy)]
      _ ≤ _ := by
        rw [← mul_sum]
        have hr : 0 ≤ r := le_trans (by norm_num) (beta_third hk h₂)
        exact mul_le_mul_of_nonneg_left out (mul_nonneg hr (Nat.cast_nonneg _))

/-- Cross-component marks. Entries are directed, so a pair marked at
both ends contributes twice. No exchange symmetry is required. -/
theorem cross_components (hk : 3 ≤ k) (z : ι → ι → ℝ) (C W : ι → ℝ)
    (hc : ∀ x, 0 ≤ C x) (hw : ∀ x, 0 ≤ W x)
    (hwc : ∀ x, W x ≤ T.size x * C x)
    (hz : ∀ x y, 0 ≤ z x y) (diag : ∀ x, z x x = 0)
    (out : ∀ x, ∀ s ∈ T.exits x, ∑ y ∈ s, z x y ≤ C x)
    (cap : ∀ x y, x ≠ y → z x y ≤ min k (T.size x : ℝ) * W y) :
    ∑ x, ∑ y, z x y ≤
      ∑ x, beta k T.total * ((T.total : ℝ) - T.size x) * C x := by
  let g := fun x y => z x y - T.due k z x y + T.due k z y x
  have cancel : ∑ x, ∑ y, g x y = ∑ x, ∑ y, z x y := by
    simp only [g, sum_add_distrib, sum_sub_distrib]
    rw [sum_comm (f := fun x y => T.due k z y x), sub_add_cancel]
  rw [← cancel]
  apply sum_le_sum
  intro x _
  have erase : ∑ y ∈ univ.erase x, g x y = ∑ y, g x y := by
    simpa only [g, sub_add_cancel, diag, add_zero] using
      (sum_erase_add univ (g x) (mem_univ x))
  have weights : ∑ s ∈ T.exits x, (T.wt s : ℝ) = (T.total : ℝ) - T.size x := by
    rw [← Nat.cast_sum]
    change (↑(∑ s ∈ T.exits x, ∑ y ∈ s, T.size y) : ℝ) = _
    rw [T.sum_exits]
    apply eq_sub_of_add_eq
    rw [← Nat.cast_add, sum_erase_add _ _ (mem_univ x)]
    rfl
  rw [← erase, ← T.sum_exits, ← weights, mul_sum, sum_mul]
  refine sum_le_sum fun s hs => T.exit_budget hs hk z (hc x) (hw x) (hwc x)
    (fun y _ => hz x y) (out x s hs) ?_
  exact fun y hy => cap y x (T.exit_of_mem hs hy).1.symm

end Cuts

/-! ## Vertex, edge and label capacities for (9) and (10) -/

/-- Destination capacity at one source, for marks sent to a fixed
component. Different starting vertices can use different labels. -/
theorem label_capacity {V L : Type*} [Fintype V] [Fintype L] [DecidableEq L]
    (label : V → L) (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) {W : ℝ}
    (cap : ∀ l, ∑ v ∈ univ.filter (fun v => label v = l), z v ≤ W) :
    ∑ v, z v ≤ min (Fintype.card L : ℝ) (Fintype.card V : ℝ) * W := by
  classical
  have bound (s : Finset L) (maps : ∀ v ∈ (univ : Finset V), label v ∈ s) :
      ∑ v, z v ≤ s.card * W := by
    calc
      _ = ∑ l ∈ s, ∑ v ∈ univ.filter (fun v => label v = l), z v :=
        (sum_fiberwise_of_maps_to maps z).symm
      _ ≤ ∑ _l ∈ s, W := sum_le_sum fun l _ => cap l
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rcases le_total (Fintype.card L : ℝ) (Fintype.card V : ℝ) with h | h
  · rw [min_eq_left h]
    exact bound univ fun _ _ => mem_univ _
  · rw [min_eq_right h]
    calc
      _ ≤ ∑ _v : V, W := by
        apply sum_le_sum
        intro v _
        have sub : ({v} : Finset V) ⊆ univ.filter (fun w => label w = label v) :=
          singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, rfl⟩)
        have le := sum_le_sum_of_subset_of_nonneg (f := z) sub (fun w _ _ => hz w)
        rw [sum_singleton] at le
        exact le.trans (cap _)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The only rooting property needed of an occupied tree is that its
edges correspond bijectively to the nonroot vertices via the child map.
The edge mass is independent of the choice of root. -/
structure Component (V E : Type*) where
  a : V → ℝ
  good : E → ℝ
  child : V → E → V
  apart : ∀ r e, child r e ≠ r
  injective : ∀ r, Function.Injective (child r)
  onto : ∀ r v, v ≠ r → ∃ e, child r e = v
  nonneg : ∀ v, 0 ≤ a v
  feasible : ∀ r e, good e ≤ a (child r e)

namespace Component

variable {V E : Type*} [Fintype V] [Fintype E] (A : Component V E)

def W : ℝ := ∑ v, A.a v
def C : ℝ := A.W - ∑ e, A.good e

lemma reindex (r : V) (f : V → ℝ) :
    ∑ e, f (A.child r e) + f r = ∑ v, f v := by
  classical
  refine Eq.trans ?_ (sum_erase_add _ _ (mem_univ r))
  apply congrArg (· + f r)
  apply sum_bij (fun e _ => A.child r e)
  · exact fun e _ => mem_erase.mpr ⟨A.apart r e, mem_univ _⟩
  · exact fun _ _ _ _ h => A.injective r h
  · intro v hv
    obtain ⟨e, he⟩ := A.onto r v (mem_erase.mp hv).1
    exact ⟨e, mem_univ e, he⟩
  · exact fun _ _ => rfl

/-- The equality in (10). -/
theorem root_identity (r : V) :
    ∑ e, (A.a (A.child r e) - A.good e) = A.C - A.a r := by
  rw [sum_sub_distrib, C, W]
  linarith only [A.reindex r A.a]

lemma root_le (r : V) : A.a r ≤ A.C := by
  apply sub_nonneg.mp
  rw [← A.root_identity r]
  exact sum_nonneg fun e _ => sub_nonneg.mpr (A.feasible r e)

lemma W_nonneg : 0 ≤ A.W := sum_nonneg fun v _ => A.nonneg v

lemma W_le : A.W ≤ Fintype.card V * A.C := by
  have h := sum_le_sum (s := univ) (fun v _ => A.root_le v)
  rwa [sum_const, card_univ, nsmul_eq_mul] at h

/-- At an exit rooted at r the residual at each nonroot vertex is
shared among all partners using that exit. -/
theorem source_capacity (r : V) (f : V → ℝ) (atRoot : f r ≤ A.a r)
    (away : ∀ e, f (A.child r e) ≤ A.a (A.child r e) - A.good e) :
    ∑ v, f v ≤ A.C := by
  rw [← A.reindex r f]
  have le := sum_le_sum (s := univ) (fun e _ => away e)
  rw [A.root_identity] at le
  linarith only [le, atRoot]

section Inside

variable [DecidableEq V]

/-- The number of roots for which v is the child on e. This is the
size of the side reached by travelling from v along e. -/
def beyond (e : E) (v : V) : ℕ :=
  (univ.filter (fun r => A.child r e = v)).card

/-- Sum the edge residuals first over directions, then over roots. -/
theorem direction_identity :
    ∑ e, ∑ v, A.beyond e v * (A.a v - A.good e) =
      Fintype.card V * A.C - A.W := by
  have fiber (e : E) : ∑ v, A.beyond e v * (A.a v - A.good e) =
      ∑ r, (A.a (A.child r e) - A.good e) := by
    refine Eq.trans ?_ (sum_fiberwise univ (fun r => A.child r e)
      (fun r => A.a (A.child r e) - A.good e))
    apply sum_congr rfl
    intro v _
    simp only [beyond, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
  simp_rw [fiber]
  rw [sum_comm]
  simp_rw [A.root_identity]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rfl

/-- An internal mark must see at least three vertices in its direction
and fit into the unused marginal for that color. -/
theorem internal_marks (h : E → V → ℝ)
    (support : ∀ e v, 0 < h e v → 3 ≤ A.beyond e v ∧ h e v ≤ A.a v - A.good e) :
    3 * ∑ e, ∑ v, h e v ≤ Fintype.card V * A.C - A.W := by
  rw [← A.direction_identity, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rcases le_or_lt (h e v) 0 with hn | hp
  · apply le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn)
    by_cases b : A.beyond e v = 0
    · rw [b, Nat.cast_zero, zero_mul]
    · have pos : 0 < A.beyond e v := Nat.pos_of_ne_zero b
      obtain ⟨r,hr⟩ := card_pos.mp pos
      have he := A.feasible r e
      rw [(mem_filter.mp hr).2] at he
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr he)
  · obtain ⟨hb,hu⟩ := support e v hp
    exact mul_le_mul (by exact_mod_cast hb) hu hp.le (Nat.cast_nonneg _)

end Inside
end Component

/-- Combine the payments in a cluster. The internal and external mark
bounds can be supplied by different counting arguments. -/
theorem combine_marks {ι : Type*} [Fintype ι] {k m : ℝ} (hk : 3 ≤ k) (hm : 0 < m)
    (s C W h z : ι → ℝ) (hw : ∀ x, W x ≤ s x * C x)
    (inside : ∀ x, 3 * h x ≤ s x * C x - W x)
    (outside : ∑ x, z x ≤ ∑ x, beta k m * (m - s x) * C x) :
    k * ((∑ x, h x) + ∑ x, z x) ≤
      (k - 2 + 4 / m) * (m * (∑ x, C x) - ∑ x, W x) := by
  have hk' : 0 < k := by linarith
  have hr : 1 ≤ 3 * beta k m := by
    unfold beta
    rw [← mul_div_assoc, le_div_iff hk']
    linarith [show (0 : ℝ) < 4 / m by positivity]
  have he : k - 2 + 4 / m = k * beta k m := by
    unfold beta
    rw [mul_div_cancel₀ _ hk'.ne']
  rw [he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk'.le
  apply le_trans (add_le_add le_rfl outside)
  rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro x _
  linarith only [inside x, mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (hw x))]

open scoped Classical

/-- Data at a regular cluster. Each source vertex has one label for a
fixed destination component. The port identifies the vertex at which a
given exit leaves its source. No one-label assumption is made on a port. -/
structure Cluster (L : Type) [Fintype L] [DecidableEq L] where
  I : Type
  [finiteI : Fintype I]
  T : Cuts I
  occupied : 0 < T.total
  V : I → Type
  E : I → Type
  [finiteV : ∀ x, Fintype (V x)]
  [finiteE : ∀ x, Fintype (E x)]
  A : ∀ x, Component (V x) (E x)
  sizes : ∀ x, T.size x = Fintype.card (V x)
  internal : ∀ x, E x → V x → ℝ
  support : ∀ x e v, 0 < internal x e v →
    3 ≤ (A x).beyond e v ∧ internal x e v ≤ (A x).a v - (A x).good e
  send : ∀ x, V x → I → ℝ
  nonneg : ∀ x v y, 0 ≤ send x v y
  diagonal : ∀ x v, send x v x = 0
  label : ∀ x, V x → I → L
  receive : ∀ x y, x ≠ y → ∀ l,
    ∑ v ∈ univ.filter (fun v => label x v y = l), send x v y ≤ (A y).W
  port : ∀ x, Finset I → V x
  atPort : ∀ x, ∀ s ∈ T.exits x,
    ∑ y ∈ s, send x (port x s) y ≤ (A x).a (port x s)
  towardPort : ∀ x, ∀ s ∈ T.exits x, ∀ e,
    ∑ y ∈ s, send x ((A x).child (port x s) e) y ≤
      (A x).a ((A x).child (port x s) e) - (A x).good e

attribute [instance] Cluster.finiteI Cluster.finiteV Cluster.finiteE

namespace Cluster

variable {L : Type} [Fintype L] [DecidableEq L] (B : Cluster L)

def m : ℕ := B.T.total
def W : ℝ := ∑ x, (B.A x).W
def C : ℝ := ∑ x, (B.A x).C
def z (x y : B.I) : ℝ := ∑ v, B.send x v y
def H : ℝ := (∑ x, ∑ e, ∑ v, B.internal x e v) + ∑ x, ∑ y, B.z x y

lemma size_bound (x : B.I) : (B.A x).W ≤ B.T.size x * (B.A x).C := by
  rw [B.sizes]
  exact (B.A x).W_le

lemma C_nonneg (x : B.I) : 0 ≤ (B.A x).C :=
  ((B.A x).nonneg (B.port x ∅)).trans ((B.A x).root_le _)

lemma W_le : B.W ≤ B.m * B.C := by
  unfold C W
  rw [mul_sum]
  refine sum_le_sum fun x _ => (B.size_bound x).trans ?_
  have h : B.T.size x ≤ B.m := B.T.size_le (mem_univ x)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (B.C_nonneg x)

lemma singleton (h : B.m = 1) : B.C = B.W := by
  apply sum_congr rfl
  intro x _
  have hcard : Fintype.card (B.V x) ≤ 1 := by
    rw [← B.sizes, ← h]
    exact B.T.size_le (mem_univ x)
  have empty : ∀ _e : B.E x, False := by
    intro e
    exact (B.A x).apart (B.port x ∅) e (Fintype.card_le_one_iff.mp hcard _ _)
  unfold Component.C
  rw [sum_eq_zero (fun e _ => (empty e).elim), sub_zero]

/-- Cross-component theorem with the capacities derived from individual
vertices, rootings and labels. -/
theorem cross (hk : 3 ≤ (Fintype.card L : ℝ)) :
    ∑ x, ∑ y, B.z x y ≤
      ∑ x, beta (Fintype.card L) B.m * ((B.m : ℝ) - B.T.size x) * (B.A x).C := by
  refine B.T.cross_components hk B.z (fun x => (B.A x).C) (fun x => (B.A x).W)
    B.C_nonneg (fun x => (B.A x).W_nonneg) B.size_bound ?_ ?_ ?_ ?_
  · exact fun x y => sum_nonneg fun v _ => B.nonneg x v y
  · exact fun x => sum_eq_zero fun v _ => B.diagonal x v
  · intro x s hs
    unfold z
    rw [sum_comm]
    exact (B.A x).source_capacity (B.port x s) (fun v => ∑ y ∈ s, B.send x v y)
      (B.atPort x s hs) (B.towardPort x s hs)
  · intro x y hne
    rw [B.sizes]
    exact label_capacity (fun v => B.label x v y) (fun v => B.send x v y)
      (fun v => B.nonneg x v y) (B.receive x y hne)

/-- Equation (9), including the one-vertex case. -/
theorem tree_estimate (hk : 3 ≤ (Fintype.card L : ℝ)) :
    (Fintype.card L : ℝ) * B.H ≤
      (Fintype.card L - 2 + 4 / (B.m : ℝ)) * (B.m * B.C - B.W) := by
  refine combine_marks hk (Nat.cast_pos.mpr B.occupied)
    (fun x => B.T.size x) (fun x => (B.A x).C) (fun x => (B.A x).W)
    (fun x => ∑ e, ∑ v, B.internal x e v) (fun x => ∑ y, B.z x y)
    B.size_bound ?_ (B.cross hk)
  intro x
  dsimp only
  rw [B.sizes]
  exact (B.A x).internal_marks (B.internal x) (B.support x)

end Cluster

/-! ## Convex prices and the local remainder in (12) -/

/-- Constants and endpoint price in the second half of Section 6. -/
def gamma (p N : ℝ) := p + 2 / N
def price (p N x : ℝ) := gamma p N * (2 * N - x) / (p * x + 2)

section Prices

variable {p N x y : ℝ}

lemma gamma_pos (hp : 1 ≤ p) (hN : 0 < N) : 0 < gamma p N := by
  unfold gamma
  linarith [show (0 : ℝ) < 2 / N by positivity]

private lemma denom (hp : 1 ≤ p) (hx : 0 ≤ x) : 0 < p * x + 2 :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hx) (by norm_num)

lemma price_nonneg (hp : 1 ≤ p) (hN : 0 < N) (hx : 0 ≤ x) (hm : x ≤ 2 * N) :
    0 ≤ price p N x :=
  div_nonneg (mul_nonneg (gamma_pos hp hN).le (sub_nonneg.mpr hm)) (denom hp hx).le

lemma price_at_half (hp : 1 ≤ p) (hN : 0 < N) : price p N N = 1 := by
  unfold price gamma
  rw [div_eq_iff (denom hp hN.le).ne', one_mul, show 2*N-N = N by ring,
    add_mul, div_mul_cancel₀ _ hN.ne']

/-- The divided difference, with the positive denominators restored. -/
lemma price_difference (hp : 1 ≤ p) (N : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (price p N x - price p N y) * (p * x + 2) * (p * y + 2) =
      gamma p N * (2 * p * N + 2) * (y - x) := by
  unfold price
  have dx := (denom hp hx).ne'
  have dy := (denom hp hy).ne'
  field_simp [dx, dy]
  ring

theorem price_antitone (hp : 1 ≤ p) (hN : 0 < N) (hx : 0 ≤ x) (hxy : x ≤ y) :
    price p N y ≤ price p N x := by
  have hy := hx.trans hxy
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (denom hp hx)
  apply nonneg_of_mul_nonneg_left _ (denom hp hy)
  rw [price_difference hp N hx hy]
  have hg := gamma_pos hp hN
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hxy)

/-- Two-point convexity for all nonnegative real arguments and arbitrary
barycentric weights. The gap is a nonnegative multiple of (x-y)^2. -/
theorem price_convex (hp : 1 ≤ p) (hN : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    price p N (a * x + b * y) ≤ a * price p N x + b * price p N y := by
  let z := a * x + b * y
  have hz : 0 ≤ z := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have split : a * price p N x + b * price p N y - price p N z =
      a * (price p N x - price p N z) + b * (price p N y - price p N z) := by
    linarith only [congrArg (fun t => t * price p N z) hab]
  apply sub_nonneg.mp
  rw [split]
  apply nonneg_of_mul_nonneg_left _ (denom hp hz)
  apply nonneg_of_mul_nonneg_left _ (denom hp hx)
  apply nonneg_of_mul_nonneg_left _ (denom hp hy)
  have hg := gamma_pos hp hN
  calc
    0 ≤ gamma p N * (2*p*N + 2) * p * a * b * (x-y)^2 := by positivity
    _ = a * (gamma p N * (2*p*N + 2) * (z-x)) * (p*y+2) +
        b * (gamma p N * (2*p*N + 2) * (z-y)) * (p*x+2) := by
      dsimp only [z]
      rw [show b = 1 - a by linarith]
      ring
    _ = _ := by
      rw [← price_difference hp N hx hz, ← price_difference hp N hy hz]
      ring

theorem price_pair (hp : 1 ≤ p) (hN : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x + y ≤ 2 * N) : 2 ≤ price p N x + price p N y := by
  have cv := price_convex hp hN hx hy (a := 1/2) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  have dec := price_antitone hp hN (x := 1/2*x + 1/2*y) (y := N)
    (by linarith) (by linarith)
  rw [price_at_half hp hN] at dec
  linarith only [cv, dec]

/-- Exact residual in (12) after reserving a price for every bad endpoint. -/
theorem residual (hp : 1 ≤ p) (hN : 0 < N) (hx : 0 < x) (C W : ℝ) :
    gamma p N * (2*N*C - W) - (p + 4/x) * (x*C - W) -
      price p N x * (p*W + 2*C) =
    (2*N-x) / (p*x+2) * (p^2 - 4/(x*N)) * (x*C - W) := by
  have dx := (denom hp hx.le).ne'
  unfold price gamma
  field_simp [dx]
  ring

theorem local_reserve (hp : 1 ≤ p) (hN : 2 ≤ N) (hx : 1 ≤ x)
    (hx' : x = 1 ∨ 2 ≤ x) (hm : x ≤ 2*N) {C W H : ℝ}
    (hw : W ≤ x*C) (single : x = 1 → C = W)
    (marks : (p+2)*H ≤ (p + 4/x) * (x*C - W)) :
    (p+2)*H + price p N x * (p*W + 2*C) ≤ gamma p N * (2*N*C - W) := by
  have h0 : 0 < N := by linarith
  have hx0 : 0 < x := by linarith
  have hr := residual hp h0 hx0 C W
  have pos : 0 ≤ (2*N-x) / (p*x+2) * (p^2 - 4/(x*N)) * (x*C - W) := by
    rcases hx' with hx1 | hx2
    · rw [show x*C - W = 0 by rw [hx1, one_mul, single hx1, sub_self], mul_zero]
    · have h4 : 4 ≤ x*N := by nlinarith
      have hfrac : 4 / (x*N) ≤ 1 := (div_le_iff (by positivity)).mpr (by linarith)
      exact mul_nonneg (mul_nonneg
        (div_nonneg (sub_nonneg.mpr hm) (denom hp hx0.le).le)
        (by nlinarith : 0 ≤ p^2 - 4/(x*N))) (sub_nonneg.mpr hw)
  linarith only [hr, pos, marks]

end Prices

/-! ## Weighted endpoint counts and the integrated charge -/

/-- Bad pairs can be indexed by plan atoms, including their labels.
Repeated endpoints are allowed. Each crossing pair has zero marks. -/
structure BadPairs (J P : Type*) where
  src : P → J
  dst : P → J
  mass : P → ℝ
  marks : P → ℕ
  nonneg : ∀ j, 0 ≤ mass j
  external : ∀ j, src j ≠ dst j → marks j = 0

namespace BadPairs

variable {J P : Type*} [Fintype J] [Fintype P] [DecidableEq J] (B : BadPairs J P)

def D : ℝ := ∑ j, B.mass j
def E : ℝ := ∑ j ∈ univ.filter (fun j => B.src j ≠ B.dst j), B.mass j
def H : ℝ := ∑ j, B.mass j * B.marks j

def endpoints (i : J) : ℝ :=
  (∑ j ∈ univ.filter (fun j => B.src j = i), B.mass j) +
  (∑ j ∈ univ.filter (fun j => B.dst j = i), B.mass j)

/-- Reindex weights on both ends of each pair. A noncrossing pair spends
two endpoint slots at the same cluster. -/
theorem collect (f : J → ℝ) :
    ∑ i, f i * B.endpoints i =
    ∑ j, (f (B.src j) + f (B.dst j)) * B.mass j := by
  have one (g : P → J) :
      ∑ i, f i * ∑ j ∈ univ.filter (fun j => g j = i), B.mass j =
      ∑ j, f (g j) * B.mass j := by
    refine Eq.trans ?_ (sum_fiberwise univ g (fun j => f (g j) * B.mass j))
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  simp only [endpoints, mul_add, add_mul, sum_add_distrib]
  rw [one, one]

lemma endpoint_total : ∑ i, B.endpoints i = 2 * B.D := by
  simpa only [one_mul, one_add_one_eq_two, ← mul_sum, D] using B.collect (fun _ => 1)

lemma size_le (m : J → ℝ) (hm : ∀ i, 0 ≤ m i) {N : ℝ} (total : ∑ i, m i ≤ 2*N)
    (i : J) : m i ≤ 2*N := by
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({i} : Finset J))
    (fun j _ _ => hm j)
  rw [sum_singleton] at h
  exact h.trans total

/-- Global payment for crossing pairs. No pairwise size bounds or
weighted sums are assumed. -/
theorem crossing_price {p N : ℝ} (hp : 1 ≤ p) (hN : 0 < N) (m : J → ℝ)
    (hm : ∀ i, 0 ≤ m i) (total : ∑ i, m i ≤ 2*N) :
    2 * B.E ≤ ∑ i, price p N (m i) * B.endpoints i := by
  rw [B.collect (fun i => price p N (m i)), E, sum_filter, mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · rename_i h
    have le := sum_le_sum_of_subset_of_nonneg
      (subset_univ ({B.src j, B.dst j} : Finset J)) (fun i _ _ => hm i)
    rw [sum_insert (by simpa using h), sum_singleton] at le
    exact mul_le_mul_of_nonneg_right (price_pair hp hN (hm _) (hm _) (le.trans total))
      (B.nonneg j)
  · rw [mul_zero]
    have hn (i : J) := price_nonneg hp hN (hm i) (size_le m hm total i)
    exact mul_nonneg (add_nonneg (hn _) (hn _)) (B.nonneg j)

/-- Temporary charge per bad pair, with L as in Section 5. -/
def charge (k L : ℝ) (j : P) : ℝ :=
  if B.src j = B.dst j then 1 + (1 - k * B.marks j / 2) / L else 1

theorem integrated (k L : ℝ) :
    ∑ j, B.mass j * B.charge k L j = B.D + (B.D - B.E - k*B.H/2) / L := by
  unfold D E H
  rw [sum_filter, mul_sum, sum_div, ← sum_sub_distrib, ← sum_sub_distrib,
    sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : B.src j = B.dst j
  · simp only [charge, if_pos h, if_neg (not_not.mpr h)]
    ring
  · simp only [charge, if_neg h, if_pos h, B.external j h, Nat.cast_zero]
    ring

end BadPairs

/-- The equivalence in (12), with W summed to two and D = p + C. -/
theorem charge_iff {p N : ℝ} (hp : 1 ≤ p) (hN : 0 < N) (H C E : ℝ) :
    gamma p N ≤ p+C + (p+C - E - (p+2)*H/2) / (p*N+1) ↔
      (p+2)*H + 2*E ≤ gamma p N * (2*N*C - 2) := by
  have hl : 0 < p*N+1 := by positivity
  have he : 2 * ((p+C - gamma p N)*(p*N+1) + (p+C)) =
      gamma p N * (2*N*C - 2) := by
    unfold gamma
    field_simp
    ring
  rw [← he]
  have shift : ∀ t : ℝ, gamma p N ≤ p+C + t ↔ gamma p N - (p+C) ≤ t :=
    fun t => by constructor <;> intro h <;> linarith only [h]
  rw [shift, le_div_iff hl]
  constructor <;> intro h <;> linarith only [h]

namespace Cluster

variable {L : Type} [Fintype L] [DecidableEq L] (A : Cluster L)

def goodMass : ℝ := ∑ x, ∑ e, (A.A x).good e

lemma good_identity : A.goodMass = A.W - A.C := by
  unfold goodMass W C Component.C
  rw [sum_sub_distrib, sub_sub_cancel]

end Cluster

section Assembly

variable {J P : Type*} {L : Type} [Fintype J] [Fintype P] [DecidableEq J]
  [Fintype L] [DecidableEq L] (A : J → Cluster L) (B : BadPairs J P)

/-- Marginal balance counts both ends of every good edge. -/
def Balanced : Prop :=
  ∀ i, B.endpoints i + 2 * (A i).goodMass = (Fintype.card L : ℝ) * (A i).W

lemma endpoint_mass (balance : Balanced A B) (i : J) :
    B.endpoints i = ((Fintype.card L : ℝ)-2) * (A i).W + 2*(A i).C := by
  have h := balance i
  rw [Cluster.good_identity] at h
  linarith only [h]

theorem bad_mass (balance : Balanced A B) (norm : ∑ i, (A i).W = 2) :
    B.D = (Fintype.card L : ℝ) - 2 + ∑ i, (A i).C := by
  have h := B.endpoint_total
  simp_rw [endpoint_mass A B balance] at h
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, norm] at h
  linarith only [h]

/-- Right side of (12), before normalizing the total marginal.
All the local estimates are derived from the individual cluster data. -/
theorem equation12 {N : ℝ} (hk : 3 ≤ (Fintype.card L : ℝ)) (hN : 2 ≤ N)
    (sizes : ∑ i, ((A i).m : ℝ) ≤ 2*N) (balance : Balanced A B) :
    (Fintype.card L : ℝ) * (∑ i, (A i).H) + 2*B.E ≤
      gamma ((Fintype.card L : ℝ)-2) N * ∑ i, (2*N*(A i).C - (A i).W) := by
  let p := (Fintype.card L : ℝ) - 2
  let m := fun i => ((A i).m : ℝ)
  have hp : 1 ≤ p := by dsimp only [p]; linarith
  have he : p + 2 = (Fintype.card L : ℝ) := sub_add_cancel _ _
  have hm : ∀ i, 0 ≤ m i := fun _ => Nat.cast_nonneg _
  have pay := B.crossing_price hp (show 0 < N by linarith) m hm sizes
  apply le_trans (add_le_add le_rfl pay)
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  have hi : 0 < (A i).m := (A i).occupied
  have hi' : 1 ≤ m i := by
    dsimp only [m]
    exact_mod_cast (show 1 ≤ (A i).m from hi)
  have split : m i = 1 ∨ 2 ≤ m i := by
    dsimp only [m]
    by_cases h : (A i).m = 1
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast (show 2 ≤ (A i).m by omega))
  have single : m i = 1 → (A i).C = (A i).W := by
    intro hi1
    dsimp only [m] at hi1
    exact (A i).singleton (by exact_mod_cast hi1)
  have reserve := local_reserve hp hN hi' split
    (BadPairs.size_le m hm sizes i) (A i).W_le single (H := (A i).H)
  rw [he] at reserve
  rw [endpoint_mass A B balance]
  exact reserve ((A i).tree_estimate hk)

/-- Integrated temporary charge at a regular radius. The consistency
condition identifies marks counted by bad pairs and by starting vertices.
It does not assert any bound on their size. -/
theorem temporary_bound {N : ℝ} (hk : 3 ≤ (Fintype.card L : ℝ)) (hN : 2 ≤ N)
    (sizes : ∑ i, ((A i).m : ℝ) ≤ 2*N) (balance : Balanced A B)
    (norm : ∑ i, (A i).W = 2) (consistent : B.H = ∑ i, (A i).H) :
    gamma ((Fintype.card L : ℝ)-2) N ≤
      ∑ j, B.mass j * B.charge (Fintype.card L) (((Fintype.card L : ℝ)-2)*N+1) j := by
  have h := equation12 A B hk hN sizes balance
  rw [sum_sub_distrib, ← mul_sum, norm, ← consistent] at h
  have hp : 1 ≤ (Fintype.card L : ℝ) - 2 := by linarith
  have eq := charge_iff hp (show 0 < N by linarith) B.H (∑ i, (A i).C) B.E
  rw [sub_add_cancel] at eq
  rw [B.integrated, bad_mass A B balance norm]
  exact eq.mpr h

end Assembly

/-! ## Building the unrooted cuts from four-point distances -/

/-- Another presentation of a component tree. The usual four-point
condition on distances allows unobserved Steiner vertices and real
lengths. Even the triangle inequality is unnecessary for the cut laws. -/
structure TreeDistances (ι : Type*) where
  dist : ι → ι → ℝ
  zero : ∀ x, dist x x = 0
  symm : ∀ x y, dist x y = dist y x
  pos : ∀ {x y}, x ≠ y → 0 < dist x y
  four : ∀ a b c d, dist a b + dist c d ≤
    max (dist a c + dist b d) (dist a d + dist b c)

namespace TreeDistances

variable {ι : Type*} (R : TreeDistances ι)

/-- From x, the paths to y and z share a first edge exactly when the
path between y and z does not pass through x. -/
def together (x y z : ι) : Prop := R.dist y z < R.dist y x + R.dist x z

lemma flip {x y z : ι} (h : R.together x y z) : R.together x z y := by
  unfold together at *
  linarith only [h, R.symm y z, R.symm y x, R.symm z x]

lemma trans {x a b c : ι} (h1 : R.together x a b) (h2 : R.together x b c) :
    R.together x a c := by
  unfold together at *
  have h := R.four a c b x
  rcases le_total (R.dist a b + R.dist c x) (R.dist a x + R.dist c b) with le | le
  · rw [max_eq_right le] at h
    linarith only [h, h2, R.symm c b]
  · rw [max_eq_left le] at h
    linarith only [h, h1, R.symm c x, R.symm b x]

/-- Construct all cuts from four-point data. In particular the cut
conditions in the proof of the cross-component bound need no root. -/
def cuts [Fintype ι] (s : ι → ℕ) (hs : ∀ x, 0 < s x) : Cuts ι where
  size := s
  positive := hs
  side x y := univ.filter (R.together x y)
  target := by
    intro x y h
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold together
    linarith only [R.zero y, R.pos h, R.pos h.symm]
  exclude := by
    intro x y h
    have h' := (mem_filter.mp h).2
    unfold together at h'
    linarith only [h', R.zero x]
  same := by
    intro x y z hz
    have h := (mem_filter.mp hz).2
    ext w
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨R.trans h, R.trans (R.flip h)⟩
  cover := by
    intro x y z hne hz
    have h : ¬ R.together x y z := fun hh => hz (mem_filter.mpr ⟨mem_univ _, hh⟩)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold together at *
    linarith only [h, R.pos hne, R.pos hne.symm]

end TreeDistances

/-! ## Checks on two tempting shortcuts -/

/-- A separate receiving constraint for each label cannot justify a
single W bound for the whole exit. With distinct source labels, each
source can use W at that destination. This is a local capacity example. -/
theorem distinct_label_load {V L : Type*} [Fintype V] [DecidableEq L]
    (label : V → L) (inj : Function.Injective label) (hv : 2 ≤ Fintype.card V)
    {W : ℝ} (hw : 0 < W) :
    (∀ l, ∑ _v ∈ univ.filter (fun v => label v = l), W ≤ W) ∧
      W < ∑ _v : V, W := by
  constructor
  · intro l
    by_cases h : ∃ v, label v = l
    · obtain ⟨v,rfl⟩ := h
      have eq : univ.filter (fun w => label w = label v) = {v} := by
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact inj.eq_iff
      rw [eq, sum_singleton]
    · have eq : univ.filter (fun v => label v = l) = ∅ := by
        ext v
        simp only [mem_filter, mem_univ, true_and, not_mem_empty, iff_false]
        exact fun he => h ⟨v,he⟩
      rw [eq, sum_empty]
      exact hw.le
  · rw [sum_const, card_univ, nsmul_eq_mul]
    have h : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hv
    linarith only [mul_le_mul_of_nonneg_right h hw.le, hw]

/-- At k=m=3 and d=1, the b=1 term alone breaks (11) if the
size-dependent part of the minimum is dropped. -/
theorem dropping_size_cap_fails :
    beta 3 3 * (3-1) < 1 + gap (beta 3 3) 1 * 3 := by
  norm_num [beta, gap, max_def]

#print axioms branch_budget
#print axioms Cuts.cross_components
#print axioms label_capacity
#print axioms Component.root_identity
#print axioms Component.direction_identity
#print axioms Cluster.cross
#print axioms Cluster.tree_estimate
#print axioms price_convex
#print axioms price_pair
#print axioms local_reserve
#print axioms BadPairs.crossing_price
#print axioms charge_iff
#print axioms equation12
#print axioms temporary_bound
#print axioms TreeDistances.cuts
#print axioms distinct_label_load
#print axioms dropping_size_cap_fails

end ClusterBudget
