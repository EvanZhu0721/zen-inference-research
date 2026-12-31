import Mathlib.Analysis.Convex.Combination
import Mathlib.Logic.Equiv.Fin
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

/-!
# Cyclic realization of finite probability floors

Theorem 1 (sufficiency) and the fixed-order convex inverse from Theorem 2
of "Common mass at bounded Hilbert diameter".
Use the excess factor `s = R - 1`. An ordered product identity both
normalizes the rows and removes the trivial zero from the root equation.
-/

open Finset
noncomputable section
namespace CyclicLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ι → ℝ} {s t R : ℝ}

/-- Indices before the cut at `i`. -/
def before (i : ι) : Finset ι := univ.filter (· < i)

/-- The running product just before reading letter `i`. -/
def B (m : ι → ℝ) (s : ℝ) (i : ι) : ℝ :=
  ∏ h ∈ before i, (1 + s * m h)

/-- The unnormalized mass of the first row. This is also the divided
difference of the full product, extended continuously to zero. -/
def mass (m : ι → ℝ) (s : ℝ) : ℝ := ∑ j, m j * B m s j

@[simp] theorem mem_before {i j : ι} : j ∈ before i ↔ j < i := by
  simp [before]

theorem before_mono {i j : ι} (h : i ≤ j) : before i ⊆ before j :=
  fun _ hx => mem_before.mpr (lt_of_lt_of_le (mem_before.mp hx) h)

/-- The product increments telescope on every initial segment. -/
theorem telescope (m : ι → ℝ) (s : ℝ) (u : Finset ι)
    (lower : ∀ j ∈ u, before j ⊆ u) :
    (∏ j ∈ u, (1 + s * m j)) = 1 + s * ∑ j ∈ u, m j * B m s j := by
  rw [prod_add_ordered u (fun _ => (1 : ℝ)) (fun j => s * m j),
    prod_const_one, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hcut : u.filter (· < j) = before j := by
    ext k
    rw [mem_filter, mem_before, and_iff_right_iff_imp]
    exact fun h => lower j hj (mem_before.mpr h)
  rw [prod_const_one, mul_one, hcut, mul_assoc]
  rfl

theorem full_product (m : ι → ℝ) (s : ℝ) :
    (∏ j, (1 + s * m j)) = 1 + s * mass m s :=
  telescope m s univ fun _ _ => subset_univ _

theorem prefix_product (m : ι → ℝ) (s : ℝ) (i : ι) :
    B m s i = 1 + s * ∑ j ∈ before i, m j * B m s j :=
  telescope m s (before i) fun _ hj => before_mono (mem_before.mp hj).le

theorem factor_pos (hm : ∀ j, 0 < m j) (hs : 0 ≤ s) (j : ι) :
    0 < 1 + s * m j :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs (hm j).le)

theorem B_pos (hm : ∀ j, 0 < m j) (hs : 0 ≤ s) (i : ι) : 0 < B m s i :=
  prod_pos fun j _ => factor_pos hm hs j

@[simp] theorem mass_zero (m : ι → ℝ) : mass m 0 = ∑ j, m j := by
  simp [mass, B]

theorem mass_continuous (m : ι → ℝ) : Continuous (mass m) := by
  unfold mass B
  refine continuous_finset_sum _ fun j _ => continuous_const.mul ?_
  refine continuous_finset_prod _ fun k _ => continuous_const.add ?_
  exact continuous_id.mul continuous_const

/-- In any ordered pair of distinct letters, the later one has a strictly
increasing prefix product. All other contributions are nondecreasing. -/
theorem mass_strictMono [Nontrivial ι] (hm : ∀ j, 0 < m j) :
    StrictMonoOn (mass m) (Set.Ici 0) := by
  intro s hs t _ hst
  have hf (k : ι) : 1 + s * m k < 1 + t * m k :=
    add_lt_add_left (mul_lt_mul_of_pos_right hst (hm k)) _
  apply sum_lt_sum
  · intro j _
    exact mul_le_mul_of_nonneg_left
      (prod_le_prod (fun k _ => (factor_pos hm hs k).le)
        (fun k _ => (hf k).le)) (hm j).le
  · obtain ⟨i, j, hij⟩ := exists_lt_of_directed_le ι
    refine ⟨j, mem_univ j, mul_lt_mul_of_pos_left ?_ (hm j)⟩
    exact prod_lt_prod (fun k _ => factor_pos hm hs k)
      (fun k _ => (hf k).le) ⟨i, mem_before.mpr hij, hf i⟩

/-- For strictly positive excess factors we may cancel the trivial root. -/
theorem product_test (m : ι → ℝ) (ht : 0 < t) :
    1 + t ≤ (∏ j, (1 + t * m j)) ↔ 1 ≤ mass m t := by
  rw [full_product, add_le_add_iff_left]
  conv_lhs => lhs; rw [← mul_one t]
  exact mul_le_mul_left ht

theorem product_eq (m : ι → ℝ) (ht : 0 < t) :
    (∏ j, (1 + t * m j)) = 1 + t ↔ mass m t = 1 := by
  rw [full_product, add_right_inj]
  exact ⟨fun h => mul_left_cancel₀ ht.ne' (by simpa using h),
    fun h => by rw [h, mul_one]⟩

/-- Equation (2) brackets a normalizing parameter, even if the sum is one. -/
theorem normalizer (m : ι → ℝ) (hR : 1 < R) (hM : ∑ j, m j ≤ 1)
    (hp : R ≤ ∏ j, (1 + (R - 1) * m j)) :
    ∃ s ∈ Set.Icc 0 (R - 1), mass m s = 1 := by
  have ht := sub_pos.mpr hR
  have htop : 1 ≤ mass m (R - 1) :=
    (product_test m ht).mp (by rwa [add_sub_cancel])
  exact intermediate_value_Icc ht.le (mass_continuous m).continuousOn
    (show (1 : ℝ) ∈ Set.Icc (mass m 0) (mass m (R - 1)) from
      ⟨by rwa [mass_zero], htop⟩)

/-- For a deficient sum, the positive root is unique and `1 + s` is the
smallest factor above one passing (2). Both comparisons range over all
positive parameters, including ones beyond the supplied upper bound. -/
theorem positive_root [Nontrivial ι] (hm : ∀ j, 0 < m j) (hR : 1 < R)
    (hM : ∑ j, m j < 1) (hp : R ≤ ∏ j, (1 + (R - 1) * m j)) :
    ∃ s, 0 < s ∧ 1 + s ≤ R ∧ (∏ j, (1 + s * m j)) = 1 + s ∧
      ∀ t : ℝ, 0 < t →
        (1 + t ≤ (∏ j, (1 + t * m j)) ↔ s ≤ t) ∧
        ((∏ j, (1 + t * m j)) = 1 + t ↔ t = s) := by
  obtain ⟨s, ⟨hs, hle⟩, h⟩ := normalizer m hR hM.le hp
  have hs' : 0 < s := hs.lt_of_ne fun he => by
    rw [← he, mass_zero] at h
    exact hM.ne h
  refine ⟨s, hs', le_sub_iff_add_le'.mp hle, (product_eq m hs').mpr h, ?_⟩
  intro t ht
  have mono := mass_strictMono hm
  constructor
  · rw [product_test m ht, ← h]
    exact mono.le_iff_le hs ht.le
  · rw [product_eq m ht, ← h]
    exact ⟨fun he => mono.injOn ht.le hs he, fun he => congrArg _ he⟩

/-! ## The forward arc in (7) -/

/-- Stop *before* the endpoint, with the empty arc on the diagonal. -/
def arc (i j : ι) : Finset ι :=
  if j < i then univ \ (before i \ before j) else before j \ before i

def turn (s : ℝ) (i j : ι) : ℝ := if j < i then 1 + s else 1

/-- Equation (7) as a product over the actual letters of the forward arc. -/
def row (m : ι → ℝ) (s : ℝ) (i j : ι) : ℝ :=
  m j * ∏ k ∈ arc i j, (1 + s * m k)

theorem arc_product (hprod : (∏ k, (1 + s * m k)) = 1 + s) (i j : ι) :
    (∏ k ∈ arc i j, (1 + s * m k)) * B m s i = B m s j * turn s i j := by
  let f := fun k => 1 + s * m k
  unfold arc turn
  split
  · rename_i hij
    have hcut : (∏ k ∈ before i \ before j, f k) * B m s j = B m s i :=
      prod_sdiff (before_mono hij.le)
    rw [← hcut, ← mul_assoc, prod_sdiff (subset_univ _), hprod, mul_comm]
  · rename_i hij
    rw [mul_one]
    exact prod_sdiff (before_mono (le_of_not_gt hij))

theorem row_scaled (hprod : (∏ k, (1 + s * m k)) = 1 + s) (i j : ι) :
    row m s i j * B m s i = m j * B m s j * turn s i j := by
  rw [row, mul_assoc, arc_product hprod i j, mul_assoc]

@[simp] theorem row_zero (m : ι → ℝ) (i j : ι) : row m 0 i j = m j := by
  simp [row]

theorem row_diag (m : ι → ℝ) (s : ℝ) (j : ι) : row m s j j = m j := by
  simp [row, arc]

theorem row_floor (hm : ∀ j, 0 < m j) (hs : 0 ≤ s) (i j : ι) :
    m j ≤ row m s i j := by
  unfold row
  have h : (1 : ℝ) ≤ ∏ k ∈ arc i j, (1 + s * m k) := by
    conv_lhs => rw [← prod_const_one (s := arc i j)]
    exact prod_le_prod (fun _ _ => zero_le_one)
      fun k _ => le_add_of_nonneg_right (mul_nonneg hs (hm k).le)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (hm j).le

theorem row_strict (hm : ∀ j, 0 < m j) (hs : 0 < s) {i j : ι} (hne : i ≠ j) :
    m j < row m s i j := by
  have hi : i ∈ arc i j := by
    unfold arc
    split
    · simp
    · rename_i h
      simp [(le_of_not_gt h).lt_of_ne hne]
  have h : (1 : ℝ) < ∏ k ∈ arc i j, (1 + s * m k) := by
    conv_lhs => rw [← prod_const_one (s := arc i j)]
    exact prod_lt_prod_of_nonempty (fun _ _ => one_pos)
      (fun k _ => lt_add_of_pos_right _ (mul_pos hs (hm k))) ⟨i, hi⟩
  simpa only [mul_one, row] using mul_lt_mul_of_pos_left h (hm j)

/-- The wrap adds exactly the missing prefix mass. This calculation also
works at `s = 0`, where the product equation alone cannot normalize a row. -/
theorem row_sum (hm : ∀ j, 0 < m j) (hs : 0 ≤ s) (h : mass m s = 1) (i : ι) :
    ∑ j, row m s i j = 1 := by
  have hprod : (∏ k, (1 + s * m k)) = 1 + s := by
    rw [full_product, h, mul_one]
  apply mul_right_cancel₀ (B_pos hm hs i).ne'
  rw [sum_mul, one_mul]
  calc
    _ = ∑ j, (m j * B m s j + if j < i then s * (m j * B m s j) else 0) := by
      refine sum_congr rfl fun j _ => ?_
      rw [row_scaled hprod, turn]
      split <;> ring
    _ = mass m s + s * ∑ j ∈ before i, m j * B m s j := by
      rw [sum_add_distrib, mul_sum, before, sum_filter]
      rfl
    _ = B m s i := by rw [h, ← prefix_product]

/-! ## The odds bound -/

theorem turn_bounds (hs : 0 ≤ s) {i l : ι} (hil : i ≤ l) (j : ι) :
    turn s i j ≤ turn s l j ∧ turn s l j ≤ (1 + s) * turn s i j := by
  have h : (1 : ℝ) ≤ 1 + s := le_add_of_nonneg_right hs
  unfold turn
  by_cases hj : j < i
  · rw [if_pos hj, if_pos (hj.trans_le hil)]
    exact ⟨le_rfl, le_mul_of_one_le_left (zero_le_one.trans h) h⟩
  · rw [if_neg hj, mul_one]
    split
    · exact ⟨h, le_rfl⟩
    · exact ⟨le_rfl, h⟩

theorem turn_cross (hs : 0 ≤ s) (i l j k : ι) :
    turn s i j * turn s l k ≤ (1 + s) * (turn s i k * turn s l j) := by
  have pos (a b : ι) : 0 ≤ turn s a b := by
    unfold turn
    split
    · exact add_nonneg zero_le_one hs
    · exact zero_le_one
  have ordered (a b c d : ι) (hab : a ≤ b) :
      turn s a c * turn s b d ≤ (1 + s) * (turn s a d * turn s b c) := by
    calc
      _ ≤ turn s b c * ((1 + s) * turn s a d) :=
        mul_le_mul (turn_bounds hs hab c).1 (turn_bounds hs hab d).2 (pos b d) (pos b c)
      _ = _ := by ring
  rcases le_total i l with h | h
  · exact ordered i l j k h
  · rw [mul_comm (turn s i j), mul_comm (turn s i k)]
    exact ordered l i k j h

/-- Equation (1) for two probability vectors. -/
def Compatible (R : ℝ) (p q : ι → ℝ) : Prop :=
  ∀ j k, p j * q k ≤ R * (p k * q j)

theorem Compatible.symm {p q : ι → ℝ} (h : Compatible R p q) : Compatible R q p := by
  intro j k
  rw [mul_comm (q j), mul_comm (q k)]
  exact h k j

theorem row_compatible (hm : ∀ j, 0 < m j) (hs : 0 ≤ s)
    (hprod : (∏ k, (1 + s * m k)) = 1 + s) (i l : ι) :
    Compatible (1 + s) (row m s i) (row m s l) := by
  intro j k
  have pos (a : ι) := mul_pos (hm a) (B_pos hm hs a)
  apply (mul_le_mul_right (mul_pos (B_pos hm hs i) (B_pos hm hs l))).mp
  rw [mul_mul_mul_comm (row m s i j), mul_assoc (1 + s),
    mul_mul_mul_comm (row m s i k), row_scaled hprod, row_scaled hprod,
    row_scaled hprod, row_scaled hprod]
  calc
    _ = (m j * B m s j * (m k * B m s k)) * (turn s i j * turn s l k) := by ring
    _ ≤ (m j * B m s j * (m k * B m s k)) *
          ((1 + s) * (turn s i k * turn s l j)) :=
      mul_le_mul_of_nonneg_left (turn_cross hs i l j k) (mul_pos (pos j) (pos k)).le
    _ = _ := by ring

/-- A sharp witness for the odds factor, using any two distinct letters. -/
theorem sharp_pair (hm : ∀ j, 0 < m j) (hs : 0 ≤ s)
    (hprod : (∏ k, (1 + s * m k)) = 1 + s) {i l : ι} (hil : i < l) :
    row m s i l * row m s l i = (1 + s) * (row m s i i * row m s l l) := by
  apply mul_right_cancel₀ (mul_pos (B_pos hm hs i) (B_pos hm hs l)).ne'
  rw [mul_mul_mul_comm (row m s i l), row_scaled hprod, row_scaled hprod,
    row_diag, row_diag, turn, turn, if_neg hil.asymm, if_pos hil]
  ring

/-- Once the cyclic product closes, the factor for these rows is exact. -/
theorem exact_factor [Nontrivial ι] (hm : ∀ j, 0 < m j) (hs : 0 ≤ s)
    (hprod : (∏ k, (1 + s * m k)) = 1 + s) (T : ℝ) :
    (∀ i l, Compatible T (row m s i) (row m s l)) ↔ 1 + s ≤ T := by
  constructor
  · intro h
    obtain ⟨i, l, hil⟩ := exists_lt_of_directed_le ι
    have bound := h i l l i
    rw [sharp_pair hm hs hprod hil, row_diag, row_diag] at bound
    exact (mul_le_mul_right (mul_pos (hm i) (hm l))).mp bound
  · intro h i l j k
    exact (row_compatible hm hs hprod i l j k).trans
      (mul_le_mul_of_nonneg_right h
        (mul_nonneg ((hm k).le.trans (row_floor hm hs i k))
          ((hm j).le.trans (row_floor hm hs l j))))

/-- The witness and its least factor, including the repeated-row case.
For every candidate strictly above one, the test on the floors agrees
exactly with the odds test on this *same* table. -/
theorem cyclic_realization [Nontrivial ι] (hm : ∀ j, 0 < m j) (hR : 1 < R)
    (hM : ∑ j, m j ≤ 1) (hp : R ≤ ∏ j, (1 + (R - 1) * m j)) :
    ∃ s, 0 ≤ s ∧ 1 + s ≤ R ∧ (s = 0 ↔ ∑ j, m j = 1) ∧
      (∏ j, (1 + s * m j)) = 1 + s ∧
      (∀ i j, 0 < row m s i j) ∧ (∀ i, ∑ j, row m s i j = 1) ∧
      (∀ j, IsLeast (Set.range fun i => row m s i j) (m j)) ∧
      (∀ T, (∀ i l, Compatible T (row m s i) (row m s l)) ↔ 1 + s ≤ T) ∧
      (∀ T : ℝ, 1 < T → (T ≤ (∏ j, (1 + (T - 1) * m j)) ↔ 1 + s ≤ T)) := by
  obtain ⟨s, ⟨hs, hle⟩, h⟩ := normalizer m hR hM hp
  have hprod : (∏ j, (1 + s * m j)) = 1 + s := by rw [full_product, h, mul_one]
  have mono := mass_strictMono hm
  refine ⟨s, hs, le_sub_iff_add_le'.mp hle, ?_, hprod, ?_, row_sum hm hs h, ?_,
    exact_factor hm hs hprod, ?_⟩
  · rw [← mass_zero, ← h]
    exact ⟨fun e => congrArg _ e.symm,
      fun e => mono.injOn hs (show (0 : ℝ) ≤ 0 from le_rfl) e.symm⟩
  · exact fun i j => (hm j).trans_le (row_floor hm hs i j)
  · intro j
    refine ⟨⟨j, row_diag m s j⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact row_floor hm hs i j
  · intro T hT
    have ht := sub_pos.mpr hT
    have test := product_test m ht
    have hcmp := mono.le_iff_le hs ht.le
    rw [h] at hcmp
    rw [add_sub_cancel, hcmp] at test
    exact test.trans le_sub_iff_add_le'

/-- Theorem 1, sufficiency, with V rows indexed by the letters.
The minimum is a member of the actual column range and a lower bound for it. -/
theorem theorem1_sufficiency {V : ℕ} (hV : 2 ≤ V) (m : Fin V → ℝ) (R : ℝ)
    (hR : 1 < R) (hm : ∀ j, 0 < m j) (hM : ∑ j, m j ≤ 1)
    (hp : R ≤ ∏ j, (1 + (R - 1) * m j)) :
    ∃ P : Fin V → Fin V → ℝ,
      (∀ i j, 0 < P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧
      (∀ i l j k, P i j * P l k ≤ R * (P i k * P l j)) ∧
      (∀ j, IsLeast (Set.range fun i => P i j) (m j)) := by
  letI : Nontrivial (Fin V) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hV)
  obtain ⟨s, _, hle, _, _, hpos, hsum, hmin, hexact, _⟩ :=
    cyclic_realization hm hR hM hp
  exact ⟨row m s, hpos, hsum, (hexact R).mpr hle, hmin⟩

/-- Summing the odds comparisons at factor one forces equality. -/
theorem Compatible.at_one {p q : ι → ℝ} (h : Compatible 1 p q)
    (hp : ∑ j, p j = 1) (hq : ∑ j, q j = 1) : p = q := by
  have bound {x y : ι → ℝ} (hc : Compatible 1 x y)
      (hx : ∑ j, x j = 1) (hy : ∑ j, y j = 1) (j : ι) : x j ≤ y j := by
    have hsum := sum_le_sum (s := univ) (fun k _ => hc j k)
    simp only [one_mul, ← mul_sum, ← sum_mul, hx, hy, mul_one] at hsum
    exact hsum
  exact funext fun j => le_antisymm (bound h hp hq j) (bound h.symm hq hp j)

/-- The endpoint must be tested separately since the product test at one
is tautological. The family here need not be finite or closed. -/
theorem unit_factor_iff (hm : ∀ j, 0 < m j) :
    (∃ S : Set (ι → ℝ), S.Nonempty ∧
      (∀ p ∈ S, (∀ j, 0 < p j) ∧ ∑ j, p j = 1) ∧
      (∀ p ∈ S, ∀ q ∈ S, Compatible 1 p q) ∧
      (∀ j, IsGLB ((fun p => p j) '' S) (m j))) ↔ ∑ j, m j = 1 := by
  constructor
  · rintro ⟨S, ⟨p, hp⟩, hlaw, hc, hfloor⟩
    have he : S = {p} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨hp, fun q hq => (hc q hq p hp).at_one (hlaw q hq).2 (hlaw p hp).2⟩
    have e : m = p := by
      funext j
      have h := hfloor j
      rw [he, Set.image_singleton] at h
      exact h.unique isGLB_singleton
    rw [e]
    exact (hlaw p hp).2
  · intro hsum
    refine ⟨{m}, ⟨m, rfl⟩, ?_, ?_, ?_⟩
    · intro p hp
      rw [Set.mem_singleton_iff.mp hp]
      exact ⟨hm, hsum⟩
    · intro p hp q hq j k
      rw [Set.mem_singleton_iff.mp hp, Set.mem_singleton_iff.mp hq, one_mul, mul_comm]
    · intro j
      rw [Set.image_singleton]
      exact isGLB_singleton

/-! ## Inverting the cyclic mixture

Weights are indexed by the edge ending at a row. We first prove an
identity for arbitrary real vectors, before imposing any probability or
compatibility condition on the vector to be represented. -/

theorem mem_arc {i j k : ι} :
    k ∈ arc i j ↔
      (j < i ∧ (i ≤ k ∨ k < j)) ∨ (i ≤ j ∧ i ≤ k ∧ k < j) := by
  unfold arc
  split
  · rename_i h
    simp [h, not_le.mpr h, imp_iff_not_or]
  · rename_i h
    simp [h, le_of_not_gt h, and_comm]

section Inverse

variable {V : ℕ}

private theorem rotate_val (j : Fin V) :
    (finRotate V j).val = j.val + 1 ∨
      ((finRotate V j).val = 0 ∧ j.val + 1 = V) := by
  cases V with
  | zero => exact Fin.elim0 j
  | succ n =>
    obtain ⟨a, ha⟩ := j
    by_cases h : a < n
    · rw [finRotate_of_lt h]
      exact Or.inl rfl
    · have : a = n := by omega
      subst a
      rw [finRotate_last']
      exact Or.inr ⟨rfl, rfl⟩

/-- Moving a cut by one step either removes one letter or opens a full lap. -/
theorem advance_start (j k : Fin V) :
    j ∉ arc (finRotate V j) k ∧
      insert j (arc (finRotate V j) k) = if j = k then univ else arc j k := by
  have step := rotate_val j
  constructor
  · rw [mem_arc]
    omega
  · ext x
    rw [mem_insert, mem_arc]
    split
    · simp only [mem_univ, iff_true]
      omega
    · rw [mem_arc]
      omega

theorem advance_end (i j : Fin V) :
    j ∉ arc i j ∧
      insert j (arc i j) = if i = finRotate V j then univ else arc i (finRotate V j) := by
  have step := rotate_val j
  constructor
  · rw [mem_arc]
    omega
  · ext x
    rw [mem_insert, mem_arc]
    split
    · simp only [mem_univ, iff_true]
      omega
    · rw [mem_arc]
      omega

variable {m p : Fin V → ℝ}

/-- Entry update when the starting row advances one step. -/
theorem row_step (hprod : (∏ k, (1 + s * m k)) = 1 + s) (j k : Fin V) :
    (1 + s * m j) * row m s (finRotate V j) k =
      row m s j k + if j = k then s * m k else 0 := by
  obtain ⟨hnot, heq⟩ := advance_start j k
  rw [row, mul_left_comm, ← prod_insert (f := fun h => 1 + s * m h) hnot, heq]
  split
  · rename_i h
    subst k
    rw [hprod, row_diag]
    ring
  · rw [add_zero]
    rfl

/-- Edge `j` labels the vertex whose first letter is the successor of `j`. -/
def weight (m : Fin V → ℝ) (s : ℝ) (p : Fin V → ℝ) (j : Fin V) : ℝ :=
  ((1 + s * m j) * (p j / m j) -
    p (finRotate V j) / m (finRotate V j)) / s

def mixture (m : Fin V → ℝ) (s : ℝ) (w : Fin V → ℝ) (k : Fin V) : ℝ :=
  ∑ j, w j * row m s (finRotate V j) k

/-- The edge differences recover the vertex coordinates exactly. -/
theorem weight_row (hm : ∀ j, 0 < m j) (hs : 0 < s)
    (hprod : (∏ k, (1 + s * m k)) = 1 + s) (i j : Fin V) :
    weight m s (row m s i) j = if i = finRotate V j then 1 else 0 := by
  have norm (k : Fin V) :
      row m s i k / m k = ∏ h ∈ arc i k, (1 + s * m h) := by
    rw [row, mul_div_cancel_left₀ _ (hm k).ne']
  obtain ⟨hnot, heq⟩ := advance_end i j
  rw [weight, norm, norm, ← prod_insert (f := fun h => 1 + s * m h) hnot, heq]
  split
  · rename_i h
    subst i
    rw [hprod, ← norm, row_diag, div_self (hm _).ne', add_sub_cancel_left, div_self hs.ne']
  · rw [sub_self, zero_div]

/-- This identity holds for signed vectors with no normalization hypothesis. -/
theorem weight_mixture (hm : ∀ j, 0 < m j) (hs : 0 < s)
    (hprod : (∏ k, (1 + s * m k)) = 1 + s) (w : Fin V → ℝ) :
    weight m s (mixture m s w) = w := by
  funext j
  calc
    _ = ∑ i, w i * weight m s (row m s (finRotate V i)) j := by
      unfold weight mixture
      rw [sum_div, sum_div, mul_sum, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun _ _ => by ring
    _ = w j := by simp [weight_row hm hs hprod]

theorem mixture_weight (hm : ∀ j, 0 < m j) (hs : 0 < s)
    (hprod : (∏ k, (1 + s * m k)) = 1 + s) (p : Fin V → ℝ) :
    mixture m s (weight m s p) = p := by
  funext k
  let a := fun j => p j / m j * row m s j k
  have step (j : Fin V) :
      s * (weight m s p j * row m s (finRotate V j) k) =
        (a j - a (finRotate V j)) + if j = k then s * p k else 0 := by
    rw [← mul_assoc, weight, mul_div_cancel₀ _ hs.ne', sub_mul,
      mul_comm (1 + s * m j), mul_assoc, row_step hprod]
    dsimp only [a]
    split
    · rename_i h
      subst j
      rw [mul_add, mul_left_comm (p k / m k) s, div_mul_cancel₀ _ (hm k).ne']
      ring
    · ring
  apply mul_left_cancel₀ hs.ne'
  unfold mixture
  simp_rw [mul_sum, step]
  rw [sum_add_distrib, sum_sub_distrib, Equiv.sum_comp, sub_self, zero_add]
  simp

/-- Normalization of the coefficients follows by summing the differences,
even before using the product equation. -/
theorem weight_sum (hm : ∀ j, 0 < m j) (hs : 0 < s) (p : Fin V → ℝ) :
    ∑ j, weight m s p j = ∑ j, p j := by
  have h (j : Fin V) :
      (1 + s * m j) * (p j / m j) = p j / m j + s * p j := by
    rw [add_mul, one_mul, mul_assoc, mul_div_cancel₀ _ (hm j).ne']
  unfold weight
  rw [← sum_div, sum_sub_distrib, Equiv.sum_comp (finRotate V) (fun j => p j / m j)]
  simp_rw [h]
  rw [sum_add_distrib, add_sub_cancel_left, ← mul_sum, mul_div_cancel_left₀ _ hs.ne']

/-- A single odds comparison against the successor vertex certifies the
sign of each weight. The row on the right is part of the construction. -/
theorem weight_nonneg_iff (hm : ∀ j, 0 < m j) (hs : 0 < s)
    (hprod : (∏ k, (1 + s * m k)) = 1 + s) (p : Fin V → ℝ) (j : Fin V) :
    0 ≤ weight m s p j ↔
      p (finRotate V j) * row m s (finRotate V j) j ≤
        (1 + s) * (p j * row m s (finRotate V j) (finRotate V j)) := by
  have step : (1 + s * m j) * row m s (finRotate V j) j = (1 + s) * m j := by
    rw [row_step hprod, if_pos rfl, row_diag]
    ring
  rw [weight, le_div_iff hs, zero_mul, sub_nonneg, ← mul_div_assoc,
    div_le_div_iff (hm _) (hm _), row_diag]
  conv_lhs => rw [← mul_le_mul_left (add_pos one_pos hs)]
  conv_rhs =>
    rw [← mul_le_mul_left (factor_pos hm hs.le j), mul_left_comm _ (p _), step]
  rw [mul_left_comm (1 + s) (p _), mul_left_comm (1 + s * m j) (1 + s), mul_assoc]

/-- The explicit coefficients are the unique barycentric coordinates.
The only restrictions on the input vector are its sum and its odds
comparisons with the vertices. -/
theorem convex_inverse (hm : ∀ j, 0 < m j) (hs : 0 < s)
    (hprod : (∏ k, (1 + s * m k)) = 1 + s)
    (hp : ∑ k, p k = 1) (hc : ∀ i, Compatible (1 + s) p (row m s i)) :
    (∀ j, 0 ≤ weight m s p j) ∧ (∑ j, weight m s p j) = 1 ∧
    mixture m s (weight m s p) = p ∧
    ∀ w, mixture m s w = p → w = weight m s p := by
  refine ⟨fun j => (weight_nonneg_iff hm hs hprod p j).mpr (hc _ _ _),
    (weight_sum hm hs p).trans hp, mixture_weight hm hs hprod p, ?_⟩
  intro w he
  rw [← he, weight_mixture hm hs hprod w]

/-- A linear odds test extends from a set to its convex hull. -/
theorem Compatible.hull_left {α : Type*} {S : Set (α → ℝ)} {q x : α → ℝ}
    (hx : x ∈ convexHull ℝ S) (h : ∀ z ∈ S, Compatible R z q) :
    Compatible R x q := by
  obtain ⟨I, _, w, z, hw, _, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  intro j k
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc, mul_assoc (w i), mul_left_comm R]
  exact mul_le_mul_of_nonneg_left (h _ (hz i) j k) (hw i)

/-- In particular the entire hull has the same pairwise bound. -/
theorem hull_compatible (hm : ∀ j, 0 < m j) (hs : 0 ≤ s)
    (hprod : (∏ k, (1 + s * m k)) = 1 + s) {q : Fin V → ℝ}
    (hp : p ∈ convexHull ℝ (Set.range (row m s)))
    (hq : q ∈ convexHull ℝ (Set.range (row m s))) : Compatible (1 + s) p q := by
  apply Compatible.hull_left hp
  rintro _ ⟨i, rfl⟩
  apply Compatible.symm
  apply Compatible.hull_left hq
  rintro _ ⟨j, rfl⟩
  exact row_compatible hm hs hprod j i

theorem hull_law (hm : ∀ j, 0 < m j) (hs : 0 < s)
    (hprod : (∏ k, (1 + s * m k)) = 1 + s)
    (hp : p ∈ convexHull ℝ (Set.range (row m s))) :
    (∑ j, p j) = 1 ∧ ∀ j, m j ≤ p j := by
  obtain ⟨I, _, w, z, hw, hsum, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hp
  have law (i : I) : (∑ j, z i j) = 1 ∧ ∀ j, m j ≤ z i j := by
    obtain ⟨a, ha⟩ := hz i
    rw [← ha]
    exact ⟨row_sum hm hs.le ((product_eq m hs).mp hprod) a, row_floor hm hs.le a⟩
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · rw [sum_comm]
    simp_rw [← mul_sum, fun i => (law i).1, mul_one]
    exact hsum
  · intro j
    calc
      _ = ∑ i, w i * m j := by rw [← sum_mul, hsum, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((law i).2 j) (hw i)

/-- Only V individual comparisons are needed. The successor at the last
edge is the first letter, exactly as on all other edges. -/
theorem hull_iff_edges (hm : ∀ j, 0 < m j) (hs : 0 < s)
    (hprod : (∏ k, (1 + s * m k)) = 1 + s) (p : Fin V → ℝ) :
    p ∈ convexHull ℝ (Set.range (row m s)) ↔
      (∑ k, p k) = 1 ∧ ∀ j, p (finRotate V j) * row m s (finRotate V j) j ≤
        (1 + s) * (p j * row m s (finRotate V j) (finRotate V j)) := by
  constructor
  · intro hp
    refine ⟨(hull_law hm hs hprod hp).1, fun j =>
      hull_compatible hm hs.le hprod hp ?_ _ _⟩
    exact subset_convexHull ℝ _ ⟨_, rfl⟩
  · rintro ⟨hp, hc⟩
    have hw (j : Fin V) := (weight_nonneg_iff hm hs hprod p j).mpr (hc j)
    refine mem_convexHull_of_exists_fintype (weight m s p)
      (fun j => row m s (finRotate V j)) hw ((weight_sum hm hs p).trans hp)
      (fun j => ⟨_, rfl⟩) ?_
    funext k
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul]
    exact congrFun (mixture_weight hm hs hprod p) k

/-- For the fixed order in (7), membership in the ordinary real convex
hull is equivalent to normalization and compatibility with its vertices. -/
theorem hull_iff (hm : ∀ j, 0 < m j) (hs : 0 < s)
    (hprod : (∏ k, (1 + s * m k)) = 1 + s) (p : Fin V → ℝ) :
    p ∈ convexHull ℝ (Set.range (row m s)) ↔
      (∑ k, p k) = 1 ∧ ∀ i, Compatible (1 + s) p (row m s i) := by
  constructor
  · intro hp
    refine ⟨(hull_law hm hs hprod hp).1, fun i => hull_compatible hm hs.le hprod hp ?_⟩
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  · rintro ⟨hp, hc⟩
    exact (hull_iff_edges hm hs hprod p).mpr ⟨hp, fun j => hc _ _ _⟩

end Inverse

end CyclicLaw

#print axioms CyclicLaw.positive_root
#print axioms CyclicLaw.row_strict
#print axioms CyclicLaw.cyclic_realization
#print axioms CyclicLaw.theorem1_sufficiency
#print axioms CyclicLaw.unit_factor_iff
#print axioms CyclicLaw.convex_inverse
#print axioms CyclicLaw.hull_compatible
#print axioms CyclicLaw.hull_iff_edges
#print axioms CyclicLaw.hull_iff
