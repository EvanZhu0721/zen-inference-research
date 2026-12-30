import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Topology

/-!
# The finite partition problem for a change of prior

The index `i ∈ range n` denotes the interval from `z i` to `z (i + 1)`.
Only the first `n + 1` nodes count. Repeated nodes are allowed.
-/

noncomputable section

namespace PriorPrice

structure Descending (n : ℕ) (z : ℕ → ℝ) : Prop where
  start : z 0 = 1
  finish : z n = 0
  step : ∀ i < n, z (i + 1) ≤ z i

def mix (q x : ℝ) : ℝ := q + (1 - q) * x

def R (p q x : ℝ) : ℝ := mix p x / mix q x

def width (z : ℕ → ℝ) (i : ℕ) : ℝ := z i - z (i + 1)

def cost (n : ℕ) (p q : ℝ) (z : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, R p q (z i) * width z i

def ratio (q : ℝ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  mix q (z (i + 1)) / mix q (z i)

def root (n : ℕ) (q : ℝ) : ℝ := q ^ (1 / (n : ℝ))

def A (n : ℕ) (p q : ℝ) : ℝ :=
  if q = 1 then p + (1 - p) * ((n : ℝ) + 1) / (2 * n)
  else (1 - p) / (1 - q) - (q - p) / (1 - q) ^ 2 * (n * (1 - root n q))

/-- Equal steps in the original coordinate at the endpoint prior,
and equal ratios in the transformed coordinate elsewhere. -/
def balanced (n : ℕ) (q : ℝ) (z : ℕ → ℝ) : Prop :=
  ∀ i < n, if q = 1 then width z i = 1 / (n : ℝ) else ratio q z i = root n q

def grid (n : ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  if q = 1 then 1 - (i : ℝ) / n else (root n q ^ i - q) / (1 - q)

variable {n : ℕ} {z : ℕ → ℝ} {p q : ℝ}

theorem Descending.bounds (hz : Descending n z) {i : ℕ} (hi : i ≤ n) :
    0 ≤ z i ∧ z i ≤ 1 := by
  have anti : ∀ a b, a ≤ b → b ≤ n → z b ≤ z a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih =>
      exact fun hk => (hz.step k hk).trans (ih (Nat.le_of_succ_le hk))
  exact ⟨hz.finish ▸ anti i n hi le_rfl, hz.start ▸ anti 0 i (Nat.zero_le i) hi⟩

theorem Descending.sum_width (hz : Descending n z) :
    ∑ i ∈ range n, width z i = 1 := by
  unfold width
  rw [sum_range_sub', hz.start, hz.finish, sub_zero]

theorem root_pos (n : ℕ) (hq : 0 < q) : 0 < root n q :=
  Real.rpow_pos_of_pos hq _

theorem root_lt_one (hn : 0 < n) (hq : 0 < q) (h1 : q < 1) : root n q < 1 :=
  Real.rpow_lt_one hq.le h1 (one_div_pos.mpr (Nat.cast_pos.mpr hn))

theorem root_pow (hn : 0 < n) (hq : 0 < q) : root n q ^ n = q := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  unfold root
  rw [← Real.rpow_mul_natCast hq.le, div_mul_cancel₀ _ hn', Real.rpow_one]

/-! ## Positive AM–GM, including the equality case -/

/-- The logarithmic tangent has a unique contact point. -/
private theorem tangent_gap {x b : ℝ} (hx : 0 < x) (hb : 0 < b) :
    0 ≤ x - b - b * Real.log (x / b) ∧
    (x - b - b * Real.log (x / b) = 0 ↔ x = b) := by
  by_cases h : x = b
  · simp [h, div_self hb.ne']
  have hne : x / b ≠ 1 := fun e => h ((div_eq_one_iff_eq hb.ne').mp e)
  have hlt := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hx hb) hne) hb
  rw [mul_sub, mul_div_cancel₀ _ hb.ne', mul_one] at hlt
  exact ⟨(sub_pos.mpr hlt).le, iff_of_false (sub_pos.mpr hlt).ne' h⟩

/-- A product constraint on any finite family of positive reals.
Equality requires every entry to equal the positive geometric mean. -/
theorem amgm {ι : Type*} (s : Finset ι) (r : ι → ℝ) {b : ℝ}
    (hr : ∀ i ∈ s, 0 < r i) (hb : 0 < b) (hprod : ∏ i ∈ s, r i = b ^ s.card) :
    (s.card : ℝ) * b ≤ ∑ i ∈ s, r i ∧
    (∑ i ∈ s, r i = (s.card : ℝ) * b ↔ ∀ i ∈ s, r i = b) := by
  let gap := fun i => r i - b - b * Real.log (r i / b)
  have hlog : ∑ i ∈ s, Real.log (r i / b) = 0 := by
    rw [← Real.log_prod s (fun i => r i / b) (fun i hi => (div_pos (hr i hi) hb).ne'),
      prod_div_distrib, prod_const, hprod, div_self (pow_pos hb _).ne', Real.log_one]
  have hsum : ∑ i ∈ s, gap i = ∑ i ∈ s, r i - (s.card : ℝ) * b := by
    dsimp only [gap]
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, hlog, mul_zero, sub_zero,
      sum_const, nsmul_eq_mul]
  have hnn : ∀ i ∈ s, 0 ≤ gap i := fun i hi => (tangent_gap (hr i hi) hb).1
  constructor
  · exact sub_nonneg.mp (hsum ▸ sum_nonneg hnn : 0 ≤ ∑ i ∈ s, r i - (s.card : ℝ) * b)
  · rw [← sub_eq_zero, ← hsum, sum_eq_zero_iff_of_nonneg hnn]
    exact forall_congr' fun i => forall_congr' fun hi => (tangent_gap (hr i hi) hb).2

/-! ## The fractional linear branch -/

theorem Descending.mix_pos (hz : Descending n z) (hq : 0 < q) (h1 : q ≤ 1)
    {i : ℕ} (hi : i ≤ n) : 0 < mix q (z i) :=
  add_pos_of_pos_of_nonneg hq (mul_nonneg (sub_nonneg.mpr h1) (hz.bounds hi).1)

theorem Descending.prod_ratio (hz : Descending n z) (hq : 0 < q) (h1 : q ≤ 1) :
    ∏ i ∈ range n, ratio q z i = q := by
  have hprefix : ∀ k ≤ n, ∏ i ∈ range k, ratio q z i = mix q (z k) := by
    intro k
    induction k with
    | zero => simp [hz.start, mix]
    | succ k ih =>
      intro hk
      have hk' := Nat.le_of_succ_le hk
      rw [prod_range_succ, ih hk', ratio, mul_div_cancel₀ _ (hz.mix_pos hq h1 hk').ne']
  rw [hprefix n le_rfl, hz.finish]
  simp [mix]

private theorem summand (p x y : ℝ) (h1 : q < 1) (hx : 0 < mix q x) :
    R p q x * (x - y) = (1 - p) / (1 - q) * (x - y) -
      (q - p) / (1 - q) ^ 2 * (1 - mix q y / mix q x) := by
  unfold R
  field_simp [hx.ne', (sub_pos.mpr h1).ne']
  unfold mix
  ring

/-- The decomposition before applying AM–GM. -/
theorem cost_decomposition (p : ℝ) (hz : Descending n z) (hq : 0 < q) (h1 : q < 1) :
    cost n p q z = (1 - p) / (1 - q) -
      (q - p) / (1 - q) ^ 2 * ∑ i ∈ range n, (1 - ratio q z i) := by
  calc
    _ = ∑ i ∈ range n, ((1 - p) / (1 - q) * width z i -
        (q - p) / (1 - q) ^ 2 * (1 - ratio q z i)) :=
      sum_congr rfl fun i hi =>
        summand p _ _ h1 (hz.mix_pos hq h1.le (mem_range.mp hi).le)
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hz.sum_width, mul_one]

theorem cost_gap (p : ℝ) (hz : Descending n z) (hq : 0 < q) (h1 : q < 1) :
    cost n p q z - A n p q =
      (q - p) / (1 - q) ^ 2 * (∑ i ∈ range n, ratio q z i - n * root n q) := by
  rw [cost_decomposition p hz hq h1, A, if_neg h1.ne, sum_sub_distrib,
    sum_const, card_range, nsmul_eq_mul]
  ring

/-! ## The endpoint prior -/

theorem twice_moment (hz : Descending n z) :
    2 * ∑ i ∈ range n, z i * width z i = 1 + ∑ i ∈ range n, width z i ^ 2 := by
  rw [mul_sum]
  calc
    _ = ∑ i ∈ range n, ((z i ^ 2 - z (i + 1) ^ 2) + width z i ^ 2) := by
      refine sum_congr rfl fun i _ => ?_
      unfold width
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_range_sub' (fun j => z j ^ 2), hz.start, hz.finish]
      norm_num

/-- Exact excess cost at q = 1, including zero-length intervals. -/
theorem cost_one_gap (p : ℝ) (hn : 0 < n) (hz : Descending n z) :
    cost n p 1 z - A n p 1 =
      (1 - p) / 2 * ∑ i ∈ range n, (width z i - 1 / (n : ℝ)) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hcost : cost n p 1 z = p + (1 - p) * ∑ i ∈ range n, z i * width z i := by
    simp only [cost, R, mix, sub_self, zero_mul, add_zero, div_one, add_mul, mul_assoc]
    rw [sum_add_distrib, ← mul_sum, hz.sum_width, mul_one, ← mul_sum]
  have hvar : ∑ i ∈ range n, (width z i - 1 / (n : ℝ)) ^ 2 =
      ∑ i ∈ range n, width z i ^ 2 - 1 / (n : ℝ) := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      hz.sum_width, sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  have hm : ∑ i ∈ range n, z i * width z i =
      (1 + ∑ i ∈ range n, width z i ^ 2) / 2 := by linarith only [twice_moment hz]
  rw [hcost, hm, hvar, A, if_pos rfl]
  field_simp
  ring

/-! ## Lower bound and all equality cases -/

private theorem from_gap {x a c g : ℝ} {P : Prop} (hc : 0 < c)
    (hgap : x - a = c * g) (h : 0 ≤ g ∧ (g = 0 ↔ P)) :
    a ≤ x ∧ (x = a ↔ P) := by
  constructor
  · exact sub_nonneg.mp (hgap.symm ▸ mul_nonneg hc.le h.1 : 0 ≤ x - a)
  · rw [← sub_eq_zero, hgap, mul_eq_zero, or_iff_right hc.ne', h.2]

theorem lower_and_eq (hn : 0 < n) (hp : 0 ≤ p) (hpq : p < q) (h1 : q ≤ 1)
    (hz : Descending n z) :
    A n p q ≤ cost n p q z ∧ (cost n p q z = A n p q ↔ balanced n q z) := by
  rcases h1.eq_or_lt with rfl | hlt
  · apply from_gap (div_pos (sub_pos.mpr hpq) two_pos) (cost_one_gap p hn hz)
    have hnn : ∀ i ∈ range n, 0 ≤ (width z i - 1 / (n : ℝ)) ^ 2 :=
      fun i _ => sq_nonneg _
    refine ⟨sum_nonneg hnn, ?_⟩
    rw [sum_eq_zero_iff_of_nonneg hnn]
    simp only [balanced, if_true, mem_range, sq_eq_zero_iff, sub_eq_zero]
  · have hq := hp.trans_lt hpq
    have hr : ∀ i ∈ range n, 0 < ratio q z i := by
      intro i hi
      have hi' := mem_range.mp hi
      exact div_pos (hz.mix_pos hq h1 hi') (hz.mix_pos hq h1 hi'.le)
    have hprod : ∏ i ∈ range n, ratio q z i = root n q ^ (range n).card := by
      rw [hz.prod_ratio hq h1, card_range, root_pow hn hq]
    have hg := amgm (range n) _ hr (root_pos n hq) hprod
    rw [card_range] at hg
    apply from_gap (div_pos (sub_pos.mpr hpq) (pow_pos (sub_pos.mpr hlt) 2))
      (cost_gap p hz hq hlt)
    rw [sub_nonneg, sub_eq_zero]
    simpa only [balanced, if_neg hlt.ne, mem_range] using hg

/-! ## Attainment and uniqueness on the relevant prefix -/

theorem grid_mix (n i : ℕ) (h1 : q < 1) :
    mix q (grid n q i) = root n q ^ i := by
  rw [mix, grid, if_neg h1.ne, mul_div_cancel₀ _ (sub_pos.mpr h1).ne']
  ring

/-- The geometric partition written with the exponent from the manuscript. -/
theorem grid_mix_rpow (n i : ℕ) (hq : 0 < q) (h1 : q < 1) :
    mix q (grid n q i) = q ^ ((i : ℝ) / n) := by
  rw [grid_mix n i h1, root, ← Real.rpow_mul_natCast hq.le]
  congr 1
  ring

theorem grid_width (n i : ℕ) (h1 : q < 1) :
    width (grid n q) i = (1 - root n q) / (1 - q) * root n q ^ i := by
  simp only [width, grid, if_neg h1.ne, pow_succ]
  ring

theorem grid_width_one (n i : ℕ) : width (grid n 1) i = 1 / (n : ℝ) := by
  simp only [width, grid, if_true, Nat.cast_add, Nat.cast_one]
  ring

theorem grid_strict (hn : 0 < n) (hq : 0 < q) (h1 : q ≤ 1) (i : ℕ) :
    grid n q (i + 1) < grid n q i := by
  apply sub_pos.mp
  change 0 < width (grid n q) i
  rcases h1.eq_or_lt with rfl | hlt
  · rw [grid_width_one]
    exact one_div_pos.mpr (Nat.cast_pos.mpr hn)
  · rw [grid_width n i hlt]
    exact mul_pos (div_pos (sub_pos.mpr (root_lt_one hn hq hlt)) (sub_pos.mpr hlt))
      (pow_pos (root_pos n hq) _)

theorem grid_width_strictAnti (hn : 0 < n) (hq : 0 < q) (h1 : q < 1) :
    StrictAnti (width (grid n q)) := by
  apply strictAnti_nat_of_succ_lt
  intro i
  have hw : 0 < width (grid n q) i := sub_pos.mpr (grid_strict hn hq h1.le i)
  calc
    _ = width (grid n q) i * root n q := by
      rw [grid_width n _ h1, grid_width n _ h1, pow_succ, mul_assoc]
    _ < _ := mul_lt_of_lt_one_right hw (root_lt_one hn hq h1)

theorem grid_descending (hn : 0 < n) (hq : 0 < q) (h1 : q ≤ 1) :
    Descending n (grid n q) := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  refine ⟨?_, ?_, fun i _ => (grid_strict hn hq h1 i).le⟩
  · rcases h1.eq_or_lt with rfl | hlt
    · simp [grid]
    · simp [grid, hlt.ne, div_self (sub_pos.mpr hlt).ne']
  · rcases h1.eq_or_lt with rfl | hlt
    · simp [grid, div_self hn']
    · simp [grid, hlt.ne, root_pow hn hq]

theorem grid_balanced (n : ℕ) (hq : 0 < q) (h1 : q ≤ 1) : balanced n q (grid n q) := by
  intro i _
  rcases h1.eq_or_lt with rfl | hlt
  · rw [if_pos rfl, grid_width_one]
  · rw [if_neg hlt.ne, ratio, grid_mix n _ hlt, grid_mix n _ hlt, pow_succ,
      mul_div_cancel_left₀ _ (pow_pos (root_pos n hq) i).ne']

theorem balanced.unique (hb : balanced n q z) (hz : Descending n z)
    (hn : 0 < n) (hq : 0 < q) (h1 : q ≤ 1) : ∀ i ≤ n, z i = grid n q i := by
  intro i
  induction i with
  | zero => exact fun _ => hz.start.trans (grid_descending hn hq h1).start.symm
  | succ i ih =>
    intro hi
    have he := ih (Nat.le_of_succ_le hi)
    have hs := hb i hi
    have hg := grid_balanced n hq h1 i hi
    rcases h1.eq_or_lt with rfl | hlt
    · simp only [if_true, width, he] at hs hg
      linarith only [hs, hg]
    · simp only [if_neg hlt.ne, ratio, ← he] at hs hg
      have hmix := (div_left_inj' (hz.mix_pos hq h1 (Nat.le_of_succ_le hi)).ne').mp
        (hs.trans hg.symm)
      exact mul_left_cancel₀ (sub_pos.mpr hlt).ne' (add_left_cancel hmix)

theorem grid_cost (hn : 0 < n) (hp : 0 ≤ p) (hpq : p < q) (h1 : q ≤ 1) :
    cost n p q (grid n q) = A n p q := by
  have hq := hp.trans_lt hpq
  exact (lower_and_eq hn hp hpq h1 (grid_descending hn hq h1)).2.mpr
    (grid_balanced n hq h1)

theorem minimizing_iff (hn : 0 < n) (hp : 0 ≤ p) (hpq : p < q) (h1 : q ≤ 1)
    (hz : Descending n z) :
    cost n p q z = A n p q ↔ ∀ i ≤ n, z i = grid n q i := by
  constructor
  · intro h
    exact ((lower_and_eq hn hp hpq h1 hz).2.mp h).unique hz hn (hp.trans_lt hpq) h1
  · intro he
    rw [← grid_cost hn hp hpq h1]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [width, width, he i hi'.le, he (i + 1) hi']

/-- The exact minimum over all descending partitions, with repetitions allowed. -/
theorem partition_minimum (hn : 0 < n) (hp : 0 ≤ p) (hpq : p < q) (h1 : q ≤ 1) :
    IsLeast {x : ℝ | ∃ z, Descending n z ∧ cost n p q z = x} (A n p q) := by
  refine ⟨⟨grid n q, grid_descending hn (hp.trans_lt hpq) h1, grid_cost hn hp hpq h1⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (lower_and_eq hn hp hpq h1 hz).1

/-! ## Changes in the number of intervals -/

/-- Repeat the last node after interval n. -/
def pad (n : ℕ) (z : ℕ → ℝ) (i : ℕ) : ℝ := z (min i n)

variable {m : ℕ}

theorem Descending.pad_to (hz : Descending n z) (hnm : n ≤ m) :
    Descending m (pad n z) := by
  refine ⟨by simpa [pad] using hz.start, ?_, ?_⟩
  · simpa [pad, min_eq_right hnm] using hz.finish
  · intro i _
    by_cases hi : i < n
    · simpa only [pad, min_eq_left hi.le, min_eq_left (show i + 1 ≤ n from hi)]
        using hz.step i hi
    · have hi' := le_of_not_gt hi
      simp only [pad, min_eq_right hi', min_eq_right (hi'.trans (Nat.le_succ i)), le_refl]

theorem pad_cost (hnm : n ≤ m) (p q : ℝ) (z : ℕ → ℝ) :
    cost m p q (pad n z) = cost n p q z := by
  calc
    _ = ∑ i ∈ range n, R p q (pad n z i) * width (pad n z) i := by
      symm
      apply sum_subset (range_mono hnm)
      intro i _ hi
      have hi' := le_of_not_gt (mt mem_range.mpr hi)
      simp [width, pad, min_eq_right hi', min_eq_right (hi'.trans (Nat.le_succ i))]
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      simp only [width, pad, min_eq_left hi'.le, min_eq_left (show i + 1 ≤ n from hi')]

/-- Padding preserves cost, but its first repeated node rules out equality. -/
theorem A_strictAntiOn (hp : 0 ≤ p) (hpq : p < q) (h1 : q ≤ 1) :
    StrictAntiOn (fun n => A n p q) (Set.Ioi 0) := by
  intro n hn m hm hnm
  have hq := hp.trans_lt hpq
  have hz := (grid_descending hn hq h1).pad_to hnm.le
  have he := (pad_cost hnm.le p q (grid n q)).trans (grid_cost hn hp hpq h1)
  refine lt_of_le_of_ne ((lower_and_eq hm hp hpq h1 hz).1.trans_eq he) ?_
  intro h
  have hg := (minimizing_iff hm hp hpq h1 hz).mp (he.trans h.symm)
  have hstep := grid_strict hm hq h1 n
  rw [← hg (n + 1) hnm, ← hg n hnm.le] at hstep
  simp [pad] at hstep

/-! ## Finite-depth error and the limiting constant

For x = -log(q)/n the only approximation needed is the quadratic
approximation to exp(-x). The following bounds hold even for x > 1.
-/

private theorem exp_neg_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have hpos : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith only [sq_nonneg (1 - x)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff (Real.exp_pos x)]
  calc
    (1 : ℝ) ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by
      nlinarith only [sq_nonneg (x ^ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hx) hpos

private theorem exp_neg_error {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x ^ 2 / 2 - (Real.exp (-x) - 1 + x) ∧
    x ^ 2 / 2 - (Real.exp (-x) - 1 + x) ≤ x ^ 3 / 2 := by
  constructor
  · linarith only [exp_neg_upper hx]
  rcases le_total x 1 with h | h
  · have hbound := Real.exp_bound (x := -x) (by rwa [abs_neg, abs_of_nonneg hx])
      (Nat.succ_pos 2)
    rw [abs_neg, abs_of_nonneg hx] at hbound
    have hlow := (abs_le.mp hbound).1
    norm_num [sum_range_succ, Nat.factorial] at hlow
    linarith only [hlow, pow_nonneg hx 3]
  · have hpow := mul_le_mul_of_nonneg_left h (sq_nonneg x)
    nlinarith only [hpow, Real.add_one_le_exp (-x)]

/-- An estimate uniform in the prior. It follows by comparing exp(t)
and exp(-t) on opposite sides of their quadratic approximations. -/
theorem log_square_bound (hq : 0 < q) (h1 : q ≤ 1) :
    q * (-Real.log q) ^ 2 ≤ (1 - q) ^ 2 := by
  let t := -Real.log q / 2
  have hlog : Real.log q ≤ 0 := (Real.log_le_log hq h1).trans_eq Real.log_one
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr hlog) two_pos.le
  have hl : -Real.log q = 2 * t := by
    dsimp only [t]
    ring
  have he : q = Real.exp (-t) ^ 2 := by
    rw [sq, ← Real.exp_add, show -t + -t = Real.log q by linarith only [hl], Real.exp_log hq]
  have hlin : -Real.log q ≤ Real.exp t - Real.exp (-t) := by
    linarith only [hl, Real.quadratic_le_exp_of_nonneg ht, exp_neg_upper ht]
  calc
    _ ≤ q * (Real.exp t - Real.exp (-t)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left (neg_nonneg.mpr hlog) hlin 2) hq.le
    _ = _ := by
      rw [he, ← mul_pow, mul_sub, ← Real.exp_add, show -t + t = 0 by ring,
        Real.exp_zero, sq (Real.exp (-t))]

/-- Limit as the depth tends to infinity. Only evaluated for 0 < q ≤ 1. -/
def limitValue (p q : ℝ) : ℝ :=
  if q = 1 then p + (1 - p) / 2
  else (1 - p) / (1 - q) + (q - p) / (1 - q) ^ 2 * Real.log q

/-- Leading coefficient of the finite-depth excess. -/
def leading (p q : ℝ) : ℝ :=
  if q = 1 then (1 - p) / 2
  else (q - p) / (1 - q) ^ 2 * ((-Real.log q) ^ 2 / 2)

theorem leading_le (hp : 0 ≤ p) (hpq : p < q) (h1 : q ≤ 1) :
    leading p q ≤ (1 - p) / 2 := by
  rcases h1.eq_or_lt with rfl | hlt
  · simp [leading]
  rw [leading, if_neg hlt.ne, div_mul_eq_mul_div, div_le_iff (pow_pos (sub_pos.mpr hlt) 2)]
  have hqp : q - p ≤ (1 - p) * q := by
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr hlt.le)]
  have hlog := log_square_bound (hp.trans_lt hpq) hlt.le
  have ha := mul_le_mul_of_nonneg_right hqp (sq_nonneg (-Real.log q))
  have hb := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr (hpq.trans hlt).le)
  linarith only [ha, hb]

theorem A_one_error (p : ℝ) (hn : 0 < n) :
    A n p 1 - limitValue p 1 = (1 - p) / (2 * n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [A, limitValue, if_true]
  field_simp [hn'.ne']
  ring

/-- A two-sided first-order expansion, with an explicit remainder. -/
theorem scaled_error (hn : 0 < n) (hp : 0 ≤ p) (hpq : p < q) (h1 : q ≤ 1) :
    0 ≤ leading p q - n * (A n p q - limitValue p q) ∧
    leading p q - n * (A n p q - limitValue p q) ≤ leading p q * (-Real.log q) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases h1.eq_or_lt with rfl | hlt
  · have hexact : (n : ℝ) * (A n p 1 - limitValue p 1) = leading p 1 := by
      rw [A_one_error p hn, ← div_div, mul_div_cancel₀ _ hn'.ne', leading, if_pos rfl]
    simp [hexact]
  have hq := hp.trans_lt hpq
  let c := (q - p) / (1 - q) ^ 2
  let x := -Real.log q / n
  have hx : 0 ≤ x := div_nonneg (neg_nonneg.mpr (Real.log_neg hq hlt).le) hn'.le
  have hlog : Real.log q = -((n : ℝ) * x) := by
    dsimp only [x]
    rw [mul_div_cancel₀ _ hn'.ne', neg_neg]
  have hb : root n q = Real.exp (-x) := by
    rw [root, Real.rpow_def_of_pos hq]
    congr 1
    dsimp only [x]
    ring
  have hc : 0 ≤ c * (n : ℝ) ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hpq.le) (sq_nonneg _)) (sq_nonneg _)
  have hd : leading p q = c * (n : ℝ) ^ 2 * (x ^ 2 / 2) := by
    rw [leading, if_neg hlt.ne, hlog]
    dsimp only [c]
    ring
  have he : leading p q - n * (A n p q - limitValue p q) =
      c * (n : ℝ) ^ 2 * (x ^ 2 / 2 - (Real.exp (-x) - 1 + x)) := by
    rw [hd, A, if_neg hlt.ne, limitValue, if_neg hlt.ne, hb, hlog]
    dsimp only [c]
    ring
  have hu : leading p q * (-Real.log q) / n = c * (n : ℝ) ^ 2 * (x ^ 3 / 2) := by
    rw [hd, mul_div_assoc]
    change c * (n : ℝ) ^ 2 * (x ^ 2 / 2) * x = _
    ring
  rw [he, hu]
  exact ⟨mul_nonneg hc (exp_neg_error hx).1, mul_le_mul_of_nonneg_left (exp_neg_error hx).2 hc⟩

theorem scaled_limit (hp : 0 ≤ p) (hpq : p < q) (h1 : q ≤ 1) :
    Tendsto (fun n : ℕ => n * (A n p q - limitValue p q)) atTop (𝓝 (leading p q)) := by
  have hz : Tendsto (fun n : ℕ => leading p q - n * (A n p q - limitValue p q))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (leading p q * (-Real.log q)))
    · exact (eventually_gt_atTop 0).mono fun _ hn => (scaled_error hn hp hpq h1).1
    · exact (eventually_gt_atTop 0).mono fun _ hn => (scaled_error hn hp hpq h1).2
  simpa only [sub_sub_cancel, sub_zero] using hz.const_sub (leading p q)

theorem A_limit (hp : 0 ≤ p) (hpq : p < q) (h1 : q ≤ 1) :
    Tendsto (fun n => A n p q) atTop (𝓝 (limitValue p q)) := by
  have hz := ((scaled_limit hp hpq h1).mul tendsto_one_div_atTop_nhds_zero_nat).add_const
    (limitValue p q)
  rw [mul_zero, zero_add] at hz
  refine hz.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [← mul_div_assoc, mul_one, mul_div_cancel_left₀ _ hn', sub_add_cancel]

/-- Error bound uniform over all admissible priors. The upper bound is exact at q = 1. -/
theorem uniform_error (hn : 0 < n) (hp : 0 ≤ p) (hpq : p < q) (h1 : q ≤ 1) :
    0 < A n p q - limitValue p q ∧ A n p q - limitValue p q ≤ (1 - p) / (2 * n) := by
  constructor
  · have hanti := A_strictAntiOn hp hpq h1
    have hsucc := Nat.succ_pos n
    have hlim : limitValue p q ≤ A (n + 1) p q :=
      le_of_tendsto (A_limit hp hpq h1) ((eventually_gt_atTop (n + 1)).mono
        fun _ hm => (hanti hsucc (hsucc.trans hm) hm).le)
    exact sub_pos.mpr (hlim.trans_lt (hanti hn hsucc (Nat.lt_succ_self n)))
  · rw [← div_div, le_div_iff (Nat.cast_pos.mpr hn), mul_comm]
    exact (sub_nonneg.mp (scaled_error hn hp hpq h1).1).trans (leading_le hp hpq h1)

/-! ## Deterministic interfaces to the manuscript -/

theorem R_strictMonoOn (hpq : p < q) (hq : 0 < q) (h1 : q ≤ 1) :
    StrictMonoOn (R p q) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 < mix q t :=
    fun _ ht => add_pos_of_pos_of_nonneg hq (mul_nonneg (sub_nonneg.mpr h1) ht)
  rw [R, R, div_lt_div_iff (hpos x hx) (hpos y hy)]
  unfold mix
  nlinarith only [mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hxy)]

/-- Move the lower endpoint from zero to s, including s = 1.
This comparison concerns only a deterministic sequence of nodes. -/
theorem rescaled_lower (hn : 0 < n) (hp : 0 ≤ p) (hpq : p < q) (h1 : q ≤ 1)
    (hz : Descending n z) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * A n p q ≤ cost n p q (fun i => s + (1 - s) * z i) := by
  have hs' := sub_nonneg.mpr hs1
  apply (mul_le_mul_of_nonneg_left (lower_and_eq hn hp hpq h1 hz).1 hs').trans
  unfold cost
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  obtain ⟨hlo, hhi⟩ := hz.bounds hi'.le
  have he : z i ≤ s + (1 - s) * z i := by
    nlinarith only [mul_nonneg hs (sub_nonneg.mpr hhi)]
  have hr := (R_strictMonoOn hpq (hp.trans_lt hpq) h1).monotoneOn hlo (hlo.trans he) he
  have hw : 0 ≤ width z i := sub_nonneg.mpr (hz.step i hi')
  calc
    _ = R p q (z i) * ((1 - s) * width z i) := by ring
    _ ≤ R p q (s + (1 - s) * z i) * ((1 - s) * width z i) :=
      mul_le_mul_of_nonneg_right hr (mul_nonneg hs' hw)
    _ = _ := by
      unfold width
      ring

/-- At equal priors every partition has the same cost. This is why
the uniqueness and strict decrease statements require p < q. -/
theorem diagonal (hq : 0 < q) (h1 : q ≤ 1) (hz : Descending n z) :
    cost n q q z = 1 ∧ A n q q = 1 := by
  constructor
  · calc
      _ = ∑ i ∈ range n, width z i := by
        refine sum_congr rfl fun i hi => ?_
        rw [R, div_self (hz.mix_pos hq h1 (mem_range.mp hi).le).ne', one_mul]
      _ = 1 := hz.sum_width
  · rcases h1.eq_or_lt with rfl | hlt
    · simp [A]
    · simp [A, hlt.ne, div_self (sub_pos.mpr hlt).ne']

theorem fair_formula (n : ℕ) :
    A n 0 (1 / 2) = 2 - 2 * n * (1 - (2 : ℝ) ^ (-(1 / (n : ℝ)))) := by
  have h : (1 : ℝ) / 2 ≠ 1 := by norm_num
  rw [A, if_neg h, root, one_div (2 : ℝ), Real.inv_rpow (by norm_num),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem fair_limit :
    Tendsto (fun n : ℕ => 2 - 2 * n * (1 - (2 : ℝ) ^ (-(1 / (n : ℝ)))))
      atTop (𝓝 (2 * (1 - Real.log 2))) := by
  have h : limitValue 0 (1 / 2) = 2 * (1 - Real.log 2) := by
    rw [limitValue, if_neg (by norm_num : (1 : ℝ) / 2 ≠ 1),
      Real.log_div one_ne_zero (by norm_num), Real.log_one]
    ring
  simp_rw [← fair_formula, ← h]
  exact A_limit le_rfl (by norm_num) (by norm_num)

end PriorPrice

end

/- Kernel dependency audit for the main statements. -/
#print axioms PriorPrice.amgm
#print axioms PriorPrice.Descending.prod_ratio
#print axioms PriorPrice.cost_decomposition
#print axioms PriorPrice.cost_gap
#print axioms PriorPrice.twice_moment
#print axioms PriorPrice.cost_one_gap
#print axioms PriorPrice.lower_and_eq
#print axioms PriorPrice.grid_mix_rpow
#print axioms PriorPrice.grid_strict
#print axioms PriorPrice.grid_width_strictAnti
#print axioms PriorPrice.grid_descending
#print axioms PriorPrice.grid_cost
#print axioms PriorPrice.minimizing_iff
#print axioms PriorPrice.partition_minimum
#print axioms PriorPrice.A_strictAntiOn
#print axioms PriorPrice.A_one_error
#print axioms PriorPrice.scaled_error
#print axioms PriorPrice.scaled_limit
#print axioms PriorPrice.A_limit
#print axioms PriorPrice.uniform_error
#print axioms PriorPrice.R_strictMonoOn
#print axioms PriorPrice.rescaled_lower
#print axioms PriorPrice.diagonal
#print axioms PriorPrice.fair_formula
#print axioms PriorPrice.fair_limit
