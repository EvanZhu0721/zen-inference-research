import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# RealFair: the common-threshold test

Positions are labelled, even when their real values coincide. The test uses
one positive threshold throughout. Its measure on the positive half-line
and its probability under a uniform draw on (0,1) are kept separate.
-/

open Finset MeasureTheory
noncomputable section
namespace RealFair

section Cycle
variable {n : ℕ} [NeZero n] (x : Fin n → ℝ)

/-- Read the array periodically. For `k ≤ n` this is the ordinary prefix sum. -/
def prefixSum (k : ℕ) : ℝ := ∑ i ∈ range k, x (i : Fin n)

/-- Start at label `j`. Addition on `Fin n` is modulo `n`. -/
def rotate (j : Fin n) : Fin n → ℝ := fun i => x (j + i)

theorem prefixSum_full : prefixSum x n = ∑ i, x i := by
  unfold prefixSum
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Fin.cast_val_eq_self]

theorem prefixSum_rotate (j k : ℕ) :
    prefixSum (rotate x (j : Fin n)) k = prefixSum x (j + k) - prefixSum x j := by
  simp only [prefixSum, rotate, sum_range_add, Nat.cast_add, add_sub_cancel_left]

theorem sum_rotate (j : Fin n) : ∑ i, rotate x j i = ∑ i, x i :=
  Equiv.sum_comp (Equiv.addLeft j) x

theorem prefixSum_period (j : ℕ) :
    prefixSum x (j + n) = prefixSum x j + ∑ i, x i := by
  have h := prefixSum_rotate x j n
  rw [prefixSum_full, sum_rotate] at h
  linarith

theorem prefixSum_neg (k : ℕ) : prefixSum (-x) k = -prefixSum x k := by
  simp only [prefixSum, Pi.neg_apply, sum_neg_distrib]

/-- The last prefix is included. The empty prefix is excluded. -/
def low : ℝ :=
  univ.inf' univ_nonempty (fun i : Fin n => prefixSum x (i.val + 1))

def gain : ℝ := max (low x) 0

theorem low_le_total : low x ≤ ∑ i, x i := by
  have hn := NeZero.pos n
  let i : Fin n := ⟨n - 1, by omega⟩
  have hi : i.val + 1 = n := Nat.sub_add_cancel hn
  have h : low x ≤ prefixSum x (i.val + 1) :=
    inf'_le (fun j : Fin n => prefixSum x (j.val + 1)) (mem_univ i)
  rwa [hi, prefixSum_full] at h

theorem gain_of_nonpos (h : ∑ i, x i ≤ 0) : gain x = 0 :=
  max_eq_right ((low_le_total x).trans h)

/-- A finite window suffices. Advancing it drops one value and adds
the same value shifted upwards by the total. -/
def valley (j : ℕ) : ℝ :=
  univ.inf' univ_nonempty (fun i : Fin n => prefixSum x (j + i.val))

theorem valley_step (h : 0 ≤ ∑ i, x i) (j : ℕ) :
    valley x j = min (prefixSum x j) (valley x (j + 1)) := by
  apply eq_of_forall_le_iff
  intro c
  simp only [valley, le_inf'_iff, mem_univ, forall_true_left, le_min_iff]
  have hn := NeZero.pos n
  constructor
  · intro hc
    have h0 : c ≤ prefixSum x j := hc ⟨0, hn⟩
    refine ⟨h0, fun i => ?_⟩
    rw [show j + 1 + i.val = j + (i.val + 1) by omega]
    by_cases hi : i.val + 1 < n
    · exact hc ⟨i.val + 1, hi⟩
    · rw [show i.val + 1 = n by omega, prefixSum_period]
      exact le_add_of_le_of_nonneg h0 h
  · rintro ⟨h0, hc⟩ ⟨i, hi⟩
    cases i with
    | zero => exact h0
    | succ i =>
      change c ≤ prefixSum x (j + (i + 1))
      rw [show j + (i + 1) = j + 1 + i by omega]
      exact hc ⟨i, by omega⟩

theorem valley_period : valley x n = valley x 0 + ∑ i, x i := by
  apply eq_of_forall_le_iff
  intro c
  rw [← sub_le_iff_le_add]
  simp only [valley, le_inf'_iff, mem_univ, forall_true_left, zero_add]
  apply forall_congr'
  intro i
  rw [Nat.add_comm n, prefixSum_period, sub_le_iff_le_add]

theorem low_rotate (j : ℕ) :
    low (rotate x (j : Fin n)) = valley x (j + 1) - prefixSum x j := by
  apply eq_of_forall_le_iff
  intro c
  simp only [low, valley, le_sub_iff_add_le, le_inf'_iff, mem_univ, forall_true_left,
    prefixSum_rotate]
  apply forall_congr'
  intro i
  rw [show j + (i.val + 1) = j + 1 + i.val by omega]

/-- For nonnegative drift the positive success length is a discrete difference. -/
theorem gain_rotate (h : 0 ≤ ∑ i, x i) (j : ℕ) :
    gain (rotate x (j : Fin n)) = valley x (j + 1) - valley x j := by
  rw [gain, low_rotate, valley_step x h j]
  by_cases hj : prefixSum x j ≤ valley x (j + 1)
  · rw [min_eq_left hj, max_eq_left (sub_nonneg.mpr hj)]
  · rw [min_eq_right (le_of_not_ge hj), sub_self, max_eq_right (sub_nonpos.mpr (le_of_not_ge hj))]

theorem cycle_positive : ∑ j : Fin n, gain (rotate x j) = max (∑ i, x i) 0 := by
  rcases le_total 0 (∑ i, x i) with h | h
  · rw [max_eq_left h]
    calc
      _ = ∑ j : Fin n, (valley x (j.val + 1) - valley x j.val) := by
        apply sum_congr rfl
        intro j _
        simpa only [Fin.cast_val_eq_self] using gain_rotate x h j.val
      _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun j => valley x (j + 1) - valley x j),
          sum_range_sub, valley_period, add_sub_cancel_left]
  · rw [max_eq_right h]
    apply sum_eq_zero
    intro j _
    exact gain_of_nonpos _ (by rw [sum_rotate]; exact h)

/-- All nonempty prefixes have to clear the same threshold on the same side. -/
def clears (u : ℝ) : Prop :=
  (∀ i : Fin n, u < prefixSum x (i.val + 1)) ∨
  (∀ i : Fin n, prefixSum x (i.val + 1) < -u)

def successSet : Set ℝ := {u | 0 < u ∧ clears x u}

/-- Unrestricted positive threshold length. -/
def successLength : ℝ := (volume (successSet x)).toReal

/-- The success probability for one independent uniform threshold in (0,1). -/
def coin : ℝ := (volume (successSet x ∩ Set.Ioo 0 1)).toReal

theorem lt_gain_iff {u : ℝ} (hu : 0 ≤ u) :
    u < gain x ↔ ∀ i : Fin n, u < prefixSum x (i.val + 1) := by
  simp only [gain, lt_max_iff, not_lt.mpr hu, or_false, low, lt_inf'_iff, mem_univ,
    forall_true_left]

theorem gain_disjoint : max (gain x) (gain (-x)) = gain x + gain (-x) := by
  rcases le_total (∑ i, x i) 0 with h | h
  · rw [gain_of_nonpos x h, zero_add, max_eq_right (show 0 ≤ gain (-x) from le_max_right _ _)]
  · have hn : ∑ i, (-x) i ≤ 0 := by simpa only [Pi.neg_apply, sum_neg_distrib, neg_nonpos] using h
    rw [gain_of_nonpos _ hn, add_zero, max_eq_left (show 0 ≤ gain x from le_max_right _ _)]

theorem successSet_eq :
    successSet x = Set.Ioo 0 (gain x + gain (-x)) := by
  ext u
  simp only [successSet, Set.mem_setOf_eq, Set.mem_Ioo, ← gain_disjoint, lt_max_iff]
  refine and_congr_right fun hu => ?_
  rw [lt_gain_iff x hu.le, lt_gain_iff (-x) hu.le]
  refine or_congr Iff.rfl (forall_congr' fun i => ?_)
  rw [prefixSum_neg]
  constructor <;> intro h <;> linarith

theorem length_eq : successLength x = gain x + gain (-x) := by
  have h : 0 ≤ gain x + gain (-x) := add_nonneg (le_max_right _ _) (le_max_right _ _)
  rw [successLength, successSet_eq, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal h]

theorem coin_eq_min : coin x = min (successLength x) 1 := by
  have h := ENNReal.toReal_nonneg (a := volume (successSet x))
  change 0 ≤ successLength x at h
  have hs : successSet x = Set.Ioo 0 (successLength x) := by rw [length_eq, successSet_eq]
  rw [coin, hs, Set.Ioo_inter_Ioo, sup_idem, inf_eq_min, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (le_min h zero_le_one)]

theorem coin_le_one : coin x ≤ 1 := by
  rw [coin_eq_min]
  exact min_le_right _ _

theorem gain_le_first : gain x ≤ |x 0| := by
  have h : low x ≤ prefixSum x ((0 : Fin n).val + 1) :=
    inf'_le (fun j : Fin n => prefixSum x (j.val + 1)) (mem_univ 0)
  have h' : low x ≤ x 0 := by simpa [prefixSum] using h
  exact max_le (h'.trans (le_abs_self _)) (abs_nonneg _)

theorem coin_eq_length (hx : |x 0| ≤ 1) : coin x = successLength x := by
  rw [coin_eq_min, min_eq_left]
  rw [length_eq, ← gain_disjoint]
  exact max_le ((gain_le_first x).trans hx) ((gain_le_first (-x)).trans (by simpa using hx))

/-- The two-sided cycle lemma with Lebesgue lengths. No magnitude restrictions. -/
theorem cycle : ∑ j : Fin n, successLength (rotate x j) = |∑ i, x i| := by
  simp_rw [length_eq, show ∀ j, -(rotate x j) = rotate (-x) j from fun _ => rfl]
  rw [sum_add_distrib, cycle_positive, cycle_positive]
  simp only [Pi.neg_apply, sum_neg_distrib]
  rcases le_total 0 (∑ i, x i) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

theorem zero_total (h : ∑ i, x i = 0) (j : Fin n) : successSet (rotate x j) = ∅ := by
  have hp : ∑ i, rotate x j i = 0 := (sum_rotate x j).trans h
  have hn : ∑ i, (-(rotate x j)) i = 0 := by simp only [Pi.neg_apply, sum_neg_distrib, hp, neg_zero]
  rw [successSet_eq, gain_of_nonpos _ hp.le, gain_of_nonpos _ hn.le, zero_add, Set.Ioo_self]

/-- Restricting to unit thresholds preserves the identity for unit-bounded replies. -/
theorem cycle_coin (hx : ∀ i, |x i| ≤ 1) :
    ∑ j : Fin n, coin (rotate x j) = |∑ i, x i| := by
  rw [← cycle x]
  exact sum_congr rfl fun j _ => coin_eq_length _ (hx (j + 0))

end Cycle

/-- An index itself witnesses nonemptiness. This form also covers the empty
array, whose sum over starts is empty. It defines no coin on an empty array. -/
theorem cycle_all {n : ℕ} (x : Fin n → ℝ) :
    (∑ j : Fin n, letI : NeZero n := ⟨(Nat.zero_lt_of_lt j.isLt).ne'⟩
                  successLength (rotate x j)) = |∑ i, x i| := by
  cases n with
  | zero => simp
  | succ n => exact cycle x

/-- Even a single step invalidates an unqualified unit-threshold claim. -/
theorem clipping_counterexample :
    let x : Fin 1 → ℝ := fun _ => 2
    (∑ j, coin (rotate x j)) < |∑ i, x i| := by
  dsimp only
  simp only [Finset.univ_unique, sum_singleton]
  exact lt_of_le_of_lt (coin_le_one _) (by norm_num)

section Average
variable {α β : Type} [Fintype α] [Fintype β]

/-- Expectation on a finite uniform sample space. -/
def avg (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

theorem avg_equiv (e : Equiv.Perm α) (f : α → ℝ) :
    avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp]

theorem avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ h

theorem avg_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem avg_add (f g : α → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  rw [avg, sum_add_distrib, add_div, avg, avg]

theorem avg_sum (f : α → β → ℝ) :
    avg (fun a => ∑ b, f a b) = ∑ b, avg (fun a => f a b) := by
  unfold avg
  rw [sum_comm, sum_div]

end Average

section Uniform
variable {n k : ℕ} (x : Fin n → ℝ) (e : Fin k ↪ Fin n)

/-- Read distinct positions of a uniformly permuted array. For a prefix,
use `e = Fin.castLEEmb h` with `h : k ≤ n`. -/
def sample (σ : Equiv.Perm (Fin n)) : Fin k → ℝ := fun i => x (σ (e i))

/-- A rotation of the selected slots is induced by a bijection of full
permutations. Repeated step values never identify two permutations. -/
theorem avg_rotate [NeZero k] (f : (Fin k → ℝ) → ℝ) (j : Fin k) :
    avg (fun σ => f (rotate (sample x e σ) j)) = avg (fun σ => f (sample x e σ)) := by
  let τ := (Equiv.addLeft j).viaEmbedding e
  have hs (σ : Equiv.Perm (Fin n)) :
      rotate (sample x e σ) j = sample x e (σ * τ) := by
    funext i
    change x (σ (e (j + i))) = x (σ (τ (e i)))
    rw [show τ (e i) = e (j + i) from Equiv.Perm.viaEmbedding_apply _ _ _]
  simp_rw [hs]
  exact avg_equiv (Equiv.mulRight τ) (fun σ => f (sample x e σ))

/-- Transfer a deterministic sum over starts to a uniform-order expectation. -/
theorem avg_cycle [NeZero k] (f : (Fin k → ℝ) → ℝ) :
    avg (fun σ => f (sample x e σ)) =
      avg (fun σ => ∑ j, f (rotate (sample x e σ) j)) / k := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [avg_sum]
  simp_rw [avg_rotate]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hk]

/-- Unrestricted lengths obey the uniform-order formula for arbitrary real replies. -/
theorem uniform_length [NeZero k] :
    avg (fun σ => successLength (sample x e σ)) =
      avg (fun σ => |∑ i, sample x e σ i|) / k := by
  rw [avg_cycle x e successLength]
  simp_rw [cycle]

/-- Weighting by any function of the prefix sum also allows conditioning
on that sum, by taking an indicator and normalizing when it has positive mass. -/
theorem weighted_survival [NeZero k] (hx : ∀ i, |x i| ≤ 1) (w : ℝ → ℝ) :
    avg (fun σ => w (∑ i, sample x e σ i) * coin (sample x e σ)) =
      avg (fun σ => w (∑ i, sample x e σ i) * |∑ i, sample x e σ i|) / k := by
  rw [avg_cycle x e (fun y => w (∑ i, y i) * coin y)]
  have h (σ : Equiv.Perm (Fin n)) : ∀ i, |sample x e σ i| ≤ 1 := fun i => hx _
  simp_rw [sum_rotate, ← mul_sum, fun σ => cycle_coin _ (h σ)]

theorem uniform_survival [NeZero k] (hx : ∀ i, |x i| ≤ 1) :
    avg (fun σ => coin (sample x e σ)) = avg (fun σ => |∑ i, sample x e σ i|) / k := by
  simpa only [one_mul] using weighted_survival x e hx (fun _ => 1)

/-- Survival through the first k slots of a random permutation. -/
theorem prefix_survival [NeZero k] (h : k ≤ n) (hx : ∀ i, |x i| ≤ 1) :
    avg (fun σ => coin (sample x (Fin.castLEEmb h) σ)) =
      avg (fun σ => |∑ i, sample x (Fin.castLEEmb h) σ i|) / k :=
  uniform_survival x _ hx

theorem full_coin [NeZero n] (hx : ∀ i, |x i| ≤ 1) :
    avg (fun σ : Equiv.Perm (Fin n) => coin (fun i => x (σ i))) = |∑ i, x i| / n := by
  have h := uniform_survival x (Function.Embedding.refl (Fin n)) hx
  have he (σ : Equiv.Perm (Fin n)) :
      (∑ i, sample x (Function.Embedding.refl (Fin n)) σ i) = ∑ i, x i := Equiv.sum_comp σ x
  simp_rw [he, avg_const] at h
  exact h

end Uniform

section Sampling
variable {n k : ℕ} (x : Fin n → ℝ)

/-- Every slot has the population mean, by exchanging it with each other slot. -/
theorem avg_at (a : Fin n) : avg (fun σ : Equiv.Perm (Fin n) => x (σ a)) = avg x := by
  have he (j : Fin n) : avg (fun σ : Equiv.Perm (Fin n) => x (σ j)) =
      avg (fun σ : Equiv.Perm (Fin n) => x (σ a)) := by
    have h := avg_equiv (Equiv.mulRight (Equiv.swap a j))
      (fun σ : Equiv.Perm (Fin n) => x (σ a))
    simpa only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left] using h
  have hs (σ : Equiv.Perm (Fin n)) : (∑ j, x (σ j)) = ∑ j, x j := Equiv.sum_comp σ x
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt))
  calc
    _ = (∑ j : Fin n, avg (fun σ : Equiv.Perm (Fin n) => x (σ j))) / n := by
      simp_rw [he]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]
    _ = avg x := by
      rw [← avg_sum (fun (σ : Equiv.Perm (Fin n)) j => x (σ j))]
      simp_rw [hs, avg_const]
      rw [avg, Fintype.card_fin]

theorem sample_mean (e : Fin k ↪ Fin n) :
    avg (fun σ => ∑ i, sample x e σ i) = k * avg x := by
  simp only [sample, avg_sum, avg_at, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

def centered (i : Fin n) : ℝ := x i - avg x

theorem centered_sum [NeZero n] : ∑ i, centered x i = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [centered, sum_sub_distrib, sum_const, card_univ, avg, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hn, sub_self]

theorem centered_squares [NeZero n] (hx : ∀ i, |x i| ≤ 1) :
    ∑ i, (centered x i) ^ 2 ≤ (n : ℝ) := by
  have he (i : Fin n) : (centered x i) ^ 2 =
      (x i) ^ 2 - (2 * avg x) * centered x i - (avg x) ^ 2 := by
    unfold centered
    ring
  have hb : (∑ i, (x i) ^ 2) ≤ ∑ _ : Fin n, (1 : ℝ) := by
    apply sum_le_sum
    intro i _
    rw [← sq_abs]
    exact pow_le_one 2 (abs_nonneg _) (hx i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hb
  simp_rw [he, sum_sub_distrib, ← mul_sum, centered_sum, mul_zero, sub_zero]
  exact (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)).trans hb

/-- Second moment at a pair of labelled slots. -/
def cross (a b : Fin n) : ℝ := avg (fun σ : Equiv.Perm (Fin n) => x (σ a) * x (σ b))

theorem cross_diag [NeZero n] (hx : ∀ i, |x i| ≤ 1) (a : Fin n) :
    cross (centered x) a a ≤ 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  calc
    _ = avg (fun i => (centered x i) ^ 2) := by
      simp only [cross, ← pow_two]
      exact avg_at (fun i => (centered x i) ^ 2) a
    _ ≤ 1 := by
      rw [avg, Fintype.card_fin, div_le_iff hn, one_mul]
      exact centered_squares x hx

/-- In each row, every off-diagonal entry is equal. The row sum is zero,
so none can be positive. No division by `n-1` is needed. -/
theorem cross_off (hz : ∑ i, x i = 0) {a b : Fin n} (hab : a ≠ b) :
    cross x a b ≤ 0 := by
  have he (j : Fin n) (hj : a ≠ j) : cross x a j = cross x a b := by
    have h := avg_equiv (Equiv.mulRight (Equiv.swap b j))
      (fun σ : Equiv.Perm (Fin n) => x (σ a) * x (σ b))
    simpa only [cross, Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hab hj] using h
  have row : ∑ j, cross x a j = 0 := by
    unfold cross
    rw [← avg_sum (fun (σ : Equiv.Perm (Fin n)) j => x (σ a) * x (σ j))]
    simp_rw [← mul_sum, fun σ : Equiv.Perm (Fin n) => Equiv.sum_comp σ x, hz,
      mul_zero, avg_const]
  by_contra! h
  have hp (j : Fin n) (_ : j ∈ univ) : 0 ≤ cross x a j := by
    by_cases hj : a = j
    · subst j
      rw [← avg_const (α := Equiv.Perm (Fin n)) 0]
      exact avg_mono fun σ => mul_self_nonneg _
    · rw [he j hj]
      exact h.le
  exact h.not_le ((single_le_sum hp (mem_univ b)).trans row.le)

/-- Variance of the sum of k slots sampled without replacement. -/
theorem sample_variance [NeZero n] (hx : ∀ i, |x i| ≤ 1) (e : Fin k ↪ Fin n) :
    avg (fun σ => ((∑ i, sample x e σ i) - k * avg x) ^ 2) ≤ k := by
  have hc (σ : Equiv.Perm (Fin n)) :
      (∑ i, sample (centered x) e σ i) = (∑ i, sample x e σ i) - k * avg x := by
    simp only [sample, centered, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [← hc]
  calc
    _ = ∑ i, ∑ j, cross (centered x) (e i) (e j) := by
      simp only [pow_two, sum_mul, mul_sum, avg_sum, cross, sample]
      rw [sum_comm]
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, if i = j then (1 : ℝ) else 0 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split_ifs with h
      · subst j
        exact cross_diag x hx _
      · exact cross_off _ (centered_sum x) (e.injective.ne h)
    _ = _ := by simp

end Sampling

section Bounds

theorem avg_abs_le_sqrt {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) {c : ℝ}
    (h : avg (fun a => f a ^ 2) ≤ c) : avg (fun a => |f a|) ≤ Real.sqrt c := by
  have hp : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : α => (1 : ℝ)) (fun a => |f a|)
  simp only [one_mul, one_pow, sq_abs, sum_const, card_univ, nsmul_eq_mul, mul_one] at hc
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ h
  rw [avg, div_pow, avg, div_le_div_iff (pow_pos hp 2) hp]
  exact (mul_le_mul_of_nonneg_right hc hp.le).trans_eq (by ring)

variable {n k : ℕ} [NeZero n] (x : Fin n → ℝ) (e : Fin k ↪ Fin n)

theorem sample_abs_bound (hx : ∀ i, |x i| ≤ 1) :
    avg (fun σ => |∑ i, sample x e σ i|) ≤ Real.sqrt k + k * |avg x| := by
  let d (σ : Equiv.Perm (Fin n)) := (∑ i, sample x e σ i) - k * avg x
  have hd : avg (fun σ => |d σ|) ≤ Real.sqrt k :=
    avg_abs_le_sqrt d (sample_variance x hx e)
  calc
    _ ≤ avg (fun σ => |d σ| + k * |avg x|) := by
      apply avg_mono
      intro σ
      have h := abs_add (d σ) ((k : ℝ) * avg x)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at h
      simpa only [d, sub_add_cancel] using h
    _ ≤ _ := by
      rw [avg_add, avg_const]
      exact add_le_add hd le_rfl

theorem survival_bound [NeZero k] (hx : ∀ i, |x i| ≤ 1) :
    avg (fun σ => coin (sample x e σ)) ≤ 1 / Real.sqrt k + |avg x| := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [uniform_survival x e hx, div_le_iff hk, add_mul, one_div, inv_mul_eq_div,
    Real.div_sqrt, mul_comm |avg x|]
  exact sample_abs_bound x e hx

/-- A telescoping majorant for the reciprocal square roots. -/
theorem root_increment (m : ℕ) :
    1 / Real.sqrt (↑(m + 1 : ℕ)) ≤
      2 * (Real.sqrt (↑(m + 1 : ℕ)) - Real.sqrt (m : ℝ)) := by
  have hp : (0 : ℝ) < ↑(m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [div_le_iff (Real.sqrt_pos.mpr hp)]
  have h₁ := Real.sq_sqrt hp.le
  have h₀ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  have hs := sq_nonneg (Real.sqrt (↑(m + 1 : ℕ)) - Real.sqrt (m : ℝ))
  push_cast at *
  nlinarith

end Bounds

section Walk
variable {n : ℕ} [NeZero n] (x : Fin n → ℝ)

/-- Thresholds still viable after k reads of a fixed order. -/
def live (k : ℕ) : Set ℝ :=
  {u | 0 < u ∧ u < 1 ∧
    ((∀ j : ℕ, j < k → u < prefixSum x (j + 1)) ∨
     (∀ j : ℕ, j < k → prefixSum x (j + 1) < -u))}

theorem live_zero : live x 0 = Set.Ioo 0 1 := by
  ext u
  simp [live]

theorem live_antitone : Antitone (live x) := by
  intro i j hij u hu
  refine ⟨hu.1, hu.2.1, ?_⟩
  rcases hu.2.2 with h | h
  · exact Or.inl fun m hm => h m (lt_of_lt_of_le hm hij)
  · exact Or.inr fun m hm => h m (lt_of_lt_of_le hm hij)

/-- The truncated array has the same ordinary prefixes before it wraps. -/
theorem prefix_truncate {k : ℕ} [NeZero k] (h : k ≤ n) (m : ℕ) (hm : m ≤ k) :
    prefixSum (fun i => x (Fin.castLEEmb h i)) m = prefixSum x m := by
  apply sum_congr rfl
  intro j hj
  have hjk := lt_of_lt_of_le (mem_range.mp hj) hm
  have hjn := lt_of_lt_of_le hjk h
  apply congrArg x
  apply Fin.ext
  change ((j : Fin k).val) = (j : Fin n).val
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hjk, Nat.mod_eq_of_lt hjn]

theorem live_eq {k : ℕ} [NeZero k] (h : k ≤ n) :
    live x k = successSet (fun i => x (Fin.castLEEmb h i)) ∩ Set.Ioo 0 1 := by
  ext u
  have hp (i : Fin k) := prefix_truncate x h (i.val + 1) i.isLt
  simp only [live, successSet, clears, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioo, hp]
  constructor
  · rintro ⟨hu, hu', hl | hr⟩
    · exact ⟨⟨hu, Or.inl fun i => hl i.val i.isLt⟩, hu, hu'⟩
    · exact ⟨⟨hu, Or.inr fun i => hr i.val i.isLt⟩, hu, hu'⟩
  · rintro ⟨⟨hu, hl | hr⟩, _, hu'⟩
    · exact ⟨hu, hu', Or.inl fun j hj => hl ⟨j, hj⟩⟩
    · exact ⟨hu, hu', Or.inr fun j hj => hr ⟨j, hj⟩⟩

theorem live_measurable {k : ℕ} (h : k ≤ n) : MeasurableSet (live x k) := by
  by_cases hk : k = 0
  · rw [hk, live_zero]
    exact measurableSet_Ioo
  · letI : NeZero k := ⟨hk⟩
    rw [live_eq x h, successSet_eq]
    exact MeasurableSet.inter measurableSet_Ioo measurableSet_Ioo

/-- Read slot i (starting at zero) exactly when all previous tests have survived.
The function is extended by zero outside the unit interval. -/
def reads (u : ℝ) : ℝ :=
  ∑ i ∈ range n, (live x i).indicator (fun _ => (1 : ℝ)) u

/-- If the first failed test is the one at step k+1, that read is charged.
At the horizon the outcome of the last test is immaterial to the cost. -/
theorem reads_at_stop {u : ℝ} {k : ℕ} (hk : k < n) (hu : u ∈ live x k)
    (hs : k + 1 = n ∨ u ∉ live x (k + 1)) : reads x u = ↑(k + 1 : ℕ) := by
  unfold reads
  rw [← sum_subset (range_mono (show k + 1 ≤ n from hk)) (f := fun i =>
    (live x i).indicator (fun _ => (1 : ℝ)) u) (by
      intro j hj hkj
      have hjn := mem_range.mp hj
      have hjk := le_of_not_gt (mt mem_range.mpr hkj)
      apply Set.indicator_of_not_mem
      intro hj'
      exact hs.elim (fun he => by omega) (fun hn => hn (live_antitone x hjk hj')))]
  calc
    _ = ∑ _ ∈ range (k + 1), (1 : ℝ) := by
      apply sum_congr rfl
      intro j hj
      exact Set.indicator_of_mem (live_antitone x (Nat.le_of_lt_succ (mem_range.mp hj)) hu) _
    _ = _ := by simp

theorem integral_reads :
    (∫ u, reads x u) = ∑ i ∈ range n, (volume (live x i)).toReal := by
  have hi (i : ℕ) (h : i ∈ range n) :
      Integrable ((live x i).indicator (fun _ => (1 : ℝ))) volume := by
    rw [integrable_indicator_iff (live_measurable x (mem_range.mp h).le), integrableOn_const]
    right
    have hs : live x i ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hu => ⟨hu.1, hu.2.1⟩
    exact lt_of_le_of_lt (measure_mono hs) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  unfold reads
  rw [integral_finset_sum (range n) hi]
  apply sum_congr rfl
  intro i h
  exact integral_indicator_one (live_measurable x (mem_range.mp h).le)

/-- Probability of still being live after k slots, for a uniform random order. -/
def survival (k : ℕ) : ℝ :=
  avg (fun σ : Equiv.Perm (Fin n) => (volume (live (fun i => x (σ i)) k)).toReal)

theorem survival_zero : survival x 0 = 1 := by
  simp only [survival, live_zero, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, avg_const]

theorem survival_coin {k : ℕ} [NeZero k] (h : k ≤ n) :
    survival x k = avg (fun σ => coin (sample x (Fin.castLEEmb h) σ)) := by
  unfold survival
  simp_rw [fun y : Fin n → ℝ => live_eq y h]
  rfl

theorem survival_formula {k : ℕ} [NeZero k] (h : k ≤ n) (hx : ∀ i, |x i| ≤ 1) :
    survival x k = avg (fun σ => |∑ i, sample x (Fin.castLEEmb h) σ i|) / k := by
  rw [survival_coin x h, prefix_survival x h hx]

/-- Exact tail sum for the stopped cost, with no charge after the nth read. -/
theorem expected_reads_eq :
    avg (fun σ : Equiv.Perm (Fin n) => ∫ u, reads (fun i => x (σ i)) u) =
      ∑ k ∈ range n, survival x k := by
  simp_rw [integral_reads]
  unfold avg survival
  rw [sum_comm, sum_div]
  rfl

theorem survival_sum_bound (hx : ∀ i, |x i| ≤ 1) {m : ℕ} (hm : m ≤ n) :
    ∑ j ∈ range m, survival x (j + 1) ≤ 2 * Real.sqrt m + m * |avg x| := by
  calc
    _ ≤ ∑ j ∈ range m,
        (2 * (Real.sqrt (↑(j + 1 : ℕ)) - Real.sqrt (j : ℝ)) + |avg x|) := by
      apply sum_le_sum
      intro j hj
      have h : j + 1 ≤ n := (Nat.succ_le_of_lt (mem_range.mp hj)).trans hm
      rw [survival_coin x h]
      exact (survival_bound x _ hx).trans (add_le_add (root_increment j) le_rfl)
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_range_sub (fun j => Real.sqrt (j : ℝ)),
        sum_const, card_range, nsmul_eq_mul, Nat.cast_zero, Real.sqrt_zero, sub_zero]

theorem expected_reads_sharp (hx : ∀ i, |x i| ≤ 1) :
    avg (fun σ : Equiv.Perm (Fin n) => ∫ u, reads (fun i => x (σ i)) u) ≤
      1 + 2 * Real.sqrt (↑(n - 1 : ℕ)) + ↑(n - 1 : ℕ) * |avg x| := by
  have he := sum_range_succ' (survival x) (n - 1)
  rw [Nat.sub_add_cancel (NeZero.pos n), survival_zero] at he
  rw [expected_reads_eq, he, add_comm _ (1 : ℝ), add_assoc]
  exact add_le_add le_rfl (survival_sum_bound x hx (Nat.sub_le _ _))

/-- Conditional on the entire array, before drawing the order or threshold. -/
theorem expected_reads (hx : ∀ i, |x i| ≤ 1) :
    avg (fun σ : Equiv.Perm (Fin n) => ∫ u, reads (fun i => x (σ i)) u) ≤
      1 + 2 * Real.sqrt n + |∑ i, x i| := by
  have hm : (↑(n - 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
  have ht : (n : ℝ) * |avg x| = |∑ i, x i| := by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [avg, Fintype.card_fin, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
      mul_div_cancel₀ _ hn]
  refine (expected_reads_sharp x hx).trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by norm_num)
  · exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans_eq ht

end Walk

section RandomArray
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} [NeZero n] (X : Ω → Fin n → ℝ)

/-- The array may have dependent coordinates. The order and threshold are
sampled conditionally uniformly after fixing it. -/
theorem integrable_reply (hm : ∀ i, Measurable fun ω => X ω i)
    (hb : ∀ᵐ ω ∂μ, ∀ i, |X ω i| ≤ 1) (i : Fin n) :
    Integrable (fun ω => X ω i) μ := by
  refine (integrable_const (1 : ℝ)).mono' (hm i).aestronglyMeasurable ?_
  filter_upwards [hb] with ω h
  exact (Real.norm_eq_abs _).trans_le (h i)

theorem integrable_abs_total (hm : ∀ i, Measurable fun ω => X ω i)
    (hb : ∀ᵐ ω ∂μ, ∀ i, |X ω i| ≤ 1) :
    Integrable (fun ω => |∑ i, X ω i|) μ :=
  (integrable_finset_sum univ (f := fun i ω => X ω i)
    (fun i _ => integrable_reply X hm hb i)).abs

theorem integrable_survival (hm : ∀ i, Measurable fun ω => X ω i)
    (hb : ∀ᵐ ω ∂μ, ∀ i, |X ω i| ≤ 1) {k : ℕ} (h : k ≤ n) :
    Integrable (fun ω => survival (X ω) k) μ := by
  by_cases hk : k = 0
  · simp_rw [hk, survival_zero]
    exact integrable_const _
  letI : NeZero k := ⟨hk⟩
  let e := Fin.castLEEmb h
  have hs (σ : Equiv.Perm (Fin n)) :
      Integrable (fun ω => |∑ i, sample (X ω) e σ i|) μ :=
    (integrable_finset_sum univ (f := fun i ω => sample (X ω) e σ i)
      (fun i _ => integrable_reply X hm hb (σ (e i)))).abs
  have ha : Integrable (fun ω => avg (fun σ => |∑ i, sample (X ω) e σ i|) / k) μ :=
    ((integrable_finset_sum univ (f := fun σ ω => |∑ i, sample (X ω) e σ i|)
      (fun σ _ => hs σ)).div_const _).div_const _
  apply ha.congr
  filter_upwards [hb] with ω hω
  exact (survival_formula (X ω) h hω).symm

/-- The per-label veto coin has mass m/n under any given reply-array law. -/
theorem random_coin (hm : ∀ i, Measurable fun ω => X ω i)
    (hb : ∀ᵐ ω ∂μ, ∀ i, |X ω i| ≤ 1) :
    Integrable (fun ω => survival (X ω) n) μ ∧
      (∫ ω, survival (X ω) n ∂μ) = (∫ ω, |∑ i, X ω i| ∂μ) / n := by
  refine ⟨integrable_survival X hm hb le_rfl, ?_⟩
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [hb] with ω hω
  rw [survival_coin (X ω) le_rfl]
  exact full_coin (X ω) hω

theorem integrable_reads (hm : ∀ i, Measurable fun ω => X ω i)
    (hb : ∀ᵐ ω ∂μ, ∀ i, |X ω i| ≤ 1) :
    Integrable (fun ω =>
      avg (fun σ : Equiv.Perm (Fin n) => ∫ u, reads (fun i => X ω (σ i)) u)) μ := by
  simp_rw [expected_reads_eq]
  exact integrable_finset_sum (range n) (f := fun k ω => survival (X ω) k)
    (fun _ hk => integrable_survival X hm hb (mem_range.mp hk).le)

/-- Expected replies used by one coin, including the failed read if it stops early. -/
theorem random_reads (hm : ∀ i, Measurable fun ω => X ω i)
    (hb : ∀ᵐ ω ∂μ, ∀ i, |X ω i| ≤ 1) :
    (∫ ω, avg (fun σ : Equiv.Perm (Fin n) => ∫ u, reads (fun i => X ω (σ i)) u) ∂μ) ≤
      1 + 2 * Real.sqrt n + (∫ ω, |∑ i, X ω i| ∂μ) := by
  have hc := integrable_const (μ := μ) (1 + 2 * Real.sqrt n)
  have ht := integrable_abs_total X hm hb
  calc
    _ ≤ ∫ ω, (1 + 2 * Real.sqrt n + |∑ i, X ω i|) ∂μ := by
      apply integral_mono_ae (integrable_reads X hm hb) (hc.add ht)
      filter_upwards [hb] with ω hω
      exact expected_reads (X ω) hω
    _ = _ := by
      rw [integral_add hc ht, integral_const, measure_univ]
      simp

end RandomArray

end RealFair
end

#print axioms RealFair.cycle_positive
#print axioms RealFair.cycle
#print axioms RealFair.cycle_all
#print axioms RealFair.cycle_coin
#print axioms RealFair.zero_total
#print axioms RealFair.clipping_counterexample
#print axioms RealFair.uniform_length
#print axioms RealFair.weighted_survival
#print axioms RealFair.prefix_survival
#print axioms RealFair.full_coin
#print axioms RealFair.sample_mean
#print axioms RealFair.sample_variance
#print axioms RealFair.survival_bound
#print axioms RealFair.survival_formula
#print axioms RealFair.reads_at_stop
#print axioms RealFair.expected_reads_eq
#print axioms RealFair.expected_reads_sharp
#print axioms RealFair.expected_reads
#print axioms RealFair.random_coin
#print axioms RealFair.random_reads
