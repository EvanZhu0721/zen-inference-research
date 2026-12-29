import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice

/-!
# Retention charges at a fixed input and for one answer

The interface is a real triangular array of cumulative masses. This file verifies
the charge comparison in "A joint accounting" of `derivations/extensions.md`.
A sum over `i ∈ range j` charges origin size `s = i + 1`. Row zero is empty.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Extension.Charge

/-- Weights act on increments at sizes 1 through j, inclusive. -/
def weighted (w F : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, w (i + 1) * (F (i + 1) - F i)

/-- Discrete integration by parts, with both boundary terms explicit. -/
theorem parts (w F : ℕ → ℝ) (j : ℕ) :
    weighted w F j + ∑ i ∈ range j, (w (i + 1) - w i) * F i =
      w j * F j - w 0 * F 0 := by
  unfold weighted
  rw [← sum_add_distrib, ← sum_range_sub (fun i => w i * F i) j]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sub, sub_mul, sub_add_sub_cancel]

/-- Moving mass earlier loses exactly the excess prefixes times weight jumps. -/
theorem weighted_gap (w H h : ℕ → ℝ) (j : ℕ) (start : H 0 = h 0) (stop : H j = h j) :
    weighted w h j - weighted w H j =
      ∑ i ∈ range j, (w (i + 1) - w i) * (H i - h i) := by
  have e := parts w H j
  rw [start, stop] at e
  simp_rw [mul_sub (w _ - w _) (H _) (h _), sum_sub_distrib]
  rw [sub_eq_sub_iff_add_eq_add, parts, ← e, add_comm (weighted w H j)]

/-- Prefix dominance with matching endpoints reverses the weighted comparison.
No sign condition is needed on the individual masses in this lemma. -/
theorem weighted_le {w H h : ℕ → ℝ} {j : ℕ}
    (inc : ∀ i < j, w i ≤ w (i + 1))
    (start : H 0 = h 0) (stop : H j = h j) (dom : ∀ i < j, h i ≤ H i) :
    weighted w H j ≤ weighted w h j := by
  rw [← sub_nonneg, weighted_gap w H h j start stop]
  exact sum_nonneg fun i hi =>
    mul_nonneg (sub_nonneg.mpr (inc i (mem_range.mp hi))) (sub_nonneg.mpr (dom i (mem_range.mp hi)))

/-- For strictly increasing weights, equality requires every prefix to agree. -/
theorem weighted_eq_iff {w H h : ℕ → ℝ} {j : ℕ}
    (inc : ∀ i < j, w i < w (i + 1))
    (start : H 0 = h 0) (stop : H j = h j) (dom : ∀ i < j, h i ≤ H i) :
    weighted w H j = weighted w h j ↔ ∀ i < j, H i = h i := by
  rw [eq_comm, ← sub_eq_zero, weighted_gap w H h j start stop,
    sum_eq_zero_iff_of_nonneg (fun i hi =>
      mul_nonneg (sub_nonneg.mpr (inc i (mem_range.mp hi)).le)
        (sub_nonneg.mpr (dom i (mem_range.mp hi))))]
  simp only [mem_range, mul_eq_zero, sub_eq_zero]
  exact ⟨fun he i hi => (he i hi).resolve_left (inc i hi).ne',
    fun he i hi => Or.inr (he i hi)⟩

/-- Only used on the triangle s ≤ j ≤ r. -/
def ratio (r j s : ℕ) : ℝ :=
  (r.choose s : ℝ) / (j.choose s : ℝ)

private theorem choose_pos {n k : ℕ} (hk : k ≤ n) : 0 < (n.choose k : ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos hk)

theorem ratio_pos {r j s : ℕ} (hs : s ≤ j) (hj : j ≤ r) :
    0 < ratio r j s :=
  div_pos (choose_pos (hs.trans hj)) (choose_pos hs)

/-- Counting j-sets and dividing by the number reachable from one origin
gives the same coefficient. Both denominators are positive. -/
theorem ratio_eq_count {r j s : ℕ} (hs : s ≤ j) (hj : j ≤ r) :
    ratio r j s = (r.choose j : ℝ) / ((r - s).choose (j - s) : ℝ) := by
  unfold ratio
  rw [div_eq_div_iff (choose_pos hs).ne' (choose_pos (Nat.sub_le_sub_right hj s)).ne',
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul hj hs]

private theorem choose_step (n s : ℕ) :
    (n.choose s : ℝ) * ↑(n - s) = (n.choose (s + 1) : ℝ) * ↑(s + 1) := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_succ_right_eq]

/-- The successive multiplier from the text, only at a valid step. -/
theorem ratio_succ_div {r j s : ℕ} (hs : s < j) (hj : j ≤ r) :
    ratio r j (s + 1) / ratio r j s = (↑(r - s) : ℝ) / ↑(j - s) := by
  rw [div_eq_iff (ratio_pos hs.le hj).ne', mul_comm]
  unfold ratio
  rw [div_mul_div_comm, choose_step, choose_step,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s))]

theorem ratio_lt_succ {r j s : ℕ} (hs : s < j) (hj : j < r) :
    ratio r j s < ratio r j (s + 1) := by
  apply (one_lt_div (ratio_pos hs.le hj.le)).mp
  rw [ratio_succ_div hs hj.le, one_lt_div (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hs)), Nat.cast_lt]
  exact Nat.sub_lt_sub_right hs.le hj

/-- The charge before scaling, for extensions leaving level j. -/
def A (r : ℕ) (H : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  weighted (ratio r j) (H j) j

theorem A_le {r j : ℕ} {H : ℕ → ℕ → ℝ} {h : ℕ → ℝ}
    (hj : j < r) (start : H j 0 = h 0) (stop : H j j = h j)
    (dom : ∀ s < j, h s ≤ H j s) :
    A r H j ≤ weighted (ratio r j) h j :=
  weighted_le (fun _ hs => (ratio_lt_succ hs hj).le) start stop dom

theorem A_eq_iff {r j : ℕ} {H : ℕ → ℕ → ℝ} {h : ℕ → ℝ}
    (hj : j < r) (start : H j 0 = h 0) (stop : H j j = h j)
    (dom : ∀ s < j, h s ≤ H j s) :
    A r H j = weighted (ratio r j) h j ↔ ∀ s < j, H j s = h s :=
  weighted_eq_iff (fun _ hs => ratio_lt_succ hs hj) start stop dom

/-- Transpose the whole finite triangle. Column i corresponds to size i + 1. -/
theorem sum_triangle (r : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ range r, ∑ i ∈ range j, f j i) =
      ∑ i ∈ range (r - 1), ∑ j ∈ (range r).filter (fun j => i + 1 ≤ j), f j i := by
  simp_rw [sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have row : (range (r - 1)).filter (fun i => i + 1 ≤ j) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, row]

/-- K_{r,s} in the book. Only sizes 1 ≤ s < r enter the maximum. -/
def K (r s : ℕ) : ℝ :=
  (r.choose s : ℝ) * ∑ j ∈ (range r).filter (fun j => s ≤ j), 1 / (j.choose s : ℝ)

theorem K_eq_sum_ratio (r s : ℕ) :
    K r s = ∑ j ∈ (range r).filter (fun j => s ≤ j), ratio r j s := by
  unfold K ratio
  rw [mul_sum]
  simp_rw [← mul_div_assoc, mul_one]

/-- The reindexed diagonal comparison is an equality before maximization. -/
theorem sum_weighted (r : ℕ) (h : ℕ → ℝ) :
    (∑ j ∈ range r, weighted (ratio r j) h j) = weighted (K r) h (r - 1) := by
  unfold weighted
  rw [sum_triangle]
  simp_rw [K_eq_sum_ratio, sum_mul]

theorem K_pos {r s : ℕ} (hs : s < r) : 0 < K r s := by
  rw [K_eq_sum_ratio]
  refine sum_pos ?_ ⟨s, mem_filter.mpr ⟨mem_range.mpr hs, le_rfl⟩⟩
  intro j hj
  obtain ⟨hj', hsj⟩ := mem_filter.mp hj
  exact ratio_pos hsj (mem_range.mp hj').le

private theorem sizes_nonempty {r : ℕ} (hr : 2 ≤ r) : (range (r - 1)).Nonempty :=
  ⟨0, mem_range.mpr (by omega)⟩

/-- A genuine finite maximum. Index zero here selects K_{r,1}. -/
def maxK (r : ℕ) (hr : 2 ≤ r) : ℝ :=
  (range (r - 1)).sup' (sizes_nonempty hr) (fun i => K r (i + 1))

theorem K_le_maxK {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (hsr : s < r) :
    K r s ≤ maxK r hr := by
  have hmem : s - 1 ∈ range (r - 1) := mem_range.mpr (by omega)
  have h := le_sup' (fun i => K r (i + 1)) hmem
  rw [Nat.sub_add_cancel hs] at h
  exact h

theorem maxK_attained {r : ℕ} (hr : 2 ≤ r) :
    ∃ s, 1 ≤ s ∧ s < r ∧ K r s = maxK r hr := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' (sizes_nonempty hr) (fun i => K r (i + 1))
  have hi' := mem_range.mp hi
  exact ⟨i + 1, by omega, by omega, he.symm⟩

/-- Nonnegative increments allow a common upper bound on the weights. -/
theorem weighted_le_const {n : ℕ} {w h : ℕ → ℝ} {M : ℝ}
    (inc : ∀ i < n, h i ≤ h (i + 1)) (bound : ∀ i < n, w (i + 1) ≤ M) :
    weighted w h n ≤ M * (h n - h 0) := by
  rw [← sum_range_sub h n, mul_sum]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (bound i (mem_range.mp hi))
      (sub_nonneg.mpr (inc i (mem_range.mp hi)))

theorem weighted_eq_const_iff {n : ℕ} {w h : ℕ → ℝ} {M : ℝ}
    (inc : ∀ i < n, h i ≤ h (i + 1)) (bound : ∀ i < n, w (i + 1) ≤ M) :
    weighted w h n = M * (h n - h 0) ↔
      ∀ i < n, h i < h (i + 1) → w (i + 1) = M := by
  unfold weighted
  rw [← sum_range_sub h n, mul_sum, sum_eq_sum_iff_of_le (fun i hi =>
    mul_le_mul_of_nonneg_right (bound i (mem_range.mp hi))
      (sub_nonneg.mpr (inc i (mem_range.mp hi))))]
  simp only [mem_range]
  constructor
  · exact fun he i hi hpos => mul_right_cancel₀ (sub_pos.mpr hpos).ne' (he i hi)
  · intro he i hi
    rcases (inc i hi).eq_or_lt with heq | hlt
    · rw [heq, sub_self, mul_zero, mul_zero]
    · rw [he i hi hlt]

/-- Cumulative masses at the diagonal sizes, denoted by h in the book. -/
def diag (H : ℕ → ℕ → ℝ) (s : ℕ) : ℝ := H s s

/-- The only interface needed from the probabilistic construction.
All inequalities refer to the finite triangle, including the last row r. -/
structure PrefixData (r : ℕ) (H : ℕ → ℕ → ℝ) (E : ℝ) : Prop where
  zero : ∀ j ≤ r, H j 0 = 0
  step : ∀ j ≤ r, ∀ s < j, H j s ≤ H j (s + 1)
  dom : ∀ j ≤ r, ∀ s < j, H s s ≤ H j s
  full : H r r = E

variable {r : ℕ} {H : ℕ → ℕ → ℝ} {E : ℝ}

/-- The diagonal is increasing by comparison through the next row. -/
theorem PrefixData.diag_step (p : PrefixData r H E) (s : ℕ) (hs : s < r) :
    diag H s ≤ diag H (s + 1) :=
  (p.dom (s + 1) hs s (Nat.lt_succ_self s)).trans
    (p.step (s + 1) hs s (Nat.lt_succ_self s))

theorem PrefixData.increment_nonneg (p : PrefixData r H E) (s : ℕ) (hs : s < r) :
    0 ≤ diag H (s + 1) - diag H s :=
  sub_nonneg.mpr (p.diag_step s hs)

/-- The last diagonal increment is uncharged. -/
theorem PrefixData.cap (p : PrefixData r H E) (hr : 2 ≤ r) :
    diag H (r - 1) ≤ E := by
  have h := p.diag_step (r - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h
  exact h.trans_eq p.full

theorem PrefixData.start (p : PrefixData r H E) {j : ℕ} (hj : j ≤ r) :
    H j 0 = diag H 0 :=
  (p.zero j hj).trans (p.zero 0 (Nat.zero_le r)).symm

theorem A_nonneg (p : PrefixData r H E) {j : ℕ} (hj : j < r) :
    0 ≤ A r H j := by
  unfold A weighted
  refine sum_nonneg fun i hi => ?_
  have hs : i + 1 ≤ j := mem_range.mp hi
  exact mul_nonneg (ratio_pos hs hj.le).le (sub_nonneg.mpr (p.step j hj.le i hs))

private theorem row_bound (p : PrefixData r H E) (j : ℕ) (hj : j ∈ range r) :
    A r H j ≤ weighted (ratio r j) (diag H) j :=
  have h := mem_range.mp hj
  A_le h (p.start h.le) rfl (p.dom j h.le)

/-- Sum the row comparisons before taking a maximum over sizes. -/
theorem sum_A_le_weighted (p : PrefixData r H E) :
    (∑ j ∈ range r, A r H j) ≤ weighted (K r) (diag H) (r - 1) := by
  rw [← sum_weighted]
  exact sum_le_sum (row_bound p)

theorem sum_A_eq_weighted_iff (p : PrefixData r H E) :
    (∑ j ∈ range r, A r H j) = weighted (K r) (diag H) (r - 1) ↔
      ∀ j < r, ∀ s < j, H j s = diag H s := by
  rw [← sum_weighted, sum_eq_sum_iff_of_le (row_bound p)]
  simp only [mem_range]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  exact A_eq_iff hj (p.start hj.le) rfl (p.dom j hj.le)

theorem maxK_pos (hr : 2 ≤ r) : 0 < maxK r hr :=
  (K_pos (show 1 < r from hr)).trans_le (K_le_maxK hr le_rfl hr)

private theorem diag_inc (p : PrefixData r H E) (i : ℕ) (hi : i < r - 1) :
    diag H i ≤ diag H (i + 1) :=
  p.diag_step i (by omega)

private theorem K_bound (hr : 2 ≤ r) (i : ℕ) (hi : i < r - 1) :
    K r (i + 1) ≤ maxK r hr :=
  K_le_maxK hr (by omega) (by omega)

private theorem mass_le (hr : 2 ≤ r) (p : PrefixData r H E) :
    maxK r hr * (diag H (r - 1) - diag H 0) ≤ E * maxK r hr := by
  have hz : diag H 0 = 0 := p.zero 0 (Nat.zero_le r)
  rw [hz, sub_zero, mul_comm E]
  exact mul_le_mul_of_nonneg_left (p.cap hr) (maxK_pos hr).le

/-- At most E times the largest K, per input and answer, before rescaling. -/
theorem total_le (hr : 2 ≤ r) (p : PrefixData r H E) :
    (∑ j ∈ range r, A r H j) ≤ E * maxK r hr := by
  calc
    _ ≤ weighted (K r) (diag H) (r - 1) := sum_A_le_weighted p
    _ ≤ maxK r hr * (diag H (r - 1) - diag H 0) :=
      weighted_le_const (diag_inc p) (K_bound hr)
    _ ≤ E * maxK r hr := mass_le hr p

private theorem tight_iff {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c) :
    a = c ↔ a = b ∧ b = c := by
  constructor
  · intro ac
    exact ⟨ab.antisymm (bc.trans_eq ac.symm), bc.antisymm (ac.symm.trans_le ab)⟩
  · exact fun h => h.1.trans h.2

/-- No strict prefix excess, no increase away from maximizing sizes, and
no mass left for size r. This concerns only the supplied array. -/
theorem total_eq_iff (hr : 2 ≤ r) (p : PrefixData r H E) :
    (∑ j ∈ range r, A r H j) = E * maxK r hr ↔
      (∀ j < r, ∀ s < j, H j s = diag H s) ∧
      (∀ i < r - 1, diag H i < diag H (i + 1) → K r (i + 1) = maxK r hr) ∧
      diag H (r - 1) = E := by
  have mid := weighted_le_const (w := K r) (diag_inc p) (K_bound hr)
  rw [tight_iff (sum_A_le_weighted p) (mid.trans (mass_le hr p)),
    tight_iff mid (mass_le hr p), sum_A_eq_weighted_iff p,
    weighted_eq_const_iff (diag_inc p) (K_bound hr)]
  have hz : diag H 0 = 0 := p.zero 0 (Nat.zero_le r)
  rw [hz, sub_zero, mul_comm E]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨mul_left_cancel₀ (maxK_pos hr).ne', congrArg (maxK r hr * ·)⟩)

#print axioms weighted_gap
#print axioms ratio_eq_count
#print axioms ratio_lt_succ
#print axioms A_le
#print axioms sum_weighted
#print axioms maxK_attained
#print axioms PrefixData.increment_nonneg
#print axioms A_nonneg
#print axioms total_le
#print axioms total_eq_iff

end Extension.Charge
end
