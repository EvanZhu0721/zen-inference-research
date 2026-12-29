import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite weighted envelopes and the strict private-cost bound.
All grids use left endpoints t i and right endpoints t (i+1).
A chain with n reports has n+1 candidate likelihoods, starting at 0.
-/

open Finset

namespace Zen.Gap

noncomputable section

section Envelope

def peak (L : ℕ → ℝ) : ℕ → ℝ
  | 0 => L 0
  | n+1 => max (peak L n) (L (n+1))

def rise (L : ℕ → ℝ) (j : ℕ) := peak L (j+1) - peak L j

theorem peak_spec (L : ℕ → ℝ) (n : ℕ) :
    (∀ i ≤ n, L i ≤ peak L n) ∧ ∃ i ≤ n, peak L n = L i := by
  induction n with
  | zero => simp [peak]
  | succ n ih =>
    rw [peak]
    constructor
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | h
      · exact le_max_right _ _
      · exact (ih.1 i (Nat.le_of_lt_succ h)).trans (le_max_left _ _)
    · rcases le_total (peak L n) (L (n+1)) with h | h
      · exact ⟨n+1, le_rfl, max_eq_right h⟩
      · obtain ⟨i, hi, e⟩ := ih.2
        exact ⟨i, Nat.le_succ_of_le hi, (max_eq_left h).trans e⟩

theorem rise_bounds (L : ℕ → ℝ) (j : ℕ) :
    0 ≤ rise L j ∧ rise L j ≤ max (L (j+1) - L j) 0 := by
  unfold rise
  rw [peak]
  refine ⟨sub_nonneg.mpr (le_max_left _ _), sub_le_iff_le_add.mpr (max_le ?_ ?_)⟩
  · exact le_add_of_nonneg_left (le_max_right _ _)
  · exact sub_le_iff_le_add.mp
      ((sub_le_sub_left ((peak_spec L j).1 j le_rfl) _).trans (le_max_left _ _))

/-- Exact summation by parts. The final gap and each intermediate gap have
separate coefficients. No sign conditions are required for the identity. -/
theorem abel (w L : ℕ → ℝ) (p : ℕ) :
    (∑ j ∈ range p, w j * rise L j) -
      (∑ j ∈ range p, w j * (L (j+1) - L j)) =
    w p * (peak L p - L p) +
      ∑ j ∈ range p, (w j - w (j+1)) * (peak L (j+1) - L (j+1)) := by
  induction p with
  | zero => simp [peak]
  | succ p ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    unfold rise at *
    linarith only [ih]

/-- Only weights actually read by the prefix need to decrease. -/
theorem weighted_envelope (w f L : ℕ → ℝ) {p n : ℕ} (hp : p ≤ n)
    (hw : ∀ j, j+1 < p → w (j+1) ≤ w j)
    (hb : ∀ j < p, 0 ≤ w j ∧ w j ≤ f j)
    (hf : ∀ j < n, 0 ≤ f j) :
    (∑ j ∈ range p, w j * (L (j+1) - L j)) ≤ (∑ j ∈ range p, w j * rise L j) ∧
    (∑ j ∈ range p, w j * rise L j) ≤ ∑ j ∈ range n, f j * rise L j := by
  constructor
  · cases p with
    | zero => simp
    | succ p =>
      have h := sum_nonneg (s := range p) (f := fun j =>
          (w j - w (j+1)) * (peak L (j+1) - L (j+1))) (fun j hj =>
        mul_nonneg (sub_nonneg.mpr (hw j (Nat.succ_lt_succ (mem_range.mp hj))))
          (sub_nonneg.mpr ((peak_spec L _).1 _ le_rfl)))
      have last := mul_nonneg (hb p (Nat.lt_succ_self p)).1
        (sub_nonneg.mpr ((peak_spec L (p+1)).1 _ le_rfl))
      rw [sum_range_succ, sum_range_succ]
      have eq := abel w L p
      unfold rise at *
      linarith only [h, last, eq]
  · refine (sum_le_sum (s := range p) (g := fun j => f j * rise L j) ?_).trans ?_
    · exact fun j hj => mul_le_mul_of_nonneg_right (hb j (mem_range.mp hj)).2 (rise_bounds L j).1
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hp)
        (fun j hj _ => mul_nonneg (hf j (mem_range.mp hj)) (rise_bounds L j).1)

variable {Z : Type*} [Fintype Z]

def variation (a b : Z → ℝ) := (∑ z, |a z - b z|) / 2

def charge (L : Z → ℕ → ℝ) (j : ℕ) := ∑ z, rise (L z) j

/-- Telescoping gives the chain price, including the empty chain. -/
theorem charge_sum (L : Z → ℕ → ℝ) (n : ℕ) (h : ∑ z, L z 0 = 1) :
    ∑ j ∈ range n, charge L j = (∑ z, peak (L z) n) - 1 := by
  unfold charge rise
  rw [sum_comm]
  simp only [sum_range_sub]
  simp only [sum_sub_distrib, peak, h]

theorem positive_part (a b : Z → ℝ) (h : ∑ z, a z = ∑ z, b z) :
    (∑ z, max (a z - b z) 0) = variation a b := by
  have hd : ∑ z, (a z - b z) = 0 := by rw [sum_sub_distrib, h, sub_self]
  have e : ∀ x : ℝ, max x 0 = (|x| + x) / 2 := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring
    · rw [max_eq_right hx, abs_of_nonpos hx]
      ring
  unfold variation
  simp only [e, ← sum_div, sum_add_distrib, hd, add_zero]

theorem charge_bounds (L : Z → ℕ → ℝ) (j : ℕ)
    (h : ∑ z, L z (j+1) = ∑ z, L z j) :
    0 ≤ charge L j ∧ charge L j ≤
      variation (fun z => L z (j+1)) (fun z => L z j) := by
  rw [← positive_part _ _ h]
  exact ⟨sum_nonneg (fun z _ => (rise_bounds (L z) j).1),
    sum_le_sum (fun z _ => (rise_bounds (L z) j).2)⟩

/-- Adjacent candidates have the same normalized likelihood on all other letters. -/
theorem product_variation {H : Type*} [Fintype H] (a b : Z → ℝ) (k : H → ℝ)
    (hk : ∀ h, 0 ≤ k h) (hs : ∑ h, k h = 1) :
    variation (fun p : Z × H => a p.1 * k p.2)
      (fun p : Z × H => b p.1 * k p.2) = variation a b := by
  unfold variation
  rw [Fintype.sum_prod_type]
  simp only [← sub_mul, abs_mul, abs_of_nonneg (hk _), ← mul_sum, hs, mul_one]

end Envelope


section Grid

/-- Exact response and its cell-average weight, also defined on zero-width cells. -/
def response (g c x : ℝ) := (x - c) / (1 + g*x)
def secant (g c x y : ℝ) := (1 + g*c) / ((1 + g*x) * (1 + g*y))

private theorem den {g x : ℝ} (hg : 0 ≤ g) (hx : 0 ≤ x) : 0 < 1 + g*x :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hg hx)

theorem response_step {g x y : ℝ} (c : ℝ) (hg : 0 ≤ g) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    response g c y - response g c x = (y - x) * secant g c x y := by
  have dx := (den hg hx).ne'
  have dy := (den hg hy).ne'
  unfold response secant
  field_simp
  ring

/-- Equation (14) on a common grid. Index k marks c and index l marks e.
Every included cell lies between these cuts on a sorted grid. The identity
itself only needs nonnegative knots, and handles k = l or repeated knots. -/
theorem threshold {g : ℝ} {t : ℕ → ℝ} {k l n : ℕ} (hg : 0 ≤ g)
    (ht : ∀ i, 0 ≤ t i) (hkl : k ≤ l) (hln : l ≤ n) :
    (∑ i ∈ range n, if k ≤ i ∧ i < l then
      (t (i+1) - t i) * secant g (t k) (t i) (t (i+1)) else 0) =
        (t l - t k) / (1 + g*t l) := by
  rw [← sum_filter]
  have he : (range n).filter (fun i => k ≤ i ∧ i < l) = Ico k l := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h.2 hln, h⟩⟩
  rw [he]
  calc
    _ = ∑ i ∈ Ico k l, (response g (t k) (t (i+1)) - response g (t k) (t i)) :=
      sum_congr rfl fun i _ => (response_step _ hg (ht i) (ht (i+1))).symm
    _ = _ := by
      rw [sum_Ico_eq_sub _ hkl, sum_range_sub (fun i => response g (t k) (t i)),
        sum_range_sub (fun i => response g (t k) (t i)), sub_sub_sub_cancel_right]
      simp [response]

/-- In (11), A is the product of preceding unread letter probabilities.
The next product is a*A. Division by zero is zero in the real field. -/
theorem ratio_update {a A b b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : b ≤ A) (hp : 0 ≤ b') (hs : b' ≤ a*b) :
    0 ≤ b'/(a*A) ∧ b' ≤ a*A ∧ 0 ≤ b/A ∧ b/A ≤ 1 ∧ b'/(a*A) ≤ b/A := by
  have hA := hb.trans hc
  have hx := div_nonneg hb hA
  refine ⟨div_nonneg hp (mul_nonneg ha hA), hs.trans (mul_le_mul_of_nonneg_left hc ha), hx, ?_, ?_⟩
  · rcases hA.eq_or_lt with h | h
    · simp [← h]
    exact (div_le_one h).mpr hc
  rcases (mul_nonneg ha hA).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact hx
  have hpos : 0 < A := lt_of_le_of_ne hA (fun hz => by rw [← hz, mul_zero] at h; exact h.false)
  apply (div_le_div_iff h hpos).mpr
  linarith only [mul_le_mul_of_nonneg_right hs hA]

/-- K is the trailing product of read letter probabilities. This signed
identity also holds if an earlier unread letter was impossible. -/
theorem likelihood_step {A b : ℝ} (hb : 0 ≤ b) (hc : b ≤ A) (a β K f : ℝ) :
    b * (a-β) * K * f = b/A * f * (A*a*K - A*β*K) := by
  rcases (hb.trans hc).eq_or_lt with h | h
  · have hz := le_antisymm (hc.trans_eq h.symm) hb
    simp [hz]
  field_simp
  ring

theorem secant_decreases {g c x y l r : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxl : x ≤ l) (hyr : y ≤ r) :
    secant g c l r ≤ secant g c x y :=
  div_le_div_of_nonneg_left (den hg hc).le (mul_pos (den hg hx) (den hg hy))
    (mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left hxl hg) _)
      (add_le_add_left (mul_le_mul_of_nonneg_left hyr hg) _)
      (den hg hy).le (den hg (hx.trans hxl)).le)

def mass (t h : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, (t (i+1) - t i) * h i

def value (g c : ℝ) (t h : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, (t (i+1) - t i) * h i * secant g c (t i) (t (i+1))

/-- The height constraint and support are imposed only on the cells in use. -/
def Profile (t h : ℕ → ℝ) (n : ℕ) (c d : ℝ) : Prop :=
  ∀ i < n, 0 ≤ h i ∧ h i ≤ d ∧ (h i = 0 ∨ c ≤ t i)

private theorem packed_step {g c d a m l r : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hd : 0 < d) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hl : c + a/d ≤ l) (hr : c + (a+m)/d ≤ r) :
    m * secant g c l r ≤
      (a+m) / (1 + g*(c + (a+m)/d)) - a / (1 + g*(c + a/d)) := by
  have hx := add_nonneg hc (div_nonneg ha hd.le)
  have hy := add_nonneg hc (div_nonneg (add_nonneg ha hm) hd.le)
  calc
    _ ≤ m * secant g c (c + a/d) (c + (a+m)/d) :=
      mul_le_mul_of_nonneg_left (secant_decreases hg hc hx hy hl hr) hm
    _ = d * (response g c (c + (a+m)/d) - response g c (c + a/d)) := by
      rw [response_step c hg hx hy, ← mul_assoc]
      congr 1
      field_simp
    _ = _ := by
      unfold response
      rw [add_sub_cancel_left, add_sub_cancel_left, mul_sub, ← mul_div_assoc,
        mul_div_cancel₀ _ hd.ne', ← mul_div_assoc, mul_div_cancel₀ _ hd.ne']

/-- Move each cell's mass to the next free segment at height d.
Both endpoints move left. The second invariant is the packed right endpoint.
No refinement, regular spacing, positive width or prescribed last point is needed. -/
theorem pack_left {g c d : ℝ} {t h : ℕ → ℝ} {n : ℕ}
    (hg : 0 ≤ g) (hc : 0 ≤ c) (ht : ∀ i < n, t i ≤ t (i+1))
    (hh : Profile t h n c d) :
    0 ≤ mass t h n ∧ c + mass t h n / d ≤ max c (t n) ∧
    value g c t h n ≤ mass t h n / (1 + g*(c + mass t h n / d)) := by
  induction n with
  | zero => simp [mass, value]
  | succ n ih =>
    obtain ⟨ha, hx, hv⟩ := ih (fun i hi => ht i (Nat.lt_succ_of_lt hi))
      (fun i hi => hh i (Nat.lt_succ_of_lt hi))
    have step := ht n (Nat.lt_succ_self n)
    obtain ⟨hn, hd, hs⟩ := hh n (Nat.lt_succ_self n)
    have hm := mul_nonneg (sub_nonneg.mpr step) hn
    have em : mass t h (n+1) = mass t h n + (t (n+1) - t n) * h n :=
      sum_range_succ _ _
    have ev : value g c t h (n+1) = value g c t h n +
        (t (n+1) - t n) * h n * secant g c (t n) (t (n+1)) := sum_range_succ _ _
    rw [em, ev]
    refine ⟨add_nonneg ha hm, ?_⟩
    by_cases hz : h n = 0
    · simp only [hz, mul_zero, zero_mul, add_zero]
      exact ⟨hx.trans (max_le_max le_rfl step), hv⟩
    have pos := lt_of_lt_of_le (lt_of_le_of_ne hn (Ne.symm hz)) hd
    rw [max_eq_right (hs.resolve_left hz)] at hx
    have length := (div_le_iff pos).mpr (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr step))
    have hy : c + (mass t h n + (t (n+1) - t n) * h n) / d ≤ t (n+1) := by
      rw [add_div]
      linarith only [hx, length]
    refine ⟨hy.trans (le_max_right _ _), ?_⟩
    exact (add_le_add hv (packed_step hg hc pos ha hm hx hy)).trans_eq (add_sub_cancel _ _)

end Grid


section Discount

/-- At s = a = 0 this is zero, agreeing with omission of the term. -/
def discount (q s a : ℝ) := a*s / (s + q*a)

theorem fork_bound {q R c d : ℝ} {t h : ℕ → ℝ} {n : ℕ}
    (hq : 0 ≤ q) (hR : 0 < R) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : ∀ i < n, t i ≤ t (i+1)) (hh : Profile t h n c d) :
    0 ≤ mass t h n ∧ value (q/R) c t h n ≤ discount q (R*d) (mass t h n) := by
  have hg := div_nonneg hq hR.le
  obtain ⟨ha, _, hv⟩ := pack_left hg hc ht hh
  refine ⟨ha, hv.trans ?_⟩
  rcases hd.eq_or_lt with rfl | pos
  · have hz : mass t h n = 0 := by
      apply sum_eq_zero
      intro i hi
      obtain ⟨hi0, hi1, _⟩ := hh i (mem_range.mp hi)
      rw [le_antisymm hi1 hi0, mul_zero]
    simp [hz, discount]
  calc
    _ ≤ mass t h n / (1 + q/R * (mass t h n / d)) :=
      div_le_div_of_nonneg_left ha (den hg (div_nonneg ha pos.le))
        (add_le_add_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hc) hg) _)
    _ = _ := by
      unfold discount
      have hp := den hg (div_nonneg ha pos.le)
      have hy := add_pos_of_pos_of_nonneg (mul_pos hR pos) (mul_nonneg hq ha)
      apply (div_eq_div_iff hp.ne' hy.ne').mpr
      field_simp
      ring

/-- Clearing the tangent inequality leaves exactly q times a square. -/
theorem tangent {q S A s a : ℝ} (hq : 0 ≤ q) (hS : 0 < S) (hA : 0 ≤ A)
    (hs : 0 ≤ s) (ha : 0 ≤ a) :
    discount q s a ≤ (S^2 * a + q * A^2 * s) / (S + q*A)^2 := by
  rcases hs.eq_or_lt with rfl | pos
  · simp only [discount, mul_zero, zero_div, add_zero]
    exact div_nonneg (mul_nonneg (sq_nonneg _) ha) (sq_nonneg _)
  apply (div_le_div_iff (add_pos_of_pos_of_nonneg pos (mul_nonneg hq ha))
    (pow_pos (add_pos_of_pos_of_nonneg hS (mul_nonneg hq hA)) 2)).mpr
  linarith only [mul_nonneg hq (sq_nonneg (S*a - A*s))]

variable {U : Type*} [Fintype U]

theorem pool {q : ℝ} (hq : 0 ≤ q) {s a : U → ℝ}
    (hs : ∀ u, 0 ≤ s u) (ha : ∀ u, 0 ≤ a u) :
    (∑ u, discount q (s u) (a u)) ≤ discount q (∑ u, s u) (∑ u, a u) := by
  classical
  have hs0 := sum_nonneg (s := univ) (fun u _ => hs u)
  have ha0 := sum_nonneg (s := univ) (fun u _ => ha u)
  rcases hs0.eq_or_lt with hz | pos
  · have he : ∀ u, s u = 0 := fun u => le_antisymm
      ((single_le_sum (f := s) (fun i _ => hs i) (mem_univ u)).trans_eq hz.symm) (hs u)
    simp [he, discount]
  refine (sum_le_sum (s := univ) (fun u _ => tangent hq pos ha0 (hs u) (ha u))).trans_eq ?_
  rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold discount
  have hd := (add_pos_of_pos_of_nonneg pos (mul_nonneg hq ha0)).ne'
  field_simp
  ring

theorem discount_amount {q S a M : ℝ} (hq : 0 ≤ q) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (hm : a ≤ M) : discount q S a ≤ discount q S M := by
  rcases hS.eq_or_lt with rfl | pos
  · simp [discount]
  apply (div_le_div_iff (add_pos_of_pos_of_nonneg pos (mul_nonneg hq ha))
    (add_pos_of_pos_of_nonneg pos (mul_nonneg hq (ha.trans hm)))).mpr
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg S)]

theorem discount_budget {q M s S : ℝ} (hq : 0 < q) (hm : 0 < M)
    (hs : 0 ≤ s) (hle : s ≤ S) : discount q s M ≤ discount q S M := by
  apply (div_le_div_iff (add_pos_of_nonneg_of_pos hs (mul_pos hq hm))
    (add_pos_of_nonneg_of_pos (hs.trans hle) (mul_pos hq hm))).mpr
  linarith only [mul_le_mul_of_nonneg_right hle (mul_nonneg hq.le (sq_nonneg M))]

theorem discount_strict {q S M : ℝ} (hq : 0 < q) (hS : 0 ≤ S) (hm : 0 < M) :
    1 + discount q S M < 1 + M := by
  apply add_lt_add_left
  apply (div_lt_iff (add_pos_of_nonneg_of_pos hS (mul_pos hq hm))).mpr
  rw [mul_add]
  exact lt_add_of_pos_right _ (mul_pos hm (mul_pos hq hm))

/-- The profile theorem exposes the intermediate budget a, before any rounding. -/
theorem profile_bound {q : ℝ} {R c d : U → ℝ} {n : ℕ} {t : ℕ → ℝ} {h : U → ℕ → ℝ}
    (hq : 0 ≤ q) (hR : ∀ u, 0 < R u) (hc : ∀ u, 0 ≤ c u) (hd : ∀ u, 0 ≤ d u)
    (ht : ∀ i < n, t i ≤ t (i+1)) (hh : ∀ u, Profile t (h u) n (c u) (d u)) :
    0 ≤ (∑ u, mass t (h u) n) ∧
    (∑ u, value (q / R u) (c u) t (h u) n) ≤
      discount q (∑ u, R u * d u) (∑ u, mass t (h u) n) := by
  have hb := fun u => fork_bound hq (hR u) (hc u) (hd u) ht (hh u)
  exact ⟨sum_nonneg (fun u _ => (hb u).1),
    (sum_le_sum (fun u _ => (hb u).2)).trans
      (pool hq (fun u => mul_nonneg (hR u).le (hd u)) (fun u => (hb u).1))⟩

end Discount


/-! A frame lists all the active suffixes for fixed preferences and one cell.
Inactive suffixes have length zero. The fork labels are injective on active slots. -/

structure Frame (U Y Z : Type*) [Fintype Z] where
  len : Y → ℕ
  fork : Y → ℕ → U
  L : Y → Z → ℕ → ℝ
  norm : ∀ y j, j ≤ len y → ∑ z, L y z j = 1
  unique : ∀ y j y' j', j < len y → j' < len y' →
    fork y j = fork y' j' → y = y' ∧ j = j'

variable {U Y Z : Type*} [Fintype U] [Fintype Y] [Fintype Z] [DecidableEq U]

namespace Frame

def price (b : Frame U Y Z) (y : Y) := (∑ z, peak (b.L y z) (b.len y)) - 1

def height (b : Frame U Y Z) (u : U) :=
  ∑ y, ∑ j ∈ range (b.len y), if b.fork y j = u then charge (b.L y) j else 0

/-- The adjacent-candidate variation is computed on entire records. -/
def HasTV (b : Frame U Y Z) (d : U → ℝ) : Prop :=
  ∀ y j, j < b.len y →
    variation (fun z => b.L y z (j+1)) (fun z => b.L y z j) = d (b.fork y j)

theorem price_eq (b : Frame U Y Z) (y : Y) :
    b.price y = ∑ j ∈ range (b.len y), charge (b.L y) j :=
  (charge_sum _ _ (b.norm y 0 (Nat.zero_le _))).symm

theorem height_at (b : Frame U Y Z) (y : Y) (j : ℕ) (hj : j < b.len y) :
    b.height (b.fork y j) = charge (b.L y) j := by
  classical
  unfold height
  rw [sum_eq_single_of_mem y (mem_univ y)]
  · rw [sum_eq_single_of_mem j (mem_range.mpr hj), if_pos rfl]
    intro k hk hne
    exact if_neg fun h => hne (b.unique _ _ _ _ (mem_range.mp hk) hj h).2
  intro x _ hne
  apply sum_eq_zero
  intro k hk
  exact if_neg fun h => hne (b.unique _ _ _ _ (mem_range.mp hk) hj h).1

theorem height_cases (b : Frame U Y Z) (u : U) :
    b.height u = 0 ∨ ∃ y j, j < b.len y ∧ b.fork y j = u := by
  by_cases e : ∃ y j, j < b.len y ∧ b.fork y j = u
  · exact Or.inr e
  left
  exact sum_eq_zero fun y _ => sum_eq_zero fun j hj =>
    if_neg fun h => e ⟨y, j, mem_range.mp hj, h⟩

theorem height_bounds {b : Frame U Y Z} {d : U → ℝ} (h : b.HasTV d)
    (hd : ∀ u, 0 ≤ d u) (u : U) : 0 ≤ b.height u ∧ b.height u ≤ d u := by
  rcases b.height_cases u with hz | ⟨y, j, hj, rfl⟩
  · rw [hz]
    exact ⟨le_rfl, hd u⟩
  rw [b.height_at y j hj, ← h y j hj]
  exact charge_bounds _ _ ((b.norm y (j+1) hj).trans
    (b.norm y j (Nat.le_of_lt hj)).symm)

theorem reindex (b : Frame U Y Z) (f : U → ℝ) :
    (∑ u, f u * b.height u) =
      ∑ y, ∑ j ∈ range (b.len y), f (b.fork y j) * charge (b.L y) j := by
  simp only [height, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [mul_ite]

theorem total (b : Frame U Y Z) : (∑ u, b.height u) = ∑ y, b.price y := by
  simpa only [one_mul, price_eq] using b.reindex (fun _ => 1)

/-- Every old candidate is present in the larger list at this suffix.
An index may be different for each old time. -/
def Includes (big small : Frame U Y Z) (y : Y) : Prop :=
  ∀ i ≤ small.len y, ∃ k ≤ big.len y, ∀ z, small.L y z i = big.L y z k

theorem price_mono {b a : Frame U Y Z} {y : Y} (h : b.Includes a y) :
    a.price y ≤ b.price y := by
  apply sub_le_sub_right
  apply sum_le_sum
  intro z _
  obtain ⟨i, hi, e⟩ := (peak_spec (a.L y z) (a.len y)).2
  obtain ⟨k, hk, ek⟩ := h i hi
  rw [e, ek]
  exact (peak_spec _ _).1 k hk

/-- Lengths and weights can be chosen separately on every record. In
particular, the prefix that wins on that record is allowed. -/
def score (b : Frame U Y Z) (p : Y → Z → ℕ) (w : Y → Z → ℕ → ℝ) :=
  ∑ y, ∑ z, ∑ j ∈ range (p y z), w y z j * (b.L y z (j+1) - b.L y z j)

structure Weights (b : Frame U Y Z) (p : Y → Z → ℕ)
    (w : Y → Z → ℕ → ℝ) (f : U → ℝ) : Prop where
  short : ∀ y z, p y z ≤ b.len y
  falls : ∀ y z j, j+1 < p y z → w y z (j+1) ≤ w y z j
  below : ∀ y z j, j < p y z → 0 ≤ w y z j ∧ w y z j ≤ f (b.fork y j)
  sign : ∀ y j, j < b.len y → 0 ≤ f (b.fork y j)

theorem weighted {b : Frame U Y Z} {p : Y → Z → ℕ} {w : Y → Z → ℕ → ℝ}
    {f : U → ℝ} (h : b.Weights p w f) :
    b.score p w ≤ ∑ u, f u * b.height u := by
  rw [b.reindex]
  apply sum_le_sum
  intro y _
  simp only [charge, mul_sum]
  rw [sum_comm (s := range (b.len y))]
  apply sum_le_sum
  intro z _
  have hh := weighted_envelope (w y z) (fun j => f (b.fork y j)) (b.L y z)
    (h.short y z) (h.falls y z) (h.below y z) (h.sign y)
  exact hh.1.trans hh.2

end Frame


/-- Cell weights decrease along an active suffix as well as along the grid.
Here g increases down the tree and the private minimum c decreases. -/
theorem secant_chain {g G c C l r : ℝ} (hg : 0 ≤ g) (hG : g ≤ G)
    (hC : 0 ≤ C) (hc : C ≤ c) (hl : c ≤ l) (hr : 0 ≤ r) :
    secant G C l r ≤ secant g c l r := by
  have hL := hC.trans (hc.trans hl)
  have hG0 := hg.trans hG
  have e : (1 + G*C) / (1 + G*l) ≤ (1 + g*c) / (1 + g*l) := by
    apply (div_le_div_iff (den hG0 hL) (den hg hL)).mpr
    have e₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc hG0) (den hg hL).le
    linarith only [e₁, mul_nonneg (sub_nonneg.mpr hG) (sub_nonneg.mpr hl)]
  unfold secant
  rw [← div_div, ← div_div]
  exact (div_le_div_of_nonneg_right e (den hG0 hr).le).trans
    (div_le_div_of_nonneg_left (div_nonneg (den hg (hC.trans hc)).le (den hg hL).le)
      (den hg hr) (add_le_add_left (mul_le_mul_of_nonneg_right hG hr) _))

def fees (q : ℝ) (R c : U → ℝ) (l r : ℝ) (u : U) := secant (q/R u) (c u) l r

theorem from_ratios {b : Frame U Y Z} {q l r : ℝ} {R c : U → ℝ}
    {p : Y → Z → ℕ} {v : Y → Z → ℕ → ℝ}
    (hq : 0 ≤ q) (hR : ∀ u, 0 < R u) (hc : ∀ u, 0 ≤ c u) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hs : ∀ y j, j < b.len y → c (b.fork y j) ≤ l)
    (hd : ∀ y j, j+1 < b.len y →
      R (b.fork y (j+1)) ≤ R (b.fork y j) ∧ c (b.fork y (j+1)) ≤ c (b.fork y j))
    (hp : ∀ y z, p y z ≤ b.len y)
    (hv : ∀ y z j, j < p y z → 0 ≤ v y z j ∧ v y z j ≤ 1)
    (hf : ∀ y z j, j+1 < p y z → v y z (j+1) ≤ v y z j) :
    b.Weights p (fun y z j => v y z j * fees q R c l r (b.fork y j)) (fees q R c l r) := by
  have nn (u : U) : 0 ≤ fees q R c l r u := by
    have hg := div_nonneg hq (hR u).le
    exact div_nonneg (den hg (hc u)).le (mul_pos (den hg hl) (den hg hr)).le
  refine ⟨hp, ?_, ?_, fun _ _ _ => nn _⟩
  · intro y z j hj
    obtain ⟨hr', hc'⟩ := hd y j (lt_of_lt_of_le hj (hp y z))
    have o := Nat.lt_of_succ_lt hj
    exact mul_le_mul (hf y z j hj)
      (secant_chain (div_nonneg hq (hR _).le) (div_le_div_of_nonneg_left hq (hR _) hr')
        (hc _) hc' (hs y j (lt_of_lt_of_le o (hp y z))) hr) (nn _) (hv y z j o).1
  · intro y z j hj
    exact ⟨mul_nonneg (hv y z j hj).1 (nn _), mul_le_of_le_one_left (nn _) (hv y z j hj).2⟩

variable {F Ω : Type*} [Fintype F] [Fintype Ω]

def mean (π : F → ℝ) (b : F → ℕ → Frame U Y Z) (u : U) (i : ℕ) :=
  ∑ f, π f * (b f i).height u

theorem mean_profile {π : F → ℝ} {b : F → ℕ → Frame U Y Z}
    {d c : U → ℝ} {t : ℕ → ℝ} {n : ℕ}
    (hπ : ∀ f, 0 ≤ π f) (h1 : ∑ f, π f = 1)
    (hd : ∀ u, 0 ≤ d u) (htv : ∀ f i, i < n → (b f i).HasTV d)
    (hs : ∀ f i, i < n → ∀ y j, j < (b f i).len y → c ((b f i).fork y j) ≤ t i)
    (u : U) : Profile t (mean π b u) n (c u) (d u) := by
  intro i hi
  have hb := fun f => Frame.height_bounds (htv f i hi) hd u
  unfold mean
  refine ⟨sum_nonneg (fun f _ => mul_nonneg (hπ f) (hb f).1), ?_, ?_⟩
  · refine (sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (hb f).2 (hπ f))).trans_eq ?_
    rw [← sum_mul, h1, one_mul]
  by_cases h : c u ≤ t i
  · exact Or.inr h
  left
  apply sum_eq_zero
  intro f _
  rcases (b f i).height_cases u with he | ⟨y, j, hj, rfl⟩
  · rw [he, mul_zero]
  exact (h (hs f i hi y j hj)).elim


def avg (π : F → ℝ) (t : ℕ → ℝ) (n : ℕ) (X : F → ℕ → ℝ) :=
  ∑ i ∈ range n, (t (i+1) - t i) * ∑ f, π f * X f i

theorem avg_sum (π : F → ℝ) (t : ℕ → ℝ) (n : ℕ) (X : U → F → ℕ → ℝ) :
    avg π t n (fun f i => ∑ u, X u f i) = ∑ u, avg π t n (X u) := by
  unfold avg
  rw [sum_comm (s := univ) (t := range n)]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  simp only [mul_sum]
  rw [sum_comm]

theorem score_bound {q : ℝ} {R c : U → ℝ} {t : ℕ → ℝ} {n : ℕ} {π : F → ℝ}
    {b : F → ℕ → Frame U Y Z} {p : F → ℕ → Y → Z → ℕ} {w : F → ℕ → Y → Z → ℕ → ℝ}
    (hπ : ∀ f, 0 ≤ π f) (ht : ∀ i < n, t i ≤ t (i+1))
    (hw : ∀ f i, i < n → (b f i).Weights (p f i) (w f i) (fees q R c (t i) (t (i+1)))) :
    avg π t n (fun f i => (b f i).score (p f i) (w f i)) ≤
      ∑ u, value (q / R u) (c u) t (mean π b u) n := by
  calc
    _ ≤ avg π t n (fun f i =>
        ∑ u, fees q R c (t i) (t (i+1)) u * (b f i).height u) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
          (Frame.weighted (hw f i (mem_range.mp hi))) (hπ f))
        (sub_nonneg.mpr (ht i (mem_range.mp hi)))
    _ = _ := by
      rw [avg_sum π t n (fun u f i => fees q R c (t i) (t (i+1)) u * (b f i).height u)]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro i _
      unfold mean fees
      rw [mul_assoc, sum_mul]
      congr 1
      apply sum_congr rfl
      intro f _
      ring

variable [DecidableEq F]

/-- The joint law can correlate suffixes arbitrarily. Only its one-suffix
marginals have to reproduce the preference and cell probabilities. -/
structure Coupling (π : F → ℝ) (t : ℕ → ℝ) (n : ℕ)
    (ρ : Ω → ℝ) (pref : Ω → F) (cell : Ω → Y → ℕ) : Prop where
  sign : ∀ o, 0 ≤ ρ o
  norm : ∑ o, ρ o = 1
  valid : ∀ o y, cell o y < n
  marginal : ∀ y f i, i < n →
    ∑ o, (if pref o = f ∧ cell o y = i then ρ o else 0) = (t (i+1) - t i) * π f

theorem marginal_avg {π : F → ℝ} {t : ℕ → ℝ} {n : ℕ} {ρ : Ω → ℝ}
    {pref : Ω → F} {cell : Ω → Y → ℕ} (h : Coupling π t n ρ pref cell)
    (y : Y) (X : F → ℕ → ℝ) :
    avg π t n X = ∑ o, ρ o * X (pref o) (cell o y) := by
  calc
    _ = ∑ i ∈ range n, ∑ f, ∑ o,
        (if pref o = f ∧ cell o y = i then ρ o else 0) * X f i := by
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro f _
      rw [← sum_mul, h.marginal y f i (mem_range.mp hi), mul_assoc]
    _ = ∑ i ∈ range n, ∑ o, (if cell o y = i then ρ o * X (pref o) i else 0) := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro o _
      by_cases hc : cell o y = i <;> simp [hc, ite_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro o _
      simp [mem_range.mpr (h.valid o y)]

/-- The discrete rounding step. M bounds whole placements, never a separate
maximum for each suffix. The expected unweighted mass bound is a conclusion. -/
theorem amount_bound {π : F → ℝ} {t : ℕ → ℝ} {n : ℕ} {ρ : Ω → ℝ} {M : ℝ}
    {pref : Ω → F} {cell : Ω → Y → ℕ} {b : F → ℕ → Frame U Y Z} {big : Ω → Frame U Y Z}
    (h : Coupling π t n ρ pref cell)
    (hi : ∀ o y, (big o).Includes (b (pref o) (cell o y)) y)
    (hm : ∀ o, (∑ y, (big o).price y) ≤ M) :
    (∑ u, mass t (mean π b u) n) ≤ M := by
  calc
    _ = avg π t n (fun f i => ∑ u, (b f i).height u) :=
      (avg_sum π t n (fun u f i => (b f i).height u)).symm
    _ = ∑ y, avg π t n (fun f i => (b f i).price y) := by
      simp only [Frame.total]
      exact avg_sum π t n (fun y f i => (b f i).price y)
    _ = ∑ o, ρ o * ∑ y, (b (pref o) (cell o y)).price y := by
      simp only [mul_sum]
      rw [sum_comm (s := (univ : Finset Ω))]
      exact sum_congr rfl (fun y _ => marginal_avg h y (fun f i => (b f i).price y))
    _ ≤ ∑ o, ρ o * M := sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
      ((sum_le_sum fun y _ => Frame.price_mono (hi o y)).trans (hm o)) (h.sign o)
    _ = M := by rw [← sum_mul, h.norm, one_mul]


/-- Main finite inequality. The left side is one plus the averaged signed
prefix score. Only the cell marginals and combinatorial inclusions are inputs
to the rounding step. Neither the weighted envelope nor a bound on a is assumed. -/
theorem finite_bound {π : F → ℝ} {t : ℕ → ℝ} {n : ℕ} {ρ : Ω → ℝ} {q M : ℝ}
    {pref : Ω → F} {cell : Ω → Y → ℕ} {b : F → ℕ → Frame U Y Z} {big : Ω → Frame U Y Z}
    {p : F → ℕ → Y → Z → ℕ} {w : F → ℕ → Y → Z → ℕ → ℝ} {R c d : U → ℝ}
    (hq : 0 ≤ q) (hR : ∀ u, 0 < R u) (hc : ∀ u, 0 ≤ c u) (hd : ∀ u, 0 ≤ d u)
    (hπ : ∀ f, 0 ≤ π f) (h1 : ∑ f, π f = 1) (ht : ∀ i < n, t i ≤ t (i+1))
    (htv : ∀ f i, i < n → (b f i).HasTV d)
    (hs : ∀ f i, i < n → ∀ y j, j < (b f i).len y → c ((b f i).fork y j) ≤ t i)
    (hw : ∀ f i, i < n → (b f i).Weights (p f i) (w f i) (fees q R c (t i) (t (i+1))))
    (h : Coupling π t n ρ pref cell)
    (hi : ∀ o y, (big o).Includes (b (pref o) (cell o y)) y)
    (hm : ∀ o, (∑ y, (big o).price y) ≤ M) :
    1 + avg π t n (fun f i => (b f i).score (p f i) (w f i)) ≤
      1 + discount q (∑ u, R u * d u) M := by
  have hprof := mean_profile hπ h1 hd htv hs
  obtain ⟨ha, hv⟩ := profile_bound hq hR hc hd ht hprof
  have hS := sum_nonneg (s := univ) (fun u _ => mul_nonneg (hR u).le (hd u))
  exact add_le_add_left (((score_bound hπ ht hw).trans hv).trans
    (discount_amount hq hS ha (amount_bound h hi hm))) _

/-- A positive price on any one frame witnesses positive variation budget. -/
theorem budget_pos {b : Frame U Y Z} {R d : U → ℝ}
    (hR : ∀ u, 0 < R u) (hd : ∀ u, 0 ≤ d u) (htv : b.HasTV d)
    (hm : 0 < ∑ y, b.price y) : 0 < ∑ u, R u * d u := by
  rw [← b.total] at hm
  by_contra h
  have hn := le_of_not_gt h
  apply (not_le.mpr hm)
  apply sum_nonpos
  intro u _
  have hu := (single_le_sum (f := fun v => R v * d v)
    (fun v _ => mul_nonneg (hR v).le (hd v)) (mem_univ u)).trans hn
  exact (Frame.height_bounds htv hd u).2.trans
    (le_of_not_gt fun hu' => hu.not_lt (mul_pos (hR u) hu'))

/-- Use the maximizing placement as b. The M = 0 branch is immediate
from the definition of discount without a division by S. -/
theorem strict_gap {b : Frame U Y Z} {R d : U → ℝ} {q M : ℝ}
    (hq : 0 < q) (hR : ∀ u, 0 < R u) (hd : ∀ u, 0 ≤ d u) (htv : b.HasTV d)
    (he : M = ∑ y, b.price y) (hm : 0 < M) :
    0 < (∑ u, R u * d u) ∧ 1 + discount q (∑ u, R u * d u) M < 1 + M := by
  have hp := budget_pos hR hd htv (he ▸ hm)
  exact ⟨hp, discount_strict hq hp.le hm⟩

/-- A fork is on the path to y precisely when y belongs to its descendant set. -/
def pathTV (below : U → Y → Prop) [∀ u y, Decidable (below u y)] (d : U → ℝ) (y : Y) :=
  ∑ u, if below u y then d u else 0

section Paths
variable (below : U → Y → Prop) [∀ u y, Decidable (below u y)]

theorem path_identity (r d : U → ℝ) (leaf : Y → ℝ)
    (hr : ∀ u, r u = ∑ y, if below u y then leaf y else 0) :
    (∑ u, r u * d u) = ∑ y, leaf y * pathTV below d y := by
  simp only [pathTV, hr, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro u _
  by_cases hy : below u y <;> simp [hy]

theorem path_bound [Nonempty Y] {R d : U → ℝ} {leaf : Y → ℝ} {q : ℝ}
    (hr : ∀ u, R u = ∑ y, if below u y then leaf y else 0)
    (hl : ∀ y, 0 ≤ leaf y) (h1 : ∑ y, leaf y = 1 - q) :
    (∑ u, R u * d u) ≤ (1-q) * univ.sup' univ_nonempty (pathTV below d) := by
  rw [path_identity below R d leaf hr, ← h1, sum_mul]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (le_sup' (pathTV below d) (mem_univ y)) (hl y)

theorem path_closure [Nonempty Y] {R d : U → ℝ} {leaf : Y → ℝ} {q M : ℝ}
    (hq : 0 < q) (hm : 0 < M) (hR : ∀ u, 0 < R u) (hd : ∀ u, 0 ≤ d u)
    (hr : ∀ u, R u = ∑ y, if below u y then leaf y else 0)
    (hl : ∀ y, 0 ≤ leaf y) (h1 : ∑ y, leaf y = 1 - q) :
    let D := univ.sup' univ_nonempty (pathTV below d)
    1 + discount q (∑ u, R u * d u) M ≤ 1 + discount q ((1-q)*D) M ∧
    1 + discount q ((1-q)*D) M < 1 + M := by
  have hS := sum_nonneg (s := univ) (fun u _ => mul_nonneg (hR u).le (hd u))
  have hle := path_bound below (d := d) hr hl h1
  exact ⟨add_le_add_left (discount_budget hq hm hS hle) _,
    discount_strict hq (hS.trans hle) hm⟩

end Paths
end
end Zen.Gap


#print axioms Zen.Gap.peak_spec
#print axioms Zen.Gap.rise_bounds
#print axioms Zen.Gap.abel
#print axioms Zen.Gap.weighted_envelope
#print axioms Zen.Gap.charge_sum
#print axioms Zen.Gap.positive_part
#print axioms Zen.Gap.charge_bounds
#print axioms Zen.Gap.product_variation
#print axioms Zen.Gap.response_step
#print axioms Zen.Gap.threshold
#print axioms Zen.Gap.ratio_update
#print axioms Zen.Gap.likelihood_step
#print axioms Zen.Gap.secant_decreases
#print axioms Zen.Gap.pack_left
#print axioms Zen.Gap.fork_bound
#print axioms Zen.Gap.tangent
#print axioms Zen.Gap.pool
#print axioms Zen.Gap.discount_amount
#print axioms Zen.Gap.discount_budget
#print axioms Zen.Gap.discount_strict
#print axioms Zen.Gap.profile_bound
#print axioms Zen.Gap.Frame.price_eq
#print axioms Zen.Gap.Frame.height_at
#print axioms Zen.Gap.Frame.height_cases
#print axioms Zen.Gap.Frame.height_bounds
#print axioms Zen.Gap.Frame.reindex
#print axioms Zen.Gap.Frame.total
#print axioms Zen.Gap.Frame.price_mono
#print axioms Zen.Gap.Frame.weighted
#print axioms Zen.Gap.secant_chain
#print axioms Zen.Gap.from_ratios
#print axioms Zen.Gap.mean_profile
#print axioms Zen.Gap.avg_sum
#print axioms Zen.Gap.score_bound
#print axioms Zen.Gap.marginal_avg
#print axioms Zen.Gap.amount_bound
#print axioms Zen.Gap.finite_bound
#print axioms Zen.Gap.budget_pos
#print axioms Zen.Gap.strict_gap
#print axioms Zen.Gap.path_identity
#print axioms Zen.Gap.path_bound
#print axioms Zen.Gap.path_closure
