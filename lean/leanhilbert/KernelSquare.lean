import CutKernel

/-!
A finite proof of the one-output cut bound. The minimum kernel counts the
common length of two intervals. Removing an endpoint of least height isolates
a square, even for signed weights and repeated heights.
-/

noncomputable section
open Finset
namespace Switch.Cut

variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]

/-- A common lower bound on the heights contributes a full square of the
total weight. Neither the weights nor the lower bound need be positive. -/
theorem min_kernel_lower {α : Type*} (s : Finset α) (w c : α → ℝ) (L : ℝ)
    (hc : ∀ i ∈ s, L ≤ c i) :
    L * (∑ i ∈ s, w i) ^ 2 ≤
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * min (c i) (c j) := by
  classical
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs]
    obtain ⟨k, hk, hmin⟩ := s.exists_min_image c hs
    have hrest := ih (s.erase k) (erase_ssubset hk) (c k)
      (fun i hi => hmin i (mem_of_mem_erase hi))
    refine le_trans (mul_le_mul_of_nonneg_right (hc k hk) (sq_nonneg _)) ?_
    have row : (∑ j ∈ s.erase k, w k * w j * min (c k) (c j)) =
        w k * (∑ j ∈ s.erase k, w j) * c k := by
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun j hj => by rw [min_eq_left (hmin j (mem_of_mem_erase hj))]
    have col : (∑ i ∈ s.erase k, w i * w k * min (c i) (c k)) =
        (∑ i ∈ s.erase k, w i) * w k * c k := by
      rw [sum_mul, sum_mul]
      exact sum_congr rfl fun i hi => by rw [min_eq_right (hmin i (mem_of_mem_erase hi))]
    simp_rw [← s.add_sum_erase _ hk]
    rw [min_self, sum_add_distrib, row, col]
    linarith only [hrest]

private def pairing (u x : I → ℝ) (v y : J → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * v j * min (x i) (y j)

private theorem pairing_lower (u x : I → ℝ) (v y : J → ℝ) (L : ℝ)
    (hx : ∀ i, L ≤ x i) (hy : ∀ j, L ≤ y j) :
    L * ((∑ i, u i) - ∑ j, v j) ^ 2 ≤
      pairing u x u x + pairing v y v y - 2 * pairing u x v y := by
  have h := min_kernel_lower univ (Sum.elim u (fun j => -v j)) (Sum.elim x y) L
    (fun i _ => by cases i with
      | inl i => exact hx i
      | inr j => exact hy j)
  have hs : pairing v y u x = pairing u x v y := by
    unfold pairing
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [mul_comm (v j), min_comm]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_add_distrib,
    mul_neg, neg_mul, neg_neg, sum_neg_distrib] at h
  unfold pairing at hs ⊢
  rw [hs, ← sub_eq_add_neg] at h
  linarith only [h]

/-- At zero weight the height is immaterial. Choosing the common floor
keeps the bound valid even when the envelope has mass off the support. -/
private def height (p : EndLaw I) (a L : ℝ) (i : I) : ℝ :=
  if a * p.A i = 0 then L else p.M i / (a * p.A i)

private theorem height_lower (p : EndLaw I) {a r : ℝ} (ha : 0 ≤ a) (har : a ≤ r)
    (i : I) : r⁻¹ ≤ height p a r⁻¹ i := by
  unfold height
  split
  · exact le_rfl
  next h =>
    have hp : 0 < a * p.A i := lt_of_le_of_ne (mul_nonneg ha (p.prob.nn i)) (Ne.symm h)
    apply (le_div_iff hp).2
    rw [← mul_assoc]
    exact le_trans (mul_le_of_le_one_left (p.prob.nn i)
      (inv_mul_le_one_of_le har (ha.trans har))) (p.dom i)

/-- The product of the two scaled masses cancels one denominator at a time.
This puts b on the left envelope and a on the right envelope. -/
private theorem pairing_overlap (p : EndLaw I) (q : EndLaw J) {a b : ℝ} (L : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairing (fun i => a * p.A i) (height p a L) (fun j => b * q.A j) (height q b L) =
      overlap p q a b := by
  simp only [pairing, overlap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hu := mul_nonneg ha (p.prob.nn i)
  have hv := mul_nonneg hb (q.prob.nn j)
  rw [show b * p.M i * q.A j = p.M i * (b * q.A j) by ring]
  unfold height
  by_cases h : a * p.A i = 0
  · simp only [h, zero_mul,
      min_eq_right (mul_nonneg ((p.prob.nn i).trans (p.dom i)) hv)]
  by_cases k : b * q.A j = 0
  · simp only [k, mul_zero, zero_mul,
      min_eq_left (mul_nonneg hu ((q.prob.nn j).trans (q.dom j)))]
  rw [if_neg h, if_neg k, mul_min_of_nonneg _ _ (mul_nonneg hu hv),
    mul_right_comm _ _ (p.M i / _), mul_div_cancel₀ _ h, mul_assoc, mul_div_cancel₀ _ k]

private theorem diagonal (p : EndLaw I) {a : ℝ} (ha : 0 ≤ a) :
    overlap p p a a = a * K p p := by
  simp only [K, overlap, mul_sum, one_mul, mul_min_of_nonneg _ _ ha, mul_assoc]

/-- One output of the middle device, before the factor 1/2 in the cut
energy. The left envelope receives b and its diagonal receives a. -/
theorem square (p : EndLaw I) (q : EndLaw J) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b)^2 / max a b ≤ a * K p p + b * K q q - 2 * overlap p q a b := by
  let L := (max a b)⁻¹
  have h := pairing_lower (fun i => a * p.A i) (height p a L)
    (fun j => b * q.A j) (height q b L) L
    (height_lower p ha (le_max_left a b)) (height_lower q hb (le_max_right a b))
  rw [← mul_sum, ← mul_sum, p.prob.total, q.prob.total, mul_one, mul_one,
    pairing_overlap p p L ha ha, pairing_overlap q q L hb hb, pairing_overlap p q L ha hb,
    diagonal p ha, diagonal q hb] at h
  rw [div_eq_mul_inv, mul_comm]
  exact h

/-- A zero multiplier isolates a single diagonal. -/
theorem inner_lower (p : EndLaw I) : 1 ≤ K p p := by
  have h := square p p (a := 1) (b := 0) zero_le_one le_rfl
  have hz : overlap p p 1 0 = 0 := by
    rw [← pairing_overlap p p 1 zero_le_one le_rfl]
    simp [pairing]
  simpa [hz, max_eq_left zero_le_one] using h

/-- The comparison of two laws at equal multipliers. -/
theorem inner_le (p : EndLaw I) (q : EndLaw J) : 2 * K p q ≤ K p p + K q q := by
  have h := square p q (a := 1) (b := 1) zero_le_one zero_le_one
  simpa [K, sub_nonneg] using h

/-- Exchanging the overlap multipliers while keeping the diagonal terms
fixed fails even for one symmetric flip next to the cut. -/
theorem swapped_fails :
    let e := flip (1/3) (by norm_num) (by norm_num)
    let q := step empty e
    let a := e.a true
    let b := e.b true
    a * K empty empty + b * K q q - 2 * overlap empty q b a < (a - b)^2 / max a b := by
  dsimp only
  calc
    _ = (4 : ℝ) / 27 := by
      norm_num [K, overlap, step, empty, flip, Repeat.bern, Fintype.sum_prod_type, Fintype.sum_bool]
    _ < 1 / 6 := by norm_num
    _ = _ := by norm_num [flip, Repeat.bern]

#print axioms min_kernel_lower
#print axioms square
#print axioms inner_lower
#print axioms inner_le
#print axioms swapped_fails

end Switch.Cut
