import Replacement

/-! The nearest report in the endpoint estimate (3).
Factor each row through its mixture mass before applying the two-tail
bound. This keeps the width variance and requires no positive row entries. -/

noncomputable section
open Finset
namespace Switch.Cut

variable {I O Z : Type} [Fintype I] [Fintype O] [Fintype Z]

/-- Reflection exchanges both the laws and the two coefficients. -/
theorem reflect_overlap (p : EndLaw I) (q : EndLaw O) (a b : ℝ) :
    overlap p q a b = overlap q p b a := by
  unfold overlap
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
    (min_comm _ _).trans (congrArg₂ min (by ring) (by ring))

/-- The left envelope is constant on the empty word. -/
theorem overlap_empty_of_le (q : EndLaw O) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    overlap empty q a b = b := by
  have h (j : O) : b * q.A j ≤ a * q.M j :=
    (mul_le_mul_of_nonneg_left (q.dom j) hb).trans
      (mul_le_mul_of_nonneg_right hba ((q.prob.nn j).trans (q.dom j)))
  simp only [overlap, empty, Fintype.sum_unique, mul_one, min_eq_left (h _),
    ← mul_sum, q.prob.total]

theorem neighbor_empty (q : EndLaw O) {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    overlap empty q (1+u) (1-u) ≤ 1-u :=
  (overlap_empty_of_le q (sub_nonneg.mpr hu1.le) (by linarith only [hu])).le

/-- Charge the new all-first term once, then compare the shorter laws
at the two coefficients scaled by the nearest report. -/
theorem overlap_step_le (p : EndLaw I) (q : EndLaw O) (e : Device Z)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    overlap (step p e) q a b ≤ b + ∑ z, overlap p q (a * e.a z) (b * e.b z) := by
  have mass : (∑ z, ∑ i, ∑ j, b * (p.A i * e.a z) * q.A j) = b := by
    simp only [← mul_sum, q.prob.total, mul_one, ← sum_mul, p.prob.total,
      one_mul, e.ha.total]
  conv_rhs =>
    lhs
    rw [← mass]
  unfold overlap
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun z _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [step]
  rw [mul_max_of_nonneg _ _ hb, max_mul_of_nonneg _ _ (q.prob.nn j),
    min_max_distrib_right, show b * (p.M i * e.b z) = b * e.b z * p.M i by ring,
    show a * (p.A i * e.a z) = a * e.a z * p.A i by ring]
  have hp := p.prob.nn i
  have hq := q.prob.nn j
  have hM := hp.trans (p.dom i)
  have hN := hq.trans (q.dom j)
  have h₁ := e.ha.nn z
  have h₂ := e.hb.nn z
  apply max_le
  · exact le_add_of_nonneg_left (by positivity)
  · exact (min_le_left _ _).trans
      (le_add_of_nonneg_right (le_min (by positivity) (by positivity)))

/-- Restore the sign of the width using the mass identity. At a common
zero the identity holds with either sign, without any cancellation. -/
private theorem signed_width_row (e : Device Z) (z : Z) :
    ∃ x : ℝ, |x| = width e z ∧ e.a z = mu e z * (1+x) ∧ e.b z = mu e z * (1-x) := by
  have hw := (width_bounds e z).1
  obtain ⟨x, hx, gap⟩ : ∃ x : ℝ, |x| = width e z ∧
      (e.a z + e.b z) * x = e.a z - e.b z := by
    rcases le_total (e.b z) (e.a z) with h | h
    · exact ⟨_, abs_of_nonneg hw,
        (Chord.mass_width e z).trans (abs_of_nonneg (sub_nonneg.mpr h))⟩
    · refine ⟨-width e z, by rw [abs_neg, abs_of_nonneg hw], ?_⟩
      rw [mul_neg, Chord.mass_width, abs_of_nonpos (sub_nonpos.mpr h), neg_neg]
  refine ⟨x, hx, ?_, ?_⟩ <;> unfold mu <;> linarith only [gap]

/-- Apply the two-tail inequality with factors (a μ, e.b, b, 1+x).
The two costs are a b μ and μ (1-x²). -/
private theorem scaled_row (p : EndLaw I) (q : EndLaw O) (hp : controlled p)
    (hq : controlled q) (e : Device Z) (z : Z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    overlap p q (a * e.a z) (b * e.b z) ≤ mu e z * (a*b + 1 - width e z ^ 2) := by
  obtain ⟨x, hx, h₁, h₂⟩ := signed_width_row e z
  have ht : 0 ≤ 1+x := by linarith only [neg_le_abs x, hx, (width_bounds e z).2]
  have h := overlap_scaled hp hq (mul_nonneg ha (mu_nn e z)) (e.hb.nn z) hb ht
  rw [mul_assoc a, ← h₁, mul_comm (e.b z) b] at h
  refine h.trans (le_of_eq ?_)
  rw [h₂, ← hx, sq_abs]
  ring

/-- A bound for arbitrary nonnegative coefficients. The correction on
the left is the mixture variance of the nearest report's width. -/
theorem overlap_step_variance (p : EndLaw I) (q : EndLaw O)
    (hp : controlled p) (hq : controlled q) (e : Device Z)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    overlap (step p e) q a b + (∑ z, mu e z * (width e z - variation e)^2) ≤
      b + a*b + (1 - (variation e)^2) := by
  have h : (∑ z, overlap p q (a * e.a z) (b * e.b z)) +
      (∑ z, mu e z * (width e z - variation e)^2) ≤
      ∑ z, (mu e z * (a*b + 1 + (variation e)^2) -
        (mu e z * width e z) * (2 * variation e)) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    refine (add_le_add (scaled_row p q hp hq e z ha hb) le_rfl).trans (le_of_eq ?_)
    ring
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, mu_total, one_mul, ← variation] at h
  linarith only [overlap_step_le p q e ha hb, h]

/-- Equation (3) for the orientation with coefficient 1-u on the left. -/
theorem neighbor (p : EndLaw I) (q : EndLaw O) (hp : controlled p) (hq : controlled q)
    (e : Device Z) {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    overlap (step p e) q (1+u) (1-u) ≤
      (1-u) + 2*(1-u^2) + max (u^2 - (variation e)^2) 0 := by
  have h := overlap_step_variance p q hp hq e
    (add_nonneg zero_le_one hu) (sub_nonneg.mpr hu1.le)
  have hv : 0 ≤ ∑ z, mu e z * (width e z - variation e)^2 :=
    sum_nonneg fun z _ => mul_nonneg (mu_nn e z) (sq_nonneg _)
  linarith only [h, hv, le_max_left (u^2 - (variation e)^2) 0]

/-! ### Why the positive part cannot simply be deleted -/

/-- With a deterministic second row, only the true branch carries
the old envelope. The false branch contributes its first-row mass. -/
private theorem one_sided_step (p : EndLaw I) (e : Device Bool) (he : e.b true = 1)
    {a b : ℝ} (hba : b ≤ a) :
    overlap (step p e) empty a b = overlap p empty (a * e.a true) b + b * e.a false := by
  have hz : e.b false = 0 := by
    have h := e.hb.total
    rw [Fintype.sum_bool, he] at h
    linarith only [h]
  have ht : e.a true ≤ 1 :=
    (single_le_sum (fun z _ => e.ha.nn z) (mem_univ true)).trans_eq e.ha.total
  have mass : (∑ i, b * (p.A i * e.a false)) = b * e.a false := by
    rw [← mul_sum, ← sum_mul, p.prob.total, one_mul]
  simp only [overlap, empty, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
    step, he, hz, mul_one, mul_zero]
  rw [← mass, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hf := mul_nonneg (p.prob.nn i) (e.ha.nn false)
  rw [max_eq_left ((mul_le_of_le_one_right (p.prob.nn i) ht).trans (p.dom i)),
    max_eq_right hf, min_eq_left (mul_le_mul_of_nonneg_right hba hf),
    show a * (p.A i * e.a true) = a * e.a true * p.A i by ring]

/-- Exact overlap on a repeated binary word while the coefficient ratio
allows every true branch to carry the previous envelope. -/
theorem one_sided_repeat (e : Device Bool) (he : e.b true = 1) (n : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ a * (e.a true)^n) :
    overlap (read nilLaw (List.replicate n (sensor e))).law empty a b =
      b + n * (b * e.a false) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, mul_one] at h
    simpa only [List.replicate_zero, read_nil, nilLaw, Nat.cast_zero, zero_mul, add_zero]
      using overlap_empty_of_le empty hb h
  | succ n ih =>
    have ht : e.a true ≤ 1 :=
      (single_le_sum (fun z _ => e.ha.nn z) (mem_univ true)).trans_eq e.ha.total
    have hba := h.trans (mul_le_of_le_one_right ha (pow_le_one _ (e.ha.nn true) ht))
    rw [List.replicate_succ', read_append, read_cons, read_nil]
    change overlap (step (read nilLaw (List.replicate n (sensor e))).law e) empty a b = _
    rw [one_sided_step _ e he hba, ih (mul_nonneg ha (e.ha.nn true))
      (by rwa [mul_assoc, ← pow_succ']), Nat.cast_succ]
    ring

/-- Eight actual reports of TV 1/2 violate the uncorrected bound on
an interval ending at 1, even with the other side empty. -/
theorem neighbor_correction_needed :
    ∃ e : Device Bool, variation e = 1/2 ∧
      let p := read nilLaw (List.replicate 7 (sensor e))
      controlled p.law ∧
      ∀ u : ℝ, 255/257 ≤ u → u < 1 →
        let g := overlap (step p.law e) empty (1+u) (1-u)
        g = 5*(1-u) ∧ (1-u) + 2*(1-u^2) < g := by
  let e : Device Bool :=
    ⟨Repeat.bern (1/2), Repeat.bern 1,
      ⟨by intro z; cases z <;> norm_num [Repeat.bern],
        by norm_num [Fintype.sum_bool, Repeat.bern]⟩,
      ⟨by intro z; cases z <;> norm_num [Repeat.bern],
        by norm_num [Fintype.sum_bool, Repeat.bern]⟩⟩
  refine ⟨e, ?_, controlled_read _ _ empty_controlled, ?_⟩
  · norm_num [variation_def, Repeat.tv, Fintype.sum_bool, e, Repeat.bern, max_def]
  intro u hu hu1
  have ha : e.a true = 1/2 := rfl
  have hf : e.a false = 1/2 := by norm_num [e, Repeat.bern]
  have h := one_sided_repeat e rfl (7+1) (a := 1+u) (b := 1-u)
    (by linarith) (sub_nonneg.mpr hu1.le) (by rw [ha]; norm_num; linarith)
  rw [List.replicate_succ', read_append, read_cons, read_nil, hf] at h
  constructor
  · refine h.trans ?_
    norm_num
    ring
  · refine lt_of_lt_of_eq ?_ h.symm
    norm_num
    linarith only [sq_pos_of_pos (sub_pos.mpr hu1)]

end Switch.Cut

#print axioms Switch.Cut.neighbor
#print axioms Switch.Cut.neighbor_empty
#print axioms Switch.Cut.reflect_overlap
#print axioms Switch.Cut.overlap_empty_of_le
#print axioms Switch.Cut.overlap_step_le
#print axioms Switch.Cut.overlap_step_variance
#print axioms Switch.Cut.one_sided_repeat
#print axioms Switch.Cut.neighbor_correction_needed
