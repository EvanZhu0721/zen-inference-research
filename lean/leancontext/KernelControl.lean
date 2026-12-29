import CutKernel
import Mathlib.Data.Real.Sqrt

/-!
# Length-independent bounds at a cut

We work with closed tail events in cross-multiplied form. Even when an
envelope is positive off the support of its probability law, those records
contribute zero to the tail. The overlap proof uses two finite sums.
-/

noncomputable section
open Finset
namespace Switch.Cut

variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]

theorem empty_controlled : controlled empty := by
  intro t _
  simp only [empty, Fintype.sum_unique, mul_one]
  split
  · rwa [mul_one]
  · rw [mul_zero]
    exact zero_le_one

private theorem tail_mass_le_one (p : EndLaw I) (t : ℝ) :
    (∑ i, if t * p.A i ≤ p.M i then p.A i else 0) ≤ 1 := by
  rw [← p.prob.total]
  refine sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  · exact p.prob.nn i

/-- The strict tail in the text, with ratios restricted to positive mass. -/
theorem strict_tail_upper {p : EndLaw I} (hp : controlled p) {t : ℝ} (ht : 0 < t) :
    (∑ i, if 0 < p.A i ∧ t < p.M i / p.A i then p.A i else 0) ≤ min 1 (1 / t) := by
  refine le_trans ?_ (le_min (tail_mass_le_one p t) ?_)
  · refine sum_le_sum fun i _ => ?_
    split
    next h => rw [if_pos ((lt_div_iff h.1).mp h.2).le]
    next =>
      split
      · exact p.prob.nn i
      · exact le_rfl
  · rw [le_div_iff ht, mul_comm]
    exact hp t ht.le

/-- A scaled closed tail. The right scale can vanish. -/
theorem controlled_scaled {p : EndLaw I} (hp : controlled p)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∑ i, if u * p.A i ≤ v * p.M i then u * p.A i else 0) ≤ v := by
  rcases hv.eq_or_lt with h | h
  · subst v
    refine sum_nonpos fun i _ => ?_
    rw [zero_mul]
    split
    · assumption
    · exact le_rfl
  calc
    _ = u * ∑ i, if u / v * p.A i ≤ p.M i then p.A i else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [div_mul_eq_mul_div, div_le_iff h, mul_comm (p.M i), mul_ite, mul_zero]
    _ = v * (u / v * ∑ i, if u / v * p.A i ≤ p.M i then p.A i else 0) := by
      rw [← mul_assoc, mul_div_cancel₀ _ h.ne']
    _ ≤ v := mul_le_of_le_one_right hv (hp _ (div_nonneg hu hv))

/-- Above level one the new all-first endpoint cannot create a crossing. -/
private theorem drop_endpoint {t x y : ℝ} (ht : 1 < t) (hy : 0 ≤ y) :
    t * x ≤ max y x ↔ t * x ≤ y := by
  refine ⟨fun h => ?_, le_max_of_le_left⟩
  rcases le_max_iff.mp h with h | h
  · exact h
  · have hx : x ≤ 0 := le_of_not_gt fun hx => (lt_mul_of_one_lt_left hx ht).not_le h
    exact h.trans (hx.trans hy)

theorem step_controlled {p : EndLaw I} (hp : controlled p) (e : Device Z) :
    controlled (step p e) := by
  intro t ht
  rcases le_or_gt t 1 with ht₁ | ht₁
  · exact (mul_le_of_le_one_right ht (tail_mass_le_one (step p e) t)).trans ht₁
  -- For fixed z the old tail has scales t * a z and b z.
  rw [Fintype.sum_prod_type, sum_comm, mul_sum, ← e.hb.total]
  refine sum_le_sum fun z _ => ?_
  rw [mul_sum]
  refine le_trans (sum_le_sum fun i _ => ?_)
    (controlled_scaled hp (mul_nonneg ht (e.ha.nn z)) (e.hb.nn z))
  have hm := (p.prob.nn i).trans (p.dom i)
  simp only [step, drop_endpoint ht₁ (mul_nonneg hm (e.hb.nn z))]
  rw [mul_ite, mul_zero, mul_comm (p.A i) (e.a z), mul_comm (p.M i) (e.b z), ← mul_assoc]

/-- The product-law expectation in the text. A record outside either
support contributes zero even if its own envelope is positive there. -/
theorem overlap_eq_supported_ratios (p : EndLaw I) (q : EndLaw J)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    overlap p q a b = ∑ i, ∑ j, if 0 < p.A i ∧ 0 < q.A j then
      p.A i * q.A j * min (b * (p.M i / p.A i)) (a * (q.M j / q.A j)) else 0 := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases (p.prob.nn i).eq_or_lt with hi | hi
  · have hx := mul_nonneg (mul_nonneg hb ((p.prob.nn i).trans (p.dom i))) (q.prob.nn j)
    simp [← hi, min_eq_right hx]
  rcases (q.prob.nn j).eq_or_lt with hj | hj
  · have hy := mul_nonneg (mul_nonneg ha hi.le) ((q.prob.nn j).trans (q.dom j))
    simp [← hj, min_eq_left hy]
  rw [if_pos ⟨hi, hj⟩, mul_min_of_nonneg _ _ (mul_nonneg hi.le hj.le)]
  congr 1
  · calc
      _ = b * (p.M i / p.A i * p.A i) * q.A j := by rw [div_mul_cancel₀ _ hi.ne']
      _ = _ := by ring
  · calc
      _ = a * p.A i * (q.M j / q.A j * q.A j) := by rw [div_mul_cancel₀ _ hj.ne']
      _ = _ := by ring

-- For a fixed left record the sum on the right is a single scaled tail.
private theorem half_bound (p : EndLaw I) {q : EndLaw J} (hq : controlled q)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∑ i, ∑ j, if s * p.M i * q.A j ≤ t * q.M j * p.A i
      then s * p.M i * q.A j else 0) ≤ t := by
  calc
    _ ≤ ∑ i, t * p.A i := by
      refine sum_le_sum fun i _ => ?_
      simp_rw [mul_right_comm t _ (p.A i)]
      exact controlled_scaled hq (mul_nonneg hs ((p.prob.nn i).trans (p.dom i)))
        (mul_nonneg ht (p.prob.nn i))
    _ = t := by rw [← mul_sum, p.prob.total, mul_one]

/-- Both halves include ties. Counting a tie twice only enlarges the bound. -/
private theorem split_min {a b x y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    min (b * x) (a * y) ≤
      b * (if x ≤ y then x else 0) + a * (if y ≤ x then y else 0) := by
  rcases le_or_gt x y with h | h
  · rw [if_pos h]
    refine (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg ha ?_))
    split
    · exact hy
    · exact le_rfl
  · rw [if_neg h.not_le, if_pos h.le, mul_zero, zero_add]
    exact min_le_right _ _

/-- A division-free comparison with two independent scales. -/
theorem overlap_scaled {p : EndLaw I} {q : EndLaw J}
    (hp : controlled p) (hq : controlled q) {a b s t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    overlap p q (a * t) (b * s) ≤ a * s + b * t := by
  have h₁ := mul_le_mul_of_nonneg_left (half_bound p hq hs ht) hb
  have h₂ := mul_le_mul_of_nonneg_left (half_bound q hp ht hs) ha
  rw [sum_comm] at h₂
  rw [add_comm]
  refine le_trans ?_ (add_le_add h₁ h₂)
  simp only [overlap, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_right_comm (a * t) (p.A i) (q.M j)]
  simp only [mul_assoc]
  exact split_min ha (mul_nonneg ht (mul_nonneg ((q.prob.nn j).trans (q.dom j)) (p.prob.nn i)))

/-- Any positive threshold gives an upper bound without square roots. -/
theorem overlap_upper_param {p : EndLaw I} {q : EndLaw J}
    (hp : controlled p) (hq : controlled q) {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    overlap p q a b ≤ a / t + b * t := by
  simpa only [div_mul_cancel₀ _ ht.ne', mul_one] using
    overlap_scaled hp hq (div_nonneg ha ht.le) hb zero_le_one ht.le

theorem overlap_upper {p : EndLaw I} {q : EndLaw J}
    (hp : controlled p) (hq : controlled q) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    overlap p q a b ≤ 2 * Real.sqrt (a * b) := by
  have h := overlap_scaled hp hq (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
    (Real.sqrt_nonneg b) (Real.sqrt_nonneg a)
  rwa [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, mul_comm (Real.sqrt b),
    ← two_mul, ← Real.sqrt_mul ha] at h

/-- Domination alone permits arbitrarily large overlap on a singleton. -/
theorem uncontrolled_overlap_unbounded (c : ℝ) :
    ∃ p : EndLaw Unit, ¬ controlled p ∧ c < overlap p p 1 1 := by
  let m := max c 1 + 1
  have h₁ : 1 < m := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have hc : c < m := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  let p : EndLaw Unit := { empty with M := fun _ => m, dom := fun _ => h₁.le }
  refine ⟨p, fun h => ?_, ?_⟩
  · have h' := h m (zero_le_one.trans h₁.le)
    simp only [p, empty, Fintype.sum_unique, mul_one, le_refl, ↓reduceIte] at h'
    exact h₁.not_le h'
  · simpa only [overlap, p, empty, Fintype.sum_unique, one_mul, mul_one, min_self] using hc

#print axioms empty_controlled
#print axioms strict_tail_upper
#print axioms controlled_scaled
#print axioms step_controlled
#print axioms overlap_eq_supported_ratios
#print axioms overlap_scaled
#print axioms overlap_upper_param
#print axioms overlap_upper
#print axioms uncontrolled_overlap_unbounded

end Switch.Cut
