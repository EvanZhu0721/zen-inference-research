import Accounting

/-! The cost of all changes cannot exceed the total variation of the path. -/

noncomputable section
open Finset
namespace Switch.Cut

variable {I Z : Type} [Fintype I] [Fintype Z]

theorem pos_var (e : Device Z) :
    (∑ z, max (e.a z - e.b z) 0) = variation e := by
  rw [tv_abs]
  have hs : ∑ z, (e.a z - e.b z) / 2 = 0 := by
    rw [← sum_div, sum_sub_distrib, e.ha.total, e.hb.total, sub_self, zero_div]
  refine Eq.trans ?_ (show (∑ z, |e.a z - e.b z| / 2) +
    (∑ z, (e.a z - e.b z) / 2) = _ by rw [hs, add_zero])
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rcases le_total 0 (e.a z - e.b z) with h|h
  · rw [max_eq_left h, abs_of_nonneg h]
    ring
  · rw [max_eq_right h, abs_of_nonpos h]
    ring

theorem increment (p : EndLaw I) (e : Device Z) :
    excess (step p e) ≤ excess p + variation e := by
  unfold excess
  rw [Fintype.sum_prod_type]
  have hs : ∑ i, ∑ z, (p.M i * e.b z + p.A i * max (e.a z - e.b z) 0) =
      (∑ i, p.M i) + variation e := by
    simp_rw [sum_add_distrib, ← mul_sum, e.hb.total, mul_one, pos_var]
    rw [← sum_mul, p.prob.total, one_mul]
  rw [show (∑ i, p.M i) - 1 + variation e = (∑ i, p.M i) + variation e - 1 by ring, ← hs]
  apply sub_le_sub_right
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro z _
  refine max_le (le_add_of_nonneg_right (mul_nonneg (p.prob.nn i) (le_max_right _ _))) ?_
  have ht := mul_le_mul_of_nonneg_right (p.dom i) (e.hb.nn z)
  have hv := mul_le_mul_of_nonneg_left (le_max_left (e.a z - e.b z) 0) (p.prob.nn i)
  change p.A i * e.a z ≤ _
  linarith only [ht,hv]

theorem read_ceiling (p : Record) (w : List Sensor) :
    excess (read p w).law ≤ excess p.law + tally tv w := by
  induction w generalizing p with
  | nil => simp
  | cons e t ih =>
    rw [read_cons, tally_cons, ← add_assoc]
    exact le_trans (ih (grow p e)) (add_le_add_right (increment p.law e.dev) _)

theorem ceiling (w : List Sensor) : J w ≤ tally tv w := by
  have he : excess nilLaw.law = 0 := by simp [nilLaw, excess, empty]
  simpa only [J, he, zero_add] using read_ceiling nilLaw w

theorem trivial_ends {w : List Sensor} {d : ℝ} (hd : d = 0 ∨ d = 1) (hm : Mean w d) :
    J w = w.length * C d ∧ D w d = 0 := by
  have hc : d = C d := by rcases hd with rfl|rfl <;> norm_num [C]
  have h0 : 0 ≤ d := by rcases hd with rfl|rfl <;> norm_num
  have hh := ceiling w
  rw [show tally tv w = _ from hm, hc] at hh
  constructor <;> linarith only [hh, lower h0 hm, D_nn w d]

end Switch.Cut
