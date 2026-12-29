import Grid

/-! On the five posterior levels, a noncentral symbol has no lower
deviation. The central symbol alone pays the diagonal correction. -/

noncomputable section
open Finset
namespace Switch.Cut

variable {I O Z : Type} [Fintype I] [Fintype O] [Fintype Z]

theorem grid_outer (e : Device Z) {d : ℝ} (h1 : d < 1) (he : OnGrid (base d) e)
    (z : Z) (hz : e.a z ≠ e.b z) : d ≤ width e z := by
  have ha := e.ha.nn z
  have hb := e.hb.nn z
  have hp : 0 < e.a z + e.b z := by rcases lt_or_gt_of_ne hz with hh|hh <;> linarith
  apply le_of_mul_le_mul_left _ hp
  rw [Chord.mass_width]
  have hv := sub_pos.mpr h1
  have hx := le_abs_self (e.a z - e.b z)
  have hy := neg_le_abs (e.a z - e.b z)
  rcases he z with h|h|h|h|h
  · rw [h, zero_add] at *
    rw [zero_sub, abs_neg, abs_of_nonneg hb]
    exact mul_le_of_le_one_right hb h1.le
  · rw [h, add_zero, sub_zero, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha h1.le
  · exact (hz h).elim
  · unfold base at h
    field_simp [hv.ne'] at h
    linarith only [hy,h]
  · unfold base at h
    field_simp [hv.ne'] at h
    linarith only [hx,h]

theorem grid_site (p : EndLaw I) (q : EndLaw O) (e : Device Z)
    {d : ℝ} (hd : 0 < d) (h1 : d < 1) (he : OnGrid (base d) e)
    (hplus : (1+d)*overlap p q (1+d) (1-d) - (1-d)*overlap p q (1-d) (1+d) ≤ 4*d*(1-d))
    (hminus : (1+d)*overlap p q (1-d) (1+d) - (1-d)*overlap p q (1+d) (1-d) ≤ 4*d*(1-d))
    (htie : d*(1-1/base d) ≤ overlap p q 1 1 -
      (overlap p q (1+d) (1-d) + overlap p q (1-d) (1+d))/2) :
    mid p q e - mid p q (flip d hd.le h1.le) ≤
      2 * above e d - (1-1/base d) * below e d := by
  have hvu : 1-d < 1+d := by linarith
  obtain ⟨c,k,hP,hN⟩ := Chord.line (overlap p q) (sub_pos.mpr h1) hvu
  rw [hP,hN] at hplus hminus htie
  have hc : c ≤ (1-d)*(2/2) := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hplus]
  have hk : k ≤ (1-d)*(2/2) := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hminus]
  have ht : d*(1-1/base d) ≤ overlap p q 1 1 - (c+k) := by linarith only [htie]
  rw [Chord.difference p q e hd.le h1.le hP hN]
  unfold above below
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro z _
  have hm : Chord.Mixing (overlap p q) := Chord.mixing_overlap p q
  by_cases hz : e.a z = e.b z
  · have hb := e.hb.nn z
    have hh : e.b z * overlap p q 1 1 ≤ 1 * overlap p q (e.b z) (e.b z) :=
      hm.scale_le hb zero_le_one (by simp) (by simp)
    have hw : width e z = 0 := by simp [width,hz]
    have hu : mu e z = e.b z := by unfold mu; rw [hz]; ring
    rw [hw,hu,hz,zero_sub,sub_zero,max_eq_right (neg_nonpos.mpr hd.le),
      max_eq_left hd.le]
    linarith only [hh, mul_le_mul_of_nonneg_left ht hb]
  · rw [max_eq_right (sub_nonpos.mpr (grid_outer e h1 he z hz)), mul_zero, mul_zero, sub_zero]
    exact (Chord.row (C := 2) hm e z hd h1 hP hN hc hk).2

end Switch.Cut
