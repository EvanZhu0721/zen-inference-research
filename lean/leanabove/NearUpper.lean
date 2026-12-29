import Replacement

/-! The upper error in replacing one device by a flip. An extra allowance
on the negative ray costs at most its size times the site's TV divided
by 1 + d. No normalization by the mass of a symbol is needed. -/

open Finset
namespace Switch.Cut

variable {I O Z : Type} [Fintype I] [Fintype O] [Fintype Z]

namespace Chord

private theorem reverse_gap_sum (e : Device Z) :
    ∑ z, max (e.b z - e.a z) 0 = variation e := by
  let rev : Device Z := ⟨e.b, e.a, e.hb, e.ha⟩
  change Repeat.tv rev.a rev.b = variation e
  rw [← variation_def]
  apply sum_congr rfl
  intro z _
  dsimp [mu, width, rev]
  rw [add_comm (e.b z), abs_sub_comm]

/-- The second coefficient has an extra allowance (1-d)T. Only symbols
with b > a can use it, and their excess is charged to the gap b - a. -/
private theorem asymmetric_row {G : ℝ → ℝ → ℝ} (h : Mixing G)
    (e : Device Z) (z : Z) {d c k L T : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hT : 0 ≤ T)
    (hP : G (1+d) (1-d) = (1+d)*c + (1-d)*k)
    (hN : G (1-d) (1+d) = (1-d)*c + (1+d)*k)
    (hc : c ≤ (1-d)*L) (hk : k ≤ (1-d)*(L+T)) :
    e.a z*c + e.b z*k - G (e.a z) (e.b z) ≤
      2*L*(mu e z * max (width e z - d) 0) + T*(1-d)*max (e.b z - e.a z) 0 := by
  have hv := sub_pos.mpr hd1
  have hvu : 1-d < 1+d := by linarith
  have ha := e.ha.nn z
  have hb := e.hb.nn z
  have mass : 2*L*(mu e z * max (width e z - d) 0) =
      L * max (|e.a z - e.b z| - (e.a z + e.b z)*d) 0 := by
    calc
      _ = L * ((e.a z + e.b z) * max (width e z - d) 0) := by unfold mu; ring
      _ = _ := by rw [mul_max_of_nonneg _ _ (add_nonneg ha hb), mul_zero, mul_sub, mass_width]
  rw [mass]
  rcases le_total (e.b z) (e.a z) with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), max_eq_right (sub_nonpos.mpr hba),
      mul_zero, add_zero, show e.a z - e.b z - (e.a z + e.b z)*d =
        (1-d)*e.a z - (1+d)*e.b z by ring]
    exact (oriented h hv hvu hb hba hP hN hc).2
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab), add_comm (e.a z*c),
      show e.b z - e.a z - (e.a z + e.b z)*d =
        (1-d)*e.b z - (1+d)*e.a z by ring]
    -- Before taking the positive part, the left side falls short by 2*d*a.
    have gap : max ((1-d)*e.b z - (1+d)*e.a z) 0 ≤ (1-d)*max (e.b z - e.a z) 0 := by
      rw [max_eq_left (sub_nonneg.mpr hab)]
      exact max_le (by linarith only [mul_nonneg hd.le ha]) (mul_nonneg hv.le (sub_nonneg.mpr hab))
    refine (oriented h.swap hv hvu ha hab (hN.trans (add_comm _ _))
      (hP.trans (add_comm _ _)) hk).2.trans ?_
    rw [add_mul, mul_assoc T]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left gap hT)

/-- An additive slack E at the negative ray contributes at most
E / (1+d) times the actual variation of the departing device. -/
theorem asymmetric_upper (p : EndLaw I) (q : EndLaw O) (e : Device Z) {d L E : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hE : 0 ≤ E)
    (hp : overlap p q (1+d) (1-d) ≤ (1+d)*(1-d)*L)
    (hn : overlap p q (1-d) (1+d) ≤ (1+d)*(1-d)*L + E) :
    mid p q e - mid p q (flip d hd.le hd1.le) ≤
      2*L*above e d + E/(1+d)*variation e := by
  have hv := sub_pos.mpr hd1
  have hvu : 1-d < 1+d := by linarith
  have hu := hv.trans hvu
  -- Scale E for coeff_le. The row bound restores a factor of 1-d.
  let T := E / (1+d) / (1-d)
  have hT : 0 ≤ T := div_nonneg (div_nonneg hE hu.le) hv.le
  have cancel : T*(1-d) = E/(1+d) := div_mul_cancel₀ _ hv.ne'
  have cap : overlap p q (1-d) (1+d) ≤ (1+d)*(1-d)*(L+T) := by
    rw [mul_add, mul_assoc (1+d) (1-d) T, mul_comm (1-d) T, cancel, mul_div_cancel₀ _ hu.ne']
    exact hn
  have hm : Mixing (overlap p q) := mixing_overlap p q
  obtain ⟨c, k, hP, hN⟩ := line (overlap p q) hv hvu
  have hc := coeff_le hm hv hvu hP hN hp
  have hk := coeff_le hm.swap hv hvu (hN.trans (add_comm _ _)) (hP.trans (add_comm _ _)) cap
  rw [difference p q e hd.le hd1.le hP hN, ← reverse_gap_sum, ← cancel]
  unfold above
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun z _ => asymmetric_row hm e z hd hd1 hT hP hN hc hk

end Chord

/-- One-site upper estimate under the two nearby-report overlap bounds.
The parameters d and r need not equal the TV of the departing device. -/
theorem near_upper (p : EndLaw I) (q : EndLaw O) (e : Device Z) {d r : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hr : 0 ≤ r)
    (hp : overlap p q (1+d) (1-d) ≤ (1-d)+2*(1-d^2))
    (hn : overlap p q (1-d) (1+d) ≤ (1-d)+2*(1-d^2)+max (d^2-r^2) 0) :
    mid p q e - mid p q (flip d hd.le hd1.le) ≤
      2*(1/(1+d)+2)*above e d + (2*d/(1+d))*max (d-r) 0 := by
  have hu := add_pos one_pos hd
  have base : (1+d)*(1-d)*(1/(1+d)+2) = (1-d)+2*(1-d^2) := by
    rw [mul_add, mul_comm (1+d) (1-d), mul_assoc, mul_div_cancel₀ _ hu.ne']
    ring
  rw [← base] at hp hn
  have hE := le_max_right (d^2-r^2) 0
  refine (Chord.asymmetric_upper p q e hd hd1 hE hp hn).trans (add_le_add le_rfl ?_)
  have tv_le : variation e ≤ 1 := by
    rw [variation_def]
    exact (sum_le_sum fun z _ => max_le (sub_le_self _ (e.hb.nn z)) (e.ha.nn z)).trans_eq e.ha.total
  refine (mul_le_of_le_one_right (div_nonneg hE hu.le) tv_le).trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hu.le
  -- The factor d+r is at most 2*d whenever the positive part is nonzero.
  have factor : max (d^2-r^2) 0 = (d+r)*max (d-r) 0 := by
    rw [mul_max_of_nonneg _ _ (add_nonneg hd.le hr), mul_zero, show d^2-r^2 = (d+r)*(d-r) by ring]
  rw [factor]
  rcases le_total r d with h | h
  · exact mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _)
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, mul_zero]

end Switch.Cut

#print axioms Switch.Cut.Chord.asymmetric_upper
#print axioms Switch.Cut.near_upper
