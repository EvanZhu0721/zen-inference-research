import RayDefs
import PriceLift

/-!
# Physical bit and exact prior range for the hinge price

A positive product B*z lets a single pair of likelihoods and its reflection
detect both outside slopes. No gate law or finite table is involved.
-/

namespace Unread

/-- The weighted excess has weakly the sign of the weighted cap. -/
private theorem scaled_excess_nonneg {B z b : ℝ} (a : ℝ)
    (h : 0 ≤ B * z) (hb : 0 ≤ b) : 0 ≤ B * excess z a b := by
  have cap : 0 ≤ B * (z * b) := by
    rw [← mul_assoc]
    exact mul_nonneg h hb
  unfold excess
  rcases le_total 0 B with hB | hB
  · rw [mul_min_of_nonneg _ _ hB]
    exact le_min (mul_nonneg hB (le_max_right ..)) cap
  · exact cap.trans (mul_le_mul_of_nonpos_left (min_le_right ..) hB)

private theorem hinge_expand (d z A B : ℝ) (c m : V) :
    hinge d z A B c m = A * (c false + c true) * min (m false) (m true) +
      (max (c false - d * c true) 0 * (B * excess z (m false) (m true)) +
       max (c true - d * c false) 0 * (B * excess z (m true) (m false))) := by
  unfold hinge
  rw [mul_add B, mul_left_comm B, mul_left_comm B]

/-- With overlap coefficient one, the free-bit test is an equality. -/
theorem hinge_base {d z B : ℝ} (hz : 0 ≤ z) (hb : 0 ≤ B) :
    Certificate bitLaw (zeroK Unit) (hinge d z 1 B) 1 := by
  apply bit_certificate
  · intro m c hm hc
    rw [hinge_expand, one_mul]
    have h := mul_nonneg hb hz
    exact add_nonneg (mul_nonneg (add_nonneg (hc false) (hc true))
        (le_min (hm false) (hm true)))
      (add_nonneg
        (mul_nonneg (le_max_right ..) (scaled_excess_nonneg _ h (hm true)))
        (mul_nonneg (le_max_right ..) (scaled_excess_nonneg _ h (hm false))))
  · intro c _
    simp [hinge, excess, min_eq_left hz]

/-- At normalized outside weights the overlap terms cancel exactly. -/
private theorem hinge_test (d z A B p : ℝ) (m : V) :
    hinge d z A B (vec (1-p) p) m ≤ A * min (m false) (m true) ↔
      max (1-p - d*p) 0 * (B * excess z (m false) (m true)) +
      max (p - d*(1-p)) 0 * (B * excess z (m true) (m false)) ≤ 0 := by
  rw [hinge_expand]
  simp [vec]

/-- Both slopes vanish on the closed cone, including its boundary. -/
theorem hinge_visible {d z A B p : ℝ} (ha : 0 ≤ A) (hp : 0 ≤ p) (hu : p ≤ 1)
    (h0 : 1-p ≤ d*p) (h1 : p ≤ d*(1-p)) : Visible (hinge d z A B) A p := by
  refine ⟨ha, hp, hu, fun m _ => ?_⟩
  rw [hinge_test, max_eq_right (sub_nonpos.mpr h0), max_eq_right (sub_nonpos.mpr h1)]
  simp

/-- Test the two slopes separately at (1 + max z 0, 1) and its reflection.
The first weighted excess is B*z and the other is nonnegative. -/
theorem hinge_visible_slopes {d z A B p : ℝ} (hbz : 0 < B * z)
    (h : Visible (hinge d z A B) A p) : 1-p ≤ d*p ∧ p ≤ d*(1-p) := by
  let t := max z 0 + 1
  have ht : 0 ≤ t := add_nonneg (le_max_right ..) zero_le_one
  have main : B * excess z t 1 = B * z := by
    simp only [excess, t, add_sub_cancel_right, mul_one, max_eq_left (le_max_right z 0),
      min_eq_right (le_max_left z 0)]
  have other : 0 ≤ B * excess z 1 t := scaled_excess_nonneg _ hbz.le ht
  have test (m : V) (hm : NN m) := (hinge_test d z A B p m).mp (h.2.2.2 m hm)
  have left := test (vec t 1) (by intro j; cases j; exact ht; exact zero_le_one)
  have right := test (vec 1 t) (by intro j; cases j; exact zero_le_one; exact ht)
  simp only [vec, Bool.false_eq_true, ↓reduceIte, main] at left right
  have force {x y : ℝ} (hy : 0 ≤ y) (hs : max x 0 * (B*z) + y ≤ 0) : x ≤ 0 := by
    exact (le_max_left x 0).trans
      (nonpos_of_mul_nonpos_left ((le_add_of_nonneg_right hy).trans hs) hbz)
  rw [add_comm] at right
  exact ⟨sub_nonpos.mp (force (mul_nonneg (le_max_right ..) other) left),
    sub_nonpos.mp (force (mul_nonneg (le_max_right ..) other) right)⟩

/-- The usual positive-parameter converse. -/
theorem hinge_visible_necessary {d z A B p : ℝ} (hz : 0 < z) (hb : 0 < B)
    (h : Visible (hinge d z A B) A p) : 1-p ≤ d*p ∧ p ≤ d*(1-p) :=
  hinge_visible_slopes (mul_pos hb hz) h

/-- The prior interval is empty below d = 1. Adding the slope inequalities
proves d ≥ 1 before either division is used. -/
theorem hinge_visible_interval {d z A B p : ℝ} (hbz : 0 < B * z) :
    Visible (hinge d z A B) A p ↔
      0 ≤ A ∧ 1 ≤ d ∧ 1 / (d+1) ≤ p ∧ p ≤ d / (d+1) := by
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := hinge_visible_slopes hbz h
    have hd : 1 ≤ d := by linarith only [h0, h1]
    have hden : 0 < d+1 := by linarith only [hd]
    refine ⟨h.1, hd, (div_le_iff hden).mpr ?_, (le_div_iff hden).mpr ?_⟩
    · linarith only [h0]
    · linarith only [h1]
  · rintro ⟨ha, hd, hl, hr⟩
    have hden : 0 < d+1 := by linarith only [hd]
    have hp := (div_pos zero_lt_one hden).le.trans hl
    have hu : p ≤ 1 := by
      refine hr.trans ?_
      rw [div_le_iff hden, one_mul]
      exact le_add_of_nonneg_right zero_le_one
    exact hinge_visible ha hp hu (by linarith only [(div_le_iff hden).mp hl])
      (by linarith only [(le_div_iff hden).mp hr])

/-- With nonpositive weighted cap every prior passes the visibility test. -/
theorem hinge_visible_of_nonpos {d z A B p : ℝ} (hbz : B * z ≤ 0)
    (ha : 0 ≤ A) (hp : 0 ≤ p) (hu : p ≤ 1) : Visible (hinge d z A B) A p := by
  refine ⟨ha, hp, hu, fun m hm => ?_⟩
  rw [hinge_test]
  have neg : 0 ≤ -B * z := by rwa [neg_mul, neg_nonneg]
  have h (i j : Bool) : B * excess z (m i) (m j) ≤ 0 := by
    simpa only [neg_mul, neg_nonneg] using scaled_excess_nonneg (m i) neg (hm j)
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (le_max_right ..) (h false true))
    (mul_nonpos_of_nonneg_of_nonpos (le_max_right ..) (h true false))

end Unread

#print axioms Unread.hinge_base
#print axioms Unread.hinge_visible
#print axioms Unread.hinge_visible_slopes
#print axioms Unread.hinge_visible_necessary
#print axioms Unread.hinge_visible_interval
#print axioms Unread.hinge_visible_of_nonpos
