import Accumulation

/-! Relate absolute and quadratic deviations from a common reference. -/

noncomputable section
open Finset
namespace Switch.Cut

def above {Z : Type} [Fintype Z] (e : Device Z) (d : ℝ) : ℝ :=
  ∑ z, mu e z * max (width e z - d) 0

theorem above_identity {Z : Type} [Fintype Z] (e : Device Z) (d : ℝ) :
    2 * above e d = deviation e d + (variation e - d) := by
  conv =>
    rhs
    arg 2
    arg 2
    rw [← one_mul d, ← mu_total e, sum_mul]
  unfold above variation deviation
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases le_total 0 (width e i - d) with h|h
  · rw [max_eq_left h, abs_of_nonneg h]
    ring
  · rw [max_eq_right h, abs_of_nonpos h]
    ring

theorem above_sum (w : List Sensor) (d : ℝ) :
    2 * tally (fun s => above s.dev d) w =
    A w d + (tally tv w - w.length * d) := by
  unfold A
  induction w with
  | nil => simp
  | cons s t ih =>
    rw [tally_cons, tally_cons, tally_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, mul_add, above_identity s.dev d, ih]
    unfold tv
    ring

private theorem combine {x y a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hx : x^2 ≤ a*b) (hy : y^2 ≤ c*e) :
    (x+y)^2 ≤ (a+c)*(b+e) := by
  have ht : (2*x*y)^2 ≤ (a*e+b*c)^2 := by
    nlinarith only [sq_nonneg (a*e-b*c),
      mul_le_mul hx hy (sq_nonneg y) (mul_nonneg ha hb)]
  have h : 2*x*y ≤ a*e+b*c := by
    by_contra! hh
    have hn := add_nonneg (mul_nonneg ha he) (mul_nonneg hb hc)
    nlinarith only [ht, mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg
      (lt_of_le_of_lt hn hh) hn)]
  linarith only [hx,hy,h]

theorem tv_nn (s : Sensor) : 0 ≤ tv s := by
  unfold tv variation
  exact sum_nonneg fun z _ => mul_nonneg (mu_nn _ _) (width_bounds _ z).1

theorem total_tv_nn (w : List Sensor) : 0 ≤ tally tv w := by
  induction w with
  | nil => simp
  | cons s _ ih =>
    rw [tally_cons]
    exact add_nonneg (tv_nn s) ih

theorem deviation_square (w : List Sensor) {d : ℝ} (hd : 0 ≤ d) :
    A w d ^ 2 ≤ (w.length + tally tv w) * (((1+d)^2/2) * D w d) := by
  induction w with
  | nil => simp [A,D]
  | cons s t ih =>
    have ht : 0 ≤ (1+d)^2/2 := by positivity
    have hh := deviation_cs s.dev hd
    rw [mul_assoc] at hh
    have h := combine (add_nonneg zero_le_one (tv_nn s))
      (mul_nonneg ht (defect_nn s.dev d))
      (add_nonneg (Nat.cast_nonneg t.length) (total_tv_nn t))
      (mul_nonneg ht (D_nn t d)) hh ih
    unfold D A at *
    rw [tally_cons, tally_cons, tally_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    convert h using 1
    ring

theorem deviation_mean {w : List Sensor} {d : ℝ} (hd : 0 ≤ d) (hm : Mean w d) :
    A w d ^ 2 ≤ (1+d)^3 / 2 * (w.length * D w d) := by
  have h := deviation_square w hd
  rw [show tally tv w = _ from hm] at h
  convert h using 1
  ring

end Switch.Cut
