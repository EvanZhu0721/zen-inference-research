import Replacement
import FlipCap

/-! Finite-word stability. The sign test permits a bound relative to the
actual finite flip word, including the endpoint correction. -/

noncomputable section
open Finset
namespace Switch.Cut

def modulus (d : ℝ) := Real.sqrt 2 * (1+d) / Real.sqrt (1-d)

theorem modulus_sq {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    modulus d ^ 2 = (2 / Real.sqrt (1-d^2))^2 * ((1+d)^3 / 2) := by
  have h₁ : 0 < 1-d := sub_pos.mpr hd1
  have h₂ : 0 < 1-d^2 := by nlinarith
  unfold modulus
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt h₁.le, div_pow, Real.sq_sqrt h₂.le]
  field_simp [h₁.ne', h₂.ne']
  ring

theorem comparison {w : List Sensor} {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hm : Mean w d) :
    |J w - (Repeat.fr d w.length - 1)| ≤
      modulus d * Real.sqrt (w.length * D w d) := by
  apply le_trans (global_compare hd hd1 hm (sqrt_cap hd hd1))
  have h : 0 ≤ modulus d := by unfold modulus; positivity
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) w.length) (D_nn w d)
  apply le_trans (le_abs_self _)
  rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_iff]
  refine ⟨mul_nonneg h (Real.sqrt_nonneg _),?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hn, modulus_sq hd hd1, mul_assoc]
  exact mul_le_mul_of_nonneg_left (deviation_mean hd.le hm) (sq_nonneg _)

theorem stability {w : List Sensor} {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (hm : Mean w d) :
    D w d ≤ J w - w.length * C d ∧
    J w - w.length * C d ≤
      (1-d)/(1+d) + modulus d * Real.sqrt (w.length * D w d) := by
  have h : Repeat.fr d w.length - 1 ≤ w.length * C d + (1-d)/(1+d) :=
    Repeat.flip_cap hd.le hd1.le w.length
  constructor
  · linarith only [lower hd.le hm]
  · linarith only [h, (abs_le.mp (comparison hd hd1 hm)).2]

theorem norm_stability {w : List Sensor} {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hm : Mean w d) (hp : 0 < w.length) :
    D w d / w.length ≤ J w / w.length - C d ∧
    J w / w.length - C d ≤
      ((1-d)/(1+d)) / w.length + modulus d * Real.sqrt (D w d / w.length) := by
  have hn : 0 < (w.length:ℝ) := by exact_mod_cast hp
  have hs : Real.sqrt (w.length * D w d) =
      (w.length:ℝ) * Real.sqrt (D w d / w.length) := by
    have hx : (w.length:ℝ) * D w d =
        (w.length:ℝ)^2 * (D w d / w.length) := by field_simp; ring
    rw [hx, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le]
  obtain ⟨lo,hi⟩ := stability hd hd1 hm
  rw [hs] at hi
  constructor
  · rw [le_sub_iff_add_le, le_div_iff hn, add_mul, div_mul_cancel₀ _ hn.ne']
    linarith only [lo]
  · rw [sub_le_iff_le_add, div_le_iff hn, add_mul, add_mul,
      div_mul_cancel₀ _ hn.ne']
    linarith only [hi]

end Switch.Cut
