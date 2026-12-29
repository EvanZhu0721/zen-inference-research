import LocalBounds
import Residual
import Pool
import EdgeVariance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Real.Sqrt

/-! Relate every two by two query problem to the cost on the full table.
The promise is applied to the sampler, before it chooses a strategy. -/

open Finset
namespace Matched.Promise

variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] [Nonempty Y]
variable {P : I → J → Y → ℝ} {t D : ℝ} {π R : Y → I → J → ℝ}

theorem Witness.bound (h : Witness π R t D) (hd : 0 ≤ D) :
    let k : ℝ := Fintype.card Y
    t ≤ (k + min (k/4) (Real.sqrt k)) * D := by
  intro k
  let μ := fun y => average (weights π y) (kernel R y)
  let e := fun y => max (μ y - D) 0
  let V := fun y => variation (weights π y) (kernel R y)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hv : 4 * (∑ y, e y ^ 2) ≤ D * (4 * D) := calc
    _ = ∑ y, 4 * (e y ^ 2) := mul_sum _ _ _
    _ ≤ ∑ y, D * V y := sum_le_sum fun y _ => (h.perColor y).variance hd
    _ ≤ D * (4 * D) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left h.variation_sum hd
  have hs : (∑ y, e y) ≤ Real.sqrt k * D := by
    have h2 : (∑ y, e y ^ 2) ≤ D^2 := by nlinarith only [hv]
    have ha : (∑ y, e y)^2 ≤ (Real.sqrt k * D)^2 := by
      rw [mul_pow, Real.sq_sqrt hk]
      exact (sq_sum_le_card_mul_sum_sq (s := univ) (f := e)).trans
        (mul_le_mul_of_nonneg_left h2 hk)
    nlinarith only [ha, mul_nonneg (Real.sqrt_nonneg k) hd]
  have ht : (∑ y, μ y) = t := h.average_sum
  have hq : t ≤ (k + k/4)*D := calc
    _ = ∑ y, μ y := ht.symm
    _ ≤ ∑ _y : Y, 5 * D / 4 := sum_le_sum fun y _ => (h.perColor y).quarter hd
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have hr : t ≤ (k + Real.sqrt k)*D := calc
    _ = ∑ y, μ y := ht.symm
    _ ≤ ∑ y, (D + e y) := by
      apply sum_le_sum
      intro y _
      have hle : μ y - D ≤ e y := le_max_left _ _
      linarith only [hle]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_mul]
      exact add_le_add_left hs _
  rcases le_total (k/4) (Real.sqrt k) with hmin|hmin
  · rw [min_eq_left hmin]
    exact hq
  · rw [min_eq_right hmin]
    exact hr

variable [Nonempty I] [Nonempty J]

/-- Different squares may use completely different policies. D = 0 is allowed. -/
theorem Local.full_price (h : Local P D) (hp : ∀ i j y, 0 ≤ P i j y)
    (hr : ∀ i j, ∑ y, P i j y = 1) (price : Price P t) :
    let k : ℝ := Fintype.card Y
    t ≤ (k + min (k/4) (Real.sqrt k)) * D := by
  let i := Classical.arbitrary I
  let j := Classical.arbitrary J
  have h4 : 0 ≤ 4*D := (sum_nonneg (fun _ _ => abs_nonneg _)).trans
    (h.l1 hp hr i i j j)
  obtain ⟨π,R,hw⟩ := witness_of_price hp hr price h (h.l1 hp hr)
    (h.corner hp hr) (h.mixed hp hr)
  exact hw.bound (by linarith only [h4])

end Matched.Promise
