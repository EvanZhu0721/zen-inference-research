import Frame

/-! Feasibility of the uniform immediate allocation for (5) of zero-read.md.
All masses are unconditional. The variable x bounds the probability of two reads.
-/

open Finset

namespace Matched
variable {Y : Type} [Fintype Y]
variable {v B : Option Y → Y → ℝ} {D : Option Y → Option Y → Y → ℝ} {a : Y}
variable {h t u b x : ℝ}

/-- The two-read budget max t (u - h + b) suffices at every immediate mass b.
Only three inequalities on the triple from (1) enter the construction. -/
theorem Frame.reserve_upper (hf : Frame v B D a)
    (htu : t ≤ u) (hu : u ≤ 1 - h) (hkt : u ≤ (Fintype.card Y + 1 : ℝ) * t)
    (hb : 0 ≤ b) (hbh : b ≤ h) (hx : max t (u - h + b) ≤ x) :
    Reserve (arranged v B D h t u) (fun _ => b / Fintype.card Y) x := by
  let k : ℝ := Fintype.card Y
  have hk : 0 < k := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
  let s := (u - t) / k
  let r := (h - b) / k
  let l := min s r
  have hst : s ≤ t := by
    change u ≤ (k + 1) * t at hkt
    exact (div_le_iff hk).mpr (by linarith only [hkt])
  have hl : 0 ≤ l := le_min (div_nonneg (sub_nonneg.mpr htu) hk.le)
    (div_nonneg (sub_nonneg.mpr hbh) hk.le)
  -- Split the additive mass between the two addresses, giving the row all of B.
  let R (y : Y) (j : Option Y) := l * (1 + v j y)
  let L (y : Y) (i : Option Y) := (r - l) + R y i + (1 - h - u) * B i y
  have hR (y : Y) (j : Option Y) : 0 ≤ R y j :=
    mul_nonneg hl (by linarith only [hf.debit j y])
  refine ⟨fun _ => div_nonneg hb hk.le, L, R, ?_, hR, ?_, ?_⟩
  · intro y i
    have hrl : 0 ≤ r - l := sub_nonneg.mpr (min_le_right _ _)
    exact add_nonneg (add_nonneg hrl (hR y i))
      (mul_nonneg (sub_nonneg.mpr hu) (hf.bpos i y))
  · intro y i j
    -- The signed term alone can be negative. Spend s - l of the D coefficient
    -- on the repaired array and leave the rest on D.
    have heq : arranged v B D h t u i j y - b / k - (L y i + R y j) =
        (s - l) * (1 + v i y + v j y + D i j y) + (t - (s - l)) * D i j y := by
      dsimp only [arranged, L, R, r, s, k]
      rw [sub_div h b]
      ring
    apply sub_nonneg.mp
    rw [heq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left s r)) (hf.repair i j y))
      (mul_nonneg (sub_nonneg.mpr ((sub_le_self s hl).trans hst)) (hf.dpos i j y))
  · intro i j
    have himm : (∑ _y : Y, b / k) = b := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ b hk.ne'
    have hcol (p : Option Y) : ∑ y, R y p = k * l := by
      dsimp only [R]
      rw [← mul_sum, sum_add_distrib, hf.vsum, add_zero, sum_const, card_univ,
        nsmul_eq_mul, mul_one, mul_comm]
    have hrow : ∑ y, L y i = (h - b) + (1 - h - u) := by
      dsimp only [L]
      rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
        hcol, ← mul_sum, hf.bsum, mul_one]
      change k * (r - l) + k * l + (1 - h - u) = _
      rw [mul_sub, sub_add_cancel, show k * r = h - b from mul_div_cancel₀ _ hk.ne']
    -- Every input pair leaves exactly this mass for the second read.
    have hprice : u - k * l = max t (u - h + b) := by
      calc
        u - k * l = u - min (u - t) (h - b) := by
          dsimp only [l, s, r]
          rw [mul_min_of_nonneg _ _ hk.le, mul_div_cancel₀ _ hk.ne', mul_div_cancel₀ _ hk.ne']
        _ = max (u - (u - t)) (u - (h - b)) := sub_inf _ _ _
        _ = _ := by congr 1 <;> ring
    rw [himm, sum_add_distrib, hrow, hcol]
    calc
      1 - x ≤ 1 - (u - k * l) := sub_le_sub_left (hprice.le.trans hx) 1
      _ = _ := by ring

#print axioms Frame.reserve_upper

end Matched
