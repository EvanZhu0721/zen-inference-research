import Price
import WalkList
import WalkSwitch
import WalkPath
import WalkPair
import WalkLabel

/-!
# A short witness for the cost of a second read

At each of N positions store a row and a column. The two paths start on
opposite sides. At step h, the assigned answer swaps the columns of
positions h and h+1. Every other unmatched position keeps its own column.
This gives literal finite lists and an inequality for a private sampler.
-/

noncomputable section
open Finset
namespace Matched

variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]
variable [Nonempty I] [Nonempty J] [Nonempty Y]

private theorem combine_bound (k n r s d z w : ℝ)
    (hk : 2 ≤ k) (hn : 0 ≤ n) (hr : r ≤ 1)
    (hw : w ≤ (n + 1)*r + d) (hd : k*d ≤ n*z) (hz : z = 2*(s-r)) :
    2*n*(1-s) ≤ k*((n+1)-w) := by
  have hv : 0 ≤ k*(n+1)-2*n := by
    nlinarith only [hk,hn,mul_nonneg (sub_nonneg.mpr hk) hn]
  have hk' : 0 ≤ k := by linarith
  rw [hz] at hd
  linarith only [mul_le_mul_of_nonneg_left hw hk',hd, mul_nonneg hv (sub_nonneg.mpr hr)]

/-- This statement applies to every balanced plan and every cellwise
subprobability array of costs, including real, non-rational entries. -/
theorem paired_lists (c w : Y → I → J → ℝ) (hw : Common w)
    (hc : ∀ i j, ∑ y, c y i j ≤ 1) (hk : 2 ≤ Fintype.card Y) (n : ℕ) :
    ∃ (x : Fin (n+1) → I × J) (σ : Y → Equiv.Perm (Fin (n+1))),
      2 * (n:ℝ) * (1 - ∑ y, ∑ i, ∑ j, w y i j * c y i j) ≤
        (Fintype.card Y:ℝ) * (((n:ℝ)+1) - ∑ y, ∑ h, c y (x h).1 (x (σ y h)).2) := by
  obtain ⟨μ,g,hm,hu,hg,hr,hs,hd⟩ := pair_kernel w c hw
  let v := fun a : I × J => ∑ y, c y a.1 a.2
  let d := fun (y : Y) (a b : I × J) =>
    c y a.1 b.2 + c y b.1 a.2 - c y a.1 a.2 - c y b.1 b.2
  let e := fun y => ∑ a, ∑ b, g y a b * d y a b
  obtain ⟨f,hf,he⟩ := alternate_le hk e n
  obtain ⟨x,hx⟩ := cheap_path μ g hm hu hg hr hs v d f
  obtain ⟨σ,hσ⟩ := swap_path c x f hf
  refine ⟨x,σ,?_⟩
  rw [hσ]
  have hk' : (2:ℝ) ≤ Fintype.card Y := by exact_mod_cast hk
  have hv : ∑ a, μ a * v a ≤ 1 := by
    conv_rhs => rw [← hu]
    exact sum_le_sum fun a _ => mul_le_of_le_one_right (hm a) (hc a.1 a.2)
  apply combine_bound _ _ _ _ _ _ _ hk' (Nat.cast_nonneg _) hv hx he
  dsimp only [e,d]
  simp_rw [hd]
  rw [← mul_sum,sum_sub_distrib]
  simp only [v,mul_sum]
  congr 2
  exact sum_comm

/-- Every length n+1 admits balanced literal lists giving a lower
certificate worth at least the fraction 2n/(k(n+1)) of the exact price.
Both inequalities concern the *same* table and the same sampler model. -/
theorem two_walks {P : I → J → Y → ℝ}
    (hp : ∀ i j y, 0 ≤ P i j y) (hr : ∀ i j, ∑ y, P i j y = 1)
    (hk : 2 ≤ Fintype.card Y) (n : ℕ) :
    ∃ (t : ℝ) (x : Fin (n+1) → I × J) (σ : Y → Equiv.Perm (Fin (n+1))),
      Price P t ∧
      let N : ℝ := (n:ℝ)+1
      let b := N - ∑ y, ∑ h, matrix P y (x h).1 (x (σ y h)).2
      2*(n:ℝ)*t ≤ (Fintype.card Y:ℝ)*b ∧ b ≤ N*t := by
  obtain ⟨t,w,_,_,ht,hw,low,eq⟩ := two_addresses hp hr
  have hc (i : I) (j : J) : ∑ y, matrix P y i j ≤ 1 := by
    calc
      _ ≤ ∑ y, P i j y := sum_le_sum fun y _ => min_le_left _ _
      _ = _ := hr i j
  obtain ⟨x,σ,ha⟩ := paired_lists (matrix P) w hw.1 hc hk n
  rw [eq, sub_sub_cancel] at ha
  refine ⟨t,x,σ,ht,ha,?_⟩
  obtain ⟨z,hz,_,he⟩ := list_plan (Nat.succ_pos n) (matrix P) x σ
  simp_rw [← he]
  rw [← mul_sum, Nat.cast_succ]
  have hn : 0 ≤ (n:ℝ)+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  linarith only [mul_le_mul_of_nonneg_left (low z hz) hn]

end Matched
