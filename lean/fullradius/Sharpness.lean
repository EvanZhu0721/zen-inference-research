import Passive

/-!
# Sharpness of the coefficient in Volume I, Chapter 5, equation (5)

For every proposed coefficient above two, a three-state probe at its radius
has price strictly above half the distance. All state masses are positive.
-/

open Finset
open scoped BigOperators
noncomputable section

namespace Passive.Probe

private def threeState (r : ℝ) (hr : 0 < r) (hr' : r < 1) : Probe (Fin 3) where
  m := ![r / 3, (2 - r) / 3, 1 / 3]
  a := ![r / 6, (3 - r) / 6, 0]
  d := 1 / 2
  mass := by simp [Fin.sum_univ_three]; ring
  bounds i := by fin_cases i <;> constructor <;> norm_num <;> linarith
  bias := by rw [abs_le]; constructor <;> norm_num

private def monitor (k : ℝ) (hk : 0 < k) (hk' : k < 1) : Channel (Fin 3) Bool where
  e i z := if z then ![1, 0, k] i else ![0, 1, 1 - k] i
  pos i z := by cases z <;> fin_cases i <;> norm_num <;> linarith
  row i := by fin_cases i <;> simp [Fintype.sum_bool]

private def shift : Fin 3 → ℝ := ![0, 1 / 6, -(1 / 6)]

/-- A single null vector suffices for the upper bound on the distance. -/
private lemma distance_bound {k : ℝ} (hk : 0 < k) (hk' : k < 1) :
    distance (monitor k hk hk') shift / 2 ≤ k / 6 := by
  let v : Fin 3 → ℝ := ![k / 6, (1 - k) / 6, -(1 / 6)]
  have hv : v ∈ (monitor k hk hk').nulls := by
    intro z
    cases z <;> simp [pair, Channel.col, monitor, v, Fin.sum_univ_three] <;> ring
  have hval : L (shift - v) = k / 6 + k / 6 := by
    rw [L, Fin.sum_univ_three]
    change |0 - k / 6| + |1 / 6 - (1 - k) / 6| + |-(1 / 6 : ℝ) - -(1 / 6)| = _
    rw [zero_sub, abs_neg, show 1 / 6 - (1 - k) / 6 = k / 6 by ring, sub_self,
      abs_zero, add_zero, abs_of_nonneg (show 0 ≤ k / 6 by linarith)]
  linarith only [distance_le (monitor k hk hk') shift hv, hval]

/-- The cap on the first coordinate forces the last coordinate strictly
above zero. The first and last loss terms then suffice. -/
private lemma price_bound {r k : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hk : 0 < k) (hk' : k < 1) (hrk : r < k) :
    k / 6 < price (threeState r hr hr').task (monitor k hk hk') := by
  let p := threeState r hr hr'
  obtain ⟨δ, hδ, hval⟩ := (binary_price (monitor k hk hk') p).1
  have hrow : δ 0 - r / 6 = k * (1 / 6 - δ 2) := by
    have h := hδ.1 true
    simp [pair, Channel.col, monitor, p, threeState, Fin.sum_univ_three] at h
    linarith only [h]
  have hcap : δ 0 ≤ r / 3 := (le_abs_self _).trans (hδ.2 0)
  have hpos : 0 < δ 2 := by
    have h : 0 < k * δ 2 := by linarith only [hrow, hcap, hrk]
    exact pos_of_mul_pos_right h hk.le
  have hstrict : k / 6 < δ 0 - r / 6 + δ 2 := by
    linarith only [hrow, mul_pos (sub_pos.mpr hk') hpos]
  have h₀ : δ 0 - r / 6 ≤ max (|δ 0| - p.a 0) 0 :=
    (sub_le_sub_right (le_abs_self _) _).trans (le_max_left _ _)
  have h₂ : δ 2 ≤ max (|δ 2| - p.a 2) 0 := by
    change δ 2 ≤ max (|δ 2| - 0) 0
    rw [sub_zero]
    exact (le_abs_self _).trans (le_max_left _ _)
  change k / 6 < price p.task _
  rw [← hval, loss, Fin.sum_univ_three]
  exact hstrict.trans_le (add_le_add (le_add_of_le_of_nonneg h₀ (le_max_right _ _)) h₂)

/-- No larger universal coefficient works, even at fixed bias one half
with three states and two reports. -/
theorem larger_radius_fails (C : ℝ) (hC : 2 < C) :
    ∃ (E : Channel (Fin 3) Bool) (p : Probe (Fin 3)) (x : Fin 3 → ℝ),
      (∀ i, 0 < p.m i) ∧ p.d = 1 / 2 ∧
      (∀ i, p.a i = p.d * p.m i + x i) ∧ (∑ i, x i = 0) ∧
      L x = C * min p.d (1 - p.d) * univ.inf' univ_nonempty p.m ∧
      distance E x / 2 < price p.task E := by
  let r := 2 / C
  let k := (1 + r) / 2
  have hC₀ := lt_trans zero_lt_two hC
  have hr : 0 < r := div_pos zero_lt_two hC₀
  have hr' : r < 1 := (div_lt_one hC₀).mpr hC
  have hrk : r < k := by dsimp [k]; linarith
  have hk := hr.trans hrk
  have hk' : k < 1 := by dsimp [k]; linarith
  let p := threeState r hr hr'
  have hmin : univ.inf' univ_nonempty p.m = r / 3 := by
    refine le_antisymm (inf'_le p.m (mem_univ 0)) (le_inf' _ _ ?_)
    intro i _
    fin_cases i <;> norm_num [p, threeState] <;> linarith
  refine ⟨monitor k hk hk', p, shift, ?_, rfl, ?_, ?_, ?_,
    (distance_bound hk hk').trans_lt (price_bound hr hr' hk hk' hrk)⟩
  · intro i
    fin_cases i <;> norm_num [p, threeState] <;> linarith
  · intro i
    fin_cases i <;> simp [p, threeState, shift] <;> ring
  · simp [Fin.sum_univ_three, shift]
  · have hCr : C * r = 2 := mul_div_cancel₀ _ hC₀.ne'
    rw [hmin]
    norm_num [L, Fin.sum_univ_three, shift, p, threeState]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 6 by norm_num)]
    linarith only [hCr]

end Passive.Probe

#print axioms Passive.Probe.larger_radius_fails
