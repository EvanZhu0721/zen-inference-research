import Affinity
import RepeatPrice
import FlipClosed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! The slope interval in Appendix C, including equality on singular rows. -/
noncomputable section
open Finset Filter Topology
namespace Switch.Repeat.Price
open Pairing Transfer
variable {Z : Type} [Fintype Z] {p q : Z → ℝ} {d : ℝ}

theorem flip_limit (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : Slope (fr d) (2*d^2/(1+d)) := by
  have ha : Prob (bern ((1+d)/2)) := bern_prob (by linarith) (by linarith)
  have hb : Prob (bern ((1-d)/2)) := bern_prob (by linarith) (by linarith)
  have he : tv (bern ((1+d)/2)) (bern ((1-d)/2)) = d :=
    (Equality.v_one _ _).symm.trans (fv_one hd0)
  rcases hd0.eq_or_lt with hz | hd
  · have h := Affinity.slope_rate ha hb
    rw [(Affinity.zero_tv ha hb (he.trans hz.symm)).2.1] at h
    change Slope (fr d) 0 at h
    simpa only [← hz, sq, mul_zero, zero_div] using h
  have ht : Tendsto (fv d) atTop (𝓝 1) :=
    Affinity.tendsto_v ha hb (he.symm ▸ hd)
  have inc : Tendsto (fun n => fr d (n+1)-fr d n) atTop (𝓝 (2*d^2/(1+d))) := by
    have h : Tendsto (fun n => (d^2 + fv d (n+2) - (1-d^2)*fv d n)/(1+d))
        atTop (𝓝 ((d^2 + 1 - (1-d^2)*1)/(1+d))) :=
      ((tendsto_const_nhds.add (ht.comp (tendsto_add_atTop_nat 2))).sub
        (tendsto_const_nhds.mul ht)).div_const _
    rw [show d^2+1-(1-d^2)*1 = 2*d^2 by ring] at h
    apply h.congr'
    filter_upwards with n
    exact (div_eq_iff (by positivity : 1+d ≠ 0)).mpr
      ((FlipClosed.slope hd0 hd1 n).symm.trans (mul_comm _ _))
  apply inc.cesaro.congr'
  filter_upwards with n
  rw [sum_range_sub, (flip_rec hd0 hd1).1, div_eq_mul_inv, mul_comm]

theorem rates (hp : Prob p) (hq : Prob q) (hd : tv p q = d) :
    Slope (R p q) (Affinity.rate p q) ∧
    2*d^2/(1+d) ≤ Affinity.rate p q ∧ Affinity.rate p q ≤ d ∧
    Real.exp ((v p q 2-d)/6) * (2*d^2/(1+d)) ≤ Affinity.rate p q ∧
    Real.exp ((1-(1-d)^2-v p q 2)/2) * Affinity.rate p q ≤ d := by
  obtain ⟨hd0,hd1⟩ := range_tv hp hq hd
  have hs := Affinity.slope_rate hp hq
  have hr := Reflected.repeated_rec hp hq
  have hu := upper_slope_gap v_nonneg hr (fun k _ => Equality.v_le_erasure hp hq hd k)
    (show 0 < (2:ℕ) by decide) hs
  norm_num at hu
  have hl := paired_slope (fv_nn d) v_nonneg (flip_rec hd0 hd1) hr
    (paired hp hq hd) (flip_limit hd0 hd1) hs
  rw [Equality.fv_two hd0] at hl
  refine ⟨hs,le_trans ?_ hl,(Affinity.rate_le_tv hp hq).trans hd.le,hl,hu⟩
  have hh : d ≤ v p q 2 := hd.ge.trans (Equality.v_two_ge hp hq)
  exact le_mul_of_one_le_left (by positivity)
    (Real.one_le_exp_iff.mpr (div_nonneg (sub_nonneg.mpr hh) (by norm_num)))

theorem rate_equalities (hp : Prob p) (hq : Prob q) (hd : tv p q = d) :
    (Affinity.rate p q = 2*d^2/(1+d) ↔ Refines p q d) ∧
    (Affinity.rate p q = d ↔ OrderedSupport p q) := by
  obtain ⟨hd0,hd1⟩ := range_tv hp hq hd
  have hs := Affinity.slope_rate hp hq
  have hf := flip_limit hd0 hd1
  have hr := Reflected.repeated_rec hp hq
  rcases hd0.eq_or_lt with hz|hpos
  · rw [← hz] at hd ⊢
    rw [(Affinity.zero_tv hp hq hd).2.1, equal_zero hp hq hd]
    simp [Refines, OrderedSupport]
  constructor
  · rw [eq_comm, paired_slope_eq_iff (fv_nn d) v_nonneg (flip_rec hd0 hd1) hr
      (paired hp hq hd) hf hs (by positivity)]
    constructor
    · intro he
      exact (two_lower hp hq hd).mp ((he 2 (by decide)).symm.trans (Equality.fv_two hd0))
    · exact fun hh k _ => (Equality.v_eq_fv hp hq hd hpos hh k).symm
  · constructor
    · intro he
      have hu (k : ℕ) (_ : 0 < k) := Equality.v_le_erasure hp hq hd k
      apply (Equality.v_two_eq_erasure_iff hp hq hd).mp
      exact (hu 2 (by decide)).eq_or_lt.resolve_right fun hlt =>
        (upper_slope_lt v_nonneg hr hu (by decide) hlt hs hpos).ne he
    · intro ho
      apply tendsto_nhds_unique hs
      apply (erasure_slope d).congr'
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [(sharp hp hq hd hn).2.mpr ho]

end Switch.Repeat.Price
