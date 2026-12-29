import PairedTest

/-!
# Sharp extrema at fixed one-report variation

All comparison statements here use the actual sum over words and change
points. There is no positivity or no-tie hypothesis on the reporting rows.
-/

noncomputable section
open Finset
namespace Switch.Repeat
namespace Price

open Pairing Reflected Equality Transfer
variable {Z : Type} [Fintype Z] {p q : Z → ℝ} {d : ℝ}

theorem range_tv (hp : Prob p) (hq : Prob q) (hd : tv p q = d) :
    0 ≤ d ∧ d ≤ 1 := by
  obtain ⟨x,y,hx,hy,hxy,_⟩ := positive_grouping hp hq hd
  exact ⟨hd ▸ tv_nonneg p q, by linarith [hx.2,hy.1]⟩

theorem bern_prob {u : ℝ} (h : 0 ≤ u) (h' : u ≤ 1) : Prob (bern u) :=
  ⟨fun z => by cases z <;> simp [bern,h,h'],by simp [Fintype.sum_bool,bern]⟩

theorem flip_rec (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : Rec (fv d) (fr d) := by
  apply repeated_rec
  · apply bern_prob <;> linarith
  · apply bern_prob <;> linarith

theorem fv_nn (d : ℝ) (n : ℕ) (hn : 0 < n) : 0 ≤ fv d n := v_nonneg n hn

theorem equal_zero (hp : Prob p) (hq : Prob q) (hd : tv p q = 0) : p = q := by
  have hl (z : Z) : p z ≤ q z := by
    have h : max (p z-q z) 0 ≤ tv p q :=
      single_le_sum (f := fun z => max (p z - q z) 0)
        (fun _ _ => le_max_right _ _) (mem_univ z)
    exact sub_nonpos.mp ((le_max_left _ _).trans (h.trans hd.le))
  funext z
  exact (sum_eq_sum_iff_of_le (s := univ) (fun z _ => hl z)).mp
    (hp.total.trans hq.total.symm) z (mem_univ z)

theorem two_lower (hp : Prob p) (hq : Prob q) (hd : tv p q = d) :
    v p q 2 = d ↔ Refines p q d := by
  rcases (range_tv hp hq hd).1.eq_or_lt with h|h
  · rw [← h] at hd ⊢
    rw [equal_zero hp hq hd]
    simp [v,tv,Refines]
  · exact v_two_eq_iff_refines hp hq hd h

theorem bounds (hp : Prob p) (hq : Prob q) (hd : tv p q = d) (n : ℕ) :
    fr d n ≤ R p q n ∧ R p q n ≤ 1 + (n:ℝ)*d := by
  obtain ⟨hd0,hd1⟩ := range_tv hp hq hd
  have h := repeated_rec hp hq
  exact ⟨paired_le (fv_nn d) v_nonneg (flip_rec hd0 hd1) h (paired hp hq hd) n,
    upper_le v_nonneg h (fun k _ => v_le_erasure hp hq hd k) n⟩

theorem gaps (hp : Prob p) (hq : Prob q) (hd : tv p q = d) {n : ℕ} (hn : 2 ≤ n) :
    (v p q 2-d)/6 * fr d (n-2) ≤ R p q n - fr d n ∧
    (1 - (1-d)^2 - v p q 2)/2 * R p q (n-2) ≤ 1+(n:ℝ)*d - R p q n := by
  obtain ⟨hd0,hd1⟩ := range_tv hp hq hd
  have h := repeated_rec hp hq
  have hl := paired_gap (fv_nn d) v_nonneg (flip_rec hd0 hd1) h (paired hp hq hd) hn
  rw [fv_two hd0] at hl
  have hu := upper_gap v_nonneg h (fun k _ => v_le_erasure hp hq hd k)
    (show 0 < (2:ℕ) by decide) hn
  norm_num at hu
  exact ⟨hl,hu⟩

theorem sharp (hp : Prob p) (hq : Prob q) (hd : tv p q = d) {n : ℕ} (hn : 2 ≤ n) :
    (R p q n = fr d n ↔ Refines p q d) ∧
    (R p q n = 1+(n:ℝ)*d ↔ OrderedSupport p q) := by
  obtain ⟨hd0,hd1⟩ := range_tv hp hq hd
  have h := repeated_rec hp hq
  have hf := flip_rec hd0 hd1
  have hle := paired hp hq hd
  have hu (k : ℕ) (_ : 0 < k) := v_le_erasure hp hq hd k
  refine ⟨⟨fun he => ?_, fun href => ?_⟩,⟨fun he => ?_, fun ho => ?_⟩⟩
  · apply (two_lower hp hq hd).mp
    have hh := (paired_eq_iff (fv_nn d) v_nonneg hf h hle n).mp he.symm 2 (by decide) hn
    exact hh.symm.trans (fv_two hd0)
  · rcases hd0.eq_or_lt with hz | hz
    · apply Eq.symm
      apply (paired_eq_iff (fv_nn d) v_nonneg hf h hle n).mpr
      intro k _ _
      rw [← hz] at hd ⊢
      rw [equal_zero hp hq hd]
      simp [fv,v,tv]
    · exact R_eq_fr hp hq hd hz href n
  · apply (v_two_eq_erasure_iff hp hq hd).mp
    exact (hu 2 (by decide)).eq_or_lt.resolve_right fun hlt =>
      (upper_lt v_nonneg h hu (by decide) hlt hn).ne he
  · apply le_antisymm (bounds hp hq hd n).2
    have hh (k : ℕ) (_ : 0 < k) : 1-(1-d)^k ≤ v p q k :=
      (v_eq_erasure_of_ordered hp hq hd ho k).ge
    have hn' (k : ℕ) (hk : 0 < k) : 0 ≤ 1-(1-d)^k := (v_nonneg k hk).trans (hu k hk)
    exact pointwise_le hh hn' (erasure_rec d) h n

end Price
end Switch.Repeat
