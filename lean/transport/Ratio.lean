import SignedGap
import SignedTight

/-! Sharpness of the signed comparison and approximation by positive tables. -/

noncomputable section
open Finset

namespace Matched
variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]
variable [Nonempty I] [Nonempty J] [Nonempty Y]

theorem signed_equality (Y : Type) [Fintype Y] (hk : 2 ≤ Fintype.card Y) :
    ∃ P : Option Y → Option Y → Y → ℝ, (∀ i j y, 0 ≤ P i j y) ∧
      (∀ i j, ∑ y, P i j y = 1) ∧ Price P 1 ∧
      IsLeast {x : ℝ | Tests (fun y i j => P i j y) (1-x)}
        (1 / ((Fintype.card Y:ℝ)+1)) := by
  haveI : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨P,hp,hr,ht,hs⟩ := signed_tight Y hk
  refine ⟨P,hp,hr,ht,hs,?_⟩
  intro x hx
  have h := (ht.1 _).mp (signed_loss hp hr hx)
  apply (div_le_iff (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)).mpr
  rw [mul_comm]
  exact h

/-- Mixing in a common answer law of mass e can hide at most one
additional copy of that mass beyond the direct rescaling of the price. -/
theorem mix_lower {P : I → J → Y → ℝ} {r : Y → ℝ} {t e : ℝ}
    (hp : ∀ i j y, 0 ≤ P i j y) (hr : ∀ i j, ∑ y, P i j y = 1)
    (ht : Price P t) (hn : ∀ y, 0 ≤ r y) (hu : ∑ y, r y = e) (he : e < 1)
    {x : ℝ} (hx : Capped (fun i j y => (1-e)*P i j y + r y) x) :
    (1-e)*t - e ≤ x := by
  have ha := sub_pos.mpr he
  let Q (i : I) (j : J) (y : Y) := (1-e)*P i j y + r y
  have hq (i : I) (j : J) (y : Y) : 0 ≤ Q i j y :=
    add_nonneg (mul_nonneg ha.le (hp i j y)) (hn y)
  have hq' (i : I) (j : J) : ∑ y, Q i j y = 1 := by
    simp only [Q,sum_add_distrib,← mul_sum,hr,hu]
    ring
  obtain ⟨u,v,hu',hv',hd,hm⟩ :=
    (common_marginals (fun y i j => Q i j y) (fun y i j => hq i j y) _).mpr
      ((access_iff hq hq' x).mp hx)
  rw [sub_le_iff_le_add, mul_comm, ← le_div_iff ha, ← ht.1, access_iff hp hr]
  apply (common_marginals (fun y i j => P i j y) (fun y i j => hp i j y) _).mp
  let f := fun y i => max (u y i-r y) 0
  let g := fun y j => max (v y j-r y) 0
  refine ⟨fun y i => f y i/(1-e),fun y j => g y j/(1-e),
    fun _ _ => div_nonneg (le_max_right _ _) ha.le,fun _ _ => div_nonneg (le_max_right _ _) ha.le,?_,?_⟩
  · intro y i j
    rw [← add_div,div_le_iff ha,mul_comm]
    have h := hd y i j
    dsimp only [Q] at h
    dsimp only [f,g]
    rcases le_total (u y i-r y) 0 with h1|h1 <;>
      rcases le_total (v y j-r y) 0 with h2|h2 <;>
      simp only [max_eq_left,max_eq_right,h1,h2] <;>
      linarith only [h, hn y, hu' y i, hv' y j, mul_nonneg ha.le (hp i j y)]
  · intro i j
    simp_rw [← add_div]
    rw [← sum_div,sub_le_iff_le_add,← add_div, le_div_iff ha,one_mul]
    have h : (∑ y, (u y i + v y j)) - (∑ y, r y) - (∑ y, r y) ≤ ∑ y, (f y i + g y j) := by
      rw [← sum_sub_distrib,← sum_sub_distrib]
      apply sum_le_sum
      intro y _
      have h1 : u y i-r y ≤ f y i := le_max_left _ _
      have h2 : v y j-r y ≤ g y j := le_max_left _ _
      linarith only [h1,h2]
    rw [hu] at h
    linarith only [hm i j,h]

theorem mix_signed {P : I → J → Y → ℝ} {r : Y → ℝ} {e τ : ℝ}
    (hu : ∑ y, r y = e) (he : e < 1)
    (hs : IsLeast {x : ℝ | Tests (fun y i j => P i j y) (1-x)} τ) :
    IsLeast {x : ℝ | Tests (fun y i j => (1-e)*P i j y+r y) (1-x)} ((1-e)*τ) := by
  have ha := sub_pos.mpr he
  have hcost (w : Y → I → J → ℝ) (h : Common w) :
      (∑ y, ∑ i, ∑ j, w y i j * ((1-e)*P i j y+r y)) =
      (1-e)*(∑ y, ∑ i, ∑ j, w y i j * P i j y)+e := by
    have hcell (y : Y) (i : I) (j : J) :
        w y i j * ((1-e)*P i j y+r y) =
        (1-e)*(w y i j * P i j y)+w y i j*r y := by ring
    simp_rw [hcell,sum_add_distrib,← mul_sum,← sum_mul,h.2.1,one_mul,hu]
  constructor
  · intro w hw
    rw [hcost w hw]
    linarith only [mul_le_mul_of_nonneg_left (hs.1 w hw) ha.le]
  · intro x hx
    rw [mul_comm,← le_div_iff ha]
    apply hs.2
    intro w hw
    have hh : 1-x ≤ (∑ y, ∑ i, ∑ j, w y i j * ((1-e)*P i j y + r y)) := hx w hw
    rw [hcost w hw] at hh
    rw [sub_le_comm, le_div_iff ha]
    linarith only [hh]

/-- Every neighborhood of the sharp factor has strictly positive witnesses.
The mixing parameter controls both the positivity floor and the price loss. -/
theorem signed_positive (Y : Type) [Fintype Y] (hk : 2 ≤ Fintype.card Y)
    {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    let k : ℝ := Fintype.card Y
    ∃ (Q : Option Y → Option Y → Y → ℝ) (t : ℝ),
      (∀ i j y, 0 < Q i j y ∧ e/k ≤ Q i j y) ∧ (∀ i j, ∑ y, Q i j y = 1) ∧
      Price Q t ∧ 1-2*e ≤ t ∧
      IsLeast {x : ℝ | Tests (fun y i j => Q i j y) (1-x)} ((1-e)/(k+1)) := by
  intro k
  haveI : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  have hk' : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨P,hp,hr,ht,hs⟩ := signed_equality Y hk
  let r := fun _ : Y => e/k
  have hn : 0 < e/k := div_pos h0 hk'
  have hu : ∑ y, r y = e := by
    simp only [r,sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel₀ _ hk'.ne'
  let Q (i j : Option Y) (y : Y) := (1-e)*P i j y + r y
  have hl (i j : Option Y) (y : Y) : e/k ≤ Q i j y :=
    le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr h1.le) (hp i j y))
  have hh (i j : Option Y) : ∑ y, Q i j y = 1 := by
    simp only [Q,sum_add_distrib,← mul_sum,hr,hu]
    ring
  obtain ⟨t,_,_,_,hq,_⟩ := two_addresses (fun i j y => hn.le.trans (hl i j y)) hh
  refine ⟨Q,t,fun i j y => ⟨lt_of_lt_of_le hn (hl i j y),hl i j y⟩,hh,hq,?_,?_⟩
  · have := mix_lower hp hr ht (fun _ => hn.le) hu h1 ((hq.1 t).mpr le_rfl)
    linarith only [this]
  · have := mix_signed hu h1 hs
    rw [← mul_div_assoc,mul_one] at this
    exact this

end Matched
