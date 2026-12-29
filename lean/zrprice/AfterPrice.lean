import Reserve

/-!
# The price of a prescribed immediate answer law

All stopping masses and the second-read budget in `Reserve` are unconditional.
For each feasible vector, the clipped transport minimum is attained, even
when no mass remains. For positive remaining mass we also identify the
conditional problem and transfer its signed comparison back to the input.
-/

noncomputable section
open Finset
namespace Matched

variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]
variable [Nonempty I] [Nonempty J] [Nonempty Y]
variable {P Q : I → J → Y → ℝ} {a : Y → ℝ} {s t x e τ : ℝ}

namespace AfterPrice

/-- The entry of the transport objective in (4), including the immediate mass. -/
def cost (P : I → J → Y → ℝ) (a : Y → ℝ) (y : Y) (i : I) (j : J) : ℝ :=
  min (P i j y)
    (univ.inf' univ_nonempty (fun l => P i l y) +
     univ.inf' univ_nonempty (fun r => P r j y) - a y)

private theorem min_shift {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) (c : ℝ) :
    univ.inf' univ_nonempty (fun z => f z - c) =
      univ.inf' univ_nonempty f - c := by
  apply le_antisymm
  · apply le_sub_iff_add_le.mpr
    exact le_inf' _ _ fun z hz => le_sub_iff_add_le.mp
      (inf'_le (fun z => f z - c) hz)
  · exact le_inf' _ _ fun z hz => sub_le_sub_right (inf'_le f hz) c

theorem cost_shift (P : I → J → Y → ℝ) (a : Y → ℝ) (y : Y) (i : I) (j : J) :
    cost P a y i j = clipped (fun r l => P r l y - a y) i j + a y := by
  unfold cost clipped
  rw [min_shift (fun l => P i l y), min_shift (fun r => P r j y),
    ← min_add_add_right, sub_add_cancel]
  congr 1
  ring

/-- Unit mass of each answer's plan charges its immediate mass exactly once. -/
theorem reserve_iff_tests (ha : ∀ y, 0 ≤ a y) (hle : ∀ i j y, a y ≤ P i j y)
    (x : ℝ) : Reserve P a x ↔ Tests (cost P a) (1-x) := by
  have h := common_marginals (fun y i j => P i j y - a y)
    (fun y i j => sub_nonneg.mpr (hle i j y)) (1-x-∑ y, a y)
  have he : Reserve P a x ↔
      Tests (fun y => clipped (fun i j => P i j y - a y)) (1-x-∑ y, a y) := by
    rw [← h]
    simp only [Reserve, ha, implies_true, true_and, sub_le_iff_le_add']
  rw [he]
  have shift (w : Y → I → J → ℝ) (hw : Common w) :
      (∑ y, ∑ i, ∑ j, w y i j * cost P a y i j) =
        (∑ y, ∑ i, ∑ j, w y i j * clipped (fun r l => P r l y - a y) i j) +
          ∑ y, a y := by
    simp only [cost_shift, mul_add, sum_add_distrib, ← sum_mul, hw.2.1, one_mul]
  constructor
  · intro htest w hw
    rw [shift w hw]
    exact sub_le_iff_le_add.mp (htest w hw)
  · intro htest w hw
    apply sub_le_iff_le_add.mpr
    rw [← shift w hw]
    exact htest w hw

/-- Both the lowest feasible budget and a minimizing extreme plan exist.
The transport argument needs only the box constraints, even for mass one. -/
theorem optimum (ha : ∀ y, 0 ≤ a y) (hle : ∀ i j y, a y ≤ P i j y) :
    ∃ s : ℝ, After P a s ∧ Tests (cost P a) (1-s) ∧ ∃ w : Y → I → J → ℝ,
      w ∈ Set.extremePoints ℝ {z | Common z} ∧
      (∑ y, ∑ i, ∑ j, w y i j * cost P a y i j) = 1-s := by
  obtain ⟨w, hw, hmin⟩ := plan_min_extreme (cost P a)
  let v := ∑ y, ∑ i, ∑ j, w y i j * cost P a y i j
  refine ⟨1-v, ?_, ?_, w, hw, (sub_sub_cancel 1 v).symm⟩
  · intro x
    rw [reserve_iff_tests ha hle, sub_le_comm]
    exact ⟨fun h => h w hw.1, fun h z hz => h.trans (hmin z hz)⟩
  · rw [sub_sub_cancel]
    exact hmin

theorem exists_after (ha : ∀ y, 0 ≤ a y) (hle : ∀ i j y, a y ≤ P i j y) :
    ∃ s, After P a s := by
  obtain ⟨s, hs, _⟩ := optimum ha hle
  exact ⟨s, hs⟩

theorem box (hs : After P a s) :
    (∀ y, 0 ≤ a y) ∧ (∀ i j y, a y ≤ P i j y) := by
  obtain ⟨ha, u, v, hu, hv, h, _⟩ := (hs s).mpr le_rfl
  exact ⟨ha, fun i j y =>
    sub_nonneg.mp ((add_nonneg (hu y i) (hv y j)).trans (h y i j))⟩

theorem exists_iff :
    (∃ s, After P a s) ↔ (∀ y, 0 ≤ a y) ∧ ∀ i j y, a y ≤ P i j y :=
  ⟨fun ⟨_, hs⟩ => box hs, fun ⟨ha, hle⟩ => exists_after ha hle⟩

theorem bounds (hs : After P a s) (hr : ∀ i j, ∑ y, P i j y = 1) :
    0 ≤ s ∧ s ≤ 1 - ∑ y, a y := by
  obtain ⟨ha, hle⟩ := box hs
  constructor
  · obtain ⟨_, u, v, _, _, hi, hm⟩ := (hs s).mpr le_rfl
    let i := Classical.arbitrary I
    let j := Classical.arbitrary J
    have h := sum_le_sum (s := univ) fun y _ => hi y i j
    rw [sum_sub_distrib, hr] at h
    linarith only [hm i j, h]
  · apply (hs _).mp
    refine ⟨ha, fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl,
      fun _ _ => le_rfl, ?_, ?_⟩
    · intro y i j
      rw [zero_add]
      exact sub_nonneg.mpr (hle i j y)
    · intro i j
      simp

/-- There is no conditional table to normalize when all mass is reserved. -/
theorem full (ha : ∀ y, 0 ≤ a y) (hle : ∀ i j y, a y ≤ P i j y)
    (hr : ∀ i j, ∑ y, P i j y = 1) (hb : (∑ y, a y) = 1) :
    (∀ i j y, P i j y = a y) ∧ After P a 0 := by
  constructor
  · intro i j y
    have h := single_le_sum (f := fun z => P i j z - a z)
      (fun z _ => sub_nonneg.mpr (hle i j z)) (mem_univ y)
    rw [sum_sub_distrib, hr, hb, sub_self] at h
    exact le_antisymm (sub_nonpos.mp h) (hle i j y)
  · obtain ⟨s, hs⟩ := exists_after ha hle
    obtain ⟨hn, hu⟩ := bounds hs hr
    rw [hb, sub_self] at hu
    exact (le_antisymm hu hn : s = 0) ▸ hs

/-- Scaling both stopping potentials gives the exact budget conversion.
The factor 1-e is positive here. No restriction on the real budget x is needed. -/
theorem reserve_mix_iff (hq : ∀ i j y, 0 ≤ Q i j y)
    (hr : ∀ i j, ∑ y, Q i j y = 1) (ha : ∀ y, 0 ≤ a y)
    (hu : ∑ y, a y = e) (he : e < 1) (x : ℝ) :
    Reserve (fun i j y => (1-e)*Q i j y + a y) a x ↔ Capped Q (x/(1-e)) := by
  have hd := sub_pos.mpr he
  rw [access_iff hq hr, show matrix Q = fun y => clipped (fun i j => Q i j y) from rfl,
    ← common_marginals (fun y i j => Q i j y) (fun y i j => hq i j y)]
  constructor
  · rintro ⟨_, u, v, h₁, h₂, hi, hm⟩
    refine ⟨fun y i => u y i / (1-e), fun y j => v y j / (1-e),
      fun y i => div_nonneg (h₁ y i) hd.le,
      fun y j => div_nonneg (h₂ y j) hd.le, ?_, ?_⟩
    · intro y i j
      rw [← add_div, div_le_iff hd, mul_comm]
      simpa only [add_sub_cancel_right] using hi y i j
    · intro i j
      simp_rw [← add_div]
      rw [← sum_div, sub_le_iff_le_add, ← add_div, le_div_iff hd, one_mul]
      linarith only [hm i j, hu]
  · rintro ⟨u, v, h₁, h₂, hi, hm⟩
    refine ⟨ha, fun y i => (1-e)*u y i, fun y j => (1-e)*v y j,
      fun y i => mul_nonneg hd.le (h₁ y i),
      fun y j => mul_nonneg hd.le (h₂ y j), ?_, ?_⟩
    · intro y i j
      rw [← mul_add, add_sub_cancel_right]
      exact mul_le_mul_of_nonneg_left (hi y i j) hd.le
    · intro i j
      simp_rw [← mul_add]
      rw [← mul_sum, hu]
      have h := (le_div_iff hd).mp (sub_le_comm.mp (hm i j))
      linarith only [h]

theorem after_mix (hq : ∀ i j y, 0 ≤ Q i j y)
    (hr : ∀ i j, ∑ y, Q i j y = 1) (ha : ∀ y, 0 ≤ a y)
    (hu : ∑ y, a y = e) (he : e < 1) (ht : Price Q t) :
    After (fun i j y => (1-e)*Q i j y + a y) a ((1-e)*t) := by
  intro x
  rw [reserve_mix_iff hq hr ha hu he, ht.1, le_div_iff (sub_pos.mpr he), mul_comm t]

/-- Normalize the part of the table left after the immediate answers. -/
def residual (P : I → J → Y → ℝ) (a : Y → ℝ) (i : I) (j : J) (y : Y) : ℝ :=
  (P i j y - a y) / (1 - ∑ z, a z)

theorem residual_spec (hle : ∀ i j y, a y ≤ P i j y)
    (hr : ∀ i j, ∑ y, P i j y = 1) (hb : (∑ y, a y) < 1) :
    (∀ i j y, 0 ≤ residual P a i j y) ∧
    (∀ i j, ∑ y, residual P a i j y = 1) ∧
    (∀ i j y, (1-∑ z, a z) * residual P a i j y + a y = P i j y) := by
  have hd := sub_pos.mpr hb
  refine ⟨fun i j y => div_nonneg (sub_nonneg.mpr (hle i j y)) hd.le, ?_, ?_⟩
  · intro i j
    unfold residual
    rw [← sum_div, sum_sub_distrib, hr, div_self hd.ne']
  · intro i j y
    unfold residual
    rw [mul_div_cancel₀ _ hd.ne', sub_add_cancel]

theorem after_residual (ha : ∀ y, 0 ≤ a y) (hle : ∀ i j y, a y ≤ P i j y)
    (hr : ∀ i j, ∑ y, P i j y = 1) (hb : (∑ y, a y) < 1)
    (ht : Price (residual P a) t) :
    After P a ((1-∑ y, a y)*t) := by
  obtain ⟨hq, hqr, he⟩ := residual_spec hle hr hb
  simpa only [he] using after_mix hq hqr ha rfl hb ht

/-- Normalization follows from the law of the delivered answer in `Price`. -/
theorem mass (ht : Price P t) : ∀ i j, ∑ y, P i j y = 1 := by
  obtain ⟨D, hd, _⟩ := ht.2
  intro i j
  simp_rw [← hd i j, SquareFlow.Draw.mean_sum, SquareFlow.delivered_sum,
    SquareFlow.Draw.mean_const]

end AfterPrice

open AfterPrice

/-- The raw deficit of the original table controls every prescribed reserve.
Both the operational price after reservation and the raw deficit scale by
the same remaining mass. The full-mass case uses no division. -/
theorem After.le_signed (hs : After P a s) (hr : ∀ i j, ∑ y, P i j y = 1)
    (hτ : IsLeast {x : ℝ | Tests (fun y i j => P i j y) (1-x)} τ) :
    s ≤ ((Fintype.card Y : ℝ)+1)*τ := by
  obtain ⟨ha, hle⟩ := box hs
  obtain ⟨hn, hu⟩ := bounds hs hr
  rcases (sub_nonneg.mp (hn.trans hu)).lt_or_eq with hb | hb
  · obtain ⟨hq, hqr, he⟩ := residual_spec hle hr hb
    obtain ⟨r, q, hrmin, _, hqprice, _, _, hqbound⟩ := signed_prices hq hqr
    have hmix := mix_signed (r := a) rfl hb hrmin
    simp only [he] at hmix
    rw [hs.unique (after_residual ha hle hr hb hqprice), hτ.unique hmix, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_trans hqbound (min_le_right _ _))
      (sub_nonneg.mpr hb.le)
  · rw [hs.unique (full ha hle hr hb).2]
    have hp (i : I) (j : J) (y : Y) := (ha y).trans (hle i j y)
    obtain ⟨u, v, hi, hm⟩ :=
      (signed_iff (fun y i j => P i j y) (fun y i j => hp i j y) _).mpr hτ.1
    exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (signed_residual hr hi hm).1

/-- No separate feasibility or stochasticity hypotheses are needed. -/
theorem After.le_factor (hs : After P a s) (ht : Price P t) :
    s ≤ ((Fintype.card Y : ℝ)+1)*t := by
  obtain ⟨ha, hle⟩ := box hs
  have hp (i : I) (j : J) (y : Y) := (ha y).trans (hle i j y)
  obtain ⟨τ, hτ, _⟩ := signed_minimum (fun y i j => P i j y)
  have h := (ht.signed_gap hp (mass ht) hτ).2.1
  exact (hs.le_signed (mass ht) hτ).trans
    (mul_le_mul_of_nonneg_left h (add_nonneg (Nat.cast_nonneg _) zero_le_one))

namespace AfterPrice

/-- A uniform lower bound of the raw deficit makes all signed optimal
cell sums nonnegative. Thus the raw price is already operational. -/
theorem price_of_floor (hp : ∀ i j y, 0 ≤ P i j y)
    (hr : ∀ i j, ∑ y, P i j y = 1)
    (hτ : IsLeast {x : ℝ | Tests (fun y i j => P i j y) (1-x)} τ)
    (hl : ∀ i j y, τ ≤ P i j y) : Price P τ := by
  obtain ⟨u, v, hi, hm⟩ :=
    (signed_iff (fun y i j => P i j y) (fun y i j => hp i j y) _).mpr hτ.1
  have hb := (signed_residual hr hi hm).2
  have lo (y : Y) (i : I) (j : J) : -(0 : ℝ) ≤ u y i + v y j := by
    linarith only [hl i j y, hb y i j]
  have hc := signed_loss_of_bounds hp hr hi hm (d := fun _ => 0) (fun _ => le_rfl) lo
  rw [sum_const_zero, add_zero] at hc
  obtain ⟨t, _, _, _, ht, _⟩ := two_addresses hp hr
  have eq := le_antisymm ((ht.1 τ).mp hc) (ht.signed_gap hp hr hτ).2.1
  exact eq ▸ ht

/-- A positive common mass at even one answer would allow that much
one-read stopping, contradicting the price one. -/
theorem zeros_of_price_one (hp : ∀ i j y, 0 ≤ P i j y) (ht : Price P 1)
    (y : Y) : ∃ i j, P i j y = 0 := by
  classical
  obtain ⟨p, _, hmin⟩ := exists_min_image (univ : Finset (I × J))
    (fun z => P z.1 z.2 y) univ_nonempty
  let c := P p.1 p.2 y
  have hc : 0 ≤ c := hp _ _ _
  have h : 1 ≤ 1-c := by
    apply (ht.after_zero hp (mass ht) _).mp
    refine ⟨fun _ => le_rfl, fun z _ => if z = y then c else 0,
      fun _ _ => 0, ?_, fun _ _ => le_rfl, ?_, ?_⟩
    · intro z _
      dsimp only
      split
      · exact hc
      · exact le_rfl
    · intro z i j
      simp only [Pi.zero_apply, add_zero, sub_zero]
      split
      · subst z
        exact hmin (i, j) (mem_univ _)
      · exact hp i j z
    · intro i j
      simp
  exact ⟨p.1, p.2, le_antisymm (by linarith only [h] : c ≤ 0) hc⟩

/-- The factor is attained with a strictly positive table, for each k ≥ 2.
The specified immediate law is the entire coordinatewise floor. -/
theorem sharp (Y : Type) [Fintype Y] (hk : 2 ≤ Fintype.card Y) :
    let k : ℝ := Fintype.card Y
    let d := 1 / (2*k+1)
    ∃ P : Option Y → Option Y → Y → ℝ,
      0 < d ∧ (∀ i j y, 0 < P i j y) ∧ (∀ i j, ∑ y, P i j y = 1) ∧
      FloorLaw P (fun _ => d) ∧ Price P d ∧ After P (fun _ => d) ((k+1)*d) := by
  intro k d
  haveI : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  have hk' : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  have hd' : 0 < 2*k+1 := by linarith
  have hd : 0 < d := div_pos zero_lt_one hd'
  have hden : (2*k+1)*d = 1 := mul_div_cancel₀ _ hd'.ne'
  let e := k*d
  have hk1 : 0 < k+1 := by linarith
  have hrem : 1-e = (k+1)*d := by
    dsimp only [e]
    linarith only [hden]
  have he : e < 1 := sub_pos.mp (hrem.symm ▸ mul_pos hk1 hd)
  let g := fun _ : Y => d
  have hg : ∑ y, g y = e := by
    simp only [g, sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨Q, hq, hqr, ht, hτ⟩ := signed_equality Y hk
  let P (i j : Option Y) (y : Y) := (1-e)*Q i j y + g y
  have hl (i j : Option Y) (y : Y) : d ≤ P i j y :=
    le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr he.le) (hq i j y))
  have hr (i j : Option Y) : ∑ y, P i j y = 1 := by
    simp only [P, sum_add_distrib, ← mul_sum, hqr, hg, mul_one, sub_add_cancel]
  refine ⟨P, hd, fun i j y => hd.trans_le (hl i j y), hr, ?_, ?_, ?_⟩
  · refine ⟨fun _ => hd.le, hl, fun y => ?_⟩
    obtain ⟨i, j, hz⟩ := zeros_of_price_one hq ht y
    exact ⟨i, j, by simp only [P, hz, mul_zero, zero_add, g]⟩
  · have hraw := mix_signed hg he hτ
    have hid : (1-e)*(1/(k+1)) = d := by
      rw [hrem, mul_comm (k+1), mul_assoc, mul_div_cancel₀ _ hk1.ne', mul_one]
    rw [hid] at hraw
    exact price_of_floor (fun i j y => hd.le.trans (hl i j y)) hr hraw hl
  · have h := after_mix hq hqr (fun _ => hd.le) hg he ht
    rw [mul_one] at h
    rw [← hrem]
    exact h

/-- Even restricting to positive tables with k+1 values per address
and taking the entire floor, no smaller universal factor works. -/
theorem best_factor (Y : Type) [Fintype Y] (hk : 2 ≤ Fintype.card Y) (C : ℝ) :
    (∀ (P : Option Y → Option Y → Y → ℝ) (g : Y → ℝ) (s t : ℝ),
      (∀ i j y, 0 < P i j y) → FloorLaw P g → After P g s → Price P t →
      s ≤ C*t) ↔ (Fintype.card Y : ℝ)+1 ≤ C := by
  haveI : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro h
    obtain ⟨P, hd, hp, _, hg, ht, hs⟩ := sharp Y hk
    exact le_of_mul_le_mul_right (h P _ _ _ hp hg hs ht) hd
  · intro h P g s t hp _ hs ht
    have hn := ht.never_negative (fun i j y => (hp i j y).le) (mass ht)
    exact (hs.le_factor ht).trans (mul_le_mul_of_nonneg_right h hn)

end AfterPrice

#print axioms AfterPrice.cost_shift
#print axioms AfterPrice.reserve_iff_tests
#print axioms AfterPrice.optimum
#print axioms AfterPrice.exists_after
#print axioms AfterPrice.box
#print axioms AfterPrice.exists_iff
#print axioms AfterPrice.bounds
#print axioms AfterPrice.full
#print axioms AfterPrice.reserve_mix_iff
#print axioms AfterPrice.after_mix
#print axioms AfterPrice.residual_spec
#print axioms AfterPrice.after_residual
#print axioms AfterPrice.mass
#print axioms After.le_signed
#print axioms After.le_factor
#print axioms AfterPrice.price_of_floor
#print axioms AfterPrice.zeros_of_price_one
#print axioms AfterPrice.sharp
#print axioms AfterPrice.best_factor

end Matched
