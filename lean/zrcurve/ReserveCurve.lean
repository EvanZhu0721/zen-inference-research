import ZeroTape

/-!
# The second-read frontier at fixed immediate mass

All three kinds of stopping mass use the original probability space.
The argument works directly with the row and column witnesses of `Reserve`.
In particular no normalization by the probability of making a first read
is needed for the projection or its endpoint estimates.
-/

noncomputable section
open Finset

namespace Matched
variable {I J Y : Type} [Fintype Y]
variable {P : I → J → Y → ℝ} {a g : Y → ℝ} {x z t u b c : ℝ}

section Transfers

theorem Reserve.dominatedByTable (hx : Reserve P a x) :
    ∀ i j y, a y ≤ P i j y := by
  obtain ⟨_, _, _, hr, hs, hc, _⟩ := hx
  intro i j y
  exact sub_nonneg.mp ((add_nonneg (hr y i) (hs y j)).trans (hc y i j))

theorem Reserve.relaxCap (hx : Reserve P a x) (hxz : x ≤ z) : Reserve P a z := by
  obtain ⟨ha, r, s, hr, hs, hc, hl⟩ := hx
  exact ⟨ha, r, s, hr, hs, hc, fun i j => (sub_le_sub_left hxz 1).trans (hl i j)⟩

theorem reserve_no_singles (ha : ∀ y, 0 ≤ a y) (hp : ∀ i j y, a y ≤ P i j y) :
    Reserve P a (1 - ∑ y, a y) := by
  refine ⟨ha, fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => le_rfl, ?_, ?_⟩
  · intro y i j
    simpa only [zero_add] using sub_nonneg.mpr (hp i j y)
  · intro i j
    simp

/-- Clip each side independently so it still depends on just one address.
Even if both vanish, the new capacity is nonnegative. -/
private theorem clipped_pair {r s d w : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hd : 0 ≤ d) (hw : 0 ≤ w) (hc : r + s ≤ w + d) :
    max 0 (r - d) + max 0 (s - d) ≤ w := by
  rcases le_total 0 (r - d) with h | h <;>
    rcases le_total 0 (s - d) with k | k <;>
    simp only [max_eq_left, max_eq_right, h, k] <;> linarith

/-- Increasing the immediate mass by d costs at most d in the cap.
Each side loses at most d and the immediate branch gains d. -/
theorem Reserve.raiseMass (hx : Reserve P a x) (hag : ∀ y, a y ≤ g y)
    (hgp : ∀ i j y, g y ≤ P i j y) :
    Reserve P g (x + (∑ y, g y) - ∑ y, a y) := by
  obtain ⟨ha, r, s, hr, hs, hc, hl⟩ := hx
  let d := fun y => g y - a y
  let R := fun y i => max 0 (r y i - d y)
  let S := fun y j => max 0 (s y j - d y)
  refine ⟨fun y => (ha y).trans (hag y), R, S, fun _ _ => le_max_left _ _,
    fun _ _ => le_max_left _ _, ?_, ?_⟩
  · intro y i j
    apply clipped_pair (hr y i) (hs y j) (sub_nonneg.mpr (hag y)) (sub_nonneg.mpr (hgp i j y))
    linarith only [hc y i j]
  · intro i j
    have loss : (∑ y, (r y i + s y j)) ≤
        (∑ y, (R y i + S y j)) + 2 * ((∑ y, g y) - ∑ y, a y) := by
      rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      have hR : r y i - (g y - a y) ≤ R y i := le_max_right _ _
      have hS : s y j - (g y - a y) ≤ S y j := le_max_right _ _
      linarith only [hR, hS]
    linarith only [loss, hl i j]

/-- The released immediate mass can all be paid out after the row read. -/
theorem Reserve.lowerMass (hx : Reserve P g x) (ha : ∀ y, 0 ≤ a y)
    (hag : ∀ y, a y ≤ g y) : Reserve P a x := by
  obtain ⟨_, r, s, hr, hs, hc, hl⟩ := hx
  refine ⟨ha, fun y i => g y - a y + r y i, s,
    fun y i => add_nonneg (sub_nonneg.mpr (hag y)) (hr y i), hs, ?_, ?_⟩
  · intro y i j
    dsimp only
    linarith only [hc y i j]
  · intro i j
    simp_rw [add_assoc, sum_add_distrib, sum_sub_distrib]
    specialize hl i j
    rw [sum_add_distrib] at hl
    linarith only [hl]

/-- Mix two complete certificates, including the two stopping potentials. -/
theorem Reserve.mix (hx : Reserve P a x) (hz : Reserve P g z) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    Reserve P (fun y => p * a y + q * g y) (p * x + q * z) := by
  obtain ⟨ha, r, s, hr, hs, hc, hl⟩ := hx
  obtain ⟨hg, R, S, hR, hS, hC, hL⟩ := hz
  refine ⟨fun y => add_nonneg (mul_nonneg hp (ha y)) (mul_nonneg hq (hg y)),
    fun y i => p * r y i + q * R y i, fun y j => p * s y j + q * S y j,
    fun y i => add_nonneg (mul_nonneg hp (hr y i)) (mul_nonneg hq (hR y i)),
    fun y j => add_nonneg (mul_nonneg hp (hs y j)) (mul_nonneg hq (hS y j)), ?_, ?_⟩
  · intro y i j
    dsimp only
    have hmul : (p + q) * P i j y = 1 * P i j y := by rw [hpq]
    linarith only [mul_le_mul_of_nonneg_left (hc y i j) hp,
      mul_le_mul_of_nonneg_left (hC y i j) hq, hmul]
  · intro i j
    have swap (y : Y) : p * r y i + q * R y i + (p * s y j + q * S y j) =
        p * (r y i + s y j) + q * (R y i + S y j) := by ring
    simp_rw [swap, sum_add_distrib, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hl i j) hp,
      mul_le_mul_of_nonneg_left (hL i j) hq, hpq]

theorem After.massBounds (ht : After P a t) (hu : After P g u)
    (hag : ∀ y, a y ≤ g y) :
    t ≤ u ∧ u ≤ t + (∑ y, g y) - ∑ y, a y := by
  have ha := (ht t).mpr le_rfl
  have hg := (hu u).mpr le_rfl
  exact ⟨(ht u).mp (hg.lowerMass ha.1 hag), (hu _).mp (ha.raiseMass hag hg.dominatedByTable)⟩

/-- For incomparable vectors one pays only for the increases. Subtracting
the total masses instead would be false, as the binary example shows. -/
theorem After.positive_part_bound (ht : After P a t) (hu : After P g u) :
    u ≤ t + ∑ y, max 0 (g y - a y) := by
  have ha := (ht t).mpr le_rfl
  have hg := (hu u).mpr le_rfl
  let m := fun y => min (a y) (g y)
  have hm : Reserve P m t :=
    ha.lowerMass (fun y => le_min (ha.1 y) (hg.1 y)) (fun y => min_le_left _ _)
  have h := (hu _).mp (hm.raiseMass (fun y => min_le_right _ _) hg.dominatedByTable)
  have he (y : Y) : max 0 (g y - a y) = g y - m y := by
    rcases le_total (a y) (g y) with k | k
    · simp [m, min_eq_left k, max_eq_right (sub_nonneg.mpr k)]
    · simp [m, min_eq_right k, max_eq_left (sub_nonpos.mpr k)]
  simp_rw [he, sum_sub_distrib]
  linarith only [h]

theorem After.mix_le (ht : After P a t) (hu : After P g u) {p q w : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hw : After P (fun y => p * a y + q * g y) w) :
    w ≤ p * t + q * u :=
  (hw _).mp (((ht t).mpr le_rfl).mix ((hu u).mpr le_rfl) hp hq hpq)

end Transfers

section Projection

/-- Interpolate inside a coordinate box. The lower endpoint also covers
the degenerate box, so the division is only used with positive denominator. -/
theorem interpolate_mass (hag : ∀ y, a y ≤ g y)
    (ha : (∑ y, a y) ≤ b) (hg : b ≤ ∑ y, g y) :
    ∃ m : Y → ℝ, (∑ y, m y) = b ∧ (∀ y, a y ≤ m y) ∧ ∀ y, m y ≤ g y := by
  rcases ha.eq_or_lt with he | hl
  · exact ⟨a, he, fun _ => le_rfl, hag⟩
  let d := (∑ y, g y) - ∑ y, a y
  have hd : 0 < d := sub_pos.mpr (hl.trans_le hg)
  let q := (b - ∑ y, a y) / d
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr ha) hd.le
  have hq' : q ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hg _)
  refine ⟨fun y => a y + q * (g y - a y), ?_, ?_, ?_⟩
  · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    have he : q * d = b - ∑ y, a y := div_mul_cancel₀ _ hd.ne'
    change (∑ y, a y) + q * d = b
    rw [he, add_sub_cancel]
  · intro y
    exact le_add_of_nonneg_right (mul_nonneg hq (sub_nonneg.mpr (hag y)))
  · intro y
    dsimp only
    linarith only [mul_le_mul_of_nonneg_right hq' (sub_nonneg.mpr (hag y))]

theorem Frontier.attainsMass (ht : Frontier P b t) :
    ∃ m : Y → ℝ, (∑ y, m y) = b ∧ Reserve P m t :=
  (ht t).mpr le_rfl

theorem Frontier.massRange (ht : Frontier P b t) (hg : FloorLaw P g) :
    0 ≤ b ∧ b ≤ ∑ y, g y := by
  obtain ⟨m, rfl, hm⟩ := ht.attainsMass
  exact ⟨sum_nonneg fun y _ => hm.1 y, sum_le_sum fun y _ => hm.le_floor hg y⟩

/-- Projection preserves the two slopes because each minimizing witness
can be adjusted inside its own order interval. -/
theorem Frontier.massBounds (ht : Frontier P b t) (hu : Frontier P c u)
    (hg : FloorLaw P g) (hbc : b ≤ c) : t ≤ u ∧ u ≤ t + c - b := by
  obtain ⟨a, ha, hx⟩ := ht.attainsMass
  obtain ⟨m, hm, hz⟩ := hu.attainsMass
  constructor
  · obtain ⟨n, hn, hn0, hnm⟩ := interpolate_mass (a := 0) hz.1
      (by simpa using (ht.massRange hg).1) (hbc.trans hm.ge)
    exact (ht _).mp ⟨n, hn, hz.lowerMass hn0 hnm⟩
  · obtain ⟨n, hn, han, hng⟩ := interpolate_mass (hx.le_floor hg)
      (ha.le.trans hbc) (hu.massRange hg).2
    have h := hx.raiseMass han (fun i j y => (hng y).trans (hg.2.1 i j y))
    rw [ha, hn] at h
    exact (hu _).mp ⟨n, hn, h⟩

theorem Frontier.lipschitz (ht : Frontier P b t) (hu : Frontier P c u)
    (hg : FloorLaw P g) : |t - u| ≤ |b - c| := by
  rcases le_total b c with h | h
  · obtain ⟨h₁, h₂⟩ := ht.massBounds hu hg h
    rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [h₂]
  · obtain ⟨h₁, h₂⟩ := hu.massBounds ht hg h
    rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [h₂]

theorem Frontier.mix_le (ht : Frontier P b t) (hu : Frontier P c u)
    {p q w : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hw : Frontier P (p * b + q * c) w) : w ≤ p * t + q * u := by
  obtain ⟨a, ha, hx⟩ := ht.attainsMass
  obtain ⟨m, hm, hz⟩ := hu.attainsMass
  refine (hw _).mp ⟨_, ?_, hx.mix hz hp hq hpq⟩
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ha, hm]

theorem frontier_zero_iff_after : Frontier P 0 t ↔ After P 0 t := by
  have he (x : ℝ) :
      (∃ m : Y → ℝ, (∑ y, m y) = 0 ∧ Reserve P m x) ↔ Reserve P 0 x := by
    constructor
    · rintro ⟨m, _, hx⟩
      exact hx.lowerMass (fun _ => le_rfl) hx.1
    · exact fun hx => ⟨0, by simp, hx⟩
  exact ⟨fun h x => (he x).symm.trans (h x), fun h x => (he x).trans (h x)⟩

theorem frontier_floor_iff_after (hg : FloorLaw P g) :
    Frontier P (∑ y, g y) u ↔ After P g u := by
  have he (x : ℝ) :
      (∃ m : Y → ℝ, (∑ y, m y) = ∑ y, g y ∧ Reserve P m x) ↔ Reserve P g x := by
    constructor
    · rintro ⟨m, hm, hx⟩
      have h := hx.raiseMass (hx.le_floor hg) hg.2.1
      rwa [hm, add_sub_cancel_right] at h
    · exact fun hx => ⟨g, rfl, hx⟩
  exact ⟨fun h x => (he x).symm.trans (h x), fun h x => (he x).trans (h x)⟩

/-- Equation (2), with a real mass parameter and an arbitrary finite answer set. -/
theorem Frontier.envelope (hg : FloorLaw P g) (hh : 0 < ∑ y, g y)
    (ht : After P 0 t) (hu : After P g u) (hx : Frontier P b x) :
    max t (u - (∑ y, g y) + b) ≤ x ∧
      x ≤ t + (u - t) * b / (∑ y, g y) := by
  have h0 := frontier_zero_iff_after.mpr ht
  have h1 := (frontier_floor_iff_after hg).mpr hu
  obtain ⟨hb, hb'⟩ := hx.massRange hg
  constructor
  · exact max_le (h0.massBounds hx hg hb).1 (by linarith only [(hx.massBounds h1 hg hb').2])
  · let q := b / ∑ y, g y
    have hq : 0 ≤ q := div_nonneg hb hh.le
    have hq' : 0 ≤ 1 - q := sub_nonneg.mpr ((div_le_one hh).mpr hb')
    have he : (1 - q) * 0 + q * (∑ y, g y) = b := by
      rw [mul_zero, zero_add]
      exact div_mul_cancel₀ _ hh.ne'
    have hf : Frontier P ((1 - q) * 0 + q * (∑ y, g y)) x := he.symm ▸ hx
    have h := h0.mix_le h1 hq' hq (sub_add_cancel 1 q) hf
    calc
      x ≤ _ := h
      _ = _ := by dsimp only [q]; ring

/-- Equality in the unit-slope endpoint bound forces the whole curve.
The last identity gives the cost variation for arbitrary tariffs. -/
theorem Frontier.saturated (hg : FloorLaw P g) (ht : After P 0 t)
    (hu : After P g (t + ∑ y, g y)) (hx : Frontier P b x) :
    x = t + b ∧ 1 - b + x = 1 + t ∧
    ∀ c₁ c₂ : ℝ, c₁ * (1 - b) + c₂ * x = c₁ + c₂ * t + (c₂ - c₁) * b := by
  have h0 := frontier_zero_iff_after.mpr ht
  have h1 := (frontier_floor_iff_after hg).mpr hu
  obtain ⟨hb, hb'⟩ := hx.massRange hg
  have he : x = t + b := by
    linarith only [(h0.massBounds hx hg hb).2, (hx.massBounds h1 hg hb').2]
  rw [he]
  exact ⟨rfl, by ring, fun _ _ => by ring⟩

end Projection

section Attainment

variable [Nonempty I] [Nonempty J]

theorem Reserve.cap_nonneg (hx : Reserve P a x) (hr : ∀ i j, ∑ y, P i j y = 1) :
    0 ≤ x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨_, r, s, _, _, hc, hl⟩ := hx
  have h := sum_le_sum (s := univ) (fun y _ => hc y i j)
  rw [sum_sub_distrib, hr] at h
  linarith only [hl i j, h]

theorem FloorLaw.total_le_one (hg : FloorLaw P g) (hr : ∀ i j, ∑ y, P i j y = 1) :
    (∑ y, g y) ≤ 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j⟩ := ‹Nonempty J›
  exact (sum_le_sum fun y _ => hg.2.1 i j y).trans_eq (hr i j)

/-- The endpoint inequalities from (1) independent of answer count.
The argument includes the full immediate mass case h = 1. -/
theorem endpoint_bounds (hr : ∀ i j, ∑ y, P i j y = 1) (hg : FloorLaw P g)
    (ht : After P 0 t) (hu : After P g u) :
    0 ≤ (∑ y, g y) ∧ (∑ y, g y) ≤ 1 ∧ 0 ≤ t ∧ t ≤ u ∧
    u ≤ min (1 - ∑ y, g y) (t + ∑ y, g y) := by
  obtain ⟨h, h'⟩ := ht.massBounds hu hg.1
  refine ⟨sum_nonneg fun y _ => hg.1 y, hg.total_le_one hr,
    ((ht t).mpr le_rfl).cap_nonneg hr, h, le_min ?_ ?_⟩
  · exact (hu _).mp (reserve_no_singles hg.1 hg.2.1)
  · simpa using h'

private abbrev Witness (I J Y : Type) :=
  ((Y → ℝ) × ℝ) × ((Y → I → ℝ) × (Y → J → ℝ))

/-- The cap and all masses lie in the unit box when we search below one.
Nonnegativity is part of this box. The remaining constraints are closed. -/
private def certificates (P : I → J → Y → ℝ) : Set (Witness I J Y) :=
  Set.Icc 0 1 ∩ {w |
    (∀ y i j, w.2.1 y i + w.2.2 y j ≤ P i j y - w.1.1 y) ∧
    ∀ i j, 1 - w.1.2 ≤ (∑ y, w.1.1 y) + ∑ y, (w.2.1 y i + w.2.2 y j)}

private theorem certificates_compact (P : I → J → Y → ℝ) :
    IsCompact (certificates P) := by
  have ha (y : Y) : Continuous (fun w : Witness I J Y => w.1.1 y) :=
    (continuous_apply y).comp continuous_fst.fst
  have h (y : Y) (i : I) (j : J) :
      Continuous (fun w : Witness I J Y => w.2.1 y i + w.2.2 y j) :=
    ((continuous_apply i).comp ((continuous_apply y).comp continuous_snd.fst)).add
      ((continuous_apply j).comp ((continuous_apply y).comp continuous_snd.snd))
  unfold certificates
  apply isCompact_Icc.inter_right
  simp only [Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun y => isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_le (h y i j) (continuous_const.sub (ha y))
  · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_le (continuous_const.sub continuous_fst.snd)
      ((continuous_finset_sum _ fun y _ => ha y).add
        (continuous_finset_sum _ fun y _ => h y i j))

/-- Compactness after projecting away the two arrays of potentials. The upper
cutoff is essential here: `Reserve` itself accepts arbitrarily large caps. -/
theorem compact_reserve_caps (hr : ∀ i j, ∑ y, P i j y = 1) :
    IsCompact {w : (Y → ℝ) × ℝ | Reserve P w.1 w.2 ∧ w.2 ≤ 1} := by
  have he : {w : (Y → ℝ) × ℝ | Reserve P w.1 w.2 ∧ w.2 ≤ 1} =
      Prod.fst '' certificates P := by
    ext ⟨a, x⟩
    constructor
    · rintro ⟨hx, hx'⟩
      have h0 := hx.cap_nonneg hr
      obtain ⟨ha, r, s, hr', hs, hc, hl⟩ := hx
      obtain ⟨i₀⟩ := ‹Nonempty I›
      obtain ⟨j₀⟩ := ‹Nonempty J›
      have bound (y : Y) (i : I) (j : J) : a y + (r y i + s y j) ≤ 1 := by
        have hp (z : Y) : 0 ≤ P i j z :=
          (ha z).trans (sub_nonneg.mp ((add_nonneg (hr' z i) (hs z j)).trans (hc z i j)))
        have hy := single_le_sum (f := P i j) (fun z _ => hp z) (mem_univ y)
        rw [hr] at hy
        exact (add_le_of_le_sub_left (hc y i j)).trans hy
      refine ⟨((a, x), r, s), ⟨⟨⟨⟨ha, h0⟩, hr', hs⟩, ?_⟩, hc, hl⟩, rfl⟩
      refine ⟨⟨?_, hx'⟩, ?_, ?_⟩
      · change ∀ y, a y ≤ 1
        intro y
        linarith only [bound y i₀ j₀, hr' y i₀, hs y j₀]
      · change ∀ y i, r y i ≤ 1
        intro y i
        linarith only [bound y i j₀, ha y, hs y j₀]
      · change ∀ y j, s y j ≤ 1
        intro y j
        linarith only [bound y i₀ j, ha y, hr' y i₀]
    · rintro ⟨⟨⟨m, z⟩, r, s⟩, ⟨⟨lo, hi⟩, hc, hl⟩, he⟩
      change (m, z) = (a, x) at he
      cases he
      exact ⟨⟨lo.1.1, r, s, lo.2.1, lo.2.2, hc, hl⟩, hi.1.2⟩
  rw [he]
  exact (certificates_compact P).image continuous_fst

/-- A closed restriction on immediate answers has a minimum whenever
it contains one legal subdistribution. Caps above one cannot improve it. -/
theorem reserve_min_on (hr : ∀ i j, ∑ y, P i j y = 1)
    {K : Set (Y → ℝ)} (hK : IsClosed K) (haK : a ∈ K)
    (ha : ∀ y, 0 ≤ a y) (hp : ∀ i j y, a y ≤ P i j y) :
    ∃ t : ℝ, ∀ x : ℝ, (∃ m ∈ K, Reserve P m x) ↔ t ≤ x := by
  let S := {w : (Y → ℝ) × ℝ | Reserve P w.1 w.2 ∧ w.2 ≤ 1} ∩ Prod.fst ⁻¹' K
  have hs : IsCompact S := (compact_reserve_caps hr).inter_right (hK.preimage continuous_fst)
  have hn : S.Nonempty := ⟨(a, 1 - ∑ y, a y), ⟨reserve_no_singles ha hp,
    sub_le_self _ (sum_nonneg fun y _ => ha y)⟩, haK⟩
  obtain ⟨⟨m, t⟩, ⟨⟨ht, ht1⟩, hm⟩, hmin⟩ :=
    hs.exists_isMinOn hn (continuous_snd.continuousOn)
  refine ⟨t, fun x => ⟨?_, fun h => ⟨m, hm, ht.relaxCap h⟩⟩⟩
  rintro ⟨n, hnK, hx⟩
  rcases le_total x 1 with h | h
  · exact hmin (show (n, x) ∈ S from ⟨⟨hx, h⟩, hnK⟩)
  · exact ht1.trans h

theorem after_of_box (hr : ∀ i j, ∑ y, P i j y = 1)
    (ha : ∀ y, 0 ≤ a y) (hp : ∀ i j y, a y ≤ P i j y) :
    ∃ t, After P a t := by
  obtain ⟨t, h⟩ := reserve_min_on hr (K := {a}) isClosed_singleton rfl ha hp
  exact ⟨t, fun x => by simpa using h x⟩

/-- Exact domain, including both endpoints and a possibly zero floor. -/
theorem frontier_exists_iff (hr : ∀ i j, ∑ y, P i j y = 1) (hg : FloorLaw P g) :
    (∃ t, Frontier P b t) ↔ 0 ≤ b ∧ b ≤ ∑ y, g y := by
  constructor
  · rintro ⟨t, ht⟩
    exact ht.massRange hg
  · rintro ⟨hb, hb'⟩
    obtain ⟨m, hm, hm0, hmg⟩ := interpolate_mass (a := 0) hg.1 (by simpa using hb) hb'
    have hc : IsClosed {n : Y → ℝ | (∑ y, n y) = b} :=
      isClosed_eq (continuous_finset_sum _ fun y _ => continuous_apply y) continuous_const
    exact reserve_min_on hr hc hm hm0 (fun i j y => (hmg y).trans (hg.2.1 i j y))

end Attainment

/-- The optimizing vector exists and itself has threshold t. Conversely
every other threshold on the same slice is at least t. -/
theorem Frontier.minimizes_after (ht : Frontier P b t) :
    (∃ m : Y → ℝ, (∑ y, m y) = b ∧ After P m t) ∧
    ∀ n : Y → ℝ, (∑ y, n y) = b → ∀ z, After P n z → t ≤ z := by
  obtain ⟨m, hm, hx⟩ := ht.attainsMass
  exact ⟨⟨m, hm, fun x => ⟨fun h => (ht x).mp ⟨m, hm, h⟩, hx.relaxCap⟩⟩,
    fun n hn z hz => (ht z).mp ⟨n, hn, (hz z).mpr le_rfl⟩⟩

theorem Frontier.unique_value (ht : Frontier P b t) (hu : Frontier P b u) : t = u :=
  le_antisymm ((ht _).mp hu.attainsMass) ((hu _).mp ht.attainsMass)

section PrivateTrees

open SquareFlow
variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- The projection fixes the *actual* root probability and minimizes
the maximum probability of the second read, with an attaining draw. -/
theorem frontier_iff_tree_min (hr : ∀ i j, ∑ y, P i j y = 1) :
    Frontier P b t ↔ IsLeast {z | ∃ D : Draw (Tree I J Y), Returns P D ∧
      (∑ y, zeroMass D y) = b ∧ worstInput (twice D) = z} t := by
  constructor
  · intro ht
    have lower (D : Draw (Tree I J Y)) (hd : Returns P D)
        (hb : (∑ y, zeroMass D y) = b) : t ≤ worstInput (twice D) :=
      (ht _).mp ⟨_, hb, Returns.reserve hd ((worstInput_le_iff _ _).mp le_rfl)⟩
    obtain ⟨m, hm, hx⟩ := ht.attainsMass
    obtain ⟨D, hd, hD, h⟩ := (reserve_tape_iff hr _ _).mp hx
    have hb : (∑ y, zeroMass D y) = b := by rw [hD, hm]
    refine ⟨⟨D, hd, hb, le_antisymm ((worstInput_le_iff _ _).mpr h) (lower D hd hb)⟩, ?_⟩
    rintro _ ⟨E, he, he', rfl⟩
    exact lower E he he'
  · rintro ⟨⟨D, hd, hb, rfl⟩, hmin⟩ x
    constructor
    · rintro ⟨m, hm, hx⟩
      obtain ⟨E, he, hE, h⟩ := (reserve_tape_iff hr _ _).mp hx
      exact (hmin (show worstInput (twice E) ∈ _ from
        ⟨E, he, by rw [hE, hm], rfl⟩)).trans ((worstInput_le_iff _ _).mpr h)
    · exact fun h => ⟨_, hb, Returns.reserve hd ((worstInput_le_iff _ _).mp h)⟩

/-- Charge a realized path. A root answer costs zero. Each other path
pays the first tariff and pays the second tariff only if it continues. -/
def pathCost (c₁ c₂ : ℝ) (i : I) (j : J) (T : Tree I J Y) : ℝ :=
  Sum.elim (fun _ => 0) (fun _ => c₁ + c₂ * readAgain (T.run i j)) T.first

theorem mean_pathCost (D : Draw (Tree I J Y)) (c₁ c₂ : ℝ) (i : I) (j : J) :
    D.mean (pathCost c₁ c₂ i j) =
      c₁ * (1 - ∑ y, zeroMass D y) + c₂ * twice D i j := by
  have h (T : Tree I J Y) : pathCost c₁ c₂ i j T =
      c₁ * (1 - ∑ y, atRoot y T.first) + c₂ * readAgain (T.run i j) := by
    rcases hf : T.first with z | f
    · have hh : (∑ y, hit y z) = 1 := delivered_sum (false, z)
      simp [pathCost, hf, Tree.run, atRoot, hh, readAgain]
    · simp [pathCost, hf, atRoot]
  unfold zeroMass twice
  rw [D.mean_sum (fun T y => atRoot y T.first), ← D.mean_const 1]
  unfold Draw.mean
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [h]
  ring

def worstExpected (D : Draw (Tree I J Y)) (c₁ c₂ : ℝ) : ℝ :=
  worstInput (fun i j => D.mean (pathCost c₁ c₂ i j))

theorem worstExpected_eq (D : Draw (Tree I J Y)) (c₁ : ℝ) {c₂ : ℝ} (h₂ : 0 ≤ c₂) :
    worstExpected D c₁ c₂ =
      c₁ * (1 - ∑ y, zeroMass D y) + c₂ * worstInput (twice D) := by
  apply le_antisymm
  · apply (worstInput_le_iff _ _).mpr
    intro i j
    rw [mean_pathCost]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      ((worstInput_le_iff _ _).mp (le_refl (worstInput (twice D))) i j) h₂) _
  · obtain ⟨i, j, he⟩ := worstInput_attained (twice D)
    rw [he, ← mean_pathCost]
    exact (worstInput_le_iff _ _).mp (le_refl (worstExpected D c₁ c₂)) i j

/-- A fixed-mass optimum for the second read also minimizes the cost on
that slice whenever the second tariff is nonnegative. -/
theorem Frontier.cost_on_slice (ht : Frontier P b t) (hr : ∀ i j, ∑ y, P i j y = 1)
    (c₁ : ℝ) {c₂ : ℝ} (h₂ : 0 ≤ c₂) :
    IsLeast {z | ∃ D : Draw (Tree I J Y), Returns P D ∧
      (∑ y, zeroMass D y) = b ∧ worstExpected D c₁ c₂ = z}
      (c₁ * (1 - b) + c₂ * t) := by
  obtain ⟨⟨D, hd, hb, ht'⟩, hmin⟩ := (frontier_iff_tree_min hr).mp ht
  refine ⟨⟨D, hd, hb, by rw [worstExpected_eq D c₁ h₂, hb, ht']⟩, ?_⟩
  rintro _ ⟨E, he, he', rfl⟩
  rw [worstExpected_eq E c₁ h₂, he']
  have hl : t ≤ worstInput (twice E) := hmin ⟨E, he, he', rfl⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_left hl h₂) _

/-- For any draw, moving all the way to the floor adds at most the
probability of a saved first read to the second-read probability. -/
theorem After.greedy_cost (hu : After P g u) (hg : FloorLaw P g)
    (hr : ∀ i j, ∑ y, P i j y = 1) {c₁ c₂ : ℝ} (h₂ : 0 ≤ c₂) (hc : c₂ ≤ c₁) :
    IsLeast {z | ∃ D : Draw (Tree I J Y), Returns P D ∧ worstExpected D c₁ c₂ = z}
      (c₁ * (1 - ∑ y, g y) + c₂ * u) := by
  have hf := (frontier_floor_iff_after hg).mpr hu
  obtain ⟨D, hd, _, hv⟩ := (hf.cost_on_slice hr c₁ h₂).1
  refine ⟨⟨D, hd, hv⟩, ?_⟩
  rintro _ ⟨E, he, rfl⟩
  have hx : Reserve P (zeroMass E) (worstInput (twice E)) :=
    Returns.reserve he ((worstInput_le_iff _ _).mp le_rfl)
  have hle := hx.le_floor hg
  have hmass := sum_le_sum (s := univ) (fun y _ => hle y)
  have hcap := (hu _).mp (hx.raiseMass hle hg.2.1)
  rw [worstExpected_eq E c₁ h₂]
  linarith only [mul_le_mul_of_nonneg_left hcap h₂,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hmass)]

/-- Equation (3) for actual finite private draws, without assuming the
existence of either an optimal reserve or an optimal sampler. -/
theorem unit_read_minimum (hr : ∀ i j, ∑ y, P i j y = 1) (hg : FloorLaw P g) :
    ∃ u, After P g u ∧
      IsLeast {z | ∃ D : Draw (Tree I J Y), Returns P D ∧ worstExpected D 1 1 = z}
        (1 - (∑ y, g y) + u) := by
  obtain ⟨u, hu⟩ := after_of_box hr hg.1 hg.2.1
  refine ⟨u, hu, ?_⟩
  simpa only [one_mul] using hu.greedy_cost hg hr (c₁ := 1) zero_le_one le_rfl

/-- The minimum over masses is itself attained, even when the second tariff
is higher. Project the minimizer of the compact cap problem to its slice. -/
theorem weighted_read_minimum (hr : ∀ i j, ∑ y, P i j y = 1) (hg : FloorLaw P g)
    (c₁ : ℝ) {c₂ : ℝ} (h₂ : 0 ≤ c₂) :
    ∃ b t, Frontier P b t ∧
      IsLeast {z | ∃ D : Draw (Tree I J Y), Returns P D ∧ worstExpected D c₁ c₂ = z}
        (c₁ * (1 - b) + c₂ * t) := by
  let f := fun w : (Y → ℝ) × ℝ => c₁ * (1 - ∑ y, w.1 y) + c₂ * w.2
  have hf : Continuous f := continuous_const.mul (continuous_const.sub
    (continuous_finset_sum _ fun y _ => (continuous_apply y).comp continuous_fst)) |>.add
      (continuous_const.mul continuous_snd)
  have hn : {w : (Y → ℝ) × ℝ | Reserve P w.1 w.2 ∧ w.2 ≤ 1}.Nonempty :=
    ⟨(g, 1 - ∑ y, g y), reserve_no_singles hg.1 hg.2.1,
      sub_le_self _ (sum_nonneg fun y _ => hg.1 y)⟩
  obtain ⟨⟨m, x⟩, ⟨hx, _⟩, hmin⟩ := (compact_reserve_caps hr).exists_isMinOn hn hf.continuousOn
  obtain ⟨t, ht⟩ := (frontier_exists_iff hr hg (b := ∑ y, m y)).mpr
    ⟨sum_nonneg fun y _ => hx.1 y, sum_le_sum fun y _ => hx.le_floor hg y⟩
  have ht' : t ≤ x := (ht _).mp ⟨m, rfl, hx⟩
  obtain ⟨D, hd, _, hv⟩ := (ht.cost_on_slice hr c₁ h₂).1
  refine ⟨_, t, ht, ⟨D, hd, hv⟩, ?_⟩
  rintro _ ⟨E, he, rfl⟩
  have hz : Reserve P (zeroMass E) (worstInput (twice E)) :=
    Returns.reserve he ((worstInput_le_iff _ _).mp le_rfl)
  have hz1 : worstInput (twice E) ≤ 1 := by
    apply (worstInput_le_iff _ _).mpr
    intro i j
    unfold twice
    rw [← E.mean_const 1]
    apply E.mean_mono
    intro T
    unfold readAgain
    split <;> norm_num
  rw [worstExpected_eq E c₁ h₂]
  have hl : f (m, x) ≤ f (zeroMass E, worstInput (twice E)) := hmin ⟨hz, hz1⟩
  exact (add_le_add_left (mul_le_mul_of_nonneg_left ht' h₂) _).trans hl

end PrivateTrees

/-!
## A strictly positive test for the projection

One corner moves mass w from true to false. The other three cells
agree. The fixed-vector price depends on the immediate false mass even
when the total is held fixed.
-/
namespace BinaryCorner
variable {d e w : ℝ}

def pairMass (d e : ℝ) (y : Bool) : ℝ := if y then e else d

def table (d e w : ℝ) (i j : Bool) : Bool → ℝ :=
  if i || j then pairMass d (e + w) else pairMass (d + w) e

theorem normalized (hm : d + e + w = 1) (i j : Bool) :
    ∑ y, table d e w i j y = 1 := by
  cases i <;> cases j <;> simp [Fintype.sum_bool, table, pairMass] <;> linarith

theorem floor_law (hd : 0 ≤ d) (he : 0 ≤ e) (hw : 0 ≤ w) :
    FloorLaw (table d e w) (pairMass d e) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | _) <;> assumption
  · rintro (_ | _) (_ | _) (_ | _) <;> simp [table, pairMass, hw]
  · rintro (_ | _)
    · exact ⟨true, true, rfl⟩
    · exact ⟨false, false, rfl⟩

/-- The off-diagonal cells bound the first term. The exceptional corner
bounds the second. A symmetric row and column allocation meets both. -/
theorem fixed_vector (hm : d + e + w = 1) (hw : 0 ≤ w)
    {m : Bool → ℝ} (ha : ∀ y, 0 ≤ m y) (hf : m false ≤ d) (ht : m true ≤ e) :
    After (table d e w) m (max (w / 2) (w - d + m false)) := by
  intro x
  constructor
  · rintro ⟨_, r, s, hr, hs, hc, hl⟩
    have h00 : r true false + s true false ≤ e - m true := hc true false false
    have h11 : r true true + s true true ≤ e + w - m true := hc true true true
    have h01 : r false false + s false true ≤ d - m false := hc false false true
    have h10 : r false true + s false false ≤ d - m false := hc false true false
    simp only [Fintype.sum_bool] at hl
    apply max_le
    · linarith only [hm, hl false true, hl true false, h00, h11, h01, h10]
    · linarith only [hm, hl false false, h00, h01, h10, hr false true, hs false true]
  · intro hx
    let k := min (d - m false) (w / 2)
    have hk : 0 ≤ k := le_min (sub_nonneg.mpr hf) (by linarith only [hw])
    have hkf : k ≤ d - m false := min_le_left _ _
    have hkw : k ≤ w / 2 := min_le_right _ _
    have hkx : w - x ≤ k := by
      obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp hx
      exact le_min (by linarith only [hx₂]) (by linarith only [hx₁])
    let r := fun y i : Bool =>
      if y then (e - m true) / 2 + (if i then k else 0)
      else (d - m false + (if i then -k else k)) / 2
    have hr (y i : Bool) : 0 ≤ r y i := by
      cases y <;> cases i <;> simp [r] <;> linarith only [hf, ht, hk, hkf]
    refine ⟨ha, r, r, hr, hr, ?_, ?_⟩
    · rintro (_ | _) (_ | _) (_ | _) <;>
        simp [table, pairMass, r] <;> linarith only [hw, hk, hkw]
    · rintro (_ | _) (_ | _) <;>
        simp [Fintype.sum_bool, r] <;> linarith only [hm, hkx]

/-- Reserve true answers first. This realizes the lower envelope in (2)
for all masses on the same table, including both endpoints. -/
theorem projected (hm : d + e + w = 1) (hd : 0 ≤ d) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hb : 0 ≤ b) (hb' : b ≤ d + e) :
    Frontier (table d e w) b (max (max (w / 2) (w - d)) (w - (d + e) + b)) := by
  intro x
  constructor
  · rintro ⟨m, hsum, hx⟩
    have hbox := hx.le_floor (floor_law hd he hw)
    have hf : m false ≤ d := hbox false
    have ht : m true ≤ e := hbox true
    have h := (fixed_vector hm hw hx.1 hf ht x).mp hx
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp h
    rw [Fintype.sum_bool] at hsum
    exact max_le (max_le h₁ (by linarith only [h₂, hx.1 false]))
      (by linarith only [ht, hsum, h₂])
  · intro hx
    let f := max 0 (b - e)
    have hf : f ≤ d := max_le hd (by linarith only [hb'])
    have hf' : f ≤ b := max_le hb (sub_le_self _ he)
    have ht : b - f ≤ e := by linarith only [show b - e ≤ f from le_max_right _ _]
    let m := pairMass f (b - f)
    have ha : ∀ y, 0 ≤ m y := by
      rintro (_ | _)
      · exact le_max_left _ _
      · exact sub_nonneg.mpr hf'
    refine ⟨m, ?_, (fixed_vector hm hw ha hf ht x).mpr ?_⟩
    · exact (Fintype.sum_bool m).trans (sub_add_cancel b f)
    · obtain ⟨h₁, h₂⟩ := max_le_iff.mp hx
      obtain ⟨h₃, h₄⟩ := max_le_iff.mp h₁
      refine max_le h₃ ?_
      change w - d + max 0 (b - e) ≤ x
      rw [← le_sub_iff_add_le']
      exact max_le (by linarith only [h₄]) (by linarith only [h₂])

/-- With d = e > 0 and 2d ≤ w, swapping the reserved answer changes
the price by d at fixed mass d. The chord from zero to 2d is strict there. -/
theorem positive_gap (hm : d + d + w = 1) (hd : 0 < d) (hw : 2 * d ≤ w) :
    (∀ i j y, d ≤ table d d w i j y) ∧
    (∑ y, pairMass 0 d y) = d ∧ (∑ y, pairMass d 0 y) = d ∧
    After (table d d w) (pairMass 0 d) (w - d) ∧
    After (table d d w) (pairMass d 0) w ∧
    Frontier (table d d w) 0 (w - d) ∧
    Frontier (table d d w) d (w - d) ∧
    Frontier (table d d w) (d + d) w ∧
    w - d < (w - d) + (w - (w - d)) * d / (d + d) := by
  have hw' : 0 ≤ w := by linarith
  have hg := floor_law hd.le hd.le hw'
  have hmax : max (w / 2) (w - d) = w - d := max_eq_right (by linarith)
  have hF {b : ℝ} := projected (b := b) hm hd.le hd.le hw'
  refine ⟨fun i j y => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases y
    · exact hg.2.1 i j false
    · exact hg.2.1 i j true
  · simp [Fintype.sum_bool, pairMass]
  · simp [Fintype.sum_bool, pairMass]
  · have ha : ∀ y, 0 ≤ pairMass 0 d y := by rintro (_ | _) <;> simp [pairMass, hd.le]
    have h := fixed_vector hm hw' ha hd.le le_rfl
    change After _ _ (max (w / 2) (w - d + 0)) at h
    rwa [add_zero, hmax] at h
  · have ha : ∀ y, 0 ≤ pairMass d 0 y := by rintro (_ | _) <;> simp [pairMass, hd.le]
    have h := fixed_vector hm hw' ha le_rfl hd.le
    change After _ _ (max (w / 2) (w - d + d)) at h
    rwa [sub_add_cancel, max_eq_right (by linarith : w / 2 ≤ w)] at h
  · have h := hF (b := 0) le_rfl (by linarith)
    rwa [hmax, max_eq_left (by linarith : w - (d + d) + 0 ≤ w - d)] at h
  · have h := hF hd.le (by linarith)
    rwa [hmax, max_eq_left (by linarith : w - (d + d) + d ≤ w - d)] at h
  · have h := hF (add_pos hd hd).le le_rfl
    rwa [hmax, sub_add_cancel, max_eq_right (sub_le_self w hd.le)] at h
  · exact lt_add_of_pos_right _ (div_pos (mul_pos (by linarith) hd) (add_pos hd hd))

end BinaryCorner

/- Dependency audit of the transfer, optimization and operational results. -/
#print axioms Matched.Reserve.raiseMass
#print axioms Matched.Reserve.lowerMass
#print axioms Matched.Reserve.mix
#print axioms Matched.After.massBounds
#print axioms Matched.After.positive_part_bound
#print axioms Matched.After.mix_le
#print axioms Matched.Frontier.massBounds
#print axioms Matched.Frontier.lipschitz
#print axioms Matched.Frontier.mix_le
#print axioms Matched.Frontier.envelope
#print axioms Matched.Frontier.saturated
#print axioms Matched.endpoint_bounds
#print axioms Matched.compact_reserve_caps
#print axioms Matched.reserve_min_on
#print axioms Matched.after_of_box
#print axioms Matched.frontier_exists_iff
#print axioms Matched.Frontier.minimizes_after
#print axioms Matched.reserve_tape_iff
#print axioms Matched.frontier_iff_tree_min
#print axioms Matched.mean_pathCost
#print axioms Matched.worstExpected_eq
#print axioms Matched.Frontier.cost_on_slice
#print axioms Matched.After.greedy_cost
#print axioms Matched.unit_read_minimum
#print axioms Matched.weighted_read_minimum
#print axioms Matched.BinaryCorner.fixed_vector
#print axioms Matched.BinaryCorner.projected
#print axioms Matched.BinaryCorner.positive_gap

end Matched
