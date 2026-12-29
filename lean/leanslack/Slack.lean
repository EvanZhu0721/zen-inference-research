import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal early commitment under erasure

This file starts at (3) of `monograph/derivations/commitment.md`.
The two positive parts respond to disjoint sets of coordinates. We first give
a budget split for two affine constraints, then realize it inside the box of
class masses. No endpoint requires a continuity argument.
-/

open Finset

noncomputable section

namespace Erasure

variable {Y : Type} [Fintype Y] {e r : ℝ} {m c a : Y → ℝ}

/-- The fixed-commitment price (3). -/
def price (e : ℝ) (m c a : Y → ℝ) : ℝ :=
  max (∑ y, max (e * a y - c y) 0)
    (e - (∑ y, c y) + ∑ y, max (c y - m y + (1 - e) * a y) 0)

/-- The four affine bounds in (1), with the constant bounds grouped together. -/
def frontier (e r : ℝ) (m c : Y → ℝ) : ℝ :=
  let M := ∑ y, m y
  let L := ∑ y, max (e * m y - c y) 0
  let G := e * (1 - M)
  let d := M - r
  let s := 1 - e
  max (max 0 (e - ∑ y, c y)) (max (L + e * G - e * s * d) (L + G - s * d))

namespace Slack

/-- Every intermediate mass fits into a finite nonnegative box, even an empty one. -/
theorem fill_box {w : Y → ℝ} {t : ℝ} (hw : ∀ y, 0 ≤ w y)
    (ht : 0 ≤ t) (htw : t ≤ ∑ y, w y) :
    ∃ x : Y → ℝ, (∀ y, 0 ≤ x y ∧ x y ≤ w y) ∧ (∑ y, x y) = t := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact ⟨fun _ => 0, fun y => ⟨le_rfl, hw y⟩, sum_const_zero⟩
  have hw' := ht'.trans_le htw
  refine ⟨fun y => (t / ∑ z, w z) * w y, fun y => ⟨?_, ?_⟩, ?_⟩
  · exact mul_nonneg (div_nonneg ht hw'.le) (hw y)
  · simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ((div_le_one hw').mpr htw) (hw y)
  · rw [← mul_sum, div_mul_cancel₀ _ hw'.ne']

/-- Eliminate the allocation variables for two simultaneous reductions.
Even if the right level R already meets the target, the entire budget
can bring the left level down to R. This is the role of hLR. -/
theorem split_budget {p q L R d h : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (hd : 0 ≤ d) (hLR : L ≤ R + p * d) :
    (∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = d ∧ L ≤ h + p * u ∧ R ≤ h + q * v) ↔
      L + p * (R - L) - p * q * d ≤ h ∧ R - q * d ≤ h := by
  constructor
  · rintro ⟨u, v, hu, _, rfl, hL, hR⟩
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hL hq, mul_le_mul_of_nonneg_left hR hp,
        congrArg (fun x => x * L) hpq, congrArg (fun x => x * h) hpq]
    · linarith only [hR, mul_nonneg hq hu]
  · rintro ⟨hmix, hright⟩
    rcases le_or_gt R h with hRh | hhR
    · exact ⟨d, 0, hd, le_rfl, add_zero d, hLR.trans (add_le_add_right hRh _),
        by simpa using hRh⟩
    -- Release exactly the amount needed on the right. Only this branch divides by q.
    have hq' : 0 < q := by
      rcases hq.eq_or_lt with h | h
      · rw [← h, zero_mul, sub_zero] at hright
        exact (hhR.not_le hright).elim
      · exact h
    let v := (R - h) / q
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hhR.le) hq
    have hvd : v ≤ d := (div_le_iff hq').mpr (by linarith only [hright])
    have hqv : q * v = R - h := mul_div_cancel₀ _ hq'.ne'
    refine ⟨d - v, v, sub_nonneg.mpr hvd, hv, sub_add_cancel d v, ?_, by linarith only [hqv]⟩
    apply le_of_mul_le_mul_left _ hq'
    linarith only [hmix, congrArg (fun x => p * x) hqv,
      congrArg (fun x => x * L) hpq, congrArg (fun x => x * h) hpq]

variable {p q : ℝ} {b δ : Y → ℝ}

/-- Total positive part at full commitment. -/
def height (b : Y → ℝ) : ℝ := ∑ y, max (b y) 0

/-- Total positive part after releasing slack δ at rate p. -/
def residual (p : ℝ) (b δ : Y → ℝ) : ℝ := ∑ y, max (b y - p * δ y) 0

theorem residual_nonneg (p : ℝ) (b δ : Y → ℝ) : 0 ≤ residual p b δ :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem residual_antitone (hp : 0 ≤ p) (b : Y → ℝ) :
    Antitone (residual p b) := by
  intro x z hxz
  exact sum_le_sum fun y _ => max_le_max
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (hxz y) hp) _) le_rfl

/-- Charge each decrease to a nonnegative allocation agreeing with δ
on the positive coordinates of b. The other coordinates need no charge. -/
theorem charge {x : Y → ℝ} (hp : 0 ≤ p) (hx : ∀ y, 0 ≤ x y)
    (hagrees : ∀ y, 0 < b y → x y = δ y) :
    height b ≤ residual p b δ + p * ∑ y, x y := by
  unfold height residual
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have h0 := add_nonneg (le_max_right (b y - p * δ y) 0) (mul_nonneg hp (hx y))
  refine max_le ?_ h0
  rcases le_or_gt (b y) 0 with hy | hy
  · exact hy.trans h0
  · rw [hagrees y hy]
    exact (sub_le_iff_le_add.mp (le_max_left _ _))

/-- Spend at most u units on a single side, using only coordinates with b > 0.
The bound b ≤ p m ensures that reducing a positive part all the way to zero
fits within the class. -/
theorem release {u h : ℝ} (hp : 0 ≤ p) (hm : ∀ y, 0 ≤ m y)
    (hbm : ∀ y, b y ≤ p * m y) (hu : 0 ≤ u) (hh : 0 ≤ h)
    (hgoal : height b ≤ h + p * u) :
    ∃ x : Y → ℝ, (∀ y, 0 ≤ x y ∧ x y ≤ m y ∧ (b y ≤ 0 → x y = 0)) ∧
      (∑ y, x y) ≤ u ∧ residual p b x ≤ h := by
  rcases le_or_gt (height b) h with hdone | hneed
  · exact ⟨fun _ => 0, fun y => ⟨le_rfl, hm y, fun _ => rfl⟩,
      by simpa using hu, by simpa [residual, height] using hdone⟩
  have hp' : 0 < p := by
    rcases hp.eq_or_lt with hz | hpos
    · rw [← hz, zero_mul, add_zero] at hgoal
      exact (hneed.not_le hgoal).elim
    · exact hpos
  let w (y : Y) := max (b y) 0 / p
  have hw (y) : 0 ≤ w y := div_nonneg (le_max_right _ _) hp
  have hwm (y) : w y ≤ m y := by
    apply (div_le_iff hp').mpr
    rw [mul_comm]
    exact max_le (hbm y) (mul_nonneg hp (hm y))
  have hwtotal : p * ∑ y, w y = height b := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_div_cancel₀ _ hp'.ne'
  have hcap : (height b - h) / p ≤ ∑ y, w y := by
    apply (div_le_iff hp').mpr
    rw [mul_comm, hwtotal]
    exact sub_le_self _ hh
  obtain ⟨x, hx, hsum⟩ := fill_box hw (div_nonneg (sub_nonneg.mpr hneed.le) hp) hcap
  have hxzero (y) (hy : b y ≤ 0) : x y = 0 := by
    apply le_antisymm _ (hx y).1
    simpa [w, max_eq_right hy] using (hx y).2
  have hexact : residual p b x + p * ∑ y, x y = height b := by
    unfold residual height
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rcases le_total (b y) 0 with hy | hy
    · simp [hxzero y hy]
    · have hxy := mul_le_mul_of_nonneg_left (hx y).2 hp
      change p * x y ≤ p * (max (b y) 0 / p) at hxy
      rw [mul_div_cancel₀ _ hp'.ne', max_eq_left hy] at hxy
      rw [max_eq_left (sub_nonneg.mpr hxy), sub_add_cancel, max_eq_left hy]
  refine ⟨x, fun y => ⟨(hx y).1, (hx y).2.trans (hwm y), hxzero y⟩, ?_, ?_⟩
  · rw [hsum]
    exact (div_le_iff hp').mpr (by linarith only [hgoal])
  · rw [hsum, mul_div_cancel₀ _ hp'.ne'] at hexact
    linarith only [hexact]

/-- A common upper bound for the two residuals is feasible exactly when
their floors are affordable and the available slack admits a scalar split.
Here A is the additive offset on the second side. The two rates may be zero. -/
theorem two_sides {A h : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : ∀ y, 0 ≤ m y)
    (hpos : ∀ y, b y ≤ p * m y) (hneg : ∀ y, -b y ≤ q * m y) (hr : 0 ≤ r) :
    (∃ a : Y → ℝ, (∀ y, 0 ≤ a y ∧ a y ≤ m y) ∧ (∑ y, a y) = r ∧
      max (residual p b (m - a)) (A + residual q (-b) (m - a)) ≤ h) ↔
    (0 ≤ h ∧ A ≤ h) ∧
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = (∑ y, m y) - r ∧
        height b ≤ h + p * u ∧ A + height (-b) ≤ h + q * v := by
  constructor
  · rintro ⟨a, ha, har, hab⟩
    obtain ⟨hL, hR⟩ := max_le_iff.mp hab
    let δ := m - a
    have hδ (y) : 0 ≤ δ y := sub_nonneg.mpr (ha y).2
    -- Every unit of slack is charged once, including ties at b = 0.
    let x (y) := if 0 < b y then δ y else 0
    let z (y) := if 0 < b y then 0 else δ y
    have hx (y) : 0 ≤ x y := by dsimp only [x]; split <;> simp [hδ]
    have hz (y) : 0 ≤ z y := by dsimp only [z]; split <;> simp [hδ]
    have hsum : (∑ y, x y) + (∑ y, z y) = (∑ y, m y) - r := by
      rw [← sum_add_distrib, ← har, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      dsimp only [x, z]
      split <;> simp [δ]
    have hcostL := charge (b := b) (δ := δ) hp hx (fun _ hy => if_pos hy)
    have hcostR := charge (b := -b) (δ := δ) hq hz (by
      intro y hy
      change 0 < -b y at hy
      exact if_neg (not_lt.mpr (neg_pos.mp hy).le))
    refine ⟨⟨(residual_nonneg _ _ _).trans hL,
        (le_add_of_nonneg_right (residual_nonneg _ _ _)).trans hR⟩,
      ∑ y, x y, ∑ y, z y, sum_nonneg (fun y _ => hx y),
      sum_nonneg (fun y _ => hz y), hsum, hcostL.trans (add_le_add_right hL _), ?_⟩
    change A + residual q (-b) δ ≤ h at hR
    linarith only [hcostR, hR]
  · rintro ⟨⟨hh, hA⟩, u, v, hu, hv, huv, hL, hR⟩
    obtain ⟨x, hx, hxu, hleft⟩ := release hp hm hpos hu hh hL
    obtain ⟨z, hz, hzv, hright⟩ := release (b := -b) hq hm hneg hv
      (sub_nonneg.mpr hA) (by linarith only [hR])
    -- The two releases have disjoint supports, so they fit jointly.
    have hfit (y) : x y + z y ≤ m y := by
      rcases le_total (b y) 0 with hy | hy
      · rw [(hx y).2.2 hy, zero_add]
        exact (hz y).2.1
      · rw [(hz y).2.2 (neg_nonpos.mpr hy), add_zero]
        exact (hx y).2.1
    -- Fill exactly r from the remaining capacities. Any additional slack helps.
    have hroom : r ≤ ∑ y, (m y - (x y + z y)) := by
      rw [sum_sub_distrib, sum_add_distrib]
      linarith only [hxu, hzv, huv]
    obtain ⟨a, ha, har⟩ := fill_box (fun y => sub_nonneg.mpr (hfit y)) hr hroom
    have hslack (y) : x y + z y ≤ m y - a y := by linarith only [(ha y).2]
    have hxa : x ≤ m - a :=
      fun y => (le_add_of_nonneg_right (hz y).1).trans (hslack y)
    have hza : z ≤ m - a :=
      fun y => (le_add_of_nonneg_left (hx y).1).trans (hslack y)
    refine ⟨a, fun y => ⟨(ha y).1, (ha y).2.trans
      (sub_le_self _ (add_nonneg (hx y).1 (hz y).1))⟩, har,
      max_le ((residual_antitone hp b hxa).trans hleft) ?_⟩
    exact add_le_of_le_sub_left ((residual_antitone hq (-b) hza).trans hright)

/-- Net signed mass is the difference of the two positive-part totals. -/
theorem height_sub (b : Y → ℝ) : height b - height (-b) = ∑ y, b y := by
  unfold height
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  change max (b y) 0 - max (-b y) 0 = b y
  rcases le_total (b y) 0 with hy | hy
  · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy), zero_sub, neg_neg]
  · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), sub_zero]

/-- Change variables in (3) without imposing sign assumptions. -/
theorem price_residual (e : ℝ) (m c a : Y → ℝ) :
    price e m c a =
      let b := fun y => e * m y - c y
      max (residual e b (m - a)) (e - (∑ y, c y) + residual (1 - e) (-b) (m - a)) := by
  simp only [price, residual, Pi.sub_apply, Pi.neg_apply]
  congr 1
  · refine sum_congr rfl fun y _ => ?_
    congr 1
    ring
  · congr 1
    refine sum_congr rfl fun y _ => ?_
    congr 1
    ring

end Slack

open Slack

/-- Exact feasibility at every proposed price, including e = 0 and e = 1.
Only r needs to be bounded by one here, even when the box has larger total mass. -/
theorem exists_price_le_iff {h : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1)
    (hc : ∀ y, 0 ≤ c y) (hmc : ∀ y, c y ≤ m y) (hr1 : r ≤ 1)
    (hr : 0 ≤ r) (hrm : r ≤ ∑ y, m y) :
    (∃ a : Y → ℝ, (∀ y, 0 ≤ a y ∧ a y ≤ m y) ∧ (∑ y, a y) = r ∧ price e m c a ≤ h) ↔
      frontier e r m c ≤ h := by
  let b (y) := e * m y - c y
  let A := e - ∑ y, c y
  let G := e * (1 - ∑ y, m y)
  have hs := sub_nonneg.mpr he1
  have hm0 (y) := (hc y).trans (hmc y)
  have hpos (y) : b y ≤ e * m y := sub_le_self _ (hc y)
  have hneg (y) : -b y ≤ (1 - e) * m y := by
    dsimp only [b]
    linarith only [hmc y]
  have hR : A + height (-b) = height b + G := by
    have hdiff := height_sub b
    change height b - height (-b) = ∑ y, (e * m y - c y) at hdiff
    rw [sum_sub_distrib, ← mul_sum] at hdiff
    dsimp only [A, G]
    linarith only [hdiff]
  -- The margin R + e d - L simplifies to e (1 - r).
  have horder : height b ≤ A + height (-b) + e * ((∑ y, m y) - r) := by
    rw [hR]
    dsimp only [G]
    linarith only [mul_nonneg he (sub_nonneg.mpr hr1)]
  simp only [price_residual]
  rw [two_sides he hs hm0 hpos hneg hr,
    split_budget he hs (by ring) (sub_nonneg.mpr hrm) horder, hR, add_sub_cancel_left]
  simp only [frontier, max_le_iff]
  rfl

/-- Minimize (3) over all feasible early commitments. The witness is obtained
at the frontier itself, without assuming attainment of an infimum. -/
theorem sharp_price (he : 0 ≤ e) (he1 : e ≤ 1) (hc : ∀ y, 0 ≤ c y)
    (hmc : ∀ y, c y ≤ m y) (hm : ∑ y, m y ≤ 1) (hr : 0 ≤ r)
    (hrm : r ≤ ∑ y, m y) :
    IsLeast {h : ℝ | ∃ a : Y → ℝ, (∀ y, 0 ≤ a y ∧ a y ≤ m y) ∧
      (∑ y, a y) = r ∧ h = price e m c a} (frontier e r m c) := by
  have feasible := fun {h : ℝ} =>
    exists_price_le_iff (h := h) he he1 hc hmc (hrm.trans hm) hr hrm
  have lower (a : Y → ℝ) (ha : ∀ y, 0 ≤ a y ∧ a y ≤ m y) (har : (∑ y, a y) = r) :
      frontier e r m c ≤ price e m c a := feasible.mp ⟨a, ha, har, le_rfl⟩
  constructor
  · obtain ⟨a, ha, har, hbound⟩ := feasible.mpr (le_refl (frontier e r m c))
    exact ⟨a, ha, har, le_antisymm (lower a ha har) hbound⟩
  · rintro _ ⟨a, ha, har, rfl⟩
    exact lower a ha har

/-- Stress test outside the probability model. If the box permits r > 1,
take c identically zero. Feasible commitments exist, yet the four-term
frontier falls strictly below every fixed-commitment price. -/
theorem frontier_too_low (he : 0 < e) (he1 : e ≤ 1) (hm0 : ∀ y, 0 ≤ m y)
    (hr : 1 < r) (hrm : r ≤ ∑ y, m y) :
    (∃ a : Y → ℝ, (∀ y, 0 ≤ a y ∧ a y ≤ m y) ∧ (∑ y, a y) = r) ∧
    ∀ a : Y → ℝ, (∑ y, a y) = r →
      frontier e r m (fun _ => 0) < price e m (fun _ => 0) a := by
  refine ⟨fill_box hm0 (zero_le_one.trans hr.le) hrm, ?_⟩
  have hL : (∑ y, max (e * m y) 0) = e * ∑ y, m y := by
    rw [mul_sum]
    exact sum_congr rfl fun y _ => max_eq_left (mul_nonneg he.le (hm0 y))
  have her : e < e * r := by simpa using mul_lt_mul_of_pos_left hr he
  have hfront : frontier e r m (fun _ => 0) < e * r := by
    simp only [frontier, sub_zero, sum_const_zero, hL, max_lt_iff]
    refine ⟨⟨he.trans her, her⟩, ?_, ?_⟩
    · linarith only [mul_pos (mul_pos he he) (sub_pos.mpr hr)]
    · linarith only [her, mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hrm)]
  intro a har
  unfold price
  refine hfront.trans_le (le_trans ?_ (le_max_left _ _))
  rw [← har, mul_sum]
  exact sum_le_sum fun _ _ => by rw [sub_zero]; exact le_max_left _ _

end Erasure

end

#print axioms Erasure.exists_price_le_iff
#print axioms Erasure.sharp_price
#print axioms Erasure.frontier_too_low
