import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating two signed laws on a finite input space

This file treats one block. All weights, including signed ones, are point
masses. Event estimates are proved first for arbitrary sets, then applied to
cylinders fixing a finite collection of Boolean observations.
-/

noncomputable section
open scoped BigOperators Classical

namespace AltMeasure

variable {X : Type*} [Fintype X]

/-- The two fibers of the inner Boolean function. -/
def side (f : X → Bool) (i : Bool) : Finset X :=
  Finset.univ.filter fun x => f x = i

def negPart (L : X → ℝ) (x : X) : ℝ := max (-L x) 0

def negMass (L : X → ℝ) : ℝ := ∑ x, negPart L x

def l1 (w : X → ℝ) : ℝ := ∑ x, |w x|

def t : ℝ := 3 / 5

def a (L : X → ℝ) : ℝ := 1 - t * negMass L

def nuSide (L μ : X → ℝ) (x : X) : ℝ := t * negPart L x + a L * μ x

def sigma (L μ : X → ℝ) (x : X) : ℝ := nuSide L μ x + 2 * t * L x

def eta (L μ : Bool → X → ℝ) (x : X) : ℝ :=
  (sigma (L true) (μ true) x - sigma (L false) (μ false) x) / 2

def nu (L μ : Bool → X → ℝ) (x : X) : ℝ :=
  (nuSide (L true) (μ true) x + nuSide (L false) (μ false) x) / 2

/-- The probability and charge normalizations, before imposing (1) or a sign. -/
structure SideLaw (f : X → Bool) (i : Bool) (L μ : X → ℝ) : Prop where
  mu_nonneg : ∀ x, 0 ≤ μ x
  mu_total : ∑ x, μ x = 1
  mu_off : ∀ x, f x ≠ i → μ x = 0
  charge_total : ∑ x, L x = 0
  charge_on : (side f i).sum L = 1

def OffNonpos (f : X → Bool) (i : Bool) (L : X → ℝ) : Prop :=
  ∀ x, f x ≠ i → L x ≤ 0

section Single

variable {f : X → Bool} {i : Bool} {L μ : X → ℝ}

theorem sum_sides (f : X → Bool) (i : Bool) (w : X → ℝ) :
    (side f i).sum w + (side f (!i)).sum w = ∑ x, w x := by
  simp only [side, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases i <;> cases f x <;> simp

theorem SideLaw.charge_off (h : SideLaw f i L μ) :
    (side f (!i)).sum L = -1 := by
  linarith only [sum_sides f i L, h.charge_total, h.charge_on]

theorem negPart_nonneg (L : X → ℝ) (x : X) : 0 ≤ negPart L x :=
  le_max_right _ _

theorem neg_le_negPart (L : X → ℝ) (x : X) : -L x ≤ negPart L x :=
  le_max_left _ _

theorem SideLaw.neg_off_ge (h : SideLaw f i L μ) :
    1 ≤ (side f (!i)).sum (negPart L) := by
  have e : ∑ x ∈ side f (!i), -L x = 1 := by
    rw [Finset.sum_neg_distrib, h.charge_off, neg_neg]
  rw [← e]
  exact Finset.sum_le_sum fun x _ => neg_le_negPart L x

/-- Equality in the off-side negative-mass estimate detects the sign pointwise. -/
theorem SideLaw.neg_off_iff (h : SideLaw f i L μ) :
    (side f (!i)).sum (negPart L) = 1 ↔ OffNonpos f i L := by
  have e : ∑ x ∈ side f (!i), -L x = 1 := by
    rw [Finset.sum_neg_distrib, h.charge_off, neg_neg]
  rw [← e, eq_comm, Finset.sum_eq_sum_iff_of_le (fun x _ => neg_le_negPart L x)]
  constructor
  · intro he x hx
    have hx' : x ∈ side f (!i) := Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, Bool.eq_not_of_ne hx⟩
    exact neg_nonneg.mp ((he x hx').symm ▸ negPart_nonneg L x : 0 ≤ -L x)
  · intro hs x hx
    have hx' : f x = !i := (Finset.mem_filter.mp hx).2
    exact (max_eq_left (neg_nonneg.mpr (hs x (hx' ▸ Bool.not_ne_self i)))).symm

theorem sum_nuSide (T : Finset X) (L μ : X → ℝ) :
    T.sum (nuSide L μ) = t * T.sum (negPart L) + a L * T.sum μ := by
  simp only [nuSide, Finset.sum_add_distrib, Finset.mul_sum]

theorem sum_sigma (T : Finset X) (L μ : X → ℝ) :
    T.sum (sigma L μ) = T.sum (nuSide L μ) + 2 * t * T.sum L := by
  simp only [sigma, Finset.sum_add_distrib, Finset.mul_sum]

theorem SideLaw.nuSide_total (h : SideLaw f i L μ) :
    ∑ x, nuSide L μ x = 1 := by
  rw [sum_nuSide, h.mu_total]
  unfold a negMass
  ring

theorem SideLaw.sigma_total (h : SideLaw f i L μ) :
    ∑ x, sigma L μ x = 1 := by
  rw [sum_sigma, h.nuSide_total, h.charge_total, mul_zero, add_zero]

theorem SideLaw.nuSide_off_formula (h : SideLaw f i L μ) :
    (side f (!i)).sum (nuSide L μ) = t * (side f (!i)).sum (negPart L) := by
  have e : (side f (!i)).sum μ = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hx' : f x = !i := (Finset.mem_filter.mp hx).2
    exact h.mu_off x (hx' ▸ Bool.not_ne_self i)
  rw [sum_nuSide, e, mul_zero, add_zero]

theorem SideLaw.nuSide_off (h : SideLaw f i L μ) (hs : OffNonpos f i L) :
    (side f (!i)).sum (nuSide L μ) = t := by
  rw [h.nuSide_off_formula, h.neg_off_iff.mpr hs, mul_one]

theorem SideLaw.nuSide_on (h : SideLaw f i L μ) (hs : OffNonpos f i L) :
    (side f i).sum (nuSide L μ) = 1 - t := by
  linarith only [sum_sides f i (nuSide L μ), h.nuSide_total, h.nuSide_off hs]

theorem SideLaw.sigma_off (h : SideLaw f i L μ) (hs : OffNonpos f i L) :
    (side f (!i)).sum (sigma L μ) = -t := by
  rw [sum_sigma, h.nuSide_off hs, h.charge_off]
  ring

theorem SideLaw.sigma_on (h : SideLaw f i L μ) (hs : OffNonpos f i L) :
    (side f i).sum (sigma L μ) = 1 + t := by
  rw [sum_sigma, h.nuSide_on hs, h.charge_on]
  ring

end Single

section Bounds

variable {f : X → Bool} {i : Bool} {L μ : X → ℝ}

theorem a_lower (hN : negMass L ≤ 3 / 2) : 1 / 10 ≤ a L := by
  unfold a t
  linarith only [hN]

/-- Keep the contribution from the negative part visible. -/
theorem SideLaw.nuSide_lower (h : SideLaw f i L μ) (hN : negMass L ≤ 3 / 2) (x : X) :
    t * negPart L x + (1 / 10) * μ x ≤ nuSide L μ x :=
  add_le_add_left (mul_le_mul_of_nonneg_right (a_lower hN) (h.mu_nonneg x)) _

theorem SideLaw.nuSide_nonneg (h : SideLaw f i L μ) (hN : negMass L ≤ 3 / 2) (x : X) :
    0 ≤ nuSide L μ x := by
  have e := h.nuSide_lower hN x
  unfold t at e
  linarith only [e, negPart_nonneg L x, h.mu_nonneg x]

theorem SideLaw.sigma_add_nuSide_nonneg (h : SideLaw f i L μ) (hN : negMass L ≤ 3 / 2)
    (x : X) : 0 ≤ sigma L μ x + nuSide L μ x := by
  have e := h.nuSide_lower hN x
  unfold sigma t
  unfold t at e
  linarith only [e, neg_le_negPart L x, h.mu_nonneg x]

/-- Only the negative part of the charge can contribute a deficit. -/
theorem SideLaw.sigma_l1 (h : SideLaw f i L μ) (hN : negMass L ≤ 3 / 2) :
    l1 (sigma L μ) ≤ 1 + 2 * t * negMass L := by
  calc
    _ ≤ ∑ x, (sigma L μ x + 2 * t * negPart L x) := by
      apply Finset.sum_le_sum
      intro x _
      have e := h.nuSide_lower hN x
      unfold t at e
      unfold sigma t
      apply abs_le.mpr
      constructor
      · linarith only [e, h.mu_nonneg x, neg_le_negPart L x]
      · linarith only [negPart_nonneg L x]
    _ = _ := by rw [Finset.sum_add_distrib, h.sigma_total, ← Finset.mul_sum, negMass]

theorem SideLaw.sigma_l1_le (h : SideLaw f i L μ) (hN : negMass L ≤ 3 / 2) :
    l1 (sigma L μ) ≤ 14 / 5 := by
  have e := h.sigma_l1 hN
  unfold t at e
  linarith only [e, hN]

/-- The lower bound does not require any information about the event price. -/
theorem SideLaw.sigma_sum_lower (h : SideLaw f i L μ) (hN : negMass L ≤ 3 / 2)
    (T : Finset X) : -T.sum (nuSide L μ) ≤ T.sum (sigma L μ) := by
  have e : 0 ≤ ∑ x ∈ T, (sigma L μ x + nuSide L μ x) :=
    Finset.sum_nonneg fun x _ => h.sigma_add_nuSide_nonneg hN x
  rw [Finset.sum_add_distrib] at e
  linarith only [e]

/-- Convert a one-sided inequality on any event, including a null event.
No division by the event mass is needed. -/
theorem SideLaw.sigma_event (h : SideLaw f i L μ) (hN : negMass L ≤ 3 / 2)
    (T : Finset X) {c : ℝ} (hc : 0 ≤ c) (hp : T.sum L ≤ c * T.sum μ) :
    |T.sum (sigma L μ)| ≤ (1 + 12 * c) * T.sum (nuSide L μ) := by
  have hn : 0 ≤ T.sum (nuSide L μ) := Finset.sum_nonneg fun x _ => h.nuSide_nonneg hN x
  have hμ : 1 / 10 * T.sum μ ≤ T.sum (nuSide L μ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have e := h.nuSide_lower hN x
    unfold t at e
    linarith only [e, negPart_nonneg L x]
  apply abs_le.mpr
  constructor
  · linarith only [h.sigma_sum_lower hN T, mul_nonneg hc hn]
  · rw [sum_sigma, t]
    linarith only [hp, mul_le_mul_of_nonneg_left hμ hc]

end Bounds

section Pair

variable {f : X → Bool} {L μ : Bool → X → ℝ}

theorem sum_eta (T : Finset X) (L μ : Bool → X → ℝ) :
    T.sum (eta L μ) =
      (T.sum (sigma (L true) (μ true)) - T.sum (sigma (L false) (μ false))) / 2 := by
  simp only [eta, ← Finset.sum_div, Finset.sum_sub_distrib]

theorem sum_nu (T : Finset X) (L μ : Bool → X → ℝ) :
    T.sum (nu L μ) =
      (T.sum (nuSide (L true) (μ true)) + T.sum (nuSide (L false) (μ false))) / 2 := by
  simp only [nu, ← Finset.sum_div, Finset.sum_add_distrib]

theorem abs_half_sub (u v : ℝ) : |(u - v) / 2| ≤ (|u| + |v|) / 2 := by
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right (abs_sub u v) (by norm_num)

variable (h : ∀ i, SideLaw f i (L i) (μ i))

theorem eta_total : ∑ x, eta L μ x = 0 := by
  rw [sum_eta, (h true).sigma_total, (h false).sigma_total, sub_self, zero_div]

theorem nu_total : ∑ x, nu L μ x = 1 := by
  rw [sum_nu, (h true).nuSide_total, (h false).nuSide_total]
  norm_num

/-- Off-side positive mass reduces the target by three tenths of its sum
over the two orientations. The formula needs neither (1) nor a sign. -/
theorem eta_true_formula :
    (side f true).sum (eta L μ) = 11 / 10 - (3 / 10) *
      (((side f false).sum (negPart (L true)) - 1) +
       ((side f true).sum (negPart (L false)) - 1)) := by
  have e (i : Bool) : (side f (!i)).sum (sigma (L i) (μ i)) =
      3 / 5 * (side f (!i)).sum (negPart (L i)) - 6 / 5 := by
    rw [sum_sigma, (h i).nuSide_off_formula, (h i).charge_off, t]
    ring
  have e₁ := e true
  have e₀ := e false
  have split := sum_sides f true (sigma (L true) (μ true))
  simp only [Bool.not_true, Bool.not_false] at e₁ e₀ split
  rw [sum_eta]
  linarith only [split, (h true).sigma_total, e₁, e₀]

/-- Even a single exact side mass forces the off-side sign for both charges. -/
theorem eta_true_iff :
    (side f true).sum (eta L μ) = 11 / 10 ↔ ∀ i, OffNonpos f i (L i) := by
  rw [eta_true_formula h]
  constructor
  · intro he i
    have e₁ := (h true).neg_off_ge
    have e₀ := (h false).neg_off_ge
    simp only [Bool.not_true, Bool.not_false] at e₁ e₀
    apply (h i).neg_off_iff.mp
    cases i <;> simp only [Bool.not_true, Bool.not_false] <;> linarith only [he, e₁, e₀]
  · intro hs
    have e₁ := (h true).neg_off_iff.mpr (hs true)
    have e₀ := (h false).neg_off_iff.mpr (hs false)
    simp only [Bool.not_true, Bool.not_false] at e₁ e₀
    rw [e₁, e₀]
    norm_num

theorem eta_sides (hs : ∀ i, OffNonpos f i (L i)) :
    (side f true).sum (eta L μ) = 11 / 10 ∧
    (side f false).sum (eta L μ) = -(11 / 10) := by
  have he := (eta_true_iff h).mpr hs
  have split := sum_sides f true (eta L μ)
  rw [Bool.not_true, he, eta_total h] at split
  exact ⟨he, by linarith only [split]⟩

theorem nu_sides (hs : ∀ i, OffNonpos f i (L i)) (i : Bool) :
    (side f i).sum (nu L μ) = 1 / 2 := by
  have h₀ := (h false).nuSide_off (hs false)
  have h₁ := (h true).nuSide_off (hs true)
  simp only [Bool.not_false, Bool.not_true] at h₀ h₁
  rw [sum_nu]
  cases i
  · rw [h₁, (h false).nuSide_on (hs false)]
    ring
  · rw [(h true).nuSide_on (hs true), h₀]
    ring

variable (hN : ∀ i, negMass (L i) ≤ 3 / 2)

theorem nu_nonneg (x : X) : 0 ≤ nu L μ x :=
  div_nonneg (add_nonneg ((h true).nuSide_nonneg (hN true) x)
    ((h false).nuSide_nonneg (hN false) x)) (by norm_num)

theorem eta_l1 : l1 (eta L μ) ≤ 14 / 5 := by
  calc
    _ ≤ ∑ x, (|sigma (L true) (μ true) x| + |sigma (L false) (μ false) x|) / 2 :=
      Finset.sum_le_sum fun _ _ => abs_half_sub _ _
    _ = (l1 (sigma (L true) (μ true)) + l1 (sigma (L false) (μ false))) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      rfl
    _ ≤ _ := by
      linarith only [(h true).sigma_l1_le (hN true), (h false).sigma_l1_le (hN false)]

theorem eta_event (T : Finset X) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ i, T.sum (L i) ≤ c * T.sum (μ i)) :
    |T.sum (eta L μ)| ≤ (1 + 12 * c) * T.sum (nu L μ) := by
  rw [sum_eta, sum_nu]
  refine (abs_half_sub _ _).trans ?_
  linarith only [(h true).sigma_event (hN true) T hc (hp true),
    (h false).sigma_event (hN false) T hc (hp false)]

end Pair

section Cylinders

variable {I : Type*} {obs : X → I → Bool} {A b : ℝ} {f : X → Bool}

/-- Fix the coordinates in S to the values of z. The width is S.card,
even if the observations have dependencies on the input space. -/
def cylinder (obs : X → I → Bool) (S : Finset I) (z : I → Bool) : Finset X :=
  Finset.univ.filter fun x => ∀ j ∈ S, obs x j = z j

def OneSided (obs : X → I → Bool) (A b : ℝ) (L μ : X → ℝ) : Prop :=
  ∀ (S : Finset I) (z : I → Bool),
    let T := cylinder obs S z
    T.sum L ≤ b * (S.card : ℝ) * T.sum μ / A

def CylinderBound (obs : X → I → Bool) (A b : ℝ) (w v : X → ℝ) : Prop :=
  ∀ (S : Finset I) (z : I → Bool),
    let T := cylinder obs S z
    |T.sum w| ≤ (1 + 12 * b * (S.card : ℝ) / A) * T.sum v

theorem OneSided.at_event {L μ : X → ℝ} (hp : OneSided obs A b L μ)
    (S : Finset I) (z : I → Bool) :
    (cylinder obs S z).sum L ≤ b * (S.card : ℝ) / A * (cylinder obs S z).sum μ := by
  rw [div_mul_eq_mul_div]
  exact hp S z

theorem SideLaw.sigma_cylinder {i : Bool} {L μ : X → ℝ} (h : SideLaw f i L μ)
    (hN : negMass L ≤ 3 / 2) (hA : 0 < A) (hb : 0 < b)
    (hp : OneSided obs A b L μ) :
    CylinderBound obs A b (sigma L μ) (nuSide L μ) := by
  intro S z
  have hc := div_nonneg (mul_nonneg hb.le (Nat.cast_nonneg S.card)) hA.le
  have e := h.sigma_event hN _ hc (hp.at_event S z)
  rw [← mul_div_assoc, ← mul_assoc] at e
  exact e

/-- On an injective finite observation table every point is a cylinder. -/
theorem cylinder_full [Fintype I] (hinj : Function.Injective obs) (x : X) :
    cylinder obs Finset.univ (obs x) = {x} := by
  apply Finset.ext
  intro y
  simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and, forall_true_left,
    Finset.mem_singleton]
  exact ⟨fun e => hinj (funext e), fun e => by rw [e]; intro _; rfl⟩

theorem OneSided.offNonpos [Fintype I] (hinj : Function.Injective obs)
    {i : Bool} {L μ : X → ℝ} (hp : OneSided obs A b L μ)
    (hμ : ∀ x, f x ≠ i → μ x = 0) : OffNonpos f i L := by
  intro x hx
  have e := hp.at_event Finset.univ (obs x)
  rw [cylinder_full hinj x, Finset.sum_singleton, Finset.sum_singleton,
    hμ x hx, mul_zero] at e
  exact e

variable {L μ : Bool → X → ℝ}

theorem eta_cylinder (h : ∀ i, SideLaw f i (L i) (μ i))
    (hN : ∀ i, negMass (L i) ≤ 3 / 2) (hA : 0 < A) (hb : 0 < b)
    (hp : ∀ i, OneSided obs A b (L i) (μ i)) :
    CylinderBound obs A b (eta L μ) (nu L μ) := by
  intro S z
  have hc := div_nonneg (mul_nonneg hb.le (Nat.cast_nonneg S.card)) hA.le
  have e := eta_event h hN _ hc (fun i => (hp i).at_event S z)
  rw [← mul_div_assoc, ← mul_assoc] at e
  exact e

/-- All claims about the output pair at the end of the one-block construction. -/
structure Alternating (f : X → Bool) (obs : X → I → Bool) (A b : ℝ)
    (w v : X → ℝ) : Prop where
  prob_nonneg : ∀ x, 0 ≤ v x
  prob_total : ∑ x, v x = 1
  prob_sides : ∀ i, (side f i).sum v = 1 / 2
  signed_total : ∑ x, w x = 0
  signed_true : (side f true).sum w = 11 / 10
  signed_false : (side f false).sum w = -(11 / 10)
  norm_le : l1 w ≤ 14 / 5
  norm_lt : l1 w < 3
  cylinders : CylinderBound obs A b w v

theorem alternating (h : ∀ i, SideLaw f i (L i) (μ i))
    (hs : ∀ i, OffNonpos f i (L i)) (hN : ∀ i, negMass (L i) ≤ 3 / 2)
    (hA : 0 < A) (hb : 0 < b) (hp : ∀ i, OneSided obs A b (L i) (μ i)) :
    Alternating f obs A b (eta L μ) (nu L μ) := by
  obtain ⟨h₁, h₀⟩ := eta_sides h hs
  exact ⟨nu_nonneg h hN, nu_total h, nu_sides h hs, eta_total h, h₁, h₀,
    eta_l1 h hN, lt_of_le_of_lt (eta_l1 h hN) (by norm_num),
    eta_cylinder h hN hA hb hp⟩

/-- In particular, use the identity observation map on a finite Boolean cube. -/
theorem alternating_of_injective [Fintype I] (hinj : Function.Injective obs)
    (h : ∀ i, SideLaw f i (L i) (μ i)) (hN : ∀ i, negMass (L i) ≤ 3 / 2)
    (hA : 0 < A) (hb : 0 < b) (hp : ∀ i, OneSided obs A b (L i) (μ i)) :
    Alternating f obs A b (eta L μ) (nu L μ) :=
  alternating h (fun i => (hp i).offNonpos hinj (h i).mu_off) hN hA hb hp

end Cylinders

/-- Specialization to the literal Boolean cube with its own coordinates. -/
theorem alternating_cube {I : Type*} [Fintype I] [DecidableEq I]
    {f : (I → Bool) → Bool}
    {L μ : Bool → (I → Bool) → ℝ} {A b : ℝ}
    (h : ∀ i, SideLaw f i (L i) (μ i)) (hN : ∀ i, negMass (L i) ≤ 3 / 2)
    (hA : 0 < A) (hb : 0 < b) (hp : ∀ i, OneSided id A b (L i) (μ i)) :
    Alternating f id A b (eta L μ) (nu L μ) :=
  alternating_of_injective Function.injective_id h hN hA hb hp

/-! ## Boundary of the cylinder estimate on the two-bit cube -/

/-- A pointwise comparison pays for every nonempty set of fixed coordinates.
At width zero it is the zero total charge that pays for the event. -/
theorem oneSided_of_pointwise {I : Type*} (obs : X → I → Bool)
    {i : Bool} {f : X → Bool} {L μ : X → ℝ} (h : SideLaw f i L μ)
    {b : ℝ} (hb : 0 ≤ b) (hp : ∀ x, L x ≤ b * μ x) :
    OneSided obs 1 b L μ := by
  intro S z
  by_cases hS : S = ∅
  · subst S
    simp [cylinder, h.charge_total]
  · have hw : (1 : ℝ) ≤ S.card := by
      have e := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr e
    dsimp only
    rw [div_one, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have e : b ≤ b * S.card := by simpa using mul_le_mul_of_nonneg_left hw hb
    exact (hp x).trans (mul_le_mul_of_nonneg_right e (h.mu_nonneg x))

namespace TwoBit

/-- Entries are in order 10, 01, 00. The fourth entry at 11 is zero. -/
def row (u v w : ℝ) (x : Bool → Bool) : ℝ :=
  if x false then (if x true then 0 else u) else (if x true then v else w)

def f (x : Bool → Bool) : Bool := xor (x false) (x true)

def μ (i : Bool) := if i then row 1 0 0 else row 0 0 1

def L (p : ℝ) (i : Bool) := if i then row p (1 - p) (-1) else row 0 (-1) 1

def vertex (u v j : Bool) : Bool := Bool.casesOn j u v

theorem sum_cube (g : (Bool → Bool) → ℝ) :
    ∑ x, g x = (g (vertex true true) + g (vertex true false)) +
      (g (vertex false true) + g (vertex false false)) := by
  rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp g]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem laws (p : ℝ) (i : Bool) : SideLaw f i (L p i) (μ i) where
  mu_nonneg := by
    intro x
    cases i <;> cases hu : x false <;> cases hv : x true <;> simp [μ, row, hu, hv]
  mu_total := by cases i <;> simp [sum_cube, μ, row, vertex]
  mu_off := by
    intro x
    cases i <;> cases hu : x false <;> cases hv : x true <;> simp [μ, row, f, hu, hv]
  charge_total := by
    cases i <;> simp [sum_cube, L, row, vertex]
    ring
  charge_on := by
    cases i <;> simp [side, Finset.sum_filter, sum_cube, f, L, row, vertex]

theorem price {p : ℝ} (hp : 1 ≤ p) (i : Bool) : OneSided id 1 p (L p i) (μ i) := by
  apply oneSided_of_pointwise id (laws p i) (by linarith only [hp])
  intro x
  cases i <;> cases hu : x false <;> cases hv : x true <;>
    simp [μ, L, row, hu, hv] <;> linarith only [hp]

theorem negative_mass {p : ℝ} (hp : 1 ≤ p) :
    negMass (L p true) = p ∧ negMass (L p false) = 1 := by
  have h₁ : -p ≤ 0 := by linarith only [hp]
  have h₂ : 0 ≤ p - 1 := by linarith only [hp]
  norm_num [negMass, negPart, sum_cube, vertex, L, row, max_eq_right h₁, max_eq_left h₂]

/-- Fix just the first bit to one. -/
def T := cylinder id {false} (vertex true false)

theorem sum_T (g : (Bool → Bool) → ℝ) :
    T.sum g = g (vertex true true) + g (vertex true false) := by
  simp [T, cylinder, Finset.sum_filter, sum_cube, vertex]

theorem witness {p : ℝ} (hp : 1 ≤ p) :
    T.sum (eta (L p) μ) = (1 + t * p) / 2 ∧
    T.sum (nu (L p) μ) = (1 - t * p) / 2 := by
  obtain ⟨e₁, e₀⟩ := negative_mass hp
  have hn : -p ≤ 0 := by linarith only [hp]
  rw [sum_T, sum_T]
  unfold eta nu sigma nuSide a
  rw [e₁, e₀]
  simp [negPart, vertex, μ, L, row, max_eq_right hn]
  ring

theorem factor_iff {p : ℝ} (hp : 1 ≤ p) (K : ℝ) :
    |T.sum (eta (L p) μ)| ≤ (1 + K * p) * T.sum (nu (L p) μ) ↔
    6 ≤ K * (5 - 3 * p) := by
  obtain ⟨e₁, e₀⟩ := witness hp
  have hpos : 0 < p := by linarith only [hp]
  rw [e₁, e₀, t, abs_of_nonneg (by linarith only [hp] : 0 ≤ (1 + 3 / 5 * p) / 2)]
  constructor
  · intro h
    apply (mul_le_mul_left hpos).mp
    linarith only [h]
  · intro h
    linarith only [mul_le_mul_of_nonneg_left h hpos.le]

/-- All hypotheses hold at p = 3/2. The width-one event forces K ≥ 12
for any bound of the form 1 + K b q / A on this very pair. -/
theorem sharp :
    Alternating f id 1 (3 / 2) (eta (L (3 / 2)) μ) (nu (L (3 / 2)) μ) ∧
    ∀ K : ℝ, (|T.sum (eta (L (3 / 2)) μ)| ≤
      (1 + K * (3 / 2)) * T.sum (nu (L (3 / 2)) μ)) ↔ 12 ≤ K := by
  have hp : (1 : ℝ) ≤ 3 / 2 := by norm_num
  constructor
  · obtain ⟨e₁, e₀⟩ := negative_mass hp
    refine alternating_cube (f := f) (L := L (3 / 2)) (μ := μ) (A := 1) (b := 3 / 2)
      (laws (3 / 2)) ?_ (by norm_num) (by norm_num) (price hp)
    intro i
    cases i <;> norm_num [e₁, e₀]
  · intro K
    refine (factor_iff hp K).trans ?_
    constructor <;> intro h <;> linarith only [h]

/-- Any increase in the cap breaks the coefficient 12. The price inequality
still holds on every cylinder, and still implies the off-side sign. -/
theorem above_cap {p : ℝ} (hp : 3 / 2 < p) :
    (∀ i, OneSided id 1 p (L p i) (μ i)) ∧
    (∀ i, OffNonpos f i (L p i)) ∧
    ¬ CylinderBound id 1 p (eta (L p) μ) (nu (L p) μ) := by
  have hp' : 1 ≤ p := by linarith only [hp]
  refine ⟨price hp', fun i => (price hp' i).offNonpos Function.injective_id
    (laws p i).mu_off, ?_⟩
  intro hb
  have bound : |T.sum (eta (L p) μ)| ≤ (1 + 12 * p) * T.sum (nu (L p) μ) := by
    simpa [T] using hb {false} (vertex true false)
  linarith only [(factor_iff hp' 12).mp bound, hp]

/-- At p = 5/3 the reference is still a probability, yet a null cylinder
has signed mass one. No finite multiplicative bound can hold there. -/
theorem null_event :
    (∀ x, 0 ≤ nu (L (5 / 3)) μ x) ∧
    (∑ x, nu (L (5 / 3)) μ x) = 1 ∧
    T.sum (nu (L (5 / 3)) μ) = 0 ∧ T.sum (eta (L (5 / 3)) μ) = 1 ∧
    ∀ C : ℝ, ¬ |T.sum (eta (L (5 / 3)) μ)| ≤ C * T.sum (nu (L (5 / 3)) μ) := by
  have hp : (1 : ℝ) ≤ 5 / 3 := by norm_num
  obtain ⟨e₁, e₀⟩ := negative_mass hp
  have hn (i : Bool) (x : Bool → Bool) : 0 ≤ nuSide (L (5 / 3) i) (μ i) x := by
    have ha : 0 ≤ a (L (5 / 3) i) := by cases i <;> norm_num [a, e₁, e₀, t]
    exact add_nonneg (mul_nonneg (by norm_num [t]) (negPart_nonneg _ _))
      (mul_nonneg ha ((laws (5 / 3) i).mu_nonneg x))
  refine ⟨fun x => div_nonneg (add_nonneg (hn true x) (hn false x)) (by norm_num),
    nu_total (laws (5 / 3)), ?_⟩
  obtain ⟨hη, hν⟩ := witness hp
  rw [hη, hν]
  norm_num [t]

/-- Keep the true charge at p = 3/2 and place the other charge's two
negative masses at 11 and 10. The signed summands now have opposite
signs or disjoint support at every point. -/
def separated (i : Bool) (x : Bool → Bool) : ℝ :=
  if i then L (3 / 2) true x
  else if x false then (if x true then -(1 / 2) else -1)
  else if x true then 0 else 3 / 2

theorem norm_sharp :
    (∀ i, SideLaw f i (separated i) (μ i)) ∧
    (∀ i, negMass (separated i) = 3 / 2) ∧
    (∀ i, OneSided id 1 (3 / 2) (separated i) (μ i)) ∧
    l1 (eta separated μ) = 14 / 5 := by
  have h (i : Bool) : SideLaw f i (separated i) (μ i) := by
    refine ⟨(laws 1 i).mu_nonneg, (laws 1 i).mu_total, (laws 1 i).mu_off, ?_, ?_⟩
    · cases i <;> norm_num [sum_cube, separated, L, row, vertex]
    · cases i <;> norm_num [side, Finset.sum_filter, sum_cube, separated, f, L, row, vertex]
  have hN (i : Bool) : negMass (separated i) = 3 / 2 := by
    cases i <;> norm_num [negMass, negPart, sum_cube, separated, L, row, vertex]
  refine ⟨h, hN, ?_, ?_⟩
  · intro i
    apply oneSided_of_pointwise id (h i) (by norm_num)
    intro x
    cases i <;> cases hu : x false <;> cases hv : x true <;>
      norm_num [separated, L, μ, row, hu, hv]
  · unfold l1 eta sigma nuSide a
    simp only [hN, sum_cube]
    norm_num [t, negPart, separated, L, μ, row, vertex]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 20),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    norm_num

/-! ## When a cylinder sees only the side -/

/-- Only the side is observable, so the two odd-parity points are indistinguishable. -/
def coarse (x : Bool → Bool) (_ : Unit) : Bool := f x

def mixed (i : Bool) := if i then L 1 true else row (1 / 2) (-(3 / 2)) 1

theorem mixed_laws (i : Bool) : SideLaw f i (mixed i) (μ i) where
  mu_nonneg := (laws 1 i).mu_nonneg
  mu_total := (laws 1 i).mu_total
  mu_off := (laws 1 i).mu_off
  charge_total := by cases i <;> norm_num [sum_cube, mixed, L, row, vertex]
  charge_on := by
    cases i <;> norm_num [side, Finset.sum_filter, sum_cube, mixed, f, L, row, vertex]

theorem coarse_price (i : Bool) : OneSided coarse 1 1 (mixed i) (μ i) := by
  intro S z
  by_cases hS : S = ∅
  · subst S
    simp [cylinder, (mixed_laws i).charge_total]
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  cases u
  have e : S = {()} := by
    apply Finset.ext
    intro u
    cases u
    simp [hu]
  subst S
  cases i <;> cases hz : z () <;>
    norm_num [cylinder, Finset.sum_filter, sum_cube, coarse, mixed, f, L, μ, row, vertex, hz]

/-- With nonseparating observations, (1) need not detect positive off-side
charge. The resulting positive side mass falls to 19/20. -/
theorem hidden_sign :
    (∀ i, negMass (mixed i) ≤ 3 / 2) ∧
    (∀ i, OneSided coarse 1 1 (mixed i) (μ i)) ∧
    ¬ OffNonpos f false (mixed false) ∧
    (side f true).sum (eta mixed μ) = 19 / 20 := by
  refine ⟨?_, coarse_price, ?_, ?_⟩
  · intro i
    cases i <;> norm_num [negMass, negPart, sum_cube, mixed, L, row, vertex]
  · intro hs
    have e := hs (vertex true false) (by simp [f, vertex])
    norm_num [mixed, row, vertex] at e
  · rw [eta_true_formula mixed_laws]
    norm_num [side, Finset.sum_filter, sum_cube, negPart, mixed, f, L, row, vertex]

end TwoBit

#print axioms AltMeasure.alternating
#print axioms AltMeasure.alternating_of_injective
#print axioms AltMeasure.alternating_cube
#print axioms AltMeasure.SideLaw.neg_off_iff
#print axioms AltMeasure.SideLaw.nuSide_on
#print axioms AltMeasure.SideLaw.sigma_on
#print axioms AltMeasure.SideLaw.sigma_off
#print axioms AltMeasure.SideLaw.sigma_cylinder
#print axioms AltMeasure.SideLaw.sigma_l1
#print axioms AltMeasure.eta_true_formula
#print axioms AltMeasure.eta_true_iff
#print axioms AltMeasure.eta_event
#print axioms AltMeasure.TwoBit.laws
#print axioms AltMeasure.TwoBit.price
#print axioms AltMeasure.TwoBit.negative_mass
#print axioms AltMeasure.TwoBit.factor_iff
#print axioms AltMeasure.TwoBit.sharp
#print axioms AltMeasure.TwoBit.above_cap
#print axioms AltMeasure.TwoBit.null_event
#print axioms AltMeasure.TwoBit.norm_sharp
#print axioms AltMeasure.TwoBit.hidden_sign

end AltMeasure
