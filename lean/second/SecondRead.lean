import ExtractStop
import PackStop
import EraseFloor

open Finset SquareFlow
noncomputable section
namespace PrivateRead.SecondRead
open TailThinning MarginalCover

variable {Q A Y : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [Nonempty A]
  [Fintype Y] [Nonempty Y] {P : (Q → A) → Y → ℝ} {a : Y → ℝ}
  (hr : 1 < Fintype.card Q) (hp : ∀ x y, 0 ≤ P x y) (hm : ∀ x, ∑ y, P x y = 1)

/-- With prescribed masses at the root, the program describes exactly
the attainable uniform bounds on the probability of a second read. -/
theorem fixed_iff (ha : ∀ y, 0 ≤ a y) (t : ℝ) :
    (∃ D : Draw (Tree Q A Y), Exact P D ∧ (∀ y, now D y = a y) ∧
      ∀ x, tail D 1 x ≤ t) ↔
    Reaches (fun x y => P x y - a y) (1 - (∑ y, a y) - t) := by
  constructor
  · rintro ⟨D, hD, hnow, ht⟩
    exact ExtractStop.reaches hr hD (funext hnow).symm ht
  · rintro ⟨f, c, hf, hs⟩
    obtain ⟨D, hD, hnow, _, ht⟩ := PackStop.compile hr hp hm ha hf
    refine ⟨D, hD, hnow, fun x => ?_⟩
    rw [ht]
    exact sub_le_comm.mp hs

/-- An optimal tape and a certificate for *all* competing tapes.
The tape has the same tail at every input. Its competitor's most
expensive input is allowed to depend on the competitor. -/
theorem fixed_optimal (ha : ∀ y, 0 ≤ a y) (hcap : ∀ y, a y ≤ floorMass P y) :
    ∃ (D : Draw (Tree Q A Y)) (ρ : Q → A → ℝ) (μ : Y → (Q → A) → ℝ) (t : ℝ),
      Exact P D ∧ (∀ y, now D y = a y) ∧ (∀ x, tail D 1 x = t) ∧ Covers ρ μ ∧
      (∀ y, 1 ≤ ∑ x, μ y x ∧ (∑ x, μ y x) ≤ (Fintype.card Q : ℝ)) ∧
      t = 1 - (∑ y, a y) - price (fun x y => P x y - a y) μ ∧
      ∀ E : Draw (Tree Q A Y), Exact P E → (∀ y, now E y = a y) →
        ∃ x, t ≤ tail E 1 x := by
  letI : Nonempty Q := Fintype.card_pos_iff.mp (Nat.zero_lt_one.trans hr)
  have hR (x : Q → A) (y : Y) : 0 ≤ P x y - a y :=
    sub_nonneg.mpr ((hcap y).trans (least_le (fun z => P z y) x))
  obtain ⟨f, c, ρ, μ, hf, hμ, hmass, he⟩ := MarginalCover.optimum hR
  obtain ⟨D, hD, hd, _, ht⟩ := PackStop.compile hr hp hm ha hf
  refine ⟨D, ρ, μ, _, hD, hd, ht, hμ, hmass, by rw [he], ?_⟩
  intro E hE haE
  obtain ⟨x, g, e, hg, _, hx, _⟩ := ExtractStop.extract hr hE
  rw [funext haE] at hg hx
  have hle := weak_duality hg hμ
  exact ⟨x, by linarith only [hx, he, hle]⟩

/-- Extract an optimizer of the program with no immediate answers. -/
theorem initial :
    ∃ f c, Feasible P f c ∧ 1 - ∑ i, c i = TailThinning.frontier P 1 0 := by
  obtain ⟨D, hD, hb, ht⟩ :=
    frontier_attained Nat.zero_lt_one hr hp hm le_rfl (common_bounds hp hm).1
  obtain ⟨z, f, c, hf, _, he, hz⟩ := ExtractStop.extract hr hD
  have hp' : Feasible P f c := by
    refine ⟨hf.nonneg, hf.total, fun x y => (hf.fits x y).trans (sub_le_self _ ?_)⟩
    apply (D.mean_const 0).symm.le.trans
    apply Draw.mean_mono
    intro T
    cases T with
    | stop u => simp only [Tree.root, hit]; split <;> simp
    | ask _ _ => exact le_rfl
  have hlow : TailThinning.frontier P 1 0 ≤ tail D 1 z :=
    frontier_le ⟨D, hD, hb, hz⟩
  rw [sum_now, hb] at he
  exact ⟨f, c, hp', by linarith only [he, ht z, hlow]⟩

/-- Reserving any feasible vector of immediate answers has a
per-answer bound, including when the old probability is zero. -/
theorem reserve (ha : ∀ y, 0 ≤ a y) (hcap : ∀ y, a y ≤ floorMass P y) :
    let t := TailThinning.frontier P 1 0
    ∃ D : Draw (Tree Q A Y), Exact P D ∧ (∀ y, now D y = a y) ∧
      ∀ x, tail D 1 x ≤ t + ((Fintype.card Q : ℝ) - 1) * ∑ y, min (a y) t := by
  obtain ⟨f, c, hf, ht⟩ := initial hr hp hm
  apply (fixed_iff hr hp hm ha _).mpr
  simpa only [ht] using EraseFloor.reaches_reserve hr hm hf ha hcap

/-- Equation (10) for the actual two endpoint values, on the full
product and without any postulate about existence of an optimizer. -/
theorem factor :
    let t := TailThinning.frontier P 1 0
    let t' := TailThinning.frontier P 1 (commonMass P)
    let R := 1 + ((Fintype.card Q : ℝ) - 1) * (Fintype.card Y : ℝ)
    t' ≤ t + ((Fintype.card Q : ℝ) - 1) * ∑ y, min (floorMass P y) t ∧
      t + ((Fintype.card Q : ℝ) - 1) * (∑ y, min (floorMass P y) t) ≤ R * t := by
  intro t t' R
  have ha (y : Y) : 0 ≤ floorMass P y := by
    obtain ⟨x, hx⟩ := least_attained (fun x => P x y)
    rw [floorMass, hx]
    exact hp x y
  obtain ⟨D, hD, hnow, ht⟩ := reserve hr hp hm ha (fun _ => le_rfl)
  constructor
  · exact frontier_le ⟨D, hD, by rw [← sum_now, funext hnow]; rfl, ht⟩
  · have hr' : 1 ≤ (Fintype.card Q : ℝ) := by exact_mod_cast hr.le
    dsimp only [R]
    rw [add_mul, one_mul, mul_assoc]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hr')
    calc
      _ ≤ ∑ _y : Y, t := sum_le_sum fun _ _ => min_le_right _ _
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end PrivateRead.SecondRead
