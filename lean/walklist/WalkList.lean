import Common

/-!
A position in a list is a copy, even when several positions carry the same pair.
For each label keep the row at each position and permute the column positions.

`Matched.list_plan` applies after the matchings in "A pair of walks" have been fixed.
`Matched.common_grid_iff_list` characterizes the resulting families at a given length.
-/

noncomputable section
open Finset
open scoped Classical

namespace Matched
namespace WalkList

variable {I J Y : Type} {n : ℕ}

/-- The empirical mass of one cell. Positivity of the length is needed for normalization. -/
def empirical (a : Fin n → I × J) (i : I) (j : J) : ℝ :=
  ((univ.filter fun h => a h = (i, j)).card : ℝ) / n

/-- One label's matched pairs, indexed by row position. -/
def pairs (x : Fin n → I × J) (τ : Equiv.Perm (Fin n)) (h : Fin n) : I × J :=
  ((x h).1, (x (τ h)).2)

/-- The same empirical plan works simultaneously for every choice of costs. -/
def plan (x : Fin n → I × J) (σ : Y → Equiv.Perm (Fin n)) (y : Y) : I → J → ℝ :=
  empirical (pairs x (σ y))

theorem scaled_cell (hn : 0 < n) (a : Fin n → I × J) (i : I) (j : J) :
    (n : ℝ) * empirical a i j = ∑ h, if a h = (i, j) then (1 : ℝ) else 0 := by
  rw [empirical, sum_boole, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

variable [Fintype I] [Fintype J]

theorem empirical_cost (hn : 0 < n) (a : Fin n → I × J) (c : I → J → ℝ) :
    (n : ℝ) * (∑ i, ∑ j, empirical a i j * c i j) = ∑ h, c (a h).1 (a h).2 := by
  rw [← Fintype.sum_prod_type (f := fun p : I × J => empirical a p.1 p.2 * c p.1 p.2)]
  simp_rw [mul_sum, ← mul_assoc, scaled_cell hn, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp only [Prod.mk.eta, Fintype.sum_ite_eq]

theorem row_count (hn : 0 < n) (a : Fin n → I × J) (i : I) :
    (n : ℝ) * (∑ j, empirical a i j) = ∑ h, if (a h).1 = i then (1 : ℝ) else 0 := by
  simpa only [mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq']
    using empirical_cost hn a (fun r _ => if r = i then 1 else 0)

theorem col_count (hn : 0 < n) (a : Fin n → I × J) (j : J) :
    (n : ℝ) * (∑ i, empirical a i j) = ∑ h, if (a h).2 = j then (1 : ℝ) else 0 := by
  simpa only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']
    using empirical_cost hn a (fun _ s => if s = j then 1 else 0)

theorem plan_common (hn : 0 < n) (x : Fin n → I × J) (σ : Y → Equiv.Perm (Fin n)) :
    Common (plan x σ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold plan
  refine ⟨fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_, ?_, ?_⟩
  · intro y
    apply mul_left_cancel₀ hn'
    simpa using empirical_cost hn (pairs x (σ y)) (fun _ _ => 1)
  · intro y z i
    apply mul_left_cancel₀ hn'
    rw [row_count hn, row_count hn]
    rfl
  · intro y z j
    apply mul_left_cancel₀ hn'
    rw [col_count hn, col_count hn]
    let f := fun h => if (x h).2 = j then (1 : ℝ) else 0
    exact (Equiv.sum_comp (σ y) f).trans (Equiv.sum_comp (σ z) f).symm

theorem plan_grid (hn : 0 < n) (x : Fin n → I × J) (σ : Y → Equiv.Perm (Fin n))
    (y : Y) (i : I) (j : J) : ∃ m : ℕ, (n : ℝ) * plan x σ y i j = (m : ℝ) := by
  unfold plan empirical
  exact ⟨_, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')⟩

theorem plan_cost (hn : 0 < n) (c : Y → I → J → ℝ) (x : Fin n → I × J)
    (σ : Y → Equiv.Perm (Fin n)) (y : Y) :
    (n : ℝ) * (∑ i, ∑ j, plan x σ y i j * c y i j) =
      ∑ h, c y (x h).1 (x (σ y h)).2 :=
  empirical_cost hn (pairs x (σ y)) (c y)

end WalkList

open WalkList

/-- The plan of a realized list has common marginals and integer cell counts
after scaling by the length. The same scaling turns expected cost into total cost. -/
theorem list_plan {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] {n : ℕ}
    (hn : 0 < n) (c : Y → I → J → ℝ) (x : Fin n → I × J) (σ : Y → Equiv.Perm (Fin n)) :
    ∃ w : Y → I → J → ℝ, Common w ∧
    (∀ y i j, ∃ m : ℕ, (n : ℝ) * w y i j = (m : ℝ)) ∧
    ∀ y, (n : ℝ) * (∑ i, ∑ j, w y i j * c y i j) = ∑ h, c y (x h).1 (x (σ y h)).2 :=
  ⟨plan x σ, plan_common hn x σ, plan_grid hn x σ, plan_cost hn c x σ⟩

namespace WalkList

variable {I J Y : Type} {n : ℕ}

/-- Match copies separately within each fiber of the address map. -/
theorem match_copies {H A : Type} [Fintype H] (f g : H → A)
    (he : ∀ b, (∑ h, if f h = b then (1 : ℝ) else 0) =
      ∑ h, if g h = b then (1 : ℝ) else 0) :
    ∃ ρ : Equiv.Perm H, ∀ h, g (ρ h) = f h := by
  have hcard (b : A) : Fintype.card {h // f h = b} = Fintype.card {h // g h = b} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [sum_boole, Nat.cast_inj] using he b
  let e (b : A) := Fintype.equivOfCardEq (hcard b)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)), ?_⟩
  intro h
  exact (e (f h) ⟨h, rfl⟩).property

variable [Fintype I] [Fintype J]

/-- Enumerate the distinct copies of each cell in a single plan. -/
theorem enumerate (hn : 0 < n) (p : I → J → ℝ) (hmass : ∑ i, ∑ j, p i j = 1)
    (hgrid : ∀ i j, ∃ m : ℕ, (n : ℝ) * p i j = (m : ℝ)) :
    ∃ a : Fin n → I × J, empirical a = p := by
  choose m hm using hgrid
  have total : n = ∑ i, ∑ j, m i j := by
    apply (Nat.cast_inj (R := ℝ)).mp
    simp_rw [Nat.cast_sum, ← hm, ← mul_sum, hmass, mul_one]
  let Copies := Σ i : I, Σ j : J, Fin (m i j)
  let e : Fin n ≃ Copies := Fintype.equivOfCardEq (by
    simpa only [Copies, Fintype.card_sigma, Fintype.card_fin] using total)
  let cell : Copies → I × J := fun t => (t.1, t.2.1)
  refine ⟨fun h => cell (e h), ?_⟩
  funext i j
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)
  rw [scaled_cell hn, hm, Equiv.sum_comp e (fun t => if cell t = (i, j) then (1 : ℝ) else 0)]
  -- Split the sum over copies, select the requested row and column, then count the fiber.
  simp only [Copies, cell, ← univ_sigma_univ, sum_sigma]
  simp only [Prod.mk.injEq, ite_and, sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq']
  simp

/-- Use the same row positions as `x` and take the matching columns from `x`.
The two bijections go in opposite directions so their composite acts on `x`. -/
theorem align (hn : 0 < n) (x a : Fin n → I × J)
    (hr : ∀ i, ∑ j, empirical x i j = ∑ j, empirical a i j)
    (hc : ∀ j, ∑ i, empirical x i j = ∑ i, empirical a i j) :
    ∃ τ : Equiv.Perm (Fin n), empirical (pairs x τ) = empirical a := by
  obtain ⟨ρ, hρ⟩ := match_copies (fun h => (x h).1) (fun h => (a h).1) (by
    intro i
    rw [← row_count hn, ← row_count hn, hr i])
  obtain ⟨κ, hκ⟩ := match_copies (fun h => (a h).2) (fun h => (x h).2) (by
    intro j
    rw [← col_count hn, ← col_count hn, hc j])
  have hpair (h : Fin n) : pairs x (ρ.trans κ) h = a (ρ h) := by
    change ((x h).1, (x (κ (ρ h))).2) = a (ρ h)
    rw [← hρ h, hκ (ρ h)]
  refine ⟨ρ.trans κ, ?_⟩
  funext i j
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)
  rw [scaled_cell hn, scaled_cell hn]
  simp_rw [hpair]
  exact Equiv.sum_comp ρ (fun h => if a h = (i, j) then (1 : ℝ) else 0)

end WalkList

/-- Recover every cell of the original family using a single base list.
A reference label supplies that list, so this direction assumes a nonempty label type. -/
theorem plan_list {I J Y : Type} [Fintype I] [Fintype J] [Nonempty Y] {n : ℕ}
    (hn : 0 < n) (w : Y → I → J → ℝ) (hw : Common w)
    (hgrid : ∀ y i j, ∃ m : ℕ, (n : ℝ) * w y i j = (m : ℝ)) :
    ∃ (x : Fin n → I × J) (σ : Y → Equiv.Perm (Fin n)), w = plan x σ := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨_, hmass, hr, hc⟩ := hw
  choose a ha using fun y => WalkList.enumerate hn (w y) (hmass y) (hgrid y)
  have match_label (y : Y) : ∃ τ : Equiv.Perm (Fin n), empirical (pairs (a y₀) τ) = w y := by
    rw [← ha y]
    apply align hn
    · simp_rw [ha]
      exact hr y₀ y
    · simp_rw [ha]
      exact hc y₀ y
  choose σ hσ using match_label
  exact ⟨a y₀, σ, funext fun y => (hσ y).symm⟩

/-- Exact characterization at a prescribed length, with no choice of cost required. -/
theorem common_grid_iff_list {I J Y : Type} [Fintype I] [Fintype J] [Nonempty Y] {n : ℕ}
    (hn : 0 < n) (w : Y → I → J → ℝ) :
    (Common w ∧ ∀ y i j, ∃ m : ℕ, (n : ℝ) * w y i j = (m : ℝ)) ↔
      ∃ (x : Fin n → I × J) (σ : Y → Equiv.Perm (Fin n)), w = plan x σ := by
  constructor
  · rintro ⟨hw, hgrid⟩
    exact plan_list hn w hw hgrid
  · rintro ⟨x, σ, rfl⟩
    exact ⟨plan_common hn x σ, plan_grid hn x σ⟩

/-- Uniform margins on two points permit a plan with four quarter-masses.
It cannot be the empirical plan of two positions, regardless of the label count. -/
theorem WalkList.margins_not_enough {Y : Type} [Nonempty Y] :
    ∃ w : Y → Bool → Bool → ℝ, Common w ∧
      (∀ y i, ∑ j, w y i j = 1 / 2) ∧ (∀ y j, ∑ i, w y i j = 1 / 2) ∧
      ¬ ∃ (x : Fin 2 → Bool × Bool) (σ : Y → Equiv.Perm (Fin 2)), w = plan x σ := by
  let w : Y → Bool → Bool → ℝ := fun _ _ _ => 1 / 4
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · norm_num [w, Common, Fintype.sum_bool]
  · norm_num [w, Fintype.sum_bool]
  · norm_num [w, Fintype.sum_bool]
  rintro ⟨x, σ, he⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨m, hm⟩ := plan_grid (by decide) x σ y false false
  rw [← he] at hm
  have hm0 : m = 0 := (Nat.cast_lt_one (α := ℝ)).mp (by rw [← hm]; norm_num [w])
  norm_num [w, hm0] at hm

#print axioms list_plan
#print axioms plan_list
#print axioms common_grid_iff_list
#print axioms WalkList.margins_not_enough

end Matched
