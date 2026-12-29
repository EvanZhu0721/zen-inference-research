import Common
import Mathlib.Dynamics.PeriodicPts
import Mathlib.Logic.Equiv.Fin

/-!
# Alternating cycles for two answers

Orient the false plan from rows to columns and the true plan back to rows.
One outgoing edge per active vertex suffices. A periodic orbit of the resulting
two-step map visits distinct rows and distinct columns.
-/

noncomputable section
open Finset Function
open scoped Classical

namespace Matched

/-- A self-map of a nonempty finite set has a periodic orbit without
repetitions. The first chosen point may lie outside that orbit. -/
theorem exists_simple_orbit {A : Type*} [Finite A] [Nonempty A] (T : A → A) :
    ∃ (s : ℕ) (r : Fin s → A), 1 ≤ s ∧ Injective r ∧
      ∀ a, T (r a) = r (finRotate s a) := by
  obtain ⟨x⟩ := ‹Nonempty A›
  obtain ⟨m, n, hmn, h⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => T^[k] x) (fun _ => Set.mem_univ _)
  let y := T^[m] x
  have hp : IsPeriodicPt T (n - m) y := by
    change T^[n - m] (T^[m] x) = T^[m] x
    rw [← iterate_add_apply, Nat.sub_add_cancel hmn.le]
    exact h.symm
  let s := minimalPeriod T y
  have hs : 0 < s := hp.minimalPeriod_pos (Nat.sub_pos_of_lt hmn)
  refine ⟨s, fun a => T^[a.val] y, hs, ?_, ?_⟩
  · intro a b hab
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := T) (x := y) a.isLt b.isLt).mp hab)
  · have step : ∀ {k : ℕ} (a : Fin k), (finRotate k a).val = (a.val + 1) % k := by
      rintro (_|k) a
      · exact Fin.elim0 a
      · rw [finRotate_succ_apply, Fin.add_def]
        exact Nat.add_mod_mod a.val 1 (k + 1)
    intro a
    change T (T^[a.val] y) = T^[(finRotate s a).val] y
    rw [step, ← iterate_succ_apply' T]
    exact iterate_mod_minimalPeriod_eq.symm

private theorem positive_term {A : Type*} [Fintype A] {p : A → ℝ}
    (hs : 0 < ∑ a, p a) : ∃ a, 0 < p a := by
  by_contra! h
  exact hs.not_le (sum_nonpos fun i _ => h i)

variable {I J : Type} [Fintype I] [Fintype J]

/-- A common pair of plans contains a simple alternating cycle in its
strictly positive support. A single cell used in both directions is allowed. -/
theorem Common.exists_simple_cycle {w : Bool → I → J → ℝ} (hw : Common w) :
    ∃ (s : ℕ) (f : Fin s → I) (g : Fin s → J),
      1 ≤ s ∧ s ≤ min (Fintype.card I) (Fintype.card J) ∧
      Injective f ∧ Injective g ∧
      ∀ a, 0 < w false (f a) (g a) ∧ 0 < w true (f (finRotate s a)) (g a) := by
  obtain ⟨hn, hm, hr, hc⟩ := hw
  let R := {i : I // 0 < ∑ j, w false i j}
  let C := {j : J // 0 < ∑ i, w true i j}
  have hR : Nonempty R := by
    obtain ⟨i, hi⟩ := positive_term (show 0 < ∑ i, ∑ j, w false i j by
      rw [hm false]
      exact zero_lt_one)
    exact ⟨⟨i, hi⟩⟩
  have forward : ∀ i : R, ∃ j : C, 0 < w false i.val j.val := by
    intro i
    obtain ⟨j, hj⟩ := positive_term i.property
    refine ⟨⟨j, ?_⟩, hj⟩
    rw [hc true false]
    exact hj.trans_le (single_le_sum (fun k _ => hn false k j) (mem_univ _))
  have backward : ∀ j : C, ∃ i : R, 0 < w true i.val j.val := by
    intro j
    obtain ⟨i, hi⟩ := positive_term j.property
    refine ⟨⟨i, ?_⟩, hi⟩
    rw [hr false true]
    exact hi.trans_le (single_le_sum (fun k _ => hn true i k) (mem_univ _))
  obtain ⟨col, hcol⟩ := Classical.skolem.mp forward
  obtain ⟨row, hrow⟩ := Classical.skolem.mp backward
  obtain ⟨s, r, hs, hrinj, step⟩ := exists_simple_orbit (row ∘ col)
  let f : Fin s → I := fun a => (r a).val
  let g : Fin s → J := fun a => (col (r a)).val
  have hf : Injective f := Subtype.val_injective.comp hrinj
  have hg : Injective g := by
    -- Equal columns force equal successor rows, and rotation is injective.
    intro a b hab
    have he : col (r a) = col (r b) := Subtype.ext hab
    apply (finRotate s).injective
    apply hrinj
    rw [← step, ← step]
    exact congrArg row he
  refine ⟨s, f, g, hs, le_min ?_ ?_, hf, hg, ?_⟩
  · simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  · simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hg
  · intro a
    refine ⟨hcol (r a), ?_⟩
    change 0 < w true (r (finRotate s a)).val (g a)
    rw [← step]
    exact hrow (col (r a))

variable {s : ℕ} (f : Fin s → I) (g : Fin s → J)

/-- The row on the outgoing or returning edge at position `a`. -/
def cycleRow (y : Bool) (a : Fin s) : I :=
  if y then f (finRotate s a) else f a

/-- Push forward the uniform measure on positions for each orientation.
Repeated occurrences contribute separately, even for a nonsimple walk. -/
def cyclePlan (y : Bool) (i : I) (j : J) : ℝ :=
  (∑ a, if g a = j then (if cycleRow f y a = i then (1 : ℝ) else 0) else 0) / s

/-- On a simple cycle every selected edge has mass exactly `1 / s`. -/
theorem cyclePlan_edge (hg : Injective g) (y : Bool) (a : Fin s) :
    cyclePlan f g y (cycleRow f y a) (g a) = 1 / (s : ℝ) := by
  unfold cyclePlan
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp
  · intro b _ hba
    exact if_neg (hg.ne hba)

/-- The row histogram is unchanged by rotating the list. -/
theorem cyclePlan_row (y : Bool) (i : I) :
    ∑ j, cyclePlan f g y i j = (∑ a, if f a = i then (1 : ℝ) else 0) / s := by
  unfold cyclePlan
  rw [← sum_div, sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  cases y
  · rfl
  · exact congrArg (fun z : ℝ => z / s)
      (Equiv.sum_comp (finRotate s) (fun a => if f a = i then (1 : ℝ) else 0))

theorem cyclePlan_col (y : Bool) (j : J) :
    ∑ i, cyclePlan f g y i j = (∑ a, if g a = j then (1 : ℝ) else 0) / s := by
  unfold cyclePlan
  rw [← sum_div, sum_comm]
  simp only [sum_ite_irrel, sum_ite_eq, mem_univ, if_true, sum_const_zero]

/-- Integration against either plan reduces to a uniform average over positions. -/
theorem cyclePlan_sum_mul (y : Bool) (c : I → J → ℝ) :
    ∑ i, ∑ j, cyclePlan f g y i j * c i j =
      (∑ a, c (cycleRow f y a) (g a)) / s := by
  simp only [cyclePlan, div_mul_eq_mul_div, sum_mul, ite_mul, zero_mul, one_mul, ← sum_div]
  simp_rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset (Fin s)))]
  simp only [sum_ite_eq, mem_univ, if_true]
  rw [sum_comm]
  simp

/-- A closed walk of any positive length gives two common marginals.
The rows and columns may repeat. -/
theorem cyclePlan_common (hs : 1 ≤ s) : Common (cyclePlan f g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y i j
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro a _
    split_ifs <;> simp
  · intro y
    have h : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
    simpa [div_self h] using cyclePlan_sum_mul f g y (fun _ _ => 1)
  · intro y z i
    rw [cyclePlan_row, cyclePlan_row]
  · intro y z j
    rw [cyclePlan_col, cyclePlan_col]

/-- The mean in equation (3), with one returning edge per outgoing edge. -/
theorem cyclePlan_cost (c : Bool → I → J → ℝ) :
    ∑ y, ∑ i, ∑ j, cyclePlan f g y i j * c y i j =
      (∑ a, (c false (f a) (g a) + c true (f (finRotate s a)) (g a))) / s := by
  rw [Fintype.sum_bool, cyclePlan_sum_mul, cyclePlan_sum_mul, add_comm,
    ← add_div, ← sum_add_distrib]
  rfl

/-- There is no additional support beyond the listed cells, with or without repetition. -/
theorem cyclePlan_pos_iff (hs : 1 ≤ s) (y : Bool) (i : I) (j : J) :
    0 < cyclePlan f g y i j ↔ ∃ a, cycleRow f y a = i ∧ g a = j := by
  rw [cyclePlan, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hs)]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := positive_term h
    refine ⟨a, ?_⟩
    split_ifs at ha with hj hi
    · exact ⟨hi, hj⟩
    · exact (lt_irrefl _ ha).elim
    · exact (lt_irrefl _ ha).elim
  · rintro ⟨a, rfl, rfl⟩
    refine sum_pos' (fun b _ => ?_) ⟨a, mem_univ _, ?_⟩
    · split_ifs <;> simp
    · simp

theorem cyclePlan_supported {w : Bool → I → J → ℝ} (hs : 1 ≤ s)
    (he : ∀ a, 0 < w false (f a) (g a) ∧ 0 < w true (f (finRotate s a)) (g a)) :
    ∀ y i j, 0 < cyclePlan f g y i j → 0 < w y i j := by
  intro y i j hp
  obtain ⟨a, rfl, rfl⟩ := (cyclePlan_pos_iff f g hs y i j).mp hp
  cases y
  · exact (he a).1
  · exact (he a).2

/-- Contact with the early masses gives the cycle mean directly. The two
lists may repeat. Only their combined early mass needs to be constant. -/
theorem cycle_mean_of_contact {w c : Bool → I → J → ℝ}
    {u : Bool → I → ℝ} {v : Bool → J → ℝ} {t : ℝ} (hs : 1 ≤ s)
    (he : ∀ a, 0 < w false (f a) (g a) ∧ 0 < w true (f (finRotate s a)) (g a))
    (contact : ∀ y i j, 0 < w y i j → c y i j = u y i + v y j)
    (flat : ∀ i j, ∑ y, (u y i + v y j) = t) :
    (∑ a, (c false (f a) (g a) + c true (f (finRotate s a)) (g a))) / s = t := by
  have h0 := fun a => contact false _ _ (he a).1
  have h1 := fun a => contact true _ _ (he a).2
  have rotate : (∑ a, u true (f (finRotate s a))) = ∑ a, u true (f a) :=
    Equiv.sum_comp (finRotate s) (fun a => u true (f a))
  calc
    _ = (∑ a, ∑ y, (u y (f a) + v y (g a))) / s := by
      simp only [h0, h1, Fintype.sum_bool]
      simp only [sum_add_distrib, rotate]
      exact congrArg (fun z : ℝ => z / s) (add_comm _ _)
    _ = t := by
      have h : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
      simp only [flat]
      simp [mul_comm (s : ℝ), h]

/-! ### An independent optimality check

From an optimum, take a small step away from another feasible plan whose
positive support is contained in the optimum's. The step preserves feasibility
even if the inclusion is strict. Costs can have either sign.
-/

private theorem support_scale {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h : ∀ x, 0 < q x → 0 < p x) :
    ∃ e : ℝ, 0 < e ∧ ∀ x, e * q x ≤ p x := by
  let S := univ.filter fun x => 0 < q x
  suffices ∃ e : ℝ, 0 < e ∧ ∀ x ∈ S, e ≤ p x / q x by
    obtain ⟨e, he, hl⟩ := this
    refine ⟨e, he, fun x => ?_⟩
    by_cases hx : 0 < q x
    · exact (le_div_iff hx).mp (hl x (mem_filter.mpr ⟨mem_univ _, hx⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos he.le (le_of_not_gt hx)).trans (hp x)
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx, hl⟩ := S.exists_min_image (fun a => p a / q a) hS
    have hq := (mem_filter.mp hx).2
    exact ⟨_, div_pos (h x hq) hq, hl⟩
  · exact ⟨1, zero_lt_one, fun x hx => (hS ⟨x, hx⟩).elim⟩

/-- Every common plan supported inside a minimizer is also a minimizer.
`Tests c t` supplies the lower bound on all feasible plans. -/
theorem Common.cost_eq_of_support {Y : Type} [Fintype Y] {w z c : Y → I → J → ℝ} {t : ℝ}
    (hw : Common w) (hz : Common z) (hsub : ∀ y i j, 0 < z y i j → 0 < w y i j)
    (lower : Tests c t) (attain : ∑ y, ∑ i, ∑ j, w y i j * c y i j = t) :
    ∑ y, ∑ i, ∑ j, z y i j * c y i j = t := by
  obtain ⟨e, he, small⟩ := support_scale
    (fun a : Y × I × J => w a.1 a.2.1 a.2.2) (fun a => z a.1 a.2.1 a.2.2)
    (fun a => hw.1 a.1 a.2.1 a.2.2) (fun a => hsub a.1 a.2.1 a.2.2)
  let q := fun y i j => (1 + e) * w y i j - e * z y i j
  have hq : Common q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y i j
      apply sub_nonneg.mpr
      exact (small (y, i, j)).trans
        (le_mul_of_one_le_left (hw.1 y i j) (le_add_of_nonneg_right he.le))
    · intro y
      simp only [q, sum_sub_distrib, ← mul_sum, hw.2.1, hz.2.1, mul_one, add_sub_cancel_right]
    · intro y b i
      simp only [q, sum_sub_distrib, ← mul_sum, hw.2.2.1 y b i, hz.2.2.1 y b i]
    · intro y b j
      simp only [q, sum_sub_distrib, ← mul_sum, hw.2.2.2 y b j, hz.2.2.2 y b j]
  have h := lower q hq
  simp only [q, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, attain] at h
  rw [add_mul, one_mul, le_sub_iff_add_le, add_le_add_iff_left] at h
  exact le_antisymm ((mul_le_mul_left he).mp h) (lower z hz)

/-- Every nonempty closed walk obeys the common-plan lower bound. -/
theorem Tests.le_cycle_mean {c : Bool → I → J → ℝ} {t : ℝ} (lower : Tests c t)
    (hs : 1 ≤ s) :
    t ≤ (∑ a, (c false (f a) (g a) + c true (f (finRotate s a)) (g a))) / s := by
  rw [← cyclePlan_cost]
  exact lower _ (cyclePlan_common f g hs)

/-- Given an attained common-plan minimum, a simple alternating cycle in
the supplied plan attains the same value. Together with `Tests.le_cycle_mean`
this identifies the minimum in equation (3). -/
theorem Common.exists_optimal_simple_cycle {w c : Bool → I → J → ℝ} {t : ℝ}
    (hw : Common w) (lower : Tests c t) (attain : ∑ y, ∑ i, ∑ j, w y i j * c y i j = t) :
    ∃ (s : ℕ) (f : Fin s → I) (g : Fin s → J),
      1 ≤ s ∧ s ≤ min (Fintype.card I) (Fintype.card J) ∧
      Injective f ∧ Injective g ∧
      (∀ a, 0 < w false (f a) (g a) ∧ 0 < w true (f (finRotate s a)) (g a)) ∧
      Common (cyclePlan f g) ∧
      (∑ a, (c false (f a) (g a) + c true (f (finRotate s a)) (g a))) / s = t := by
  obtain ⟨s, f, g, hs, hb, hf, hg, he⟩ := hw.exists_simple_cycle
  have hz := cyclePlan_common f g hs
  refine ⟨s, f, g, hs, hb, hf, hg, he, hz, ?_⟩
  rw [← cyclePlan_cost]
  exact hw.cost_eq_of_support hz (cyclePlan_supported f g hs he) lower attain

#print axioms exists_simple_orbit
#print axioms positive_term
#print axioms Common.exists_simple_cycle
#print axioms cyclePlan_edge
#print axioms cyclePlan_row
#print axioms cyclePlan_col
#print axioms cyclePlan_sum_mul
#print axioms cyclePlan_common
#print axioms cyclePlan_cost
#print axioms cyclePlan_pos_iff
#print axioms cyclePlan_supported
#print axioms cycle_mean_of_contact
#print axioms support_scale
#print axioms Common.cost_eq_of_support
#print axioms Tests.le_cycle_mean
#print axioms Common.exists_optimal_simple_cycle

end Matched
