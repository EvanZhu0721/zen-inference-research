import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Basic

/-!
# A pair of walks, one realization at a time

A position carries a row and a column. A step exchanges the two column
partners of its endpoints for its own label. Positions remain distinct even
when they carry identical data.
-/

open Finset

namespace Matched
namespace WalkSwitch

/-- When both endpoints are fixed, only those two summands change. -/
private theorem swap_delta {V A : Type*} [Fintype V] [DecidableEq V] [AddCommGroup A]
    (w : V → V → A) (σ : Equiv.Perm V) {u v : V}
    (huv : u ≠ v) (hu : σ u = u) (hv : σ v = v) :
    (∑ h, w h (σ (Equiv.swap u v h))) = (∑ h, w h (σ h)) +
      (w u v + w v u - w u u - w v v) := by
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, ← sum_subset (subset_univ {u, v})]
  · rw [sum_pair huv, Equiv.swap_apply_left, Equiv.swap_apply_right, hu, hv,
      sub_add_sub_comm, sub_sub]
  · intro h _ hh
    simp only [mem_insert, mem_singleton, not_or] at hh
    rw [Equiv.swap_apply_of_ne_of_ne hh.1 hh.2, sub_self]

/-- Exchange the endpoints of every edge of a finite matching. The same
permutation works for every weight function into any additive abelian group. -/
theorem matching {E V : Type*} [Fintype V] (a b : E → V) (s : Finset E)
    (hloop : ∀ i ∈ s, a i ≠ b i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j) :
    ∃ σ : Equiv.Perm V,
      (∀ i ∈ s, σ (a i) = b i ∧ σ (b i) = a i) ∧
      (∀ h, (∀ i ∈ s, h ≠ a i ∧ h ≠ b i) → σ h = h) ∧
      ∀ {A : Type*} [AddCommGroup A] (w : V → V → A),
        (∑ h, w h (σ h)) = (∑ h, w h h) +
          ∑ i ∈ s, (w (a i) (b i) + w (b i) (a i) - w (a i) (a i) - w (b i) (b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Equiv.refl V, ?_, fun _ _ => rfl, ?_⟩
    · simp
    · intro A _ w
      simp
  | @insert i s hi ih =>
    have hi' := mem_insert_self i s
    have old : ∀ j ∈ s, j ∈ insert i s := fun _ hj => mem_insert_of_mem hj
    obtain ⟨σ, moves, fixes, cost⟩ := ih
      (fun j hj => hloop j (old j hj))
      (fun j hj k hk => hsep j (old j hj) k (old k hk))
    have sep (j) (hj : j ∈ s) := hsep i hi' j (old j hj) (ne_of_mem_of_not_mem hj hi).symm
    have left := fixes (a i) fun j hj => ⟨(sep j hj).1, (sep j hj).2.1⟩
    have right := fixes (b i) fun j hj => (sep j hj).2.2
    refine ⟨(Equiv.swap (a i) (b i)).trans σ, ?_, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp [left, right]
      · obtain ⟨haa, hab, hba, hbb⟩ := sep j hj
        rw [Equiv.trans_apply, Equiv.trans_apply,
          Equiv.swap_apply_of_ne_of_ne haa.symm hba.symm,
          Equiv.swap_apply_of_ne_of_ne hab.symm hbb.symm]
        exact moves j hj
    · intro h hh
      obtain ⟨ha, hb⟩ := hh i hi'
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ha hb]
      exact fixes h fun j hj => hh j (old j hj)
    · intro A _ w
      simp only [Equiv.trans_apply]
      rw [swap_delta w σ (hloop i hi') left right, cost, sum_insert hi, add_assoc,
        add_comm (∑ j ∈ s, _)]

/-- One permutation per label. Both directions of every prescribed exchange
and all untouched positions are specified before weights are chosen. -/
theorem path_switches {Y : Type*} [Fintype Y] {n : ℕ} (f : Fin n → Y)
    (ha : ∀ i j : Fin n, i.succ = j.castSucc → f i ≠ f j) :
    ∃ σ : Y → Equiv.Perm (Fin (n+1)),
      (∀ i, σ (f i) i.castSucc = i.succ ∧ σ (f i) i.succ = i.castSucc) ∧
      (∀ y h, (∀ i, f i = y → h ≠ i.castSucc ∧ h ≠ i.succ) → σ y h = h) ∧
      ∀ {A : Type*} [AddCommGroup A] (w : Y → Fin (n+1) → Fin (n+1) → A),
        (∑ y, ∑ h, w y h (σ y h)) = (∑ h, ∑ y, w y h h) +
          ∑ i, (w (f i) i.castSucc i.succ + w (f i) i.succ i.castSucc -
            w (f i) i.castSucc i.castSucc - w (f i) i.succ i.succ) := by
  classical
  let edges (y : Y) := univ.filter fun i => f i = y
  have label (y : Y) (i : Fin n) : i ∈ edges y ↔ f i = y := by simp [edges]
  have separated (y : Y) (i : Fin n) (hi : i ∈ edges y) (j : Fin n) (hj : j ∈ edges y)
      (hne : i ≠ j) :
      i.castSucc ≠ j.castSucc ∧ i.castSucc ≠ j.succ ∧
      i.succ ≠ j.castSucc ∧ i.succ ≠ j.succ := by
    have hsame := ((label y i).mp hi).trans ((label y j).mp hj).symm
    exact ⟨fun e => hne (Fin.castSucc_injective n e), fun e => ha j i e.symm hsame.symm,
      fun e => ha i j e hsame, fun e => hne (Fin.succ_injective n e)⟩
  have per (y : Y) := matching Fin.castSucc Fin.succ (edges y)
    (fun _ _ => ne_of_lt (Fin.castSucc_lt_succ_iff.mpr le_rfl)) (separated y)
  let σ := fun y => (per y).choose
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro i
    exact (per (f i)).choose_spec.1 i ((label (f i) i).mpr rfl)
  · intro y h hh
    exact (per y).choose_spec.2.1 h fun i hi => hh i ((label y i).mp hi)
  · intro A _ w
    let d (i : Fin n) (y : Y) := w y i.castSucc i.succ + w y i.succ i.castSucc -
      w y i.castSucc i.castSucc - w y i.succ i.succ
    calc
      (∑ y, ∑ h, w y h (σ y h)) =
          ∑ y, ((∑ h, w y h h) + ∑ i ∈ edges y, d i y) :=
        sum_congr rfl fun y _ => (per y).choose_spec.2.2 (w y)
      _ = (∑ h, ∑ y, w y h h) + ∑ i, d i (f i) := by
        rw [sum_add_distrib, sum_comm]
        congr 1
        simp only [edges, sum_filter]
        rw [sum_comm]
        simp only [Fintype.sum_ite_eq]

/-- A shared vertex of two equally labeled consecutive steps invalidates even
the scalar identity for some binary costs. Test the single diagonal cell
of that label and vertex, with distinct positions as row and column data. -/
theorem collision_obstruction {Y : Type*} [Fintype Y] {n : ℕ}
    (f : Fin n → Y) (i j : Fin n) (touch : i.succ = j.castSucc) (same : f i = f j) :
    ∃ w : Y → Fin (n+1) → Fin (n+1) → ℝ,
      (∀ y a b, w y a b = 0 ∨ w y a b = 1) ∧
      ∀ σ : Y → Equiv.Perm (Fin (n+1)),
      (∑ h, ∑ y, w y h h) +
        (∑ k, (w (f k) k.castSucc k.succ + w (f k) k.succ k.castSucc -
          w (f k) k.castSucc k.castSucc - w (f k) k.succ k.succ)) <
        ∑ y, ∑ h, w y h (σ y h) := by
  classical
  let w (y : Y) (a b : Fin (n+1)) : ℝ :=
    if i.succ = a then (if f i = y then (if a = b then 1 else 0) else 0) else 0
  have baseline : (∑ h, ∑ y, w y h h) = 1 := by
    rw [sum_comm]
    simp only [w, Fintype.sum_ite_eq, if_true]
  have cross (k : Fin n) : w (f k) k.castSucc k.succ + w (f k) k.succ k.castSucc = 0 := by
    have hk : k.castSucc ≠ k.succ := ne_of_lt (Fin.castSucc_lt_succ_iff.mpr le_rfl)
    simp [w, hk, hk.symm]
  -- The shared position occurs once as a left endpoint and once as a right endpoint.
  have hit (g : Fin n → Fin (n+1)) (hg : Function.Injective g) (t : Fin n)
      (hv : i.succ = g t) (hy : f i = f t) : (∑ k, w (f k) (g k) (g k)) = 1 := by
    rw [sum_eq_single_of_mem t (mem_univ t)]
    · simp [w, hv, hy]
    · intro k _ hkt
      have hne : i.succ ≠ g k := fun he => hkt (hg (he.symm.trans hv))
      simp [w, hne]
  refine ⟨w, ?_, ?_⟩
  · intro y a b
    simp only [w]
    split_ifs <;> simp
  intro σ
  simp only [baseline, cross, sum_sub_distrib, sum_const_zero,
    hit Fin.castSucc (Fin.castSucc_injective n) j touch same,
    hit Fin.succ (Fin.succ_injective n) i rfl rfl]
  rw [← add_sub_assoc, add_sub_cancel, zero_sub]
  simp only [w, Fintype.sum_ite_eq]
  apply lt_of_lt_of_le (neg_lt_zero.mpr zero_lt_one)
  split <;> simp

end WalkSwitch

/-- The two walks' total cost, relative to pairing the row and column at
each position. Entries of either coordinate of `x` may repeat. -/
theorem swap_path {I J Y : Type} [Fintype Y] {n : ℕ}
    (c : Y → I → J → ℝ) (x : Fin (n+1) → I × J) (f : Fin n → Y)
    (ha : ∀ i j : Fin n, i.succ = j.castSucc → f i ≠ f j) :
    ∃ σ : Y → Equiv.Perm (Fin (n+1)),
     (∑ y, ∑ h, c y (x h).1 (x (σ y h)).2) =
     (∑ h, ∑ y, c y (x h).1 (x h).2) +
     ∑ i, (c (f i) (x i.castSucc).1 (x i.succ).2 + c (f i) (x i.succ).1 (x i.castSucc).2 -
       c (f i) (x i.castSucc).1 (x i.castSucc).2 - c (f i) (x i.succ).1 (x i.succ).2) := by
  obtain ⟨σ, _, _, cost⟩ := WalkSwitch.path_switches f ha
  exact ⟨σ, cost fun y h k => c y (x h).1 (x k).2⟩

end Matched

#print axioms Matched.WalkSwitch.matching
#print axioms Matched.WalkSwitch.path_switches
#print axioms Matched.WalkSwitch.collision_obstruction
#print axioms Matched.swap_path
