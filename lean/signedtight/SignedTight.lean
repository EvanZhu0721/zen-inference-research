import Price

/-! Sharp examples for Theorem 2 of `two-addresses.md`, §3.
The price uses clipped costs. The final test uses the original probabilities. -/

noncomputable section
open Finset
open scoped Classical

namespace Matched

/-- At the intersection of this row and column neither address alone can
certify any answer. The zero locations may depend on the answer. -/
theorem price_one_of_cross_zeros {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]
    [Nonempty I] [Nonempty J] [Nonempty Y] {P : I → J → Y → ℝ}
    (hp : ∀ i j y, 0 ≤ P i j y) (hr : ∀ i j, ∑ y, P i j y = 1)
    (i₀ : I) (j₀ : J)
    (hz : ∀ y, (∃ j, P i₀ j y = 0) ∧ (∃ i, P i j₀ y = 0)) :
    Price P 1 := by
  have upper (x : ℝ) (hx : 1 ≤ x) : Capped P x :=
    (access_iff hp hr x).mpr fun w hw => (sub_nonpos.mpr hx).trans (tests_zero hp w hw)
  refine ⟨fun x => ⟨fun hx => ?_, upper x⟩, constant_cost hp hr le_rfl (upper 1 le_rfl)⟩
  obtain ⟨u, v, hu, hv, hdom, hmass⟩ :=
    (common_marginals (fun y i j => P i j y) (fun y i j => hp i j y) (1 - x)).mpr
      ((access_iff hp hr x).mp hx)
  apply sub_nonpos.mp
  refine (hmass i₀ j₀).trans (sum_nonpos fun y _ => ?_)
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := hz y
  linarith only [hdom y i₀ j, hdom y i j₀, hu y i, hv y j, hi, hj]

namespace SignedTight

variable {Y : Type}

private def atom (x y : Y) : ℝ := if x = y then 1 else 0

private theorem atom_nonneg (x y : Y) : 0 ≤ atom x y :=
  ite_nonneg zero_le_one le_rfl

private theorem sum_atom [Fintype Y] (x : Y) : ∑ y, atom x y = 1 := by
  simp [atom]

/-- Work in units of 1/(k+1). Repair the sole deficit if there is one.
Otherwise use a maximum, which is positive since the total is positive.
In both cases every zero survives. -/
private theorem repair [Fintype Y] [Nonempty Y] (q : Y → ℝ)
    (hs : 0 < ∑ y, q y) (hb : ∀ y, -1 ≤ q y)
    (hu : ∀ y z, q y < 0 → q z < 0 → y = z) :
    ∃ a, q a ≠ 0 ∧ ∀ y, 0 ≤ q y + atom a y := by
  by_cases h : ∃ y, q y < 0
  · obtain ⟨a, ha⟩ := h
    refine ⟨a, ha.ne, fun y => ?_⟩
    by_cases hy : q y < 0
    · rw [atom, if_pos (hu a y ha hy)]
      linarith only [hb y]
    · exact add_nonneg (le_of_not_gt hy) (atom_nonneg a y)
  · obtain ⟨a, _, hmax⟩ := exists_max_image univ q univ_nonempty
    have ha : 0 < q a := lt_of_not_ge fun hn =>
      not_le_of_gt hs (sum_nonpos fun y hy => (hmax y hy).trans hn)
    exact ⟨a, ha.ne', fun y =>
      add_nonneg (le_of_not_gt fun hy => h ⟨y, hy⟩) (atom_nonneg a y)⟩

/-- A move preserves mass. Its only possible debit is at its own address. -/
private def shift (f : Y → Y) : Option Y → Y → ℝ
  | none, _ => 0
  | some x, y => atom (f x) y - atom x y

private theorem sum_shift [Fintype Y] (f : Y → Y) (i : Option Y) :
    ∑ y, shift f i y = 0 := by
  cases i <;> simp [shift, sum_sub_distrib, sum_atom]

private theorem shift_debit (f : Y → Y) (i : Option Y) (y : Y) :
    -1 ≤ shift f i y ∧ (shift f i y < 0 → i = some y) := by
  cases i with
  | none => simp [shift]
  | some x =>
    have hn := atom_nonneg (f x) y
    simp only [shift]
    by_cases h : x = y
    · subst x
      rw [show atom y y = 1 from if_pos rfl]
      exact ⟨by linarith only [hn], fun _ => rfl⟩
    · rw [show atom x y = 0 from if_neg h, sub_zero]
      exact ⟨by linarith only [hn], fun hneg => (not_lt_of_ge hn hneg).elim⟩

end SignedTight

open SignedTight

/-- For every finite answer alphabet of size k ≥ 2 the true price can be
one even though every raw common-marginal test costs at least 1 - 1/(k+1). -/
theorem signed_tight (Y : Type) [Fintype Y] (hk : 2 ≤ Fintype.card Y) :
    ∃ P : Option Y → Option Y → Y → ℝ, (∀ i j y, 0 ≤ P i j y) ∧
      (∀ i j, ∑ y, P i j y = 1) ∧ Price P 1 ∧
      Tests (fun y i j => P i j y) (1 - 1 / ((Fintype.card Y : ℝ) + 1)) := by
  letI : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp hk
  -- No order on the alphabet or injectivity of the move is needed.
  choose f hf using fun y : Y => exists_ne y
  let k : ℝ := Fintype.card Y
  let d := k + 1
  have hpos : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < d := add_pos hpos zero_lt_one
  let q (i j : Option Y) (y : Y) := 1 + shift f i y + shift f j y
  have mass (i j : Option Y) : ∑ y, q i j y = k := by
    simp [q, sum_add_distrib, sum_shift, k]

  -- Two debits at y require both addresses to equal some y.
  have diagonal (i j : Option Y) (y : Y) (h : q i j y < 0) :
      i = some y ∧ j = some y := by
    obtain ⟨hi, ei⟩ := shift_debit f i y
    obtain ⟨hj, ej⟩ := shift_debit f j y
    dsimp only [q] at h
    exact ⟨ei (by linarith only [h, hj]), ej (by linarith only [h, hi])⟩
  have cell (i j : Option Y) : ∃ a, q i j a ≠ 0 ∧ ∀ y, 0 ≤ q i j y + atom a y := by
    apply repair _ ((mass i j).symm ▸ hpos)
    · intro y
      dsimp only [q]
      linarith only [(shift_debit f i y).1, (shift_debit f j y).1]
    · intro y z hy hz
      exact Option.some.inj ((diagonal i j y hy).1.symm.trans (diagonal i j z hz).1)
  choose a ha hcell using cell
  let P (i j : Option Y) (y : Y) := (q i j y + atom (a i j) y) / d
  have hp (i j : Option Y) (y : Y) : 0 ≤ P i j y := div_nonneg (hcell i j y) hd.le
  have hr (i j : Option Y) : ∑ y, P i j y = 1 := by
    dsimp only [P]
    rw [← sum_div, sum_add_distrib, mass, sum_atom, div_self hd.ne']
  have keep (i j : Option Y) (y : Y) (h : q i j y = 0) : P i j y = 0 := by
    have ne : a i j ≠ y := fun e => ha i j (e.symm ▸ h)
    simp [P, h, atom, ne]
  refine ⟨P, hp, hr, price_one_of_cross_zeros hp hr none none ?_, ?_⟩
  · intro y
    exact ⟨⟨some y, keep _ _ _ (by simp [q, shift, atom, hf y])⟩,
           ⟨some y, keep _ _ _ (by simp [q, shift, atom, hf y])⟩⟩

  -- The raw tests accept signed potentials. Put the constant on the left.
  · apply (signed_iff (fun y i j => P i j y) (fun y i j => hp i j y) _).mp
    refine ⟨fun y i => (1 + shift f i y) / d, fun y j => shift f j y / d, ?_, ?_⟩
    · intro y i j
      rw [← add_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (atom_nonneg (a i j) y)) hd.le
    · intro i j
      simp_rw [← add_div]
      change 1 - 1 / d ≤ ∑ y, q i j y / d
      rw [← sum_div, mass]
      exact le_of_eq (calc
        1 - 1 / d = d / d - 1 / d := by rw [div_self hd.ne']
        _ = k / d := by rw [← sub_div, show d - 1 = k from add_sub_cancel_right k 1])

end Matched

#print axioms Matched.price_one_of_cross_zeros
#print axioms Matched.signed_tight
