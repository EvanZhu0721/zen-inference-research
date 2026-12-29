import Price

/-!
# The cost of replacing signed potentials by stopping probabilities

The raw tests use the original entries of P. The operational price uses
the clipped costs in `matrix P`. All bounds are uniform over input pairs.
-/

open Finset
namespace Matched

/-- For one answer, a lower bound on the signed sum controls how much
we lose when replacing its two terms by nonnegative masses. -/
theorem signed_slice {I J : Type} [Fintype I] [Nonempty I]
    {p : I → J → ℝ} {u : I → ℝ} {v : J → ℝ} {d : ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (hd : 0 ≤ d)
    (lo : ∀ i j, -d ≤ u i + v j) (hi : ∀ i j, u i + v j ≤ p i j) :
    ∃ (f : I → ℝ) (g : J → ℝ), (∀ i, 0 ≤ f i) ∧ (∀ j, 0 ≤ g j) ∧
      ∀ i j, u i + v j - d ≤ f i + g j ∧ f i + g j ≤ p i j := by
  obtain ⟨a, _, ha⟩ := exists_min_image univ u univ_nonempty
  -- Shift the minimum of u to zero. The shifted v is bounded below by -d.
  refine ⟨fun i => max (u i - u a - d) 0, fun j => max (v j + u a) 0,
    fun _ => le_max_right _ _, fun _ => le_max_right _ _, ?_⟩
  intro i j
  have he : u i + v j - d = (u i - u a - d) + (v j + u a) := by ring
  constructor
  · rw [he]
    exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · -- The sum of the two maxima is the maximum of four subsums.
    rw [← max_add_add_right, ← max_add_add_left, add_zero, zero_add]
    refine max_le (max_le ?_ ?_) (max_le ?_ (hp i j))
    · rw [← he]
      exact (sub_le_self _ hd).trans (hi i j)
    · linarith only [lo a j, hi i j]
    · linarith only [ha i (mem_univ i), hi i j]

variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]
variable [Nonempty I] [Nonempty J] [Nonempty Y]
variable {P : I → J → Y → ℝ} {τ : ℝ}

/-- Answer-specific allowances can replace the uniform allowance τ. -/
theorem signed_loss_of_bounds (hp : ∀ i j y, 0 ≤ P i j y)
    (hr : ∀ i j, ∑ y, P i j y = 1)
    {u : Y → I → ℝ} {v : Y → J → ℝ} {d : Y → ℝ}
    (hi : ∀ y i j, u y i + v y j ≤ P i j y)
    (hm : ∀ i j, 1 - τ ≤ ∑ y, (u y i + v y j))
    (hd : ∀ y, 0 ≤ d y) (lo : ∀ y i j, -d y ≤ u y i + v y j) :
    Capped P (τ + ∑ y, d y) := by
  choose f g hf hg hfg using fun y =>
    signed_slice (fun i j => hp i j y) (hd y) (lo y) (hi y)
  obtain ⟨D, hD, he⟩ := realize_sums hr f g hf hg (fun y i j => (hfg y i j).2)
  refine ⟨D, hD, fun i j => ?_⟩
  have hl := sum_le_sum (s := univ) fun y _ => (hfg y i j).1
  rw [sum_sub_distrib] at hl
  rw [he]
  linarith only [hl, hm i j]

/-- Even at a nonoptimal raw threshold, the residual is nonnegative
and has total mass at most τ in each cell. -/
theorem signed_residual (hr : ∀ i j, ∑ y, P i j y = 1)
    {u : Y → I → ℝ} {v : Y → J → ℝ}
    (hi : ∀ y i j, u y i + v y j ≤ P i j y)
    (hm : ∀ i j, 1 - τ ≤ ∑ y, (u y i + v y j)) :
    0 ≤ τ ∧ ∀ y i j, P i j y - (u y i + v y j) ≤ τ := by
  have hn (i : I) (j : J) (y : Y) := sub_nonneg.mpr (hi y i j)
  have hb (i : I) (j : J) : ∑ y, (P i j y - (u y i + v y j)) ≤ τ := by
    rw [sum_sub_distrib, hr]
    linarith only [hm i j]
  constructor
  · let i := Classical.arbitrary I
    let j := Classical.arbitrary J
    exact (sum_nonneg fun y _ => hn i j y).trans (hb i j)
  · intro y i j
    exact (single_le_sum (fun z _ => hn i j z) (mem_univ y)).trans (hb i j)

/-- A raw transport threshold gives a genuine sampler with at most
one extra τ of second-read probability per answer. -/
theorem signed_loss (hp : ∀ i j y, 0 ≤ P i j y) (hr : ∀ i j, ∑ y, P i j y = 1)
    (hs : Tests (fun y i j => P i j y) (1-τ)) :
    Capped P (((Fintype.card Y : ℝ)+1)*τ) := by
  obtain ⟨u, v, hi, hm⟩ :=
    (signed_iff (fun y i j => P i j y) (fun y i j => hp i j y) (1-τ)).mpr hs
  obtain ⟨hn, hb⟩ := signed_residual hr hi hm
  have lo (y : Y) (i : I) (j : J) : -τ ≤ u y i + v y j := by
    linarith only [hp i j y, hb y i j]
  have h := signed_loss_of_bounds hp hr hi hm (d := fun _ => τ) (fun _ => hn) lo
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  rw [add_mul, one_mul, add_comm]
  exact h

/-- The least feasible deficit is attained. The same witness attains
the minimum cost 1 - τ over all common-marginal plans. -/
theorem signed_minimum (c : Y → I → J → ℝ) :
    ∃ τ : ℝ, IsLeast {x : ℝ | Tests c (1-x)} τ ∧
      ∃ w : Y → I → J → ℝ, Common w ∧
        (∑ y, ∑ i, ∑ j, w y i j * c y i j) = 1-τ := by
  obtain ⟨w, hw, hmin⟩ := plan_min c
  let v := ∑ y, ∑ i, ∑ j, w y i j * c y i j
  refine ⟨1-v, ⟨?_, ?_⟩, w, hw, ?_⟩
  · change Tests c (1-(1-v))
    rw [sub_sub_cancel]
    exact hmin
  · intro x hx
    have h : 1-x ≤ v := hx w hw
    linarith only [h]
  · rw [sub_sub_cancel]

/-- Compare any operational price with the least raw deficit for the same
table. Dropping the sign restrictions on stopping masses gives the lower
bound. Rounding a raw witness gives the upper bound. -/
theorem Price.signed_gap {t : ℝ} (ht : Price P t)
    (hp : ∀ i j y, 0 ≤ P i j y) (hr : ∀ i j, ∑ y, P i j y = 1)
    (hτ : IsLeast {x : ℝ | Tests (fun y i j => P i j y) (1-x)} τ) :
    0 ≤ τ ∧ τ ≤ t ∧ t ≤ ((Fintype.card Y : ℝ)+1)*τ := by
  let p (y : Y) (i : I) (j : J) := P i j y
  have hn (y : Y) (i : I) (j : J) : 0 ≤ p y i j := hp i j y
  refine ⟨?_, hτ.2 ?_, (ht.1 _).mp (signed_loss hp hr hτ.1)⟩
  · obtain ⟨u, v, hi, hm⟩ := (signed_iff p hn (1-τ)).mpr hτ.1
    exact (signed_residual hr hi hm).1
  · have hc := (access_iff hp hr t).mp ((ht.1 t).mpr le_rfl)
    obtain ⟨u, v, _, _, hi, hm⟩ := (common_marginals p hn (1-t)).mpr hc
    exact (signed_iff p hn (1-t)).mp ⟨u, v, hi, hm⟩

/-- Inequality (E), including both optima and the probability cap. -/
theorem signed_prices (hp : ∀ i j y, 0 ≤ P i j y) (hr : ∀ i j, ∑ y, P i j y = 1) :
    ∃ τ t : ℝ, IsLeast {x : ℝ | Tests (fun y i j => P i j y) (1-x)} τ ∧
      (∃ w : Y → I → J → ℝ, Common w ∧
        (∑ y, ∑ i, ∑ j, w y i j * P i j y) = 1-τ) ∧
      Price P t ∧ 0 ≤ τ ∧ τ ≤ t ∧ t ≤ min 1 (((Fintype.card Y : ℝ)+1)*τ) := by
  obtain ⟨τ, hτ, hw⟩ := signed_minimum (fun y i j => P i j y)
  obtain ⟨t, _, _, h1, ht, _⟩ := two_addresses hp hr
  obtain ⟨hn, hlo, hhi⟩ := ht.signed_gap hp hr hτ
  exact ⟨τ, t, hτ, hw, ht, hn, hlo, le_min h1 hhi⟩

#print axioms signed_slice
#print axioms signed_loss_of_bounds
#print axioms signed_residual
#print axioms signed_loss
#print axioms signed_minimum
#print axioms Price.signed_gap
#print axioms signed_prices

end Matched
