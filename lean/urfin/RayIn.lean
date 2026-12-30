import RayDefs

/-!
# Incoming hinge prices

In descending mass order, subtract as much of the middle ray (R,U)
as the gap and the smaller mass permit. The capped excess tells us
exactly how much to subtract. The remainder lies on the diagonal or
on an axis. Only the fixed ray parameters occur in denominators.
-/

noncomputable section
namespace Unread

/-- Put the larger entry in position `j`. -/
private def oriented (j : Bool) (p q : ℝ) : V :=
  if j then vec q p else vec p q

private theorem oriented_nn (j : Bool) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    NN (oriented j p q) := by
  intro i
  cases j <;> cases i <;> simp [oriented, vec, hp, hq]

/-- The smaller side contributes no reverse excess, even on the diagonal. -/
private theorem oriented_price (j : Bool) (c : V) (d A B : ℝ) {z p q : ℝ}
    (hz : 0 ≤ z) (hq : 0 ≤ q) (hpq : q ≤ p) :
    hinge d z A B c (oriented j p q) =
      A * (c false + c true) * q +
      B * (max (c j - d * c (!j)) 0 * min (p - q) (z * q)) := by
  have forward : excess z p q = min (p - q) (z * q) := by
    rw [excess, max_eq_left (sub_nonneg.mpr hpq)]
  have backward : excess z q p = 0 := by
    rw [excess, max_eq_right (sub_nonpos.mpr hpq),
      min_eq_left (mul_nonneg hz (hq.trans hpq))]
  cases j <;> simp [hinge, oriented, vec, min_eq_left hpq, min_eq_right hpq,
    forward, backward]

/-- In sorted coordinates the second generator is (1,k). The same two
weights interpolate the masses and the capped excess. -/
private theorem split_sorted {R U z p q : ℝ} (hR : U < R)
    (hz : 0 < z) (hzU : z * U = R - U) (hq : 0 ≤ q) (hpq : q ≤ p) :
    ∃ a b k : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (k = 0 ∨ k = 1) ∧
      p = a * R + b ∧ q = a * U + b * k ∧ min (p - q) (z * q) = a * (R - U) := by
  let e := min (p - q) (z * q)
  let a := e / (R - U)
  have he : 0 ≤ e := le_min (sub_nonneg.mpr hpq) (mul_nonneg hz.le hq)
  have ha : 0 ≤ a := div_nonneg he (sub_nonneg.mpr hR.le)
  have gap : a * (R - U) = e := div_mul_cancel₀ _ (sub_pos.mpr hR).ne'
  have small : z * (a * U) = e := by rw [mul_left_comm z a U, hzU, gap]
  have au : a * U ≤ q := (mul_le_mul_left hz).mp (small.trans_le (min_le_right _ _))
  have ar : a * R ≤ p := by
    have h : a * (R - U) ≤ p - q := gap.trans_le (min_le_left _ _)
    linarith only [h, au]
  refine ⟨a, p - a * R, ?_⟩
  rcases le_total (p - q) (z * q) with h | h
  · -- The gap is exhausted. Both residual entries coincide.
    have hgap : a * (R - U) = p - q := gap.trans (min_eq_left h)
    refine ⟨1, ha, sub_nonneg.mpr ar, Or.inr rfl, by ring, ?_, gap.symm⟩
    rw [mul_one]
    linarith only [hgap]
  · -- The smaller mass is exhausted. This includes q = 0.
    have hsmall : a * U = q :=
      mul_left_cancel₀ hz.ne' (small.trans (min_eq_right h))
    exact ⟨0, ha, sub_nonneg.mpr ar, Or.inl rfl, by ring, by rw [mul_zero, add_zero, hsmall],
      gap.symm⟩

/-- Positive parts of linear forms are subadditive under nonnegative weights. -/
private theorem slope_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (d : ℝ) (y w : V) (i j : Bool) :
    max (combination a b y w i - d * combination a b y w j) 0 ≤
      a * max (y i - d * y j) 0 + b * max (w i - d * w j) 0 := by
  apply max_le
  · calc
      _ = a * (y i - d * y j) + b * (w i - d * w j) := by unfold combination; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

/-- Five input rays suffice for the mass interpolation and coefficient
convexity required by `Incoming`. The linear terms allow arbitrary `d` and `A`. -/
theorem hinge_incoming {d R U A B : ℝ} (hU : 0 < U) (hR : U < R) (hB : 0 ≤ B) :
    Incoming (hinge d ((R-U)/U) A B) (rays R U) := by
  let z := (R-U)/U
  have hz : 0 < z := div_pos (sub_pos.mpr hR) hU
  have hzU : z * U = R - U := div_mul_cancel₀ _ hU.ne'
  change Incoming (hinge d z A B) (rays R U)
  constructor
  · intro x hx
    obtain ⟨j, p, q, hq, hpq, rfl⟩ :
        ∃ (j : Bool) (p q : ℝ), 0 ≤ q ∧ q ≤ p ∧ x = oriented j p q := by
      rcases le_total (x true) (x false) with h | h
      · exact ⟨false, x false, x true, hx true, h, by funext i; cases i <;> rfl⟩
      · exact ⟨true, x true, x false, hx false, h, by funext i; cases i <;> rfl⟩
    obtain ⟨a, b, k, ha, hb, hk, hp', hq', he⟩ := split_sorted hR hz hzU hq hpq
    have ⟨hk0, hk1, ek⟩ : 0 ≤ k ∧ k ≤ 1 ∧ min (1-k) (z*k) = 0 := by
      rcases hk with rfl | rfl <;> simp [min_eq_left hz.le, min_eq_right zero_le_one]
    refine ⟨a, b, oriented j R U, oriented j 1 k, ha, hb,
      oriented_nn j (hU.trans hR).le hU.le, oriented_nn j zero_le_one hk0, ?_, ?_, ?_, ?_⟩
    · cases j <;> simp [rays, oriented]
    · rcases hk with rfl | rfl <;> cases j <;> simp [rays, oriented]
    · rw [hp', hq']
      funext i
      cases j <;> cases i <;> simp [oriented, vec, combination]
    · intro c _
      rw [oriented_price j c d A B hz.le hq hpq,
        oriented_price j c d A B hz.le hU.le hR.le,
        oriented_price j c d A B hz.le hk0 hk1, he, ek, hzU, min_self, hq']
      ring
  · intro a b y w x ha hb _ _ hx
    have enn (i j : Bool) : 0 ≤ excess z (x i) (x j) :=
      le_min (le_max_right _ _) (mul_nonneg hz.le (hx j))
    have bound (i j : Bool) := mul_le_mul_of_nonneg_right
      (slope_bound ha hb d y w i j) (enn i j)
    unfold hinge
    refine (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add (bound false true) (bound true false)) hB)).trans ?_
    unfold combination
    exact le_of_eq (by ring)

#print axioms hinge_incoming

/-- The sign restriction cannot be dropped uniformly. For the slope and cap
of the three-child example, convexity alone forces it for every ray set. -/
private theorem sign_from_convexity {A B : ℝ} {S : V → Prop}
    (h : Incoming (hinge 2 1 A B) S) : 0 ≤ B := by
  have test := h.convex 1 1 (vec 1 0) (vec 0 1) (vec 2 1) zero_le_one zero_le_one
    (by intro i; cases i <;> norm_num [vec])
    (by intro i; cases i <;> norm_num [vec])
    (by intro i; cases i <;> norm_num [vec])
  norm_num [hinge, combination, vec, excess, max_def, min_def] at test
  linarith only [test]

#print axioms sign_from_convexity

end Unread
