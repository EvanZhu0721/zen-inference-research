import RayDefs

/-!
# Output prices for a two-label gate

Two identities drive the proof. Adding the capped excess to the smaller
mass gives a minimum of two linear forms. Removing the two positive parts
from the coefficient pair leaves a pair between the two inner test rays.
-/

noncomputable section
namespace Unread

private theorem remainder_eq (x y : ℝ) : max (x - y) 0 = x - min x y := by
  simpa only [sub_self, min_comm y x] using max_sub_sub_left x y x

private theorem capped_eq {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) (x : ℝ) :
    min x y + excess z x y = min x ((1 + z) * y) := by
  rw [excess, remainder_eq, ← min_add_add_left, add_comm (min x y) (_ - _),
    sub_add_cancel, ← min_add_add_right, ← min_assoc,
    min_eq_left (le_add_of_nonneg_right (mul_nonneg hz hy)), add_mul, one_mul]

private theorem min_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y u v : ℝ) :
    a * min x y + b * min u v ≤ min (a*x + b*u) (a*y + b*v) :=
  le_min
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb))
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb))

private theorem capped_mix {a b z y v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hy : 0 ≤ y) (hv : 0 ≤ v) (x u : ℝ) :
    a * (min x y + excess z x y) + b * (min u v + excess z u v) ≤
      min (a*x + b*u) (a*y + b*v) + excess z (a*x + b*u) (a*y + b*v) := by
  rw [capped_eq hz hy, capped_eq hz hv,
    capped_eq hz (add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hv)),
    mul_add (1 + z), mul_left_comm (1 + z) a, mul_left_comm (1 + z) b]
  exact min_mix ha hb _ _ _ _

/-- For fixed outside weights the output price is a nonnegative sum of
three minima of linear forms. The mixing weights need not sum to one. -/
theorem hinge_outgoing {d z A B : ℝ} (hd : 1 ≤ d) (hz : 0 ≤ z) (hb : 0 ≤ B)
    (hA : B ≤ A) : Outgoing (hinge d z A B) := by
  intro a b x y c ha hb' hx hy hc
  have bound (i j : Bool) : max (c i - d * c j) 0 ≤ c i :=
    max_le (sub_le_self _ (mul_nonneg (zero_le_one.trans hd) (hc j))) (hc i)
  have budget :=
    (mul_le_mul_of_nonneg_left (add_le_add (bound false true) (bound true false)) hb).trans
      (mul_le_mul_of_nonneg_right hA (add_nonneg (hc false) (hc true)))
  have base := min_mix ha hb' (x false) (x true) (y false) (y true)
  have left := capped_mix ha hb' hz (hx true) (hy true) (x false) (y false)
  have right := capped_mix ha hb' hz (hx false) (hy false) (x true) (y true)
  rw [min_comm (x true), min_comm (y true), min_comm (a*x true + b*y true)] at right
  dsimp only [hinge, combination]
  linarith only [mul_le_mul_of_nonneg_left base (sub_nonneg.mpr budget),
    mul_le_mul_of_nonneg_left left (mul_nonneg hb (le_max_right (c false - d*c true) 0)),
    mul_le_mul_of_nonneg_left right (mul_nonneg hb (le_max_right (c true - d*c false) 0))]

-- The two inner tests control all weights between their rays.
private theorem between_rays {d u v x y : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≤ d*v) (hvu : v ≤ d*u)
    (hxy : d*x + y ≤ 0) (hyx : d*y + x ≤ 0) :
    u*x + v*y ≤ 0 := by
  rcases le_total 0 x with hx | hx
  · linarith only [mul_le_mul_of_nonneg_right huv hx, mul_nonpos_of_nonneg_of_nonpos hv hxy]
  rcases le_total 0 y with hy | hy
  · linarith only [mul_le_mul_of_nonneg_right hvu hy, mul_nonpos_of_nonneg_of_nonpos hu hyx]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx) (mul_nonpos_of_nonneg_of_nonpos hv hy)

private theorem clip_le {d u : ℝ} (hd : 1 ≤ d) (hu : 0 ≤ u) (v : ℝ) :
    min u (d*v) ≤ d * min v (d*u) := by
  have h := le_mul_of_one_le_left hu hd
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans hd)]
  exact le_min (min_le_right _ _)
    ((min_le_left _ _).trans (h.trans (le_mul_of_one_le_left (hu.trans h) hd)))

-- Subtract the common price first. The two axial bounds p and q can
-- have either sign. Clipping avoids division even when d = 1.
private theorem four_bounds {d u v x y p q : ℝ}
    (hd : 1 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : x ≤ p) (hy : y ≤ q)
    (hxy : d*x + y ≤ 0) (hyx : d*y + x ≤ 0) :
    u*x + v*y ≤ max (u - d*v) 0 * p + max (v - d*u) 0 * q := by
  have hd0 := zero_le_one.trans hd
  have middle := between_rays (le_min hu (mul_nonneg hd0 hv)) (le_min hv (mul_nonneg hd0 hu))
    (clip_le hd hu v) (clip_le hd hv u) hxy hyx
  calc
    _ = max (u - d*v) 0 * x + max (v - d*u) 0 * y +
          (min u (d*v) * x + min v (d*u) * y) := by rw [remainder_eq, remainder_eq]; ring
    _ ≤ max (u - d*v) 0 * p + max (v - d*u) 0 * q + 0 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (le_max_right _ _))
        (mul_le_mul_of_nonneg_left hy (le_max_right _ _))) middle
    _ = _ := add_zero _

private theorem pair_nn {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : NN (vec u v) := by
  intro j
  cases j
  · exact hu
  · exact hv

private theorem fits_iff_four {d z A B : ℝ} {m a : V} (hd : 1 ≤ d) :
    Fits (hinge d z A B) m a ↔ Tests d z A B m a := by
  constructor
  · intro fit
    have hd0 := zero_le_one.trans hd
    have hdd : 1 - d*d ≤ 0 := sub_nonpos.mpr (one_le_mul_of_one_le_of_one_le hd hd)
    have f := fit (vec 1 0) (pair_nn zero_le_one le_rfl)
    have t := fit (vec 0 1) (pair_nn le_rfl zero_le_one)
    have ft := fit (vec d 1) (pair_nn hd0 zero_le_one)
    have tf := fit (vec 1 d) (pair_nn zero_le_one hd0)
    simp [inner, hinge, vec, hd0, max_eq_right hdd, min_comm (m true) (m false)] at f t ft tf
    intro j
    cases j <;> simp only [Bool.not_true, Bool.not_false, min_comm (m true) (m false)]
    · exact ⟨f, by linarith only [ft]⟩
    · exact ⟨t, by linarith only [tf]⟩
  · intro tests c hc
    obtain ⟨f, ft⟩ := tests false
    obtain ⟨t, tf⟩ := tests true
    simp only [Bool.not_true, Bool.not_false, min_comm (m true) (m false)] at f t ft tf
    have bound := four_bounds hd (hc false) (hc true)
      (sub_le_iff_le_add'.mpr f) (sub_le_iff_le_add'.mpr t)
      (by linarith only [ft]) (by linarith only [tf])
    dsimp only [inner, hinge]
    linarith only [bound]

/-- The two axes and the two inner rays suffice for all outside
weights. The gate interface supplies more hypotheses than this step needs. -/
theorem hinge_tests {d z A B : ℝ} {m a : V} (hd : 1 < d) (hm : NN m)
    (hz : 0 ≤ z) (hb : 0 ≤ B) :
    Fits (hinge d z A B) m a ↔ Tests d z A B m a := by
  clear hm hz hb
  exact fits_iff_four hd.le

/-! ## Limits of the hypotheses -/

-- For a positive cap the price bounds are necessary. Start at (1,1),
-- add z times the first axis, then z times the second axis.
private theorem outgoing_necessary {d z A B : ℝ} (hd : 1 ≤ d) (hz : 0 < z)
    (h : Outgoing (hinge d z A B)) : 0 ≤ B ∧ B ≤ A := by
  have h1 := le_add_of_nonneg_right (a := (1 : ℝ)) hz.le
  have e : NN (vec 1 0) := pair_nn zero_le_one le_rfl
  have lo := h 1 z (vec 1 1) (vec 1 0) (vec 1 0)
    zero_le_one hz.le (pair_nn zero_le_one zero_le_one) e e
  have hi := h 1 z (vec (1+z) 1) (vec 0 1) (vec 1 0)
    zero_le_one hz.le (pair_nn (zero_le_one.trans h1) zero_le_one) (pair_nn le_rfl zero_le_one) e
  have hd0 := zero_le_one.trans hd
  simp [hinge, combination, vec, excess, hd0, hz.le, h1,
    min_eq_left (mul_nonneg hz.le (zero_le_one.trans h1))] at lo hi
  exact ⟨nonneg_of_mul_nonneg_left lo hz,
    le_of_mul_le_mul_right (by linarith only [hi] : B*z ≤ A*z) hz⟩

-- Below slope one the price may still cover a nonnegative vector that
-- violates the tests. All three remaining parameters are positive here.
private theorem tests_below_one {d : ℝ} (hd : d < 1) :
    ∃ m a : V, NN m ∧ NN a ∧ Fits (hinge d 1 1 1) m a ∧ ¬ Tests d 1 1 1 m a := by
  refine ⟨vec 2 1, vec 2 (1-d), ?_, ?_, ?_, ?_⟩
  · intro j
    cases j <;> norm_num [vec]
  · intro j
    cases j
    · norm_num [vec]
    · exact sub_nonneg.mpr hd.le
  · intro c _
    norm_num [hinge, inner, vec, excess]
    linarith only [le_max_left (c false - d*c true) 0]
  · intro tests
    have h := tests true
    norm_num [vec, excess] at h
    have hd0 : 0 ≤ d := by linarith only [h.1]
    linarith only [h.2, mul_pos (sub_pos.mpr hd) (add_pos_of_nonneg_of_pos hd0 zero_lt_one)]

#print axioms hinge_outgoing
#print axioms hinge_tests
#print axioms fits_iff_four
#print axioms outgoing_necessary
#print axioms tests_below_one

end Unread
