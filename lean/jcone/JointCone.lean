import JointDefs

/-!
# Extending the joint discount inequalities from five rays

`Cone.Blend` records the five quantities needed from the moving child.
Only its own summand in `B` uses the last three. All other estimates hold
for arbitrary nonnegative combinations, including across a cone boundary.
-/

namespace JointCost
namespace Cone

variable {u r a b : ℝ} {x p q y z : Pair}

private theorem nn_swap (hx : NN x) : NN x.swap := ⟨hx.2, hx.1⟩

private theorem knot_nn (h : Knots x) : NN x := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num [NN]

private theorem knot_swap (h : Knots x) : Knots x.swap := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [Knots, Prod.swap]

private theorem m_swap (x : Pair) : m x.swap = m x := min_comm _ _

/-- A nonnegative combination preserving the overlap and both capped excesses.
The weights need not sum to one. -/
structure Blend (a b : ℝ) (x p q : Pair) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  fst : x.1 = a * p.1 + b * q.1
  snd : x.2 = a * p.2 + b * q.2
  overlap : m x = a * m p + b * m q
  excess : e x = a * e p + b * e q
  reverse : e x.swap = a * e p.swap + b * e q.swap

theorem Blend.swap (h : Blend a b x p q) : Blend a b x.swap p.swap q.swap where
  ha := h.ha
  hb := h.hb
  fst := h.snd
  snd := h.fst
  overlap := by simpa only [m_swap] using h.overlap
  excess := h.reverse
  reverse := h.excess

private theorem split_high (hx : NN x) (h : x.2 ≤ x.1) :
    ∃ (a b : ℝ) (p q : Pair), Knots p ∧ Knots q ∧ Blend a b x p q := by
  have hm : m x = x.2 := min_eq_right h
  have he : e x = min (x.1 - x.2) x.2 := by
    rw [e, max_eq_left (sub_nonneg.mpr h)]
  have hs : e x.swap = 0 := by
    rw [e, Prod.fst_swap, Prod.snd_swap, max_eq_right (sub_nonpos.mpr h),
      min_eq_left hx.1]
  rcases le_total (2 * x.2) x.1 with ht | ht
  · have he' := he.trans (min_eq_right (by linarith : x.2 ≤ x.1 - x.2))
    refine ⟨x.1 - 2 * x.2, x.2, (1,0), (2,1), Or.inl rfl, Or.inr (Or.inl rfl),
      ⟨sub_nonneg.mpr ht, hx.2, ?_, ?_, hm.trans ?_, he'.trans ?_, hs.trans ?_⟩⟩
    all_goals norm_num [m, e, min_def, max_def] <;> ring
  · have he' := he.trans (min_eq_left (by linarith : x.1 - x.2 ≤ x.2))
    refine ⟨x.1 - x.2, 2 * x.2 - x.1, (2,1), (1,1), Or.inr (Or.inl rfl),
      Or.inr (Or.inr (Or.inl rfl)),
      ⟨sub_nonneg.mpr h, sub_nonneg.mpr ht, ?_, ?_, hm.trans ?_, he'.trans ?_, hs.trans ?_⟩⟩
    all_goals norm_num [m, e, min_def, max_def] <;> ring

/-- Decomposition by adjacent rays, with the zero pair included. -/
theorem decompose (hx : NN x) :
    ∃ (a b : ℝ) (p q : Pair), Knots p ∧ Knots q ∧ Blend a b x p q := by
  rcases le_total x.2 x.1 with h | h
  · exact split_high hx h
  · obtain ⟨a, b, p, q, hp, hq, H⟩ := split_high (nn_swap hx) h
    exact ⟨a, b, p.swap, q.swap, knot_swap hp, knot_swap hq, H.swap⟩


/-! ### Bounds valid across cones -/

private theorem weighted_le {s t v w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s ≤ v) (ht : t ≤ w) : a * s + b * t ≤ a * v + b * w :=
  add_le_add (mul_le_mul_of_nonneg_left hs ha) (mul_le_mul_of_nonneg_left ht hb)

private theorem min_super {s t v w i j : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : a * s + b * v ≤ i) (hj : a * t + b * w ≤ j) :
    a * min s t + b * min v w ≤ min i j :=
  le_min ((weighted_le ha hb (min_le_left _ _) (min_le_left _ _)).trans hi)
    ((weighted_le ha hb (min_le_right _ _) (min_le_right _ _)).trans hj)

private theorem hinge_sub {s t v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : v = a * s + b * t) : max v 0 ≤ a * max s 0 + b * max t 0 := by
  rw [hv]
  exact max_le (weighted_le ha hb (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))

/-- This identity also holds for signed pairs. The cap is applied after
adding the overlap, which eliminates the inner positive part. -/
theorem overlap_excess (x : Pair) : m x + e x = min x.1 (m x + x.2) := by
  unfold e
  rw [← min_add_add_left]
  congr 1
  unfold m
  rcases le_total x.1 x.2 with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring

private theorem m_super (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : x.1 = a * p.1 + b * q.1) (hs : x.2 = a * p.2 + b * q.2) :
    a * m p + b * m q ≤ m x :=
  min_super ha hb hf.ge hs.ge

/-- The one-sided score is a nonnegative combination of two superadditive,
positively homogeneous functions for every rate in the closed unit interval. -/
theorem score_super (hu : 0 ≤ u) (hu' : u ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : x.1 = a * p.1 + b * q.1) (hs : x.2 = a * p.2 + b * q.2) :
    a * (m p + u * e p) + b * (m q + u * e q) ≤ m x + u * e x := by
  have hm := m_super ha hb hf hs
  have hcap : a * (m p + e p) + b * (m q + e q) ≤ m x + e x := by
    rw [overlap_excess, overlap_excess, overlap_excess]
    exact min_super ha hb hf.ge (by linarith only [hm, hs])
  linarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hu'),
    mul_le_mul_of_nonneg_left hcap hu]

private theorem e_nonneg (hx : NN x) : 0 ≤ e x :=
  le_min (le_max_right _ _) hx.2

/-- With its mass pair fixed, a child's charge is sublinear in its prices. -/
theorem F_prices {c d c₁ d₁ c₂ d₂ : ℝ} (hu : 0 ≤ u) (hx : NN x)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c = a * c₁ + b * c₂) (hd : d = a * d₁ + b * d₂) :
    F u c d x ≤ a * F u c₁ d₁ x + b * F u c₂ d₂ x := by
  have h₁ : max (c - 2*d) 0 ≤ a * max (c₁ - 2*d₁) 0 + b * max (c₂ - 2*d₂) 0 :=
    hinge_sub ha hb (by rw [hc, hd]; ring)
  have h₂ : max (d - 2*c) 0 ≤ a * max (d₁ - 2*c₁) 0 + b * max (d₂ - 2*c₂) 0 :=
    hinge_sub ha hb (by rw [hc, hd]; ring)
  have hlin : (c + d) * m x = a * ((c₁ + d₁) * m x) + b * ((c₂ + d₂) * m x) := by
    rw [hc, hd]
    ring
  unfold F
  linarith only [hlin, mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right h₁ (e_nonneg hx))
    (mul_le_mul_of_nonneg_right h₂ (e_nonneg (nn_swap hx)))) hu]

/-- The subtracted hinge product makes the potential superlinear in the
moving pair on the whole quadrant. The fixed pairs may even be signed. -/
theorem V_super (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : x.1 = a * p.1 + b * q.1) (hs : x.2 = a * p.2 + b * q.2) (y z : Pair) :
    a * V u p y z + b * V u q y z ≤ V u x y z := by
  have hh : max (2*x.1 - x.2) 0 ≤ a * max (2*p.1 - p.2) 0 + b * max (2*q.1 - q.2) 0 :=
    hinge_sub ha hb (by rw [hf, hs]; ring)
  have hw : 0 ≤ u/4 * max (2*y.1 - y.2) 0 * max (2*z.1 - z.2) 0 :=
    mul_nonneg (mul_nonneg (div_nonneg hu (by norm_num)) (le_max_right _ _))
      (le_max_right _ _)
  unfold V
  linarith only [mul_le_mul_of_nonneg_left hh hw,
    congrArg (fun t => (1+u) * t * y.1 * z.1) hf]


/-! ### One moving child -/

/-- This is the only step that uses preservation of all three features. -/
theorem Blend.F_mass (h : Blend a b x p q) (u c d : ℝ) :
    F u c d x = a * F u c d p + b * F u c d q := by
  unfold F
  rw [h.overlap, h.excess, h.reverse]
  ring

theorem N_sub (hu : 0 ≤ u) (hy : NN y) (hz : NN z) (h : Blend a b x p q) :
    N u x y z ≤ a * N u p y z + b * N u q y z := by
  have fy : F u (C z x) (D z x) y ≤
      a * F u (C z p) (D z p) y + b * F u (C z q) (D z q) y :=
    F_prices hu hy h.ha h.hb (by unfold C; rw [h.fst, h.snd]; ring)
      (by unfold D; rw [h.fst]; ring)
  have fz : F u (C x y) (D x y) z ≤
      a * F u (C p y) (D p y) z + b * F u (C q y) (D q y) z :=
    F_prices hu hz h.ha h.hb (by unfold C; rw [h.fst, h.snd]; ring)
      (by unfold D; rw [h.fst]; ring)
  unfold N B
  linarith only [h.F_mass u (C y z) (D y z), fy, fz,
    V_super hu h.ha h.hb h.fst h.snd y z]

private theorem P_linear (hf : x.1 = a * p.1 + b * q.1)
    (hs : x.2 = a * p.2 + b * q.2) (y z : Pair) :
    P x y z = a * P p y z + b * P q y z := by
  unfold P
  rw [hf, hs]
  ring

/-- Conical interpolation of both inequalities in (8). Neither the two
rate equations nor strict positivity of the multiplier is needed. -/
theorem local_blend (hu : 0 ≤ u) (hu' : u ≤ 1) (hr : 0 ≤ r)
    (hy : NN y) (hz : NN z) (h : Blend a b x p q)
    (hp : Local u r p y z) (hq : Local u r q y z) : Local u r x y z := by
  have hf : (parent x y z).1 = a * (parent p y z).1 + b * (parent q y z).1 :=
    P_linear h.fst h.snd y z
  have hs : (parent x y z).2 = a * (parent p y z).2 + b * (parent q y z).2 :=
    P_linear h.swap.fst h.swap.snd y.swap z.swap
  have hn := N_sub hu hy hz h
  constructor
  · have hs₁ := score_super hu hu' h.ha h.hb hf hs
    linarith only [hn, weighted_le h.ha h.hb hp.1 hq.1, mul_le_mul_of_nonneg_left hs₁ hr]
  · -- The joint right side is twice the overlap plus the reversed score.
    have hm := m_super h.ha h.hb hf hs
    have hs₂ := score_super (x := (parent x y z).swap) (p := (parent p y z).swap)
      (q := (parent q y z).swap) hu hu' h.ha h.hb hs hf
    simp only [m_swap] at hs₂
    have hn' := N_sub hu (nn_swap hy) (nn_swap hz) h.swap
    linarith only [hn, hn', weighted_le h.ha h.hb hp.2 hq.2,
      mul_le_mul_of_nonneg_left hm hr, mul_le_mul_of_nonneg_left hs₂ hr]

theorem extend_first (hu : 0 ≤ u) (hu' : u ≤ 1) (hr : 0 ≤ r)
    (hx : NN x) (hy : NN y) (hz : NN z)
    (onRays : ∀ p, Knots p → Local u r p y z) : Local u r x y z := by
  obtain ⟨a, b, p, q, hp, hq, h⟩ := decompose hx
  exact local_blend hu hu' hr hy hz h (onRays p hp) (onRays q hq)


/-! ### Rotation and extension in all three coordinates -/

private theorem N_rotate (u : ℝ) (x y z : Pair) : N u z x y = N u x y z := by
  unfold N
  congr 1
  · unfold B
    ring
  · unfold V
    ring

private theorem parent_rotate (x y z : Pair) : parent z x y = parent x y z := by
  unfold parent P
  apply Prod.ext <;> dsimp <;> ring

theorem rotate (h : Local u r x y z) : Local u r z x y := by
  unfold Local
  rw [N_rotate u x y z, N_rotate u x.swap y.swap z.swap, parent_rotate x y z]
  exact h

/-- Three extensions with one cyclic rotation at each step. The hypothesis
covers ordered triples, so no reduction to unordered triples is required. -/
theorem extend_grid (hu : 0 ≤ u) (hu' : u ≤ 1) (hr : 0 ≤ r)
    (grid : Grid u r) : Valid u r := by
  intro x y z hx hy hz
  refine extend_first hu hu' hr hx hy hz ?_
  intro p hp
  refine rotate (extend_first hu hu' hr hy hz (knot_nn hp) ?_)
  intro q hq
  refine rotate (extend_first hu hu' hr hz (knot_nn hp) (knot_nn hq) ?_)
  intro t ht
  exact rotate (grid p q t hp hq ht)

/-- Crossing a cone boundary really can break subadditivity, even after
subtracting the right side of the first inequality. Both fixed children
have masses (1,1). The two summands are the extreme rays of the quadrant. -/
theorem cross_cone_gap (h : Rates u r) :
    let g := fun x : Pair =>
      let w := parent x (1,1) (1,1)
      N u x (1,1) (1,1) - r * (m w + u * e w)
    g ((1,0) + (0,1)) - (g (1,0) + g (0,1)) = 2/3 - u/4 ∧ 0 < 2/3 - u/4 := by
  obtain ⟨_, hu, _, hrate, hprod⟩ := h
  constructor
  · norm_num [N, B, V, F, C, D, m, e, parent, P, min_def, max_def]
    linarith only [hrate, hprod]
  · linarith only [hu]

end Cone

/-- The finite certificate implies the local inequalities on the full
nonnegative orthant, including zero masses. -/
theorem valid_of_grid (u r : ℝ) : Rates u r → Grid u r → Valid u r := by
  rintro ⟨hu, hu', hr, _⟩
  exact Cone.extend_grid hu hu' hr.le

end JointCost

#print axioms JointCost.Cone.extend_grid
#print axioms JointCost.Cone.cross_cone_gap
#print axioms JointCost.valid_of_grid
