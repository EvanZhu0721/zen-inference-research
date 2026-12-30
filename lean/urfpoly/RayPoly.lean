import RayDefs

/-!
# Nonnegative combinations of local gate certificates

Fix the row law. The coefficients and row masses used by a gate then stay
the same in each certificate. The linear operations below act on the two
prices, the correction and the two budgets together.
-/

namespace Unread

section Prices

variable {I : Type} [Fintype I] [DecidableEq I]
variable {w : Law I} {D D' : (I → V) → V} {F G F' G' : Price} {t s t' s' : ℝ}

/-- A scale of zero is allowed. No sign condition on a price or correction is needed. -/
theorem Step.scale (h : Step w D F G t s) (r : ℝ) (hr : 0 ≤ r) :
    Step w (fun m b => r * D m b) (fun c m => r * F c m) (fun c m => r * G c m)
      (r * t) (r * s) where
  prob := h.prob
  initial b := by
    rw [h.initial, mul_sub, mul_left_comm r (Fintype.card I : ℝ)]
  split m l u i hbr b := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h.split m l u i hbr b) hr
  fits m hm c hc := by
    calc
      inner c (net w (fun x y => r * F x y) (fun n b => r * D n b) m) =
          r * inner c (net w F D m) := by
        simp only [inner, net, ← Finset.mul_sum]
        ring
      _ ≤ r * G c (rowMass w m) := mul_le_mul_of_nonneg_left (h.fits m hm c hc) hr

/-- Two certificates at the same gate can be added pointwise. -/
theorem Step.add (h : Step w D F G t s) (h' : Step w D' F' G' t' s') :
    Step w (fun m b => D m b + D' m b) (fun c m => F c m + F' c m)
      (fun c m => G c m + G' c m) (t + t') (s + s') where
  prob := h.prob
  initial b := by
    rw [h.initial, h'.initial, mul_add, sub_add_sub_comm]
  split m l u i hbr b := by
    rw [add_add_add_comm]
    exact add_le_add (h.split m l u i hbr b) (h'.split m l u i hbr b)
  fits m hm c hc := by
    calc
      inner c (net w (fun x y => F x y + F' x y) (fun n b => D n b + D' n b) m) =
          inner c (net w F D m) + inner c (net w F' D' m) := by
        simp only [inner, net, Finset.sum_add_distrib]
        ring
      _ ≤ G c (rowMass w m) + G' c (rowMass w m) :=
        add_le_add (h.fits m hm c hc) (h'.fits m hm c hc)

end Prices

section Hinges

/-- Scale both hinge prices with their breakpoints fixed. -/
theorem scale_hinge_step {I : Type} [Fintype I] [DecidableEq I]
    {d z A B C E t s : ℝ} {w : Law I} {D : (I → V) → V}
    (h : Step w D (hinge d z A B) (hinge d z C E) t s) (r : ℝ) (hr : 0 ≤ r) :
    Step w (fun m b => r * D m b) (hinge d z (r*A) (r*B))
      (hinge d z (r*C) (r*E)) (r*t) (r*s) := by
  have scale (a b : ℝ) : hinge d z (r*a) (r*b) = fun c m => r * hinge d z a b c m := by
    funext c m
    unfold hinge
    ring
  rw [scale, scale]
  exact h.scale r hr

variable {I : Type} [Fintype I] [DecidableEq I] {w : Law I}
variable {D D' : (I → V) → V} {d z A B C E t s A' B' C' E' t' s' : ℝ}

/-- A unit-budget check gives the whole nonnegative ray. -/
theorem scale_unit_hinge_step
    (h : Step w D (hinge d z A B) (hinge d z C E) 1 s) (r : ℝ) (hr : 0 ≤ r) :
    Step w (fun m b => r * D m b) (hinge d z (r*A) (r*B))
      (hinge d z (r*C) (r*E)) r (r*s) := by
  simpa only [mul_one] using scale_hinge_step h r hr

/-- Add the coefficients of prices in the same hinge family. -/
theorem add_hinge_step
    (h : Step w D (hinge d z A B) (hinge d z C E) t s)
    (h' : Step w D' (hinge d z A' B') (hinge d z C' E') t' s') :
    Step w (fun m b => D m b + D' m b) (hinge d z (A + A') (B + B'))
      (hinge d z (C + C') (E + E')) (t + t') (s + s') := by
  have add (a b x y : ℝ) : hinge d z (a + x) (b + y) =
      fun c m => hinge d z a b c m + hinge d z x y c m := by
    funext c m
    unfold hinge
    ring
  rw [add, add]
  exact h.add h'

/-- The two multipliers need not sum to one. -/
theorem combine_hinge_steps
    (h : Step w D (hinge d z A B) (hinge d z C E) t s)
    (h' : Step w D' (hinge d z A' B') (hinge d z C' E') t' s')
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Step w (fun m b => x * D m b + y * D' m b)
      (hinge d z (x*A + y*A') (x*B + y*B')) (hinge d z (x*C + y*C') (x*E + y*E'))
      (x*t + y*t') (x*s + y*s') :=
  add_hinge_step (scale_hinge_step h x hx) (scale_hinge_step h' y hy)

/-- Two unit checks at distinct slopes cover the whole sector between them.
The denominator is the difference of the slopes, so the origin is included.
The correction, output price and output budget are specified by the conclusion. -/
theorem hinge_step_of_endpoints {u v : ℝ}
    (hu : Step w D (hinge d z 1 u) (hinge d z C E) 1 s)
    (hv : Step w D' (hinge d z 1 v) (hinge d z C' E') 1 s')
    (huv : u < v) (hlo : u*t ≤ B) (hhi : B ≤ v*t) :
    let x := (v*t - B) / (v-u)
    let y := (B - u*t) / (v-u)
    Step w (fun m b => x * D m b + y * D' m b)
      (hinge d z t B) (hinge d z (x*C + y*C') (x*E + y*E')) t (x*s + y*s') := by
  intro x y
  have hd : 0 < v-u := sub_pos.mpr huv
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hhi) hd.le
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hlo) hd.le
  have ht : x + y = t := by
    dsimp only [x, y]
    rw [← add_div, div_eq_iff hd.ne']
    ring
  have hB : x*u + y*v = B := by
    dsimp only [x, y]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']
    ring
  have h := combine_hinge_steps hu hv x y hx hy
  rw [mul_one, mul_one, ht, hB] at h
  exact h

end Hinges

/-- The sign restriction is sharp even when both budgets match their leading
price coefficients. The unary gate always emits the child label false. -/
theorem unary_hinge_step_iff (d z r : ℝ) :
    let w : Law Unit := fun _ x => if x = (fun _ => false) then 1 else 0
    Step w (fun _ _ => 0) (hinge d z r 0) (hinge d z r 0) r r ↔ 0 ≤ r := by
  intro w
  have row (m : Unit → V) (b : Bool) : rowMass w m b = m () false := by
    simp [rowMass, w]
  have coeff (m : Unit → V) (b : Bool) : coef w m b () = vec 1 0 := by
    funext a
    unfold coef
    rw [Finset.sum_eq_single (fun _ : Unit => false)]
    · cases a <;> simp [w, vec]
    · intro y _ hy
      simp [w, hy]
    · simp
  have cost (m : Unit → V) (b : Bool) :
      net w (hinge d z r 0) (fun _ _ => 0) m b = r * min (m () false) (m () true) := by
    simp [net, coeff, hinge, vec]
  constructor
  · intro h
    have hn : NN (vec 1 0) := by
      intro j
      cases j <;> simp [vec]
    have hf := h.fits (fun _ => vec 1 0) (fun _ => hn) (vec 1 0) hn
    simpa [inner, cost, hinge, row, vec] using hf
  · intro hr
    have prob : Probability w := by
      constructor
      · intro b x
        by_cases h : x = (fun _ => false) <;> simp [w, h]
      · intro b
        simp [w]
    refine ⟨prob, fun _ => by simp, fun _ _ _ _ _ _ => by simp, ?_⟩
    intro m _ c hc
    simp only [inner, cost, hinge, row, min_self, zero_mul, add_zero]
    calc
      _ = r * (c false + c true) * min (m () false) (m () true) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_left _ _)
        (mul_nonneg hr (add_nonneg (hc false) (hc true)))

#print axioms Step.scale
#print axioms Step.add
#print axioms scale_hinge_step
#print axioms scale_unit_hinge_step
#print axioms add_hinge_step
#print axioms combine_hinge_steps
#print axioms hinge_step_of_endpoints
#print axioms unary_hinge_step_iff

end Unread
