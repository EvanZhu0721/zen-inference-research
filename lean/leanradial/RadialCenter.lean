import Tied
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Central comparison for adjacent binomial tests

We use the tie index of `Tied`. Integration of the derivative of
`x * radial (s+2) x` gives both the normalization and the comparison identity.
A two-step estimate for adjacent normalization ratios replaces the Gaussian
argument for concavity.
-/

noncomputable section
open Set

namespace Switch.Repeat.Binomial.RadialCenter

variable {s : ℕ} {x u : ℝ}

theorem radial_continuous (s : ℕ) : Continuous (radial s) :=
  (continuous_const.sub (continuous_id.pow 2)).sqrt.pow _

private theorem base_pos (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < 1 - x ^ 2 := by
  nlinarith [hx.1, hx.2]

theorem radial_pos (s : ℕ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < radial s x :=
  pow_pos (Real.sqrt_pos.2 (base_pos hx)) _

theorem integral_radial_pos (s : ℕ) : 0 < ∫ x in (0 : ℝ)..1, radial s x :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((radial_continuous s).intervalIntegrable 0 1) (fun _ hx => radial_pos s hx) zero_lt_one

theorem normC_pos (s : ℕ) : 0 < normC s :=
  inv_pos.mpr (integral_radial_pos s)

theorem center_zero (s : ℕ) : center s 0 = 0 := by simp [center]

theorem center_one (s : ℕ) : center s 1 = 1 := by
  exact inv_mul_cancel (integral_radial_pos s).ne'

theorem center_hasDerivAt (s : ℕ) (x : ℝ) :
    HasDerivAt (center s) (normC s * radial s x) x := by
  have h := radial_continuous s
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).const_mul _

theorem radial_next (hs : 2 ≤ s) (x : ℝ) :
    radial (s+1) x = radial s x * Real.sqrt (1 - x^2) := by
  unfold radial
  rw [show s + 1 - 2 = s - 2 + 1 by omega, pow_succ]

theorem radial_step (hs : 2 ≤ s) (hx : x ∈ Icc (0 : ℝ) 1) :
    radial (s+2) x = radial s x * (1 - x^2) := by
  rw [radial_next (by omega : 2 ≤ s + 1), radial_next hs, mul_assoc,
    ← sq, Real.sq_sqrt (by nlinarith [hx.1, hx.2])]

/-- Differentiate only in the interior. No division by the radius at one. -/
theorem radial_hasDerivAt (hs : 2 ≤ s) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (radial (s+2)) (-(s : ℝ) * x * radial s x) x := by
  have h := (((hasDerivAt_pow 2 x).const_sub 1).sqrt (base_pos hx).ne').pow s
  unfold radial
  rw [Nat.add_sub_cancel]
  convert h using 1
  rw [show s - 1 = s - 2 + 1 by omega, pow_succ _ (s - 2)]
  have ht := (Real.sqrt_pos.2 (base_pos hx)).ne'
  rw [← mul_div_assoc, eq_div_iff (mul_ne_zero two_ne_zero ht)]
  norm_num
  ring

/-- Unnormalized identity, including the boundary term at an arbitrary cut. -/
theorem integral_radial_step (hs : 2 ≤ s) (hu : u ∈ Icc (0 : ℝ) 1) :
    ((s : ℝ) + 1) * (∫ x in (0 : ℝ)..u, radial (s+2) x) -
      (s : ℝ) * (∫ x in (0 : ℝ)..u, radial s x) = u * radial (s+2) u := by
  have h₂ := continuous_const (y := (s : ℝ) + 1) |>.mul (radial_continuous (s+2))
  have h₀ := continuous_const (y := (s : ℝ)) |>.mul (radial_continuous s)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h₂.intervalIntegrable 0 u) (h₀.intervalIntegrable 0 u)]
  have hd : ∀ x ∈ Ioo (0 : ℝ) u, HasDerivAt (fun y => y * radial (s+2) y)
      (((s : ℝ) + 1) * radial (s+2) x - (s : ℝ) * radial s x) x := by
    intro x hx
    have hi : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hu.2⟩
    convert (hasDerivAt_id' x).mul (radial_hasDerivAt hs hi) using 1
    rw [radial_step hs (Ioo_subset_Icc_self hi)]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
    (continuous_id.mul (radial_continuous (s+2))).continuousOn hd
    ((h₂.sub h₀).intervalIntegrable 0 u)]
  simp

theorem normC_step (hs : 2 ≤ s) :
    normC (s+2) = ((s : ℝ) + 1) / (s : ℝ) * normC s := by
  have h := integral_radial_step hs (right_mem_Icc.mpr zero_le_one)
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hz : radial (s+2) 1 = 0 := by
    simp [radial, zero_pow (show s ≠ 0 by omega)]
  rw [hz, mul_zero, sub_eq_zero] at h
  unfold normC
  rw [← one_div, ← one_div, div_mul_div_comm, mul_one,
    div_eq_div_iff (integral_radial_pos (s+2)).ne'
      (mul_pos hs₀ (integral_radial_pos s)).ne', one_mul, h]

/-- The normalized reference integrates to the next central comparison. -/
theorem center_eq_integral_reference (s : ℕ) (u : ℝ) :
    center (s+2) u = ((s : ℝ) + 1) * ∫ x in (0 : ℝ)..u, reference s x := by
  unfold center reference
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]

theorem integral_reference_one (s : ℕ) :
    ((s : ℝ) + 1) * (∫ x in (0 : ℝ)..1, reference s x) = 1 := by
  rw [← center_eq_integral_reference, center_one]

/-- The comparison counterpart of F = H - u f in (B). -/
theorem center_sub_reference (hs : 2 ≤ s) (hu : u ∈ Icc (0 : ℝ) 1) :
    center (s+2) u - u * reference s u = center s u := by
  have hcoef : normC (s+2) / ((s : ℝ) + 1) * (s : ℝ) = normC s := by
    rw [normC_step hs]
    field_simp
    ring
  unfold center reference
  rw [mul_left_comm u, ← integral_radial_step hs hu, mul_sub,
    ← mul_assoc, div_mul_cancel₀ _ (by positivity),
    ← mul_assoc, hcoef]
  ring

/-! ## The adjacent ratio -/

theorem normC_le_next (hs : 2 ≤ s) : normC s ≤ normC (s+1) := by
  unfold normC
  rw [← one_div, ← one_div]
  refine one_div_le_one_div_of_le (integral_radial_pos _) ?_
  apply intervalIntegral.integral_mono_on zero_le_one
    ((radial_continuous _).intervalIntegrable _ _) ((radial_continuous _).intervalIntegrable _ _)
  intro x _
  rw [radial_next hs]
  exact mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg _) _)
    (Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg x)))

theorem normC_ratio_step (hs : 2 ≤ s) :
    normC (s+1) / normC s =
      (1 + 1 / ((s : ℝ) * (s + 2 : ℝ))) * (normC (s+2+1) / normC (s+2)) := by
  have hc := normC_pos s
  rw [show s+2+1 = s+1+2 by omega, normC_step (by omega : 2 ≤ s+1), normC_step hs]
  push_cast
  field_simp
  ring

/-- The sequence r n - 1/(2n) is nonincreasing in steps of two. The hypotheses
are required only from the starting index onwards. -/
theorem ratio_lower_of_step {r : ℕ → ℝ} (hs : 0 < s)
    (hb : ∀ n ≥ s, 1 ≤ r n)
    (hr : ∀ n ≥ s, r n = (1 + 1 / ((n : ℝ) * (n + 2 : ℝ))) * r (n+2)) :
    1 + 1 / (2 * (s : ℝ)) ≤ r s := by
  have step (n : ℕ) (hn : s ≤ n) :
      r (n+2) - 1 / (2 * ((n+2 : ℕ) : ℝ)) ≤ r n - 1 / (2 * (n : ℝ)) := by
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hs.trans_le hn
    have hdiff : 1 / ((n : ℝ) * (n + 2 : ℝ)) =
        1 / (2 * (n : ℝ)) - 1 / (2 * (n + 2 : ℝ)) := by
      field_simp
      ring
    have h := mul_le_mul_of_nonneg_left (hb (n+2) (by omega))
      (show 0 ≤ 1 / ((n : ℝ) * (n + 2 : ℝ)) by positivity)
    push_cast
    linarith only [hr n hn, hdiff, h]
  have iter (k : ℕ) : r (s+2*k) - 1 / (2 * ((s+2*k : ℕ) : ℝ)) ≤
      r s - 1 / (2 * (s : ℝ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (step _ (by omega)).trans ih
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have he : 1 / (2 * ((s+2*k : ℕ) : ℝ)) < ε := by
    apply (one_div_lt (by positivity) hε).2
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) k]
  linarith only [iter k, hb (s+2*k) (by omega), he]

theorem normC_ratio_lower (hs : 2 ≤ s) :
    1 + 1 / (2 * (s : ℝ)) ≤ normC (s+1) / normC s :=
  ratio_lower_of_step (r := fun n => normC (n+1) / normC n) (by omega : 0 < s)
    (fun n hn => (one_le_div (normC_pos n)).mpr (normC_le_next (hs.trans hn)))
    (fun _ hn => normC_ratio_step (hs.trans hn))

theorem normC_concave (hs : 2 ≤ s) :
    normC s + normC (s+2) ≤ 2 * normC (s+1) := by
  have h := (le_div_iff (normC_pos s)).mp (normC_ratio_lower hs)
  rw [normC_step hs]
  have hcoef : ((s : ℝ) + 1) / (s : ℝ) = 1 + 2 * (1 / (2 * (s : ℝ))) := by
    field_simp
    ring
  rw [hcoef]
  linarith only [h]

/-! ## The change of sign of the derivative -/

/-- If a function vanishes at both ends, a nonpositive interior value
would give a nonpositive slope on its left and a nonnegative one on its
right. The sign condition on the derivative excludes this pair. -/
theorem pos_of_deriv_crossing {F g : ℝ → ℝ} (hd : ∀ x, HasDerivAt F (g x) x)
    (h₀ : F 0 = 0) (h₁ : F 1 = 0)
    (hcross : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, x < y → 0 ≤ g y → 0 < g x)
    (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < F u := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x, hx, hL⟩ := exists_hasDerivAt_eq_slope F g hu.1 hc.continuousOn (fun z _ => hd z)
  obtain ⟨y, hy, hR⟩ := exists_hasDerivAt_eq_slope F g hu.2 hc.continuousOn (fun z _ => hd z)
  by_contra! h
  have hy' : 0 ≤ g y := by
    rw [hR, h₁]
    exact div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu.2.le)
  have hx' := hcross x ⟨hx.1, hx.2.trans hu.2⟩ y ⟨hu.1.trans hy.1, hy.2⟩
    (hx.2.trans hy.1) hy'
  rw [hL, h₀, sub_zero, sub_zero] at hx'
  exact hx'.not_le (div_nonpos_of_nonpos_of_nonneg h hu.1.le)

/-- Between a nonnegative point and 1 the quadratic is strictly positive.
Compare with whichever endpoint gives a strict inequality. -/
private theorem quadratic_pos {a b c v t : ℝ} (hc : 0 < c) (h₁ : a + c ≤ b)
    (hv : 0 ≤ -a + b * v - c * v^2) (hvt : v < t) (ht : t < 1) :
    0 < -a + b * t - c * t^2 := by
  by_cases h : c * (v + t) < b
  · linarith only [hv, mul_pos (sub_pos.mpr hvt) (sub_pos.mpr h)]
  · have h' : b < c * (t + 1) :=
      (not_lt.mp h).trans_lt (mul_lt_mul_of_pos_left (by linarith) hc)
    linarith only [h₁, mul_pos (sub_pos.mpr ht) (sub_pos.mpr h')]

private theorem radius_lt (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.sqrt (1 - x^2) < 1 := by
  rw [Real.sqrt_lt' zero_lt_one]
  nlinarith [hx.1]

private theorem radius_order {y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y) :
    Real.sqrt (1 - y^2) < Real.sqrt (1 - x^2) := by
  apply Real.sqrt_lt_sqrt (base_pos hy).le
  nlinarith [hx.1]

/-- For interior gaps, discrete concavity in the index is strict for both parities. -/
theorem center_strict_concave (hs : 2 ≤ s) (hu : u ∈ Ioo (0 : ℝ) 1) :
    center s u + center (s+2) u < 2 * center (s+1) u := by
  have hd (x : ℝ) : HasDerivAt
      (fun z => 2 * center (s+1) z - (center s z + center (s+2) z))
      (radial s x * (-normC s + 2 * normC (s+1) * Real.sqrt (1 - x^2) -
        normC (s+2) * Real.sqrt (1 - x^2) ^ 2)) x := by
    convert ((center_hasDerivAt (s+1) x).const_mul 2).sub
      ((center_hasDerivAt s x).add (center_hasDerivAt (s+2) x)) using 1
    rw [radial_next (by omega : 2 ≤ s + 1), radial_next hs]
    ring
  refine sub_pos.mp (pos_of_deriv_crossing
    (F := fun z => 2 * center (s+1) z - (center s z + center (s+2) z))
    hd (by simp [center_zero])
    (by norm_num [center_one]) ?_ hu)
  intro x hx y hy hxy hg
  exact mul_pos (radial_pos s hx) (quadratic_pos (normC_pos (s+2)) (normC_concave hs)
    (nonneg_of_mul_nonneg_right hg (radial_pos s hy)) (radius_order hx hy hxy) (radius_lt hx))

/-- Discrete concavity in the tie index on the full closed gap interval. -/
theorem center_concave (hs : 2 ≤ s) (hu : u ∈ Icc (0 : ℝ) 1) :
    center s u + center (s+2) u ≤ 2 * center (s+1) u := by
  rcases hu.1.eq_or_lt with h | h
  · simp [← h, center_zero]
  rcases hu.2.eq_or_lt with h' | h'
  · norm_num [h', center_one]
  exact (center_strict_concave hs ⟨h, h'⟩).le

/-- The same derivative test gives strict growth at every interior gap. -/
theorem center_lt_next (hs : 2 ≤ s) (hu : u ∈ Ioo (0 : ℝ) 1) :
    center s u < center (s+1) u := by
  have hd (x : ℝ) : HasDerivAt (fun z => center (s+1) z - center s z)
      (radial s x * (normC (s+1) * Real.sqrt (1 - x^2) - normC s)) x := by
    convert (center_hasDerivAt (s+1) x).sub (center_hasDerivAt s x) using 1
    rw [radial_next hs]
    ring
  refine sub_pos.mp (pos_of_deriv_crossing (F := fun z => center (s+1) z - center s z)
    hd (by simp [center_zero]) (by simp [center_one]) ?_ hu)
  intro x hx y hy hxy hg
  have h := nonneg_of_mul_nonneg_right hg (radial_pos s hy)
  exact mul_pos (radial_pos s hx) (h.trans_lt
    (sub_lt_sub_right (mul_lt_mul_of_pos_left (radius_order hx hy hxy) (normC_pos _)) _))

/-- Extending the statement to s = 1 with natural subtraction would reverse
the inequality at every interior gap, since the first two kernels coincide. -/
theorem center_reversed_at_index_one (hu : u ∈ Ioo (0 : ℝ) 1) :
    2 * center 2 u < center 1 u + center 3 u := by
  have h : center 2 u < center 3 u := center_lt_next (s := 2) le_rfl hu
  have he : center 1 u = center 2 u := rfl
  rw [he, two_mul]
  exact add_lt_add_left h _

#print axioms normC_pos
#print axioms normC_step
#print axioms integral_radial_step
#print axioms center_sub_reference
#print axioms center_eq_integral_reference
#print axioms integral_reference_one
#print axioms normC_ratio_lower
#print axioms normC_concave
#print axioms center_strict_concave
#print axioms center_concave
#print axioms center_lt_next
#print axioms center_reversed_at_index_one

end Switch.Repeat.Binomial.RadialCenter
