import Tied

/-!
# Moving tied intervals and the two comparisons of §3.2

The moving integral only needs a continuous integrand and equal endpoint
heights. The comparison works with a signed excess, whose quotient by a
positive decreasing weight is antitone on the *open* interval.
-/

noncomputable section
open Set intervalIntegral
open MeasureTheory (volume)

namespace Switch.Repeat.Binomial.TiedInterval

/-- The two endpoint velocities cancel except for the change in length.
No derivative of the endpoint path is required at zero or at the final gap. -/
theorem moving_integral {w b : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) (hw : Continuous w)
    (hb : ContinuousOn b (Icc 0 u)) (hd : DifferentiableOn ℝ b (Ioo 0 u))
    (he : ∀ t ∈ Ioo 0 u, w (b t + t) = w (b t)) :
    (∫ x in b u..b u + u, w x) = ∫ t in (0:ℝ)..u, w (b t) := by
  let P (x : ℝ) := ∫ y in (0:ℝ)..x, w y
  have hP : Continuous P := continuous_primitive hw.intervalIntegrable 0
  have dP (x : ℝ) : HasDerivAt P (w x) x :=
    (hw.integral_hasStrictDerivAt 0 x).hasDerivAt
  let Q (t : ℝ) := P (b t + t) - P (b t)
  have hQ : ContinuousOn Q (Icc 0 u) :=
    (hP.comp_continuousOn (hb.add continuousOn_id)).sub (hP.comp_continuousOn hb)
  have dQ (t : ℝ) (ht : t ∈ Ioo 0 u) : HasDerivAt Q (w (b t)) t := by
    have db := (hd.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have da := db.add (hasDerivAt_id' t)
    have h := ((dP (b t + t)).comp t (h := fun x => b x + x) da).sub ((dP (b t)).comp t db)
    rw [he t ht, mul_add, mul_one, add_sub_cancel_left] at h
    exact h
  have hi : IntervalIntegrable (fun t => w (b t)) volume 0 u :=
    (hw.comp_continuousOn hb).intervalIntegrable_of_Icc hu
  rw [integral_eq_sub_of_hasDerivAt_of_le hu hQ dQ hi, show Q 0 = 0 by simp [Q], sub_zero]
  exact (integral_interval_sub_left (hw.intervalIntegrable 0 (b u + u))
    (hw.intervalIntegrable 0 (b u))).symm

private theorem closed_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Ioo a b, f x ≤ g x) : ∀ x ∈ Icc a b, f x ≤ g x := by
  rw [← closure_Ioo hab.ne] at hf hg ⊢
  exact fun _ hx => le_on_closure h hf hg hx

/-- A nonnegative total and an antitone quotient control both the cumulative
excess and the cumulative excess minus the rectangle at the current height.
The weight may vanish at the right endpoint. -/
theorem excess_bound {d g : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hd : ContinuousOn d (Icc 0 L)) (htotal : 0 ≤ ∫ t in (0:ℝ)..L, d t)
    (hg : ∀ t ∈ Ioo 0 L, 0 < g t) (hg' : AntitoneOn g (Ioo 0 L))
    (hr : AntitoneOn (fun t => d t / g t) (Ioo 0 L)) :
    ∀ u ∈ Icc (0:ℝ) L, u * max (d u) 0 ≤ ∫ t in (0:ℝ)..u, d t := by
  have hp : ContinuousOn (fun u => ∫ t in (0:ℝ)..u, d t) (Icc 0 L) := by
    have h := continuousOn_primitive_interval'
      (hd.intervalIntegrable_of_Icc (μ := volume) hL.le) left_mem_uIcc
    rwa [uIcc_of_le hL.le] at h
  have hm : ContinuousOn (fun t => max (d t) 0) (Icc 0 L) :=
    (continuous_id.max (continuous_const (y := (0:ℝ)))).comp_continuousOn hd
  refine closed_le hL (continuousOn_id.mul hm) hp ?_
  intro u hu
  have hl := hd.mono (Icc_subset_Icc le_rfl hu.2.le)
  have il := hl.intervalIntegrable_of_Icc (μ := volume) hu.1.le
  by_cases h : d u ≤ 0
  · -- The tail is nonpositive, so the prefix covers the total.
    rw [max_eq_right h, mul_zero]
    have hrgt := hd.mono (Icc_subset_Icc hu.1.le le_rfl)
    have ir := hrgt.intervalIntegrable_of_Icc (μ := volume) hu.2.le
    have tail : (∫ t in u..L, d t) ≤ ∫ _ in u..L, (0:ℝ) := by
      refine integral_mono_on hu.2.le ir intervalIntegrable_const
        (closed_le hu.2 hrgt continuousOn_const ?_)
      intro t ht
      have ht' : t ∈ Ioo (0:ℝ) L := ⟨hu.1.trans ht.1, ht.2⟩
      simpa only [zero_mul] using (div_le_iff (hg t ht')).mp
        ((hr hu ht' ht.1.le).trans (div_nonpos_of_nonpos_of_nonneg h (hg u hu).le))
    simp only [integral_const, smul_zero] at tail
    rw [← integral_add_adjacent_intervals il ir] at htotal
    exact htotal.trans (add_le_of_nonpos_right tail)
  · -- Both factors of d = (d / g) * g dominate their values at u.
    have hpos := (not_le.mp h).le
    rw [max_eq_left hpos]
    have hprefix : (∫ _ in (0:ℝ)..u, d u) ≤ ∫ t in (0:ℝ)..u, d t := by
      refine integral_mono_on hu.1.le intervalIntegrable_const il
        (closed_le hu.1 continuousOn_const hl ?_)
      intro t ht
      have ht' : t ∈ Ioo (0:ℝ) L := ⟨ht.1, ht.2.trans hu.2⟩
      calc
        d u = d u / g u * g u := (div_mul_cancel₀ _ (hg u hu).ne').symm
        _ ≤ d t / g t * g t :=
          mul_le_mul_of_nonneg_left (hg' ht' hu ht.2.le) (div_nonneg hpos (hg u hu).le)
            |>.trans (mul_le_mul_of_nonneg_right (hr ht' hu ht.2.le) (hg t ht').le)
        _ = d t := div_mul_cancel₀ _ (hg t ht').ne'
    simpa only [integral_const, sub_zero, smul_eq_mul] using hprefix

/-! ## The tied binomial integral -/

variable {s j : ℕ} {b : ℝ → ℝ} {u : ℝ}

private theorem mass_continuous (s j : ℕ) : Continuous (fun x => mass x s j) :=
  continuous_const.mul ((continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _))

private theorem height_continuous (h : Arc s j b) :
    ContinuousOn (height s j b) (Icc 0 1) :=
  (mass_continuous s j).comp_continuousOn h.cont

private theorem endpoints (h : Arc s j b) (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ b u ∧ b u + u ≤ 1 := by
  rcases hu.1.eq_or_lt with e | h0
  · subst u
    have hs : (0:ℝ) < s := Nat.cast_pos.mpr (h.hj.trans h.hjs)
    rw [h.start, add_zero]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hs.le, (div_le_one hs).mpr (Nat.cast_le.mpr h.hjs.le)⟩
  rcases hu.2.eq_or_lt with e | h1
  · subst u
    simp [h.finish]
  have hi := h.inside u ⟨h0, h1⟩
  exact ⟨hi.1.le, hi.2.2.2.le⟩

/-- All equalities in (B) at the original tie index, including both boundary gaps. -/
theorem formula_B (h : Arc s j b) (hu : u ∈ Icc (0:ℝ) 1) :
    Test (s - 1) (b u + u) (b u) = Test s (b u + u) (b u) ∧
    Test (s + 1) (b u + u) (b u) = Test s (b u + u) (b u) + u * height s j b u ∧
    Test (s + 1) (b u + u) (b u) = ((s:ℝ) + 1) * (∫ x in b u..b u + u, mass x s j) ∧
    Test (s + 1) (b u + u) (b u) = ((s:ℝ) + 1) * ∫ t in (0:ℝ)..u, height s j b t := by
  obtain ⟨hb, ha⟩ := endpoints h hu
  have hab : b u ≤ b u + u := le_add_of_nonneg_right hu.1
  have he := h.tie u hu
  obtain ⟨prev, next⟩ := tie_identities hb hab ha h.hj h.hjs he
  have hm : mass (b u + u) s j = height s j b u := by rw [height, mass, he, mass]
  have hi := v_next_integral_of_tie hb hab ha h.hjs.le he
  rw [Nat.cast_add, Nat.cast_one] at hi
  refine ⟨prev, ?_, hi, hi.trans (congrArg (((s:ℝ) + 1) * ·) ?_)⟩
  · rw [← hm]
    simpa only [Test, mass, word, add_sub_cancel_left, mul_assoc] using next
  · refine moving_integral hu.1 (mass_continuous s j)
      (h.cont.mono (Icc_subset_Icc le_rfl hu.2))
      (h.diff.mono (Ioo_subset_Ioo le_rfl hu.2)) ?_
    intro t ht
    exact congrArg ((s.choose j : ℝ) * ·) (h.tie t ⟨ht.1.le, ht.2.le.trans hu.2⟩)

private theorem separated_test (s : ℕ) : Test (s + 1) 1 0 = 1 := by
  have ht (p : ℝ) : tail p (s + 1) 1 = 1 - mass p (s + 1) 0 := by
    rw [eq_sub_iff_add_eq, ← tail_split p (j := 0) (Nat.zero_le _), tail_zero]
  rw [Test, ← separated_all (j := 1) le_rfl (Nat.succ_pos s), diff, ht, ht]
  simp [mass, word]

/-- Normalization follows from the completely separated test at gap one. -/
theorem height_total (h : Arc s j b) :
    ((s:ℝ) + 1) * (∫ t in (0:ℝ)..1, height s j b t) = 1 := by
  rw [← (formula_B h (right_mem_Icc.mpr zero_le_one)).2.2.2, h.finish, zero_add, separated_test]

/-! ## Comparing the tied and reference heights -/

private theorem radial_continuous (n : ℕ) : Continuous (radial n) :=
  (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).pow _

private theorem radial_positive (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < radial n x :=
  pow_pos (Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one hx.1.le hx.2 (by decide : 2 ≠ 0)))) _

private theorem radial_decreasing (n : ℕ) : AntitoneOn (radial n) (Ioo (0:ℝ) 1) := by
  intro x hx y _ hxy
  exact pow_le_pow_left (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
    (sub_le_sub_left (pow_le_pow_left hx.1.le hxy 2) 1)) _

private theorem radial_integral_pos (n : ℕ) : 0 < ∫ t in (0:ℝ)..1, radial n t :=
  intervalIntegral_pos_of_pos_on ((radial_continuous n).intervalIntegrable 0 1)
    (radial_positive n) zero_lt_one

private theorem center_one (n : ℕ) : center n 1 = 1 :=
  inv_mul_cancel (radial_integral_pos n).ne'

private theorem scale_pos (s : ℕ) : 0 < (s:ℝ) + 1 :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

private theorem reference_continuous (s : ℕ) : Continuous (reference s) :=
  continuous_const.mul (radial_continuous (s + 2))

/-- Integrating the reference density uses only its definition, for any real upper limit. -/
theorem reference_integral (s : ℕ) (u : ℝ) :
    ((s:ℝ) + 1) * (∫ t in (0:ℝ)..u, reference s t) = center (s + 2) u := by
  simp only [reference, integral_const_mul, ← mul_assoc, mul_div_cancel₀ _ (scale_pos s).ne',
    center]

/-- Endpoint obstruction to extending the quotient calculation in `test_excess`.
Even a continuous numerator would not justify cancelling the weight at one. -/
theorem shift_fails_at_one (hs : 0 < s) (f : ℝ → ℝ) :
    (f 1 - reference s 1) / radial (s + 2) 1 ≠
      f 1 / radial (s + 2) 1 - normC (s + 2) / ((s:ℝ) + 1) := by
  have hz : radial (s + 2) 1 = 0 := by simp [radial, zero_pow hs.ne']
  have hc : 0 < normC (s + 2) / ((s:ℝ) + 1) :=
    div_pos (inv_pos.mpr (radial_integral_pos _)) (scale_pos s)
  rw [hz, div_zero, div_zero, zero_sub]
  exact (neg_neg_of_pos hc).ne'

/-- The excess in the next test covers the positive height difference,
multiplied by the gap and the full factor s + 1. -/
theorem test_excess (h : Arc s j b)
    (hanti : AntitoneOn (fun t => height s j b t / radial (s + 2) t) (Ioo (0:ℝ) 1))
    (hu : u ∈ Icc (0:ℝ) 1) :
    ((s:ℝ) + 1) * (u * max (height s j b u - reference s u) 0) ≤
      Test (s + 1) (b u + u) (b u) - center (s + 2) u := by
  let d (t : ℝ) := height s j b t - reference s t
  have hd : ContinuousOn d (Icc 0 1) :=
    (height_continuous h).sub (reference_continuous s).continuousOn
  have integral_d (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      ((s:ℝ) + 1) * (∫ t in (0:ℝ)..v, d t) =
        ((s:ℝ) + 1) * (∫ t in (0:ℝ)..v, height s j b t) - center (s + 2) v := by
    have hi := ((height_continuous h).mono (Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc
      (μ := volume) hv.1
    dsimp only [d]
    rw [integral_sub hi ((reference_continuous s).intervalIntegrable 0 v), mul_sub,
      reference_integral]
  have htotal : 0 ≤ ∫ t in (0:ℝ)..1, d t := by
    have he := integral_d 1 (right_mem_Icc.mpr zero_le_one)
    rw [height_total h, center_one, sub_self] at he
    exact ((mul_eq_zero.mp he).resolve_left (scale_pos s).ne').ge
  -- Subtracting the reference shifts the quotient by a constant only in the interior.
  have hr : AntitoneOn (fun t => d t / radial (s + 2) t) (Ioo (0:ℝ) 1) := by
    intro x hx y hy hxy
    simp only [d, reference, sub_div, mul_div_cancel_right₀ _ (radial_positive _ x hx).ne',
      mul_div_cancel_right₀ _ (radial_positive _ y hy).ne']
    exact sub_le_sub_right (hanti hx hy hxy) _
  have hbound := excess_bound zero_lt_one hd htotal (radial_positive (s + 2))
    (radial_decreasing (s + 2)) hr u hu
  rw [(formula_B h hu).2.2.2, ← integral_d u hu]
  exact mul_le_mul_of_nonneg_left hbound (scale_pos s).le

/-- Both comparisons at a tie for every gap in the closed unit interval.
The second left side is left in the form preceding the radial recurrence. -/
theorem bounds (h : Arc s j b)
    (hanti : AntitoneOn (fun t => height s j b t / radial (s + 2) t) (Ioo (0:ℝ) 1))
    (hu : u ∈ Icc (0:ℝ) 1) :
    center (s + 2) u ≤ Test (s + 1) (b u + u) (b u) ∧
    center (s + 2) u - u * reference s u ≤ Test s (b u + u) (b u) := by
  have he := test_excess h hanti hu
  have hnn : 0 ≤ u * max (height s j b u - reference s u) 0 :=
    mul_nonneg hu.1 (le_max_right _ _)
  have hs : 1 ≤ (s:ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg s)
  have hrect := (le_mul_of_one_le_left hnn hs).trans he
  refine ⟨sub_nonneg.mp (hnn.trans hrect), ?_⟩
  have hdiff := (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.1).trans hrect
  rw [(formula_B h hu).2.1, mul_sub] at hdiff
  linarith only [hdiff]

#print axioms moving_integral
#print axioms excess_bound
#print axioms formula_B
#print axioms height_total
#print axioms reference_integral
#print axioms shift_fails_at_one
#print axioms test_excess
#print axioms bounds

end Switch.Repeat.Binomial.TiedInterval
end
