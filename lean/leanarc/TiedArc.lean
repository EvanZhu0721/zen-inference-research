import Tied
import Mathlib.Analysis.Calculus.Dslope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Equal-height intervals, parametrized by length

The two endpoints are nested as the length increases. This gives continuity
even at the degenerate interval. In the interior the derivative follows by
subtracting two equal-height identities and taking limits of secant slopes.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace Switch.Repeat.Binomial.TiedArc

section Chords

variable {f b : ℝ → ℝ} {c u v x y : ℝ}

/-- A horizontal chord of width `u`, with the designated peak `c` between
the endpoints. The peak condition selects the limit when the width is zero. -/
structure Chord (f : ℝ → ℝ) (c u x : ℝ) : Prop where
  left : x ∈ Icc 0 c
  right : x + u ∈ Icc c 1
  equal : f (x + u) = f x

variable (L : StrictMonoOn f (Icc 0 c)) (R : StrictAntiOn f (Icc c 1))

/-- At positive width every actual tie straddles the peak. -/
theorem chord_of_tie (hu : 0 < u) (hx : 0 ≤ x) (hxu : x + u ≤ 1)
    (he : f (x + u) = f x) : Chord f c u x := by
  have h : x < x + u := lt_add_of_pos_right _ hu
  have hl : x < c := by
    by_contra! hc
    exact (R ⟨hc, h.le.trans hxu⟩ ⟨hc.trans h.le, hxu⟩ h).ne he
  have hr : c < x + u := by
    by_contra! hc
    exact (L ⟨hx, h.le.trans hc⟩ ⟨hx.trans h.le, hc⟩ h).ne he.symm
  exact ⟨⟨hx, hl.le⟩, ⟨hr.le, hxu⟩, he⟩

/-- Left and right endpoints move in opposite directions. -/
theorem Chord.order (p : Chord f c u x) (q : Chord f c v y) :
    y < x ↔ x + u < y + v := by
  rw [← L.lt_iff_lt q.left p.left, ← R.lt_iff_lt q.right p.right, p.equal, q.equal]

theorem Chord.nested (p : Chord f c u x) (q : Chord f c v y) (huv : u < v) :
    y < x ∧ x + u < y + v := by
  have h : y < x := by
    by_contra! hle
    exact (not_lt.mpr hle) ((p.order L R q).mpr (add_lt_add_of_le_of_lt hle huv))
  exact ⟨h, (p.order L R q).mp h⟩

theorem Chord.unique (p : Chord f c u x) (q : Chord f c u y) : x = y := by
  have h := p.order L R q
  rw [add_lt_add_iff_right] at h
  exact le_antisymm (le_of_not_gt fun h' => (h.mp h').not_le h'.le)
    (le_of_not_gt fun h' => (h.mpr h').not_le h'.le)

/-- The intermediate value theorem applies to a difference, even when
one or both endpoints have height zero. -/
theorem exists_chord (hc : c ∈ Icc (0 : ℝ) 1) (hf : ContinuousOn f (Icc 0 1))
    (hend : f 0 = f 1) (hu : u ∈ Icc (0 : ℝ) 1) : ∃ x, Chord f c u x := by
  rcases hu.1.eq_or_lt with h | h
  · subst u
    exact ⟨c, ⟨hc.1, le_rfl⟩, by rw [add_zero]; exact ⟨le_rfl, hc.2⟩,
      by rw [add_zero]⟩
  have hmin : ∀ z ∈ Icc (0 : ℝ) 1, f 0 ≤ f z := by
    intro z hz
    rcases le_total z c with hzc | hcz
    · exact L.monotoneOn ⟨le_rfl, hc.1⟩ ⟨hz.1, hzc⟩ hz.1
    · rw [hend]
      exact R.antitoneOn ⟨hcz, hz.2⟩ ⟨hc.2, le_rfl⟩ hz.2
  have hsub : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  have hg : ContinuousOn (fun z => f z - f (z + u)) (Icc 0 (1 - u)) := by
    refine (hf.mono (Icc_subset_Icc_right hsub.2)).sub
      (hf.comp (continuous_id.add continuous_const).continuousOn ?_)
    exact fun z hz => ⟨add_nonneg hz.1 hu.1, le_sub_iff_add_le.mp hz.2⟩
  have hz : (0 : ℝ) ∈ Icc (f 0 - f (0 + u)) (f (1 - u) - f (1 - u + u)) := by
    rw [zero_add, sub_add_cancel, ← hend]
    exact ⟨sub_nonpos.mpr (hmin u hu), sub_nonneg.mpr (hmin _ hsub)⟩
  obtain ⟨z, hz', he⟩ := intermediate_value_Icc hsub.1 hg hz
  exact ⟨z, chord_of_tie L R h hz'.1 (le_sub_iff_add_le.mp hz'.2)
    (sub_eq_zero.mp he).symm⟩

/-- Every choice of such intervals is strictly nested, including at both
boundary widths. -/
theorem chord_mono (h : ∀ u ∈ Icc (0 : ℝ) 1, Chord f c u (b u)) :
    StrictAntiOn b (Icc 0 1) ∧ StrictMonoOn (fun u => b u + u) (Icc 0 1) :=
  ⟨fun _ hu _ hv huv => ((h _ hu).nested L R (h _ hv) huv).1,
   fun _ hu _ hv huv => ((h _ hu).nested L R (h _ hv) huv).2⟩

/-- A change in length bounds the displacement of the left endpoint. -/
theorem chord_lipschitz (h : ∀ u ∈ Icc (0 : ℝ) 1, Chord f c u (b u)) :
    LipschitzOnWith 1 b (Icc 0 1) := by
  obtain ⟨hl, hr⟩ := chord_mono L R h
  refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (hl.antitoneOn hx hy hxy)),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith only [show b x + x ≤ b y + y from hr.monotoneOn hx hy hxy]
  · rw [abs_of_nonpos (sub_nonpos.mpr (hl.antitoneOn hy hx hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith only [show b y + y ≤ b x + x from hr.monotoneOn hy hx hyx]

/-- At any interior width the endpoints are strictly inside their branches. -/
theorem chord_inside (h : ∀ u ∈ Icc (0 : ℝ) 1, Chord f c u (b u))
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < b u ∧ b u < c ∧ c < b u + u ∧ b u + u < 1 := by
  have h₀ := h 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := h 1 (right_mem_Icc.mpr zero_le_one)
  have p := h u (Ioo_subset_Icc_self hu)
  obtain ⟨hl, hr⟩ := h₀.nested L R p hu.1
  obtain ⟨hl', hr'⟩ := p.nested L R h₁ hu.2
  exact ⟨h₁.left.1.trans_lt hl', hl.trans_le h₀.left.2,
    h₀.right.1.trans_lt hr, hr'.trans_le h₁.right.2⟩

end Chords

/-- Secant proof of the implicit derivative. Only local continuity of the
chosen endpoint, equality of heights near `u`, and distinct endpoint
derivatives at `u` are needed. -/
theorem hasDerivAt_of_tie {f b : ℝ → ℝ} {u : ℝ} (hb : ContinuousAt b u)
    (he : ∀ᶠ v in 𝓝 u, f (b v + v) = f (b v))
    (hl : DifferentiableAt ℝ f (b u)) (hr : DifferentiableAt ℝ f (b u + u))
    (hne : deriv f (b u) ≠ deriv f (b u + u)) :
    HasDerivAt b (deriv f (b u + u) / (deriv f (b u) - deriv f (b u + u))) u := by
  -- The diagonal values of these divided differences are the derivatives.
  let P := fun v => dslope f (b u) (b v)
  let Q := fun v => dslope f (b u + u) (b v + v)
  have hP : ContinuousAt P u := (continuousAt_dslope_same.mpr hl).comp hb
  have hQ : ContinuousAt Q u :=
    (continuousAt_dslope_same.mpr hr).comp (f := fun v => b v + v)
      (hb.add (continuousAt_id' u))
  have hn : (P - Q) u ≠ 0 := by
    simpa only [Pi.sub_apply, P, Q, dslope_same] using sub_ne_zero.mpr hne
  have ht := (hQ.div (hP.sub hQ) hn).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] u ≤ 𝓝 u)
  have hlim : (Q / (P - Q)) u =
      deriv f (b u + u) / (deriv f (b u) - deriv f (b u + u)) := by
    simp only [Pi.div_apply, Pi.sub_apply, P, Q, dslope_same]
  rw [hasDerivAt_iff_tendsto_slope, ← hlim]
  refine ht.congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin,
    ((hP.sub hQ).eventually_ne hn).filter_mono nhdsWithin_le_nhds] with v hv hvu hd
  -- Equal increments give (P v - Q v) * Δb = Q v * Δu.
  -- Neither endpoint displacement needs to be cancelled.
  have hs : (b v + v - (b u + u)) * Q v = (b v - b u) * P v := by
    have h := sub_smul_dslope f (b u + u) (b v + v)
    rw [hv, he.self_of_nhds, ← sub_smul_dslope f (b u) (b v)] at h
    exact h
  rw [Pi.div_apply, slope_def_field, div_eq_div_iff hd (sub_ne_zero.mpr hvu)]
  linarith only [hs]

section Binomial

variable {s j : ℕ} {u x : ℝ} {b : ℝ → ℝ}

/-- Factoring out both powers keeps this identity valid even at 0 and 1. -/
theorem hasDerivAt_word (hj : 0 < j) (hjs : j < s) (x : ℝ) :
    HasDerivAt (fun z => word z s j)
      (x ^ (j - 1) * (1 - x) ^ (s - j - 1) * ((j : ℝ) - x * s)) x := by
  have h := (hasDerivAt_pow j x).mul (((hasDerivAt_id' x).const_sub 1).pow (s - j))
  rw [← mul_pow_sub_one hj.ne' x, ← mul_pow_sub_one (Nat.sub_pos_of_lt hjs).ne' (1 - x),
    Nat.cast_sub hjs.le] at h
  convert h using 1
  ring

theorem peak_mem (hj : 0 < j) (hjs : j < s) : (j : ℝ) / s ∈ Ioo (0 : ℝ) 1 := by
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (hj.trans hjs)
  exact ⟨div_pos (Nat.cast_pos.mpr hj) hs, (div_lt_iff hs).mpr
    (by rw [one_mul]; exact Nat.cast_lt.mpr hjs)⟩

theorem deriv_signs (hj : 0 < j) (hjs : j < s) :
    (∀ x ∈ Ioo (0 : ℝ) ((j : ℝ) / s), 0 < deriv (fun z => word z s j) x) ∧
    (∀ x ∈ Ioo ((j : ℝ) / s) 1, deriv (fun z => word z s j) x < 0) := by
  have hc := peak_mem hj hjs
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (hj.trans hjs)
  have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < x ^ (j - 1) * (1 - x) ^ (s - j - 1) :=
    fun x hx => mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _)
  constructor
  · intro x hx
    rw [(hasDerivAt_word hj hjs x).deriv]
    exact mul_pos (hpos x ⟨hx.1, hx.2.trans hc.2⟩) (sub_pos.mpr ((lt_div_iff hs).mp hx.2))
  · intro x hx
    rw [(hasDerivAt_word hj hjs x).deriv]
    exact mul_neg_of_pos_of_neg (hpos x ⟨hc.1.trans hx.1, hx.2⟩)
      (sub_neg.mpr ((div_lt_iff hs).mp hx.1))

theorem word_branches (hj : 0 < j) (hjs : j < s) :
    StrictMonoOn (fun z => word z s j) (Icc 0 ((j : ℝ) / s)) ∧
    StrictAntiOn (fun z => word z s j) (Icc ((j : ℝ) / s) 1) := by
  have hf : Continuous (fun z => word z s j) :=
    continuous_iff_continuousAt.mpr fun z => (hasDerivAt_word hj hjs z).continuousAt
  obtain ⟨hl, hr⟩ := deriv_signs hj hjs
  exact ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuousOn
      (by rw [interior_Icc]; exact hl),
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hf.continuousOn
      (by rw [interior_Icc]; exact hr)⟩

/-- The strict decrease stated in §3.2, with the actual binomial mass.
Both endpoints must be interior for the logarithms. The two positive
ratios decrease separately before taking the powers. -/
theorem log_mass_strictAntiOn (hj : 0 < j) (hjs : j < s) (hu : 0 < u) :
    StrictAntiOn (fun x => Real.log (mass (x + u) s j) - Real.log (mass x s j))
      (Ioo 0 (1 - u)) := by
  have hk : 0 < (s.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjs.le)
  have hw : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < word z s j :=
    fun z hz => mul_pos (pow_pos hz.1 _) (pow_pos (sub_pos.mpr hz.2) _)
  have reduce : ∀ z ∈ Ioo 0 (1 - u),
      Real.log (mass (z + u) s j) - Real.log (mass z s j) =
      Real.log (word (z + u) s j / word z s j) := by
    intro z hz
    have hz₀ := hw z ⟨hz.1, hz.2.trans (sub_lt_self _ hu)⟩
    have hz₁ := hw (z + u) ⟨add_pos hz.1 hu, lt_sub_iff_add_lt.mp hz.2⟩
    rw [mass, mass, ← Real.log_div (mul_pos hk hz₁).ne' (mul_pos hk hz₀).ne',
      mul_div_mul_left _ _ hk.ne']
  intro x hx y hy hxy
  simp only [reduce x hx, reduce y hy]
  have hy' : y < 1 := hy.2.trans (sub_lt_self _ hu)
  have hyu : y + u < 1 := lt_sub_iff_add_lt.mp hy.2
  refine Real.log_lt_log
    (div_pos (hw _ ⟨add_pos hy.1 hu, hyu⟩) (hw _ ⟨hy.1, hy'⟩)) ?_
  have h₁ : (y + u) / y < (x + u) / x := by
    rw [div_lt_div_iff hy.1 hx.1]
    linarith only [mul_lt_mul_of_pos_left hxy hu]
  have h₂ : (1 - (y + u)) / (1 - y) < (1 - (x + u)) / (1 - x) := by
    rw [div_lt_div_iff (sub_pos.mpr hy') (sub_pos.mpr (hxy.trans hy'))]
    linarith only [mul_lt_mul_of_pos_left hxy hu]
  have hp := div_pos (add_pos hy.1 hu) hy.1
  have hq := div_pos (sub_pos.mpr hyu) (sub_pos.mpr hy')
  simp only [word, mul_div_mul_comm, ← div_pow]
  exact mul_lt_mul (pow_lt_pow_left h₁ hp.le hj.ne')
    (pow_lt_pow_left h₂ hq.le (Nat.sub_pos_of_lt hjs).ne').le (pow_pos hq _)
    (pow_pos (hp.trans h₁) _).le

/-- The nonzero difference of endpoint derivatives follows from strict
signs on the two open branches, even for counts 1 and `s - 1`. -/
theorem hasDerivAt_chords (hj : 0 < j) (hjs : j < s)
    (h : ∀ v ∈ Icc (0 : ℝ) 1, Chord (fun z => word z s j) ((j : ℝ) / s) v (b v))
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt b (deriv (fun z => word z s j) (b u + u) /
      (deriv (fun z => word z s j) (b u) - deriv (fun z => word z s j) (b u + u))) u := by
  obtain ⟨L, R⟩ := word_branches hj hjs
  obtain ⟨hl, hr⟩ := deriv_signs hj hjs
  obtain ⟨hx, hxc, hcy, hy⟩ := chord_inside L R h hu
  have hnb := Icc_mem_nhds hu.1 hu.2
  exact hasDerivAt_of_tie ((chord_lipschitz L R h).continuousOn.continuousAt hnb)
    (eventually_of_mem hnb fun v hv => (h v hv).equal)
    (hasDerivAt_word hj hjs _).differentiableAt (hasDerivAt_word hj hjs _).differentiableAt
    ((hr _ ⟨hcy, hy⟩).trans (hl _ ⟨hx, hxc⟩)).ne'

/-- The frozen interface, for every interior count. No endpoint
differentiability of the selected function is required. -/
theorem exists_arc (hj : 0 < j) (hjs : j < s) : ∃ b, Arc s j b := by
  obtain ⟨L, R⟩ := word_branches hj hjs
  have hf : ContinuousOn (fun z => word z s j) (Icc 0 1) :=
    fun z _ => (hasDerivAt_word hj hjs z).continuousAt.continuousWithinAt
  have hend : word 0 s j = word 1 s j := by
    simp only [word, zero_pow hj.ne', zero_mul, sub_self,
      zero_pow (Nat.sub_pos_of_lt hjs).ne', mul_zero]
  have hex := fun v hv => exists_chord L R (Ioo_subset_Icc_self (peak_mem hj hjs)) hf hend
    (u := v) hv
  -- Choice extends the function to ℝ. Only widths in [0,1] are constrained.
  choose! b hb using hex
  refine ⟨b, hj, hjs, (chord_lipschitz L R hb).continuousOn, ?_, ?_, ?_,
    fun _ hu => chord_inside L R hb hu, fun v hv => (hb v hv).equal⟩
  · intro v hv
    exact (hasDerivAt_chords hj hjs hb hv).differentiableAt.differentiableWithinAt
  · have p := hb 0 (left_mem_Icc.mpr zero_le_one)
    exact le_antisymm p.left.2 (by simpa only [add_zero] using p.right.1)
  · have p := hb 1 (right_mem_Icc.mpr zero_le_one)
    exact le_antisymm (by linarith only [p.right.2]) p.left.1

/-- Recover the closed branches from any implementation of `Arc`. -/
theorem arc_chords (h : Arc s j b) :
    ∀ u ∈ Icc (0 : ℝ) 1, Chord (fun z => word z s j) ((j : ℝ) / s) u (b u) := by
  intro u hu
  have hc := peak_mem h.hj h.hjs
  have he := h.tie u hu
  rcases hu.1.eq_or_lt with h₀ | h₀
  · subst u
    refine ⟨?_, ?_, he⟩ <;> rw [h.start]
    · exact ⟨hc.1.le, le_rfl⟩
    · rw [add_zero]
      exact ⟨le_rfl, hc.2.le⟩
  rcases hu.2.eq_or_lt with h₁ | h₁
  · subst u
    refine ⟨?_, ?_, he⟩ <;> rw [h.finish]
    · exact ⟨le_rfl, hc.1.le⟩
    · rw [zero_add]
      exact ⟨hc.2.le, le_rfl⟩
  obtain ⟨hp, hq, hr, ht⟩ := h.inside u ⟨h₀, h₁⟩
  exact ⟨⟨hp.le, hq.le⟩, ⟨hr.le, ht.le⟩, he⟩

/-- Endpoint monotonicity is strict on the *closed* interval of widths. -/
theorem arc_mono (h : Arc s j b) :
    StrictAntiOn b (Icc 0 1) ∧ StrictMonoOn (fun u => b u + u) (Icc 0 1) :=
  (word_branches h.hj h.hjs).elim fun L R => chord_mono L R (arc_chords h)

theorem arc_lipschitz (h : Arc s j b) : LipschitzOnWith 1 b (Icc 0 1) :=
  (word_branches h.hj h.hjs).elim fun L R => chord_lipschitz L R (arc_chords h)

/-- Identify a prescribed tie without assuming its position relative to
the peak. No restriction is imposed on the extension outside [0,1]. -/
theorem eq_of_tie (h : Arc s j b) (hu : 0 < u) (hx : 0 ≤ x) (ha : x + u ≤ 1)
    (he : word (x + u) s j = word x s j) : x = b u := by
  obtain ⟨L, R⟩ := word_branches h.hj h.hjs
  have hu' : u ≤ 1 := (le_add_of_nonneg_left hx).trans ha
  exact (chord_of_tie L R hu hx ha he).unique L R (arc_chords h u ⟨hu.le, hu'⟩)

/-- The same characterization with the full binomial mass of §3.2. -/
theorem mass_tie_iff (h : Arc s j b) (hu : 0 < u) (hx : 0 ≤ x) (ha : x + u ≤ 1) :
    mass (x + u) s j = mass x s j ↔ x = b u := by
  have hk : (s.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos h.hjs.le).ne'
  constructor
  · exact fun hm => eq_of_tie h hu hx ha (mul_left_cancel₀ hk hm)
  · rintro rfl
    exact congrArg (fun z => (s.choose j : ℝ) * z)
      (h.tie u ⟨hu.le, (le_add_of_nonneg_left hx).trans ha⟩)

/-- The unique pair of §3.2, parametrized by the lower endpoint. -/
theorem existsUnique_mass_tie (hj : 0 < j) (hjs : j < s) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃! x, 0 ≤ x ∧ x + u ≤ 1 ∧ mass (x + u) s j = mass x s j := by
  obtain ⟨b, h⟩ := exists_arc hj hjs
  obtain ⟨hl, -, -, hr⟩ := h.inside u hu
  refine ⟨b u, ⟨hl.le, hr.le, (mass_tie_iff h hu.1 hl.le hr.le).mpr rfl⟩, ?_⟩
  exact fun _ hx => (mass_tie_iff h hu.1 hx.1 hx.2.1).mp hx.2.2

/-- The positive-width hypothesis cannot be dropped, even if endpoints
are required to lie strictly inside the probability interval. -/
theorem zero_width_counterexample (h : Arc s j b) :
    ∃ x ∈ Ioo (0 : ℝ) 1, mass (x + 0) s j = mass x s j ∧ x ≠ b 0 := by
  have hc : b 0 ∈ Ioo (0 : ℝ) 1 := h.start.symm ▸ peak_mem h.hj h.hjs
  have hlt := half_lt_self hc.1
  exact ⟨b 0 / 2, ⟨half_pos hc.1, hlt.trans hc.2⟩, by rw [add_zero], hlt.ne⟩

/-- `Arc` determines the function exactly on the interval of widths. -/
theorem arc_eqOn {b' : ℝ → ℝ} (h : Arc s j b) (h' : Arc s j b') :
    EqOn b b' (Icc 0 1) := by
  obtain ⟨L, R⟩ := word_branches h.hj h.hjs
  exact fun v hv => (arc_chords h v hv).unique L R (arc_chords h' v hv)

/-- Preserve a given count and recover both endpoints in the original
coordinates used by the threshold lemmas. -/
theorem endpoints_of_tie {a : ℝ} (h : Arc s j b) (hx : 0 ≤ x) (hxa : x < a)
    (ha : a ≤ 1) (he : word a s j = word x s j) :
    x = b (a - x) ∧ a = b (a - x) + (a - x) := by
  have hl : x = b (a - x) := eq_of_tie h (sub_pos.mpr hxa) hx
    (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel])
  exact ⟨hl, by rw [← hl, add_sub_cancel]⟩

/-- Eliminate the existential count of `Tie` into the common interface.
The width may equal one, in which case the count need not be unique. -/
theorem exists_arc_of_tie {a : ℝ} (hx : 0 ≤ x) (hxa : x < a) (ha : a ≤ 1)
    (ht : Tie s a x) :
    ∃ j b, Arc s j b ∧ x = b (a - x) ∧ a = b (a - x) + (a - x) := by
  obtain ⟨j, hj, hjs, he⟩ := ht
  obtain ⟨b, h⟩ := exists_arc hj hjs
  exact ⟨j, b, h, endpoints_of_tie h hx hxa ha he⟩

end Binomial

#print axioms hasDerivAt_of_tie
#print axioms word_branches
#print axioms log_mass_strictAntiOn
#print axioms hasDerivAt_chords
#print axioms exists_arc
#print axioms arc_mono
#print axioms arc_lipschitz
#print axioms eq_of_tie
#print axioms mass_tie_iff
#print axioms existsUnique_mass_tie
#print axioms zero_width_counterexample
#print axioms arc_eqOn
#print axioms endpoints_of_tie
#print axioms exists_arc_of_tie

end Switch.Repeat.Binomial.TiedArc
