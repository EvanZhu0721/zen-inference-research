import Tied
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Heights of tied binomial chords

The gap is the independent variable. The chord estimate is a real inequality
about two log increments. Only its specialization to a binomial word needs
natural exponents. Differentiation uses the two moving endpoints of an `Arc`.
-/

open Set Real
noncomputable section

namespace Switch.Repeat.Binomial.ChordHeight

/-! ## Two log increments -/

/-- Translating both arguments by the same positive amount strictly increases
`x * log (y / x)` away from the diagonal. Apply the tangent bound for log
twice, with the translated ratio as the common reference. -/
private lemma shift_log_lt {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (ht : 0 < t) :
    x * (log y - log x) < (x + t) * (log (y + t) - log (x + t)) := by
  have hX := add_pos hx ht
  have hY := add_pos hy ht
  have h₁ := log_le_sub_one_of_pos (div_pos (div_pos hy hx) (div_pos hY hX))
  have h₂ := log_lt_sub_one_of_pos (div_pos hX hY) (by
    rw [Ne, div_eq_one_iff_eq hY.ne']
    exact fun h => hne (add_right_cancel h))
  rw [log_div (div_pos hy hx).ne' (div_pos hY hX).ne',
    log_div hy.ne' hx.ne', log_div hY.ne' hX.ne'] at h₁
  rw [log_div hX.ne' hY.ne'] at h₂
  have cancel : x * (y / x / ((y + t) / (x + t)) - 1) +
      t * ((x + t) / (y + t) - 1) = 0 := by
    field_simp
    ring
  linarith only [mul_le_mul_of_nonneg_left h₁ hx.le, mul_lt_mul_of_pos_left h₂ ht, cancel]

variable {s j : ℕ}

section Endpoints

variable {a b c : ℝ}

private lemma left_chord_lt (hb : 0 < b) (hba : b < a) (hsum : a + b < 1)
    (htie : c * (log a - log b) = (1 - c) * (log (1 - b) - log (1 - a))) :
    c * (1 - c) * (a - b)^2 < (a - c) * (c - b) := by
  have ha := hb.trans hba
  have ht : 0 < 1 - a - b := by linarith
  have h₁ := shift_log_lt hb ha hba.ne ht
  have h₂ := shift_log_lt ha hb hba.ne' ht
  have hb' : b + (1 - a - b) = 1 - a := by ring
  have ha' : a + (1 - a - b) = 1 - b := by ring
  rw [ha', hb'] at h₁ h₂
  let L := log a - log b
  let R := log (1 - b) - log (1 - a)
  have hZ : 0 < L + R := add_pos (sub_pos.mpr (log_lt_log hb hba))
    (sub_pos.mpr (log_lt_log (by linarith) (by linarith)))
  have hR : c * (L + R) = R := by dsimp only [L, R]; linarith only [htie]
  have hL : (1 - c) * (L + R) = L := by linarith only [hR]
  have hP : 0 < c * (1 - a) - b * (1 - c) := by
    apply pos_of_mul_pos_left _ hZ.le
    rw [sub_mul, mul_right_comm c, hR, mul_assoc, hL]
    dsimp only [L, R]
    linarith only [h₁]
  have hQ : 0 < a * (1 - c) - c * (1 - b) := by
    apply pos_of_mul_pos_left _ hZ.le
    rw [sub_mul, mul_assoc, hL, mul_right_comm c, hR]
    dsimp only [L, R]
    linarith only [h₂]
  -- The excess is the product of the two signed differences.
  linarith only [mul_pos hP hQ]

/-- Strict chord bound for asymmetric endpoints, with no restriction on the
real parameter `c` other than the log balance. -/
theorem log_chord_lt (hb : 0 < b) (hba : b < a) (ha : a < 1) (hne : a + b ≠ 1)
    (htie : c * (log a - log b) = (1 - c) * (log (1 - b) - log (1 - a))) :
    c * (1 - c) * (a - b)^2 < (a - c) * (c - b) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact left_chord_lt hb hba h htie
  · have href := left_chord_lt (c := 1 - c) (a := 1 - b) (sub_pos.mpr ha)
      (by linarith) (by linarith) (by simpa only [sub_sub_cancel] using htie.symm)
    linarith only [href]

/-- The pointwise estimate `D ≥ (a - b)^2`, with the denominator cleared. -/
theorem log_chord (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (htie : c * (log a - log b) = (1 - c) * (log (1 - b) - log (1 - a))) :
    c * (1 - c) * (a - b)^2 ≤ (a - c) * (c - b) := by
  by_cases h : a + b = 1
  · rw [show 1 - b = a by linarith, show 1 - a = b by linarith] at htie
    have hc : c = 1 - c := mul_right_cancel₀ (sub_pos.mpr (log_lt_log hb hba)).ne' htie
    rw [show c = 1 / 2 by linarith, show a = 1 - b by linarith]
    exact le_of_eq (by ring)
  · exact (log_chord_lt hb hba ha h htie).le

/-! ## From tied words to the real inequality -/

theorem log_balance_of_word (hjs : j < s) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (htie : word a s j = word b s j) :
    (j : ℝ) / s * (log a - log b) =
      (1 - (j : ℝ) / s) * (log (1 - b) - log (1 - a)) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast (Nat.zero_le j).trans_lt hjs
  have hw := congrArg log htie
  unfold word at hw
  rw [log_mul (pow_pos (hb.trans hba) _).ne' (pow_pos (sub_pos.mpr ha) _).ne',
    log_mul (pow_pos hb _).ne' (pow_pos (sub_pos.mpr (hba.trans ha)) _).ne',
    log_pow, log_pow, log_pow, log_pow, Nat.cast_sub hjs.le] at hw
  field_simp
  linarith only [hw]

private lemma word_pos_inside (s j : ℕ) (hb : 0 < b) (hb' : b < 1) :
    0 < word b s j :=
  mul_pos (pow_pos hb j) (pow_pos (sub_pos.mpr hb') (s - j))

/-- A tied word at an interior count controls the product of the two distances
to its mode. This also covers the full chord from zero to one. -/
theorem word_chord (hj : 0 < j) (hjs : j < s) (hb : 0 ≤ b) (hba : b < a) (ha : a ≤ 1)
    (htie : word a s j = word b s j) :
    (j : ℝ) / s * (1 - (j : ℝ) / s) * (a - b)^2 ≤
      (a - (j : ℝ) / s) * ((j : ℝ) / s - b) := by
  rcases hb.eq_or_lt with h | h
  · subst b
    rcases ha.eq_or_lt with h | h
    · subst a
      exact le_of_eq (by ring)
    · have hpos := word_pos_inside s j hba h
      rw [htie] at hpos
      simp [word, hj.ne'] at hpos
  · rcases ha.eq_or_lt with h' | h'
    · subst a
      have hpos := word_pos_inside s j h hba
      rw [← htie] at hpos
      simp [word, (Nat.sub_pos_of_lt hjs).ne'] at hpos
    · exact log_chord h hba h' (log_balance_of_word hjs h hba h' htie)

end Endpoints


/-! ## Differential identities -/

/-- Write the power rule as the value times its logarithmic derivative. -/
private lemma power_along {g : ℝ → ℝ} {u t : ℝ} (hg : HasDerivAt g t u)
    (hx : g u ≠ 0) (n : ℕ) :
    HasDerivAt (fun v => g v ^ n) (g u ^ n * ((n : ℝ) * t / g u)) u := by
  convert hg.pow n using 1
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ]
    field_simp
    ring

private lemma mass_along {g : ℝ → ℝ} {u t : ℝ} (hjs : j < s)
    (hg : HasDerivAt g t u) (hx : 0 < g u) (hx' : g u < 1) :
    HasDerivAt (fun v => mass (g v) s j)
      (mass (g u) s j * s * ((j : ℝ) / s - g u) * t / (g u * (1 - g u))) u := by
  have hs : (0 : ℝ) < s := by exact_mod_cast (Nat.zero_le j).trans_lt hjs
  have hy := sub_pos.mpr hx'
  have hp := (power_along hg hx.ne' j).mul
    (power_along (hg.const_sub 1) hy.ne' (s - j))
  convert hp.const_mul (s.choose j : ℝ) using 1
  simp only [mass, word, Nat.cast_sub hjs.le]
  field_simp
  ring

private lemma gap_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < 1 - u^2 := by
  nlinarith [hu.1, hu.2]

theorem hasDerivAt_radial (s : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (radial (s + 2))
      (radial (s + 2) u * (-(s : ℝ) * u / (1 - u^2))) u := by
  have hq := gap_pos hu
  have hr := sqrt_pos_of_pos hq
  have hd := ((hasDerivAt_pow 2 u).const_sub 1).sqrt hq.ne'
  convert power_along hd hr.ne' s using 1
  simp only [radial, Nat.add_sub_cancel, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  congr 1
  field_simp
  ring_nf
  rw [sq_sqrt hq.le]
  ring

/-- Eliminate the unknown velocity `t` of the lower endpoint.
Here `m` is the height derivative and `M` is the height times the trial count. -/
private lemma eliminate_velocity {a b c m M t : ℝ}
    (hhi : m * (a * (1 - a)) = M * (c - a) * (t + 1))
    (hlo : m * (b * (1 - b)) = M * (c - b) * t) :
    m * ((a - b) * (c * (1 - c) - (a - c) * (c - b))) =
      -M * ((a - c) * (c - b)) := by
  linear_combination (c - b) * hhi + (a - c) * hlo

private lemma residual_pos {a b c : ℝ} (hb : 0 < b) (hbc : b < c) (hca : c < a) (ha : a < 1) :
    0 < c * (1 - c) - (a - c) * (c - b) := by
  rw [mul_comm c]
  exact sub_pos.mpr (mul_lt_mul (sub_lt_sub_right ha c)
    (sub_le_self c hb.le) (sub_pos.mpr hbc) (sub_pos.mpr (hca.trans ha)).le)


variable {b : ℝ → ℝ} {u : ℝ}

/-- The exact height derivative on the open arc. With `D = p / (c * (1-c))`,
its logarithmic derivative is `-s * D / (u * (1-D))`. -/
theorem hasDerivAt_height (h : Arc s j b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    let c := (j : ℝ) / s
    let p := (b u + u - c) * (c - b u)
    HasDerivAt (height s j b) (-(height s j b u * s) * p /
      (u * (c * (1 - c) - p))) u := by
  intro c p
  obtain ⟨hb, hbc, hca, ha⟩ := h.inside u hu
  have hb' := hbc.trans (hca.trans ha)
  have ha' := hb.trans (hbc.trans hca)
  have hq : 0 < c * (1 - c) - p := residual_pos hb hbc hca ha
  have hpath := (h.diff.differentiableAt (isOpen_Ioo.mem_nhds hu)).hasDerivAt
  have hlo := mass_along h.hjs hpath hb hb'
  have hhi := mass_along h.hjs (hpath.add (hasDerivAt_id' u)) ha' ha
  have heq : (fun v => mass (b v + v) s j) =ᶠ[nhds u] height s j b := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact congrArg (fun w => (s.choose j : ℝ) * w) (h.tie v (Ioo_subset_Icc_self hv))
  have hh := hhi.congr_of_eventuallyEq heq.symm
  have hw : mass (b u + u) s j = height s j b u := heq.eq_of_nhds
  rw [hw] at hh
  have dh := (eq_div_iff (mul_pos ha' (sub_pos.mpr ha)).ne').mp hh.deriv
  have dl := (eq_div_iff (mul_pos hb (sub_pos.mpr hb')).ne').mp hlo.deriv
  have helim := eliminate_velocity dh dl
  rw [add_sub_cancel_left] at helim
  exact ((eq_div_iff (mul_pos hu.1 hq).ne').mpr helim) ▸ hh.differentiableAt.hasDerivAt


/-! ## Normalization by the central profile -/

private lemma radial_pos (s : ℕ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < radial (s + 2) u :=
  pow_pos (sqrt_pos_of_pos (gap_pos hu)) _

private lemma quotient_slope {f r n p q : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hd : 0 < 1 - u^2) (hq : 0 < q - p) :
    ((-(f * n) * p / (u * (q - p))) * r - f * (r * (-n * u / (1 - u^2)))) / r^2 =
      -(f / r * n) * (p - q * u^2) / (u * (q - p) * (1 - u^2)) := by
  field_simp
  ring

/-- The sign of the normalized derivative is opposite to that of the
excess in `word_chord`. No normalizing integral enters this identity. -/
theorem hasDerivAt_height_ratio (h : Arc s j b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    let c := (j : ℝ) / s
    let p := (b u + u - c) * (c - b u)
    let q := c * (1 - c)
    HasDerivAt (fun v => height s j b v / radial (s + 2) v)
      (-(height s j b u / radial (s + 2) u * s) * (p - q * u^2) /
        (u * (q - p) * (1 - u^2))) u := by
  intro c p q
  obtain ⟨hb, hbc, hca, ha⟩ := h.inside u hu
  have hq : 0 < q - p := residual_pos hb hbc hca ha
  have hr := radial_pos s hu
  have hd := (hasDerivAt_height h hu).div (hasDerivAt_radial s hu) hr.ne'
  rw [quotient_slope hr hu.1 (gap_pos hu) hq] at hd
  exact hd

/-- Along any tied arc the ratio of its height to the central profile is
nonincreasing. Only interior values of the path and its derivative are used. -/
theorem height_ratio_antitone (h : Arc s j b) :
    AntitoneOn (fun u => height s j b u / radial (s + 2) u) (Ioo (0 : ℝ) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
  · exact fun u hu => (hasDerivAt_height_ratio h hu).continuousAt.continuousWithinAt
  · exact fun u hu =>
      (hasDerivAt_height_ratio h (interior_subset hu)).differentiableAt.differentiableWithinAt
  intro u hu'
  have hu := interior_subset hu'
  obtain ⟨hb, hbc, hca, ha⟩ := h.inside u hu
  have hq := residual_pos hb hbc hca ha
  have hp := word_chord h.hj h.hjs hb.le (hbc.trans hca) ha.le
    (h.tie u (Ioo_subset_Icc_self hu))
  rw [add_sub_cancel_left] at hp
  have hf : 0 ≤ height s j b u := mul_nonneg (Nat.cast_nonneg _)
    (word_nonneg hb.le (hbc.trans (hca.trans ha)).le s j)
  rw [(hasDerivAt_height_ratio h hu).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (div_nonneg hf (radial_pos s hu).le) (Nat.cast_nonneg _)))
      (sub_nonneg.mpr hp))
    (mul_pos (mul_pos hu.1 hq) (gap_pos hu)).le


/-- Sharpness check. At a central count the ratio is constant on the open
interval. The proof uses the tie directly and does not differentiate. -/
theorem central_height_ratio (h : Arc (2 * j) j b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    height (2 * j) j b u / radial (2 * j + 2) u =
      ((2 * j).choose j : ℝ) * (1 / 4)^j := by
  obtain ⟨hb, hbc, hca, ha⟩ := h.inside u hu
  have hj : 2 * j - j = j := by rw [two_mul, Nat.add_sub_cancel]
  have ht := h.tie u (Ioo_subset_Icc_self hu)
  simp only [word, hj, ← mul_pow] at ht
  have he := (pow_left_strictMonoOn h.hj.ne').injOn
    (mul_pos (add_pos hb hu.1) (sub_pos.mpr ha)).le
    (mul_pos hb (sub_pos.mpr (hbc.trans (hca.trans ha)))).le ht
  have hx : b u = (1 - u) / 2 := by
    apply mul_left_cancel₀ hu.1.ne'
    linarith only [he]
  have hw : b u * (1 - b u) = 1 / 4 * (1 - u^2) := by rw [hx]; ring
  rw [height, mass, word, hj, ← mul_pow, hw, mul_pow, radial, Nat.add_sub_cancel,
    pow_mul, sq_sqrt (gap_pos hu).le, ← mul_assoc,
    mul_div_cancel_right₀ _ (pow_pos (gap_pos hu) j).ne']

#print axioms log_chord_lt
#print axioms log_chord
#print axioms log_balance_of_word
#print axioms word_chord
#print axioms hasDerivAt_radial
#print axioms hasDerivAt_height
#print axioms hasDerivAt_height_ratio
#print axioms height_ratio_antitone
#print axioms central_height_ratio

end Switch.Repeat.Binomial.ChordHeight
