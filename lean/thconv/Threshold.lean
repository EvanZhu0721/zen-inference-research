import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Threshold chords for the two-label lower bound

The convexity calculation needs only a strictly concave increasing response
through the origin. We prove it on the full nonnegative real axis, and use
the integer lattice only when turning an exterior chord into a support.
-/

noncomputable section
open Set

namespace Zen.ThresholdConvexity

/-- The response at a real threshold. In the noisy model, δ is the positive
log-likelihood increment divided by two. -/
def m (δ t : ℝ) : ℝ := Real.tanh (t * δ)

structure Response (f : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  mono : StrictMonoOn f (Ici 0)
  concave : StrictConcaveOn ℝ (Ici 0) f

theorem hasDerivAt_m (δ t : ℝ) :
    HasDerivAt (m δ) (δ / Real.cosh (t * δ) ^ 2) t := by
  have h := (Real.hasDerivAt_sinh (t * δ)).div (Real.hasDerivAt_cosh (t * δ))
    (Real.cosh_pos (t * δ)).ne'
  have h' : HasDerivAt Real.tanh (1 / Real.cosh (t * δ) ^ 2) (t * δ) := by
    simp only [← sq, Real.cosh_sq_sub_sinh_sq] at h
    simpa only [Pi.div_def, ← Real.tanh_eq_sinh_div_cosh] using h
  simpa only [m, Function.comp_def, one_mul, div_mul_eq_mul_div] using
    h'.comp t ((hasDerivAt_id' t).mul_const δ)

theorem response_m {δ : ℝ} (hδ : 0 < δ) : Response (m δ) := by
  have mono : StrictMono (m δ) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(hasDerivAt_m δ t).deriv]
    exact div_pos hδ (pow_pos (Real.cosh_pos _) _)
  refine ⟨by simp [m], mono.strictMonoOn _, ?_⟩
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (fun t _ => (hasDerivAt_m δ t).continuousAt.continuousWithinAt)
  intro a ha b hb hab
  rw [(hasDerivAt_m δ a).deriv, (hasDerivAt_m δ b).deriv]
  have h := Real.cosh_strictMonoOn
    (show a * δ ∈ Ici 0 from mul_nonneg (interior_subset ha) hδ.le)
    (show b * δ ∈ Ici 0 from mul_nonneg (interior_subset hb) hδ.le)
    (mul_lt_mul_of_pos_right hab hδ)
  exact div_lt_div_of_pos_left hδ (pow_pos (Real.cosh_pos _) _)
    (pow_lt_pow_left h (Real.cosh_pos _).le (by decide))

/-- Slope and intercept of the chord in the (squared response, cost) plane.
The theorems below always use distinct knots in increasing order. -/
def slope (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b * f b - a * f a) / (f b ^ 2 - f a ^ 2)

def intercept (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  a * f a - slope f a b * f a ^ 2

def line (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  slope f a b * x + intercept f a b

namespace Response

variable {f : ℝ → ℝ} (h : Response f) {a b c : ℝ}

theorem nonneg (ha : 0 ≤ a) : 0 ≤ f a :=
  h.zero ▸ h.mono.monotoneOn (left_mem_Ici : (0 : ℝ) ∈ Ici 0) ha ha

theorem lt (ha : 0 ≤ a) (hab : a < b) : f a < f b :=
  h.mono ha (ha.trans hab.le) hab

theorem sq_lt (ha : 0 ≤ a) (hab : a < b) : f a ^ 2 < f b ^ 2 :=
  pow_lt_pow_left (h.lt ha hab) (h.nonneg ha) (by decide)

/-- Concavity at the origin bounds the cost per unit response. -/
theorem cross (ha : 0 ≤ a) (hab : a < b) : a * f b ≤ b * f a := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [h.zero]
  have hb := ha'.trans hab
  have H := h.concave.secant_strict_mono (left_mem_Ici : (0 : ℝ) ∈ Ici 0)
    (show a ∈ Ici 0 from ha) (show b ∈ Ici 0 from hb.le) ha'.ne' hb.ne' hab
  rw [h.zero, sub_zero, sub_zero, sub_zero, sub_zero] at H
  simpa only [mul_comm] using ((div_lt_div_iff hb ha').mp H).le

theorem slope_pos (ha : 0 ≤ a) (hab : a < b) : 0 < slope f a b := by
  have hfb := (h.nonneg ha).trans_lt (h.lt ha hab)
  apply div_pos _ (sub_pos.mpr (h.sq_lt ha hab))
  apply sub_pos.mpr
  exact (mul_le_mul_of_nonneg_left (h.lt ha hab).le ha).trans_lt
    (mul_lt_mul_of_pos_right hab hfb)

/-- Twice the transformed slope is a ratio of sums plus the inverse secant
slope of the original response. Neither term divides by the left response. -/
theorem slope_split (ha : 0 ≤ a) (hab : a < b) :
    2 * slope f a b = (b + a) / (f b + f a) + (b - a) / (f b - f a) := by
  have hd := sub_pos.mpr (h.lt ha hab)
  have hs := add_pos_of_pos_of_nonneg ((h.nonneg ha).trans_lt (h.lt ha hab)) (h.nonneg ha)
  rw [slope, sq_sub_sq]
  field_simp [hs.ne', hd.ne']
  ring

/-- Every pair of consecutive real intervals has strictly ordered transformed
slopes. The first summand in the split is bounded on each side by b / f b. -/
theorem slope_lt (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) :
    slope f a b < slope f b c := by
  have hb := ha.trans hab.le
  have hfb := (h.nonneg ha).trans_lt (h.lt ha hab)
  have hfc := hfb.trans (h.lt hb hbc)
  have left : (b + a) / (f b + f a) ≤ b / f b := by
    rw [div_le_div_iff (add_pos_of_pos_of_nonneg hfb (h.nonneg ha)) hfb]
    linarith only [h.cross ha hab]
  have right : b / f b ≤ (c + b) / (f c + f b) := by
    rw [div_le_div_iff hfb (add_pos hfc hfb)]
    linarith only [h.cross hb hbc]
  have inv : (b - a) / (f b - f a) < (c - b) / (f c - f b) := by
    have H := h.concave.slope_anti_adjacent ha (hb.trans hbc.le) hab hbc
    rw [div_lt_div_iff (sub_pos.mpr hbc) (sub_pos.mpr hab)] at H
    rw [div_lt_div_iff (sub_pos.mpr (h.lt ha hab)) (sub_pos.mpr (h.lt hb hbc))]
    simpa only [mul_comm] using H
  apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ 2 by norm_num)
  rw [h.slope_split ha hab, h.slope_split hb hbc]
  exact add_lt_add_of_le_of_lt (left.trans right) inv

theorem line_left (f : ℝ → ℝ) (a b : ℝ) : line f a b (f a ^ 2) = a * f a := by
  unfold line intercept
  ring

theorem line_right (ha : 0 ≤ a) (hab : a < b) : line f a b (f b ^ 2) = b * f b := by
  have he : slope f a b * (f b ^ 2 - f a ^ 2) = b * f b - a * f a :=
    div_mul_cancel₀ _ (sub_pos.mpr (h.sq_lt ha hab)).ne'
  unfold line intercept
  linarith only [he]

/-- To the left of both endpoints, the extended chord lies strictly below. -/
theorem line_lt_before (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) :
    line f b c (f a ^ 2) < a * f a := by
  have H := (div_lt_iff (sub_pos.mpr (h.sq_lt ha hab))).mp (h.slope_lt ha hab hbc)
  unfold line intercept
  linarith only [H]

/-- To the right of both endpoints, the extended chord lies strictly below. -/
theorem line_lt_after (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) :
    line f a b (f c ^ 2) < c * f c := by
  have H := (lt_div_iff (sub_pos.mpr (h.sq_lt (ha.trans hab.le) hbc))).mp
    (h.slope_lt ha hab hbc)
  have E := h.line_right ha hab
  unfold line at E ⊢
  linarith only [H, E]

/-- The opposite strict inequality holds inside. A skipped knot invalidates
a proposed supporting chord. -/
theorem lt_line_inside (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) :
    b * f b < line f a c (f b ^ 2) := by
  by_contra! H
  have E := h.line_right ha (hab.trans hbc)
  have D := line_left f a c
  unfold line at H E D
  have left : slope f a c ≤ slope f a b := by
    apply (le_div_iff (sub_pos.mpr (h.sq_lt ha hab))).mpr
    linarith only [H, D]
  have right : slope f b c ≤ slope f a c := by
    apply (div_le_iff (sub_pos.mpr (h.sq_lt (ha.trans hab.le) hbc))).mpr
    linarith only [H, E]
  exact (h.slope_lt ha hab hbc).not_le (right.trans left)

/-- Strict monotonicity in each endpoint, including overlapping intervals. -/
theorem slope_between (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) :
    slope f a b < slope f a c ∧ slope f a c < slope f b c := by
  have H := h.lt_line_inside ha hab hbc
  have E := h.line_right ha (hab.trans hbc)
  have D := line_left f a c
  unfold line at H E D
  constructor
  · apply (div_lt_iff (sub_pos.mpr (h.sq_lt ha hab))).mpr
    linarith only [H, D]
  · apply (lt_div_iff (sub_pos.mpr (h.sq_lt (ha.trans hab.le) hbc))).mpr
    linarith only [H, E]

theorem slopes_strictMono : StrictMono (fun n : ℕ => slope f n (n + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [Nat.cast_succ]
  exact h.slope_lt (Nat.cast_nonneg _) (lt_add_one _) (lt_add_one _)

theorem knot_lt (n k : ℕ) (hne : k ≠ n) (hne' : k ≠ n + 1) :
    line f n (n + 1) (f k ^ 2) < k * f k := by
  rcases lt_or_gt_of_ne hne with hkn | hnk
  · exact h.line_lt_before (Nat.cast_nonneg _) (Nat.cast_lt.mpr hkn) (lt_add_one _)
  · have hk : (n : ℝ) + 1 < k := by exact_mod_cast (show n + 1 < k by omega)
    exact h.line_lt_after (Nat.cast_nonneg _) (lt_add_one _) hk

theorem knot_le (n k : ℕ) : line f n (n + 1) (f k ^ 2) ≤ k * f k := by
  by_cases hl : k = n
  · subst k
    exact (line_left f _ _).le
  by_cases hr : k = n + 1
  · subst k
    rw [Nat.cast_add, Nat.cast_one]
    exact (h.line_right (Nat.cast_nonneg _) (lt_add_one _)).le
  exact (h.knot_lt n k hl hr).le

/-- Exact gap decomposition. The first two terms are single-knot gaps.
The last term measures the additional cost of unequal responses. -/
theorem gap_identity (f : ℝ → ℝ) (a b i j : ℝ) :
    (i * f i + j * f j) / 2 - line f a b (f i * f j) =
      ((i * f i - line f a b (f i ^ 2)) + (j * f j - line f a b (f j ^ 2)) +
        slope f a b * (f i - f j) ^ 2) / 2 := by
  unfold line
  ring

theorem gap_lower (n i j : ℕ) :
    slope f n (n + 1) * (f i - f j) ^ 2 / 2 ≤
      (i * f i + j * f j) / 2 - line f n (n + 1) (f i * f j) := by
  rw [gap_identity]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_left (add_nonneg (sub_nonneg.mpr (h.knot_le n i))
      (sub_nonneg.mpr (h.knot_le n j)))) (by norm_num : (0 : ℝ) ≤ 2)

theorem pair_le (n i j : ℕ) :
    line f n (n + 1) (f i * f j) ≤ (i * f i + j * f j) / 2 := by
  have hs := h.slope_pos (Nat.cast_nonneg n) (lt_add_one _)
  exact sub_nonneg.mp ((div_nonneg (mul_nonneg hs.le (sq_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 2)).trans (h.gap_lower n i j))

/-- Only the two diagonal endpoint choices make the pair bound tight. -/
theorem pair_eq_iff (n i j : ℕ) :
    line f n (n + 1) (f i * f j) = (i * f i + j * f j) / 2 ↔
      i = j ∧ (i = n ∨ i = n + 1) := by
  constructor
  · intro he
    have hij : i = j := by
      by_contra hne
      have hdiff : f i ≠ f j := fun heq =>
        hne (Nat.cast_injective (h.mono.injOn (mem_Ici.mpr (Nat.cast_nonneg i))
          (mem_Ici.mpr (Nat.cast_nonneg j)) heq))
      have hs := h.slope_pos (Nat.cast_nonneg n) (lt_add_one _)
      have hp := div_pos (mul_pos hs (sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff)))
        (by norm_num : (0 : ℝ) < 2)
      exact (sub_pos.mp (hp.trans_le (h.gap_lower n i j))).ne he
    subst j
    refine ⟨rfl, ?_⟩
    rw [← sq, add_self_div_two] at he
    by_contra! hne
    exact (h.knot_lt n i hne.1 hne.2).ne he
  · rintro ⟨rfl, hj⟩
    rw [← sq, add_self_div_two]
    rcases hj with rfl | rfl
    · exact line_left _ _ _
    · rw [Nat.cast_add, Nat.cast_one]
      exact h.line_right (Nat.cast_nonneg _) (lt_add_one _)

end Response

variable {δ : ℝ}

/-- The adjacent slopes of the noisy-threshold interpolation strictly increase. -/
theorem slope_strictMono (hδ : 0 < δ) :
    StrictMono (fun n : ℕ => slope (m δ) n (n + 1)) :=
  (response_m hδ).slopes_strictMono

theorem knot_strict (hδ : 0 < δ) (n k : ℕ) (h₁ : k ≠ n) (h₂ : k ≠ n + 1) :
    line (m δ) n (n + 1) (m δ k ^ 2) < k * m δ k :=
  (response_m hδ).knot_lt n k h₁ h₂

/-- Pointwise supporting line for the absolute thresholds of §3. -/
theorem support_nat (hδ : 0 < δ) (n i j : ℕ) :
    slope (m δ) n (n + 1) * (m δ i * m δ j) + intercept (m δ) n (n + 1) ≤
      (i * m δ i + j * m δ j) / 2 :=
  (response_m hδ).pair_le n i j

/-- The same knot inequality holds for a signed integer. Both coordinates
are invariant under a simultaneous sign change of input and response. -/
theorem knot_int (hδ : 0 < δ) (n : ℕ) (k : ℤ) :
    line (m δ) n (n + 1) (m δ k ^ 2) ≤ k * m δ k := by
  have H := (response_m hδ).knot_le n k.natAbs
  rw [Int.cast_natAbs, Int.cast_abs] at H
  rcases le_total 0 (k : ℝ) with hk | hk
  · rwa [abs_of_nonneg hk] at H
  · have hneg : m δ (-(k : ℝ)) = -m δ k := by rw [m, neg_mul, Real.tanh_neg, m]
    rwa [abs_of_nonpos hk, hneg, neg_sq, neg_mul_neg] at H

/-- The product may even use the signed responses to arbitrary integers.
The chord index is still nonnegative, as in the interpolation of §3. -/
theorem support_int (hδ : 0 < δ) (n : ℕ) (i j : ℤ) :
    slope (m δ) n (n + 1) * (m δ i * m δ j) + intercept (m δ) n (n + 1) ≤
      (i * m δ i + j * m δ j) / 2 := by
  apply sub_nonneg.mp
  change 0 ≤ _ - line (m δ) n (n + 1) (m δ i * m δ j)
  rw [Response.gap_identity]
  have hs := (response_m hδ).slope_pos (Nat.cast_nonneg n) (lt_add_one _)
  exact div_nonneg (add_nonneg
    (add_nonneg (sub_nonneg.mpr (knot_int hδ n i)) (sub_nonneg.mpr (knot_int hδ n j)))
    (mul_nonneg hs.le (sq_nonneg _))) (by norm_num)

theorem knot_mem (hδ : 0 < δ) (n : ℕ) : m δ n ^ 2 ∈ Ico (0 : ℝ) 1 := by
  have ht : m δ n < 1 := by
    rw [m, Real.tanh_eq_sinh_div_cosh]
    exact (div_lt_one (Real.cosh_pos _)).mpr (Real.sinh_lt_cosh _)
  refine ⟨sq_nonneg _, ?_⟩
  simpa only [one_pow] using pow_lt_pow_left ht ((response_m hδ).nonneg (Nat.cast_nonneg n))
    (by decide : 2 ≠ 0)

/-- Every target below one is exceeded by a finite squared response.
We use cosh² t = 1 + sinh² t > sinh t ≥ t for t ≥ 0. -/
theorem exists_knot_gt (hδ : 0 < δ) {x : ℝ} (hx : x < 1) :
    ∃ k : ℕ, x < m δ k ^ 2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - x) / δ)
  refine ⟨k, ?_⟩
  have hs := ((div_lt_iff hδ).mp hk).trans_le
    (Real.self_le_sinh_iff.mpr (mul_nonneg (Nat.cast_nonneg k) hδ.le))
  have he := Real.cosh_sq_sub_sinh_sq (k * δ)
  have hc : 1 / (1 - x) < Real.cosh (k * δ) ^ 2 := by
    linarith only [hs, he, sq_nonneg (Real.sinh (k * δ) - 1 / 2)]
  rw [m, Real.tanh_eq_sinh_div_cosh, div_pow,
    lt_div_iff (pow_pos (Real.cosh_pos _) _)]
  linarith only [(div_lt_iff (sub_pos.mpr hx)).mp hc, he]

theorem exists_segment (hδ : 0 < δ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ n : ℕ, m δ n ^ 2 ≤ x ∧ x < m δ (n + 1) ^ 2 := by
  have H := exists_knot_gt hδ hx.2
  have hn : Nat.find H ≠ 0 := by
    rw [Ne, Nat.find_eq_zero]
    simpa only [Nat.cast_zero, (response_m hδ).zero, zero_pow (by decide : 2 ≠ 0)]
      using hx.1.not_lt
  obtain ⟨n, en⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hu := Nat.find_spec H
  have hl := Nat.find_min H (show n < Nat.find H by rw [en]; exact Nat.lt_succ_self _)
  rw [en, Nat.cast_succ] at hu
  exact ⟨n, le_of_not_gt hl, hu⟩

/-- On [0,1) this upper envelope is precisely the piecewise-linear interpolant.
Theorems about its value use only this domain or an explicit knot interval. -/
def phi (δ x : ℝ) : ℝ :=
  sSup (range fun k : ℕ => line (m δ) k (k + 1) x)

variable {x : ℝ}

/-- On a closed segment its own chord dominates all others. It suffices
to compare the two lines at the endpoint where their difference is largest. -/
theorem segment_max (hδ : 0 < δ) (n : ℕ)
    (hl : m δ n ^ 2 ≤ x) (hr : x ≤ m δ (n + 1) ^ 2) :
    IsGreatest (range fun k : ℕ => line (m δ) k (k + 1) x)
      (line (m δ) n (n + 1) x) := by
  refine ⟨⟨n, rfl⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  change line (m δ) k (k + 1) x ≤ line (m δ) n (n + 1) x
  have h := response_m hδ
  rcases le_total (slope (m δ) k (k + 1)) (slope (m δ) n (n + 1)) with hs | hs
  · have L := h.knot_le k n
    rw [← Response.line_left (m δ) n (n + 1)] at L
    unfold line at L ⊢
    linarith only [L, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl)]
  · have R := h.knot_le k (n + 1)
    rw [Nat.cast_add, Nat.cast_one,
      ← h.line_right (Nat.cast_nonneg n) (lt_add_one _)] at R
    unfold line at R ⊢
    linarith only [R, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hr)]

/-- Ordinary linear interpolation, including the endpoints. -/
theorem phi_interpolates (hδ : 0 < δ) (n : ℕ)
    (hl : m δ n ^ 2 ≤ x) (hr : x ≤ m δ (n + 1) ^ 2) :
    phi δ x =
      ((m δ (n + 1) ^ 2 - x) * (n * m δ n) +
        (x - m δ n ^ 2) * ((n + 1) * m δ (n + 1))) /
      (m δ (n + 1) ^ 2 - m δ n ^ 2) := by
  have hd := (response_m hδ).sq_lt (Nat.cast_nonneg n) (lt_add_one _)
  rw [phi, (segment_max hδ n hl hr).csSup_eq]
  unfold line intercept slope
  field_simp [(sub_pos.mpr hd).ne']
  ring

theorem phi_attained (hδ : 0 < δ) (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ n : ℕ, phi δ x = line (m δ) n (n + 1) x := by
  obtain ⟨n, hl, hr⟩ := exists_segment hδ hx
  exact ⟨n, (segment_max hδ n hl hr.le).csSup_eq⟩

theorem line_le_phi (hδ : 0 < δ) (hx : x ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    line (m δ) k (k + 1) x ≤ phi δ x := by
  obtain ⟨n, hl, hr⟩ := exists_segment hδ hx
  have H := segment_max hδ n hl hr.le
  rw [phi, H.csSup_eq]
  exact H.2 ⟨k, rfl⟩

theorem phi_strictMonoOn (hδ : 0 < δ) : StrictMonoOn (phi δ) (Ico 0 1) := by
  intro a ha b hb hab
  obtain ⟨n, en⟩ := phi_attained hδ ha
  rw [en]
  apply lt_of_lt_of_le _ (line_le_phi hδ hb n)
  have hs := (response_m hδ).slope_pos (Nat.cast_nonneg n) (lt_add_one _)
  exact add_lt_add_right (mul_lt_mul_of_pos_left hab hs) _

theorem phi_convexOn (hδ : 0 < δ) : ConvexOn ℝ (Ico 0 1) (phi δ) := by
  have hc : Convex ℝ (Ico (0 : ℝ) 1) := convex_Ico _ _
  refine ⟨hc, ?_⟩
  intro a ha b hb u v hu hv huv
  obtain ⟨n, en⟩ := phi_attained hδ (hc ha hb hu hv huv)
  rw [en]
  simp only [smul_eq_mul]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (line_le_phi hδ ha n) hu)
    (mul_le_mul_of_nonneg_left (line_le_phi hδ hb n) hv))
  unfold line
  linarith only [congrArg (fun z => z * intercept (m δ) n (n + 1)) huv]

/-- Discrete averaging step in §3. The weights are the normalized masses
of threshold pairs after conditioning on no read. The index type may be
infinite. The product moment need only be at least the requested target. -/
theorem interpolation_lower_bound {Ω : Type*} (hδ : 0 < δ) (hx : x ∈ Ico (0 : ℝ) 1)
    (p : Ω → ℝ) (i j : Ω → ℕ) (hp : ∀ ω, 0 ≤ p ω) (hmass : HasSum p 1)
    {μ C : ℝ}
    (hprod : HasSum (fun ω => p ω * (m δ (i ω) * m δ (j ω))) μ)
    (hcost : HasSum (fun ω => p ω * (i ω * m δ (i ω) + j ω * m δ (j ω))) C)
    (hμ : x ≤ μ) : 2 * phi δ x ≤ C := by
  obtain ⟨n, en⟩ := phi_attained hδ hx
  have hs := (response_m hδ).slope_pos (Nat.cast_nonneg n) (lt_add_one _)
  have hsum := (hprod.mul_left (slope (m δ) n (n + 1))).add
    (hmass.mul_left (intercept (m δ) n (n + 1)))
  have bound : slope (m δ) n (n + 1) * μ + intercept (m δ) n (n + 1) * 1 ≤ C / 2 := by
    apply hasSum_le _ hsum (hcost.div_const 2)
    intro ω
    dsimp only
    linarith only [mul_le_mul_of_nonneg_left (support_nat hδ n (i ω) (j ω)) (hp ω)]
  rw [en, line]
  linarith only [bound, mul_le_mul_of_nonneg_left hμ hs.le]

/-- Sharpness for the moment problem alone. Use the same threshold twice,
choosing n + 1 with probability w and n otherwise. The last identity is
the mean cost per label. It does not construct a noisy-query algorithm. -/
theorem optimal_mixture (hδ : 0 < δ) (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ (n : ℕ) (w : ℝ), w ∈ Ico (0 : ℝ) 1 ∧
      (1 - w) * m δ n ^ 2 + w * m δ (n + 1) ^ 2 = x ∧
      (1 - w) * (n * m δ n) + w * ((n + 1) * m δ (n + 1)) = phi δ x := by
  obtain ⟨n, hl, hr⟩ := exists_segment hδ hx
  have hd := sub_pos.mpr (hl.trans_lt hr)
  let w := (x - m δ n ^ 2) / (m δ (n + 1) ^ 2 - m δ n ^ 2)
  have hw : w * (m δ (n + 1) ^ 2 - m δ n ^ 2) = x - m δ n ^ 2 :=
    div_mul_cancel₀ _ hd.ne'
  have hm : (1 - w) * m δ n ^ 2 + w * m δ (n + 1) ^ 2 = x := by linarith only [hw]
  refine ⟨n, w, ⟨div_nonneg (sub_nonneg.mpr hl) hd.le,
    (div_lt_one hd).mpr (sub_lt_sub_right hr _)⟩, hm, ?_⟩
  rw [phi, (segment_max hδ n hl hr.le).csSup_eq,
    ← Response.line_left (m δ) n (n + 1),
    ← (response_m hδ).line_right (Nat.cast_nonneg n) (lt_add_one _)]
  unfold line
  linarith only [congrArg (fun z => slope (m δ) n (n + 1) * z) hm]

#print axioms response_m
#print axioms Response.slope_lt
#print axioms Response.slope_between
#print axioms Response.lt_line_inside
#print axioms slope_strictMono
#print axioms knot_strict
#print axioms Response.gap_lower
#print axioms Response.pair_eq_iff
#print axioms support_nat
#print axioms support_int
#print axioms knot_mem
#print axioms exists_segment
#print axioms phi_interpolates
#print axioms phi_strictMonoOn
#print axioms phi_convexOn
#print axioms interpolation_lower_bound
#print axioms optimal_mixture

end Zen.ThresholdConvexity
