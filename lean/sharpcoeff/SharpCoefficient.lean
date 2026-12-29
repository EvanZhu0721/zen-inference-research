import Sharp
import Ceiling

/-!
# The square-root coefficient for independent, heterogeneous reports

The reference flip is free in `sharp_comparison`. Changing the reference in
`tangent` charges exactly a square in the likelihood ratio. This lets us use
`deviation_square` on the original columns, including singular ones.
-/

noncomputable section
open Finset Filter Topology

namespace Switch.Cut.SharpCoefficient

variable {d e : ℝ} {w : List Sensor}

def p (d : ℝ) : ℝ := (1 + d) / 2
def r (d : ℝ) : ℝ := (1 - d) / (1 + d)

private theorem p_pos (hd : 0 < d) : 0 < p d := by unfold p; positivity

private theorem r_range (hd : 0 < d) (h1 : d < 1) : 0 < r d ∧ r d < 1 := by
  unfold r
  exact ⟨div_pos (sub_pos.mpr h1) (by positivity),
    (div_lt_one (by positivity : 0 < 1 + d)).mpr (by linarith)⟩

private theorem r_invol (hd : 0 < d) (h1 : d < 1) : r (r d) = d := by
  have hr := (r_range hd h1).1
  rw [r, div_eq_iff (by positivity : 1 + r d ≠ 0)]
  unfold r
  field_simp
  ring

private theorem rate_gap (hd : 0 < d) : d - C d = d * r d := by
  unfold C r
  field_simp
  ring

private theorem factor (hd : 0 < d) : d / p d = p d * (1 - r d ^ 2) := by
  unfold p r
  field_simp
  ring

/-- The two signed budgets away from the observed mean. -/
theorem grid_price_sum (w : List Sensor) (e : ℝ) :
    tally (gridPrice e) w = (1 + r e) / 2 * A w e +
      (3 - r e) / 2 * (tally tv w - w.length * e) := by
  have site (s : Sensor) : gridPrice e s = (1 + r e) / 2 * deviation s.dev e +
      (3 - r e) / 2 * (tv s - e) := by
    rw [gridPrice, show 1 / base e = r e by rw [one_div, base, inv_div, r], tv]
    linear_combination (3 - r e) / 2 * above_identity s.dev e -
      (1 - r e) * above_below s.dev e
  unfold A
  induction w with
  | nil => simp
  | cons s u ih =>
    rw [tally_cons, tally_cons, tally_cons, site, ih, List.length_cons, Nat.cast_succ]
    ring

/-- The exact flip remainder is evaluated at the free reference e. -/
theorem comparison_at (hd : 0 < d) (hm : Mean w d) (he : 0 < e) (he1 : e < 1) :
    J w - w.length * C d ≤
      (Repeat.fr e w.length - 1 - w.length * C e) + A w e / (1 + e) -
      w.length * p d * r d * (r d - r e) := by
  have h := sharp_comparison w he he1
  rw [grid_price_sum, show tally tv w = _ from hm] at h
  have ha : (1 + r e) / 2 * A w e = A w e / (1 + e) := by
    unfold r
    field_simp
    ring
  have hb : C e - C d + (3 - r e) / 2 * (d - e) =
      -(p d * r d * (r d - r e)) := by
    unfold C p r
    field_simp
    ring
  rw [ha] at h
  linarith only [h, congrArg (fun x : ℝ => (w.length : ℝ) * x) hb]

/-- Recentring the quadratic dispersion is an exact identity. -/
theorem defect_shift (hd : 0 < d) (hm : Mean w d) (he : 0 < e) :
    D w e = D w d + w.length * p d * (r d - r e)^2 := by
  have h := (tangent w hd.le).symm.trans (tangent w he.le)
  rw [show tally tv w = _ from hm, sub_self, mul_zero, add_zero] at h
  have hid : C d - C e - 2*e*(2+e)/(1+e)^2 * (d - e) =
      p d * (r d - r e)^2 := by
    unfold C p r
    field_simp
    ring
  linarith only [h, congrArg (fun x : ℝ => (w.length : ℝ) * x) hid]

/-- Cauchy on the very same finite columns, after changing the centre. -/
theorem shifted_cauchy (hd : 0 < d) (hm : Mean w d) (he : 0 < e) :
    (A w e / (1 + e))^2 ≤
      w.length * p d * (D w d + w.length * p d * (r d - r e)^2) := by
  have h := deviation_square w he.le
  rw [show tally tv w = _ from hm] at h
  rw [← defect_shift hd hm he, div_pow, div_le_iff (by positivity : 0 < (1 + e)^2)]
  refine h.trans_eq ?_
  unfold p
  ring

/-- The two existing bounds on J put the optimizing shift inside the grid. -/
theorem dispersion_bound (hd : 0 < d) (hm : Mean w d) :
    D w d ≤ w.length * (d / p d) * ((1 - d) / 2) := by
  have h := (lower hd.le hm).trans (ceiling w)
  rw [show tally tv w = _ from hm] at h
  have hr : d - C d = d / p d * ((1 - d) / 2) := by
    rw [rate_gap hd]
    unfold p r
    field_simp
    ring
  linarith only [h, congrArg (fun x : ℝ => (w.length : ℝ) * x) hr]

private theorem scale (hd : 0 < d) (hm : Mean w d) :
    let t := Real.sqrt (D w d / (w.length * (d / p d)))
    0 ≤ t ∧ t < 1 ∧ D w d = w.length * (d / p d) * t^2 := by
  dsimp only
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hu := dispersion_bound hd hm
  have hn := D_nn w d
  by_cases hz : w.length = 0
  · rw [hz, Nat.cast_zero, zero_mul, zero_mul] at hu
    simp [hz, le_antisymm hu hn]
  have hlen : 0 < (w.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have ha := mul_pos hlen (div_pos hd (p_pos hd))
  have hq := div_nonneg hn ha.le
  constructor
  · apply (Real.sqrt_lt' zero_lt_one).mpr
    rw [one_pow, div_lt_iff ha, one_mul]
    exact hu.trans_lt (mul_lt_of_lt_one_right ha (by linarith))
  · rw [Real.sq_sqrt hq, mul_div_cancel₀ _ ha.ne']

private theorem root_scale {n k x t : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (ht : 0 ≤ t) (hx : x = n * k * t^2) :
    Real.sqrt k * Real.sqrt (n * x) = n * k * t := by
  rw [← Real.sqrt_mul hk, hx, show k * (n * (n * k * t^2)) = (n*k*t)^2 by ring,
    Real.sqrt_sq (by positivity)]

/-- The optimizing reference lies above the mean. Retain its exact
remainder for comparisons between two finite flip experiments. -/
theorem shifted_comparison (hd : 0 < d) (h1 : d < 1) (hm : Mean w d) :
    ∃ e : ℝ, d ≤ e ∧ e < 1 ∧
      r e = r d * (1 - Real.sqrt (D w d / (w.length * (d / p d)))) ∧
      J w - w.length * C d ≤ (Repeat.fr e w.length - 1 - w.length * C e) +
        Real.sqrt (d / p d) * Real.sqrt (w.length * D w d) := by
  let t := Real.sqrt (D w d / (w.length * (d / p d)))
  obtain ⟨ht, ht1, hD⟩ := scale hd hm
  change D w d = w.length * (d / p d) * t^2 at hD
  obtain ⟨hr, hr1⟩ := r_range hd h1
  let ρ := r d * (1 - t)
  have hρ : 0 < ρ := mul_pos hr (sub_pos.mpr ht1)
  have hρ1 : ρ < 1 := (mul_le_of_le_one_right hr.le (sub_le_self 1 ht)).trans_lt hr1
  let e := r ρ
  obtain ⟨he, he1⟩ := r_range hρ hρ1
  have hre : r e = ρ := r_invol hρ hρ1
  have hshift : r d - r e = r d * t := by rw [hre]; dsimp [ρ]; ring
  have hc : A w e / (1 + e) ≤ w.length * p d * t := by
    apply (le_abs_self _).trans
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_iff]
    refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (p_pos hd).le) ht,
      (shifted_cauchy hd hm he).trans_eq ?_⟩
    rw [hD, hshift, factor hd]
    ring
  have hde : d ≤ e := by
    have hrle : r e ≤ r d := sub_nonneg.mp (hshift.symm ▸ mul_nonneg hr.le ht)
    rw [r, r, div_le_div_iff (by positivity) (by positivity)] at hrle
    linarith only [hrle]
  refine ⟨e, hde, he1, hre, (comparison_at hd hm he he1).trans ?_⟩
  rw [root_scale (Nat.cast_nonneg _) (div_pos hd (p_pos hd)).le ht hD, hshift]
  change _ ≤ (Repeat.fr e w.length - 1 - w.length * C e) + w.length * (d / p d) * t
  rw [factor hd]
  linarith only [hc]

/-- Keep the gain from evaluating the flip cap at the new reference.
The inequality is strict even at zero dispersion and for the empty word. -/
theorem shifted_strict (hd : 0 < d) (h1 : d < 1) (hm : Mean w d) :
    J w - w.length * C d <
      r d * (1 - Real.sqrt (D w d / (w.length * (d / p d)))) +
      Real.sqrt (d / p d) * Real.sqrt (w.length * D w d) := by
  obtain ⟨e, hde, he1, hre, h⟩ := shifted_comparison hd h1 hm
  have he := hd.trans_le hde
  have hs : Repeat.fr e w.length - 1 < w.length * C e + r e :=
    lt_of_le_of_ne (Repeat.flip_cap he.le he1.le _) fun heq =>
      he1.ne ((Repeat.flip_cap_eq_iff he.le he1.le _).mp heq)
  rw [← hre]
  exact h.trans_lt (add_lt_add_right (sub_lt_iff_lt_add'.mpr hs) _)

/-- The bound (A) is never attained by a finite word with interior mean. -/
theorem sharp_strict (hd : 0 < d) (h1 : d < 1) (hm : Mean w d) :
    J w - w.length * C d <
      r d + Real.sqrt (d / p d) * Real.sqrt (w.length * D w d) := by
  apply (shifted_strict hd h1 hm).trans_le
  exact add_le_add_right (mul_le_of_le_one_right (r_range hd h1).1.le
    (sub_le_self 1 (Real.sqrt_nonneg _))) _

/-- The coefficient in the original variables, with both sides of the estimate. -/
theorem sharp_stability (hd : 0 < d) (h1 : d < 1) (hm : Mean w d) :
    D w d ≤ J w - w.length * C d ∧
    J w - w.length * C d ≤ (1-d)/(1+d) +
      Real.sqrt (d / ((1+d)/2)) * Real.sqrt (w.length * D w d) := by
  exact ⟨le_sub_iff_add_le'.mpr (lower hd.le hm), (sharp_strict hd h1 hm).le⟩

/-! ## Extremal families -/

/-- If every positive a-column dominates b, prepending the device costs
exactly its variation, for any suffix. This includes uninformative rows. -/
theorem prepend (s : Sensor) (w : List Sensor)
    (h : ∀ z, s.dev.a z = 0 ∨ s.dev.b z ≤ s.dev.a z) :
    J (s :: w) = tv s + J w := by
  have site (i : s.Z) (z : Reports w) :
      wordPeak (s :: w) (i, z) = s.dev.a i * wordPeak w z +
        (s.dev.b i - s.dev.a i + max (s.dev.a i - s.dev.b i) 0) * likelihood w 0 z := by
    rw [wordPeak_cons]
    change max (s.dev.b i * likelihood w 0 z) (s.dev.a i * wordPeak w z) = _
    rcases h i with hi | hi
    · have hb := s.dev.hb.nn i
      rw [hi, zero_mul, max_eq_left (mul_nonneg hb (likelihood_nonneg w 0 z)),
        max_eq_right (sub_nonpos.mpr hb)]
      ring
    · have hu := mul_le_mul hi (allB_le_wordPeak w z) (likelihood_nonneg w 0 z) (s.dev.ha.nn i)
      rw [max_eq_right hu, max_eq_left (sub_nonneg.mpr hi)]
      ring
  rw [J_eq_sum_wordPeak, J_eq_sum_wordPeak]
  change (∑ z : s.Z × Reports w, wordPeak (s :: w) z) - 1 = _
  rw [Fintype.sum_prod_type]
  simp_rw [site, sum_add_distrib, ← mul_sum, (likelihood_prob w 0).total, mul_one]
  rw [← sum_mul, s.dev.ha.total, sum_add_distrib, sum_sub_distrib, s.dev.hb.total,
    s.dev.ha.total, pos_var]
  unfold tv
  ring

/-- A binary channel, with rows (1,0) and (1-d,d) in true/false order. -/
def sided (d : ℝ) (hd : 0 < d) (h1 : d < 1) : Device Bool where
  a := Repeat.bern 1
  b := Repeat.bern (1 - d)
  ha := Repeat.Price.bern_prob zero_le_one le_rfl
  hb := Repeat.Price.bern_prob (sub_pos.mpr h1).le (sub_le_self 1 hd.le)

private theorem sided_tv (hd : 0 < d) (h1 : d < 1) :
    tv (sensor (sided d hd h1)) = d := by
  rw [tv, ← pos_var]
  simp [sensor, sided, Repeat.bern, Fintype.sum_bool, max_eq_left hd.le,
    max_eq_right (neg_nonpos.mpr hd.le)]

private theorem sided_cost (hd : 0 < d) (h1 : d < 1) :
    cost (sensor (sided d hd h1)) = (d^2 + d) / 2 := by
  simp [cost, sensor, B, Fintype.sum_bool, sided, Repeat.bern,
    max_eq_left (sub_le_self 1 hd.le), max_eq_right hd.le]
  field_simp
  ring

private theorem replicated (f : Sensor → ℝ) (s : Sensor) (n : ℕ) :
    tally f (List.replicate n s) = n * f s := by
  simp [tally, List.map_replicate, List.sum_replicate, nsmul_eq_mul]

/-- The unshifted square-root *term* alone is attained at every length. -/
theorem sided_witness (hd : 0 < d) (h1 : d < 1) (n : ℕ) :
    let v := List.replicate n (sensor (sided d hd h1))
    Mean v d ∧ J v = n * d ∧ D v d = n * (d / p d) * ((1-d)/2)^2 ∧
    J v - n * C d = Real.sqrt (d / p d) * Real.sqrt (n * D v d) := by
  let s := sensor (sided d hd h1)
  let v := List.replicate n s
  have hm : Mean v d := by rw [Mean, replicated, List.length_replicate, sided_tv]
  have hj : J v = n * d := by
    have hs : ∀ z, s.dev.a z = 0 ∨ s.dev.b z ≤ s.dev.a z := by
      intro z
      change Repeat.bern 1 z = 0 ∨ Repeat.bern (1-d) z ≤ Repeat.bern 1 z
      cases z <;> simp [Repeat.bern, hd.le]
    change J (List.replicate n s) = _
    clear hm v
    induction n with
    | zero => simp [J_eq_sum_wordPeak, wordPeak_nil, Reports, reportsFintype]
    | succ n ih =>
      rw [List.replicate_succ, prepend s _ hs, ih, sided_tv, Nat.cast_succ]
      ring
  have hD : D v d = n * (d / p d) * ((1-d)/2)^2 := by
    have h := tangent v hd.le
    rw [show tally tv v = _ from hm, sub_self, mul_zero, add_zero, replicated,
      sided_cost, List.length_replicate] at h
    rw [show D v d = n * ((d^2 + d)/2) - n * C d by linarith only [h]]
    unfold C p
    field_simp
    ring
  refine ⟨hm, hj, hD, ?_⟩
  rw [root_scale (Nat.cast_nonneg _) (div_pos hd (p_pos hd)).le
    (div_nonneg (sub_pos.mpr h1).le zero_le_two) hD, hj]
  unfold p C
  field_simp
  ring

/-- The zero-dispersion family identifies the intercept independently. -/
theorem flip_witness (hd : 0 ≤ d) (h1 : d ≤ 1) (n : ℕ) :
    let v := List.replicate n (sensor (flip d hd h1))
    Mean v d ∧ D v d = 0 ∧ J v = Repeat.fr d n - 1 := by
  have ht : tv (sensor (flip d hd h1)) = d := by
    rw [tv, variation_def, ← Repeat.Equality.v_one]
    exact Repeat.Pairing.fv_one hd
  refine ⟨?_, ?_, homogeneous _ _⟩
  · rw [Mean, replicated, ht, List.length_replicate]
  · apply (D_zero _ hd).mpr
    intro s hs
    rw [(List.mem_replicate.mp hs).2]
    intro z
    cases z <;> simp [sensor, flip, Repeat.bern]
    · rw [abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith)]
      ring

/-- For each positive length, the square-root scale on the binary witness
is a fixed positive multiple of the length. -/
private theorem sided_scale (hd : 0 < d) (h1 : d < 1) (n : ℕ) :
    let v := List.replicate n (sensor (sided d hd h1))
    Real.sqrt (n * D v d) = n * (Real.sqrt (d / p d) * ((1-d)/2)) := by
  have hk := div_pos hd (p_pos hd)
  have hq : 0 < (1-d)/2 := half_pos (sub_pos.mpr h1)
  have hD := (sided_witness hd h1 n).2.2.1
  dsimp only
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr hk).ne'
  rw [root_scale (Nat.cast_nonneg _) hk.le hq.le hD]
  rw [show Real.sqrt (d / p d) * (n * (Real.sqrt (d / p d) * ((1-d)/2))) =
      n * Real.sqrt (d / p d)^2 * ((1-d)/2) by ring, Real.sq_sqrt hk.le]

/-- Complete feasible region for any two real constants. The quantifier
uses nonempty words as in the review. Neither constant buys a decrease
in the other. -/
theorem sharp_constants (hd : 0 < d) (h1 : d < 1) (b c : ℝ) :
    (∀ w : List Sensor, 0 < w.length → Mean w d →
      J w - w.length * C d ≤ b + c * Real.sqrt (w.length * D w d)) ↔
    r d ≤ b ∧ Real.sqrt (d / p d) ≤ c := by
  constructor
  · intro H
    constructor
    · apply le_of_tendsto (Repeat.flip_cap_limit hd h1.le)
      filter_upwards [eventually_gt_atTop 0] with n hn
      obtain ⟨hm, hz, hj⟩ := flip_witness hd.le h1.le n
      have h := H _ (by rwa [List.length_replicate]) hm
      rw [hj, List.length_replicate, hz, mul_zero, Real.sqrt_zero, mul_zero, add_zero] at h
      exact h
    · by_contra! hc
      have hu := Real.sqrt_pos.mpr (div_pos hd (p_pos hd))
      have hq := half_pos (sub_pos.mpr h1)
      have hgap := mul_pos (sub_pos.mpr hc) (mul_pos hu hq)
      obtain ⟨m, hm⟩ := exists_nat_gt
        (b / ((Real.sqrt (d / p d) - c) * (Real.sqrt (d / p d) * ((1-d)/2))))
      let n := m + 1
      have hn : (m : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_succ_self m
      have hb := (div_lt_iff hgap).mp (hm.trans hn)
      obtain ⟨hmean, _, _, heq⟩ := sided_witness hd h1 n
      have h := H _ (by rw [List.length_replicate]; exact Nat.succ_pos m) hmean
      rw [List.length_replicate, heq, sided_scale hd h1] at h
      linarith only [h, hb]
  · rintro ⟨hb, hc⟩ w _ hm
    exact (sharp_strict hd h1 hm).le.trans
      (add_le_add hb (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)))

/-- The unshifted Cauchy bound would give sqrt(p), strictly larger. -/
theorem coefficient_lt (hd : 0 < d) (h1 : d < 1) :
    Real.sqrt (d / p d) < Real.sqrt (p d) ∧ Real.sqrt (p d) < 1 := by
  have hp := p_pos hd
  constructor
  · apply Real.sqrt_lt_sqrt (div_pos hd hp).le
    rw [factor hd]
    exact mul_lt_of_lt_one_right hp
      (sub_lt_self _ (sq_pos_of_pos (r_range hd h1).1))
  · rw [Real.sqrt_lt' zero_lt_one, one_pow, p]
    linarith

/-- A single coefficient works for all interior means, allowing a separate
finite intercept for each mean, exactly when it is at least one. -/
theorem uniform_constants (c : ℝ) :
    (∀ d : ℝ, 0 < d → d < 1 → ∃ b : ℝ, ∀ w : List Sensor, 0 < w.length → Mean w d →
      J w - w.length * C d ≤ b + c * Real.sqrt (w.length * D w d)) ↔ 1 ≤ c := by
  constructor
  · intro H
    have hall (x : ℝ) (hx : 0 < x) (hx1 : x < 1) : Real.sqrt (x / p x) ≤ c := by
      obtain ⟨b, hb⟩ := H x hx hx1
      exact ((sharp_constants hx hx1 b c).mp hb).2
    have hc : 0 ≤ c := (Real.sqrt_nonneg _).trans (hall (1/2) (by norm_num) (by norm_num))
    by_contra! hc1
    let x := (1 + c^2) / 2
    have hx : 0 < x := by dsimp [x]; positivity
    have hx1 : x < 1 := by dsimp [x]; nlinarith only [hc, hc1]
    have hu := (Real.sqrt_le_iff.mp (hall x hx hx1)).2
    have hv : x ≤ x / p x := by
      rw [le_div_iff (p_pos hx)]
      exact mul_le_of_le_one_right hx.le (by unfold p; linarith)
    have h := hv.trans hu
    dsimp [x] at h hx1
    linarith
  · intro hc x hx hx1
    obtain ⟨hk, hp⟩ := coefficient_lt hx hx1
    exact ⟨r x, (sharp_constants hx hx1 _ _).mpr ⟨le_rfl, (hk.trans hp).le.trans hc⟩⟩

/-! ## The exact remainder at the observed mean -/

open Repeat Repeat.FlipClosed

private theorem fr_one (hd : 0 ≤ d) (h1 : d ≤ 1) : fr d 1 - 1 = d := by
  obtain ⟨hz, hs⟩ := FlipClosed.flip_rec hd h1
  have h := hs 0
  simp [sum_range_succ, hz, Pairing.fv_one hd] at h
  linarith

/-- Increasing first differences on a tail and a finite upper bound
force the sequence to be nonincreasing on that tail. -/
private theorem bounded_convex {start : ℕ} (f : ℕ → ℝ) (b : ℝ) (hb : ∀ n, f n ≤ b)
    (hc : ∀ n, start ≤ n → f (n+1) - f n ≤ f (n+2) - f (n+1))
    (n : ℕ) (hn : start ≤ n) : f (n+1) ≤ f n := by
  by_contra! h
  let a := f (n+1) - f n
  have ha : 0 < a := sub_pos.mpr h
  have grow (k : ℕ) : f n + k * a ≤ f (n+k) ∧ a ≤ f (n+k+1) - f (n+k) := by
    induction k with
    | zero => simp [a]
    | succ k ih =>
      rw [Nat.cast_succ, ← Nat.add_assoc]
      refine ⟨?_, ih.2.trans (hc (n+k) (by omega))⟩
      linarith only [ih.1, ih.2]
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - f n) / a)
  linarith only [(div_lt_iff ha).mp hk, (grow k).1, hb (n+k)]

private theorem cubic_le (hd : (1:ℝ)/3 ≤ d) (hde : d ≤ e) (he1 : e < 1) :
    e*(1-e)^2 ≤ d*(1-d)^2 := by
  have hfactor : 0 ≤ (1-e)*(3*d-1) + (e-d)*(1-e+d) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
  linarith only [mul_nonneg (sub_nonneg.mpr hde) hfactor]

/-- The first two powers of (1-x²) suffice from index 2j with j ≥ 2.
The two cubic factors both decrease from 1/3 onwards. -/
private theorem double_power (hd : (1:ℝ)/3 ≤ d) (hde : d ≤ e) (he1 : e < 1) :
    (1-e)*e*(1-e^2)^2 ≤ (1-d)*d*(1-d^2)^2 := by
  have hd0 : 0 < d := by linarith
  have hg := cubic_le hd hde he1
  have hh : 0 ≤ d+e+d^2+d*e+e^2-1 := by
    nlinarith only [hd, hde, sq_nonneg (d-1/3), sq_nonneg (e-1/3),
      mul_nonneg (show 0 ≤ d-1/3 by linarith) (show 0 ≤ e-1/3 by linarith)]
  have hl : (1-e)*(1+e)^2 ≤ (1-d)*(1+d)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hde) hh]
  linarith only [mul_le_mul hg hl (mul_nonneg (sub_pos.mpr he1).le (sq_nonneg _))
    (mul_nonneg hd0.le (sq_nonneg _))]

private theorem curvature_le (hd : (1:ℝ)/3 ≤ d) (hde : d ≤ e) (he1 : e < 1)
    (n : ℕ) (hn : 3 ≤ n) :
    (1-e) * inc (fv e) n ≤ (1-d) * inc (fv d) n := by
  have hd0 : 0 < d := by linarith
  have he := hd0.trans_le hde
  have hd1 := hde.trans_lt he1
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, inc_even he.le he1.le, inc_even hd0.le hd1.le]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
    rw [hk, add_comm 2 k, pow_add _ k 2, pow_add _ k 2]
    have hx : 0 ≤ (1-e^2)/4 := by nlinarith
    have hy : (1-e^2)/4 ≤ (1-d^2)/4 := by nlinarith
    have h := mul_le_mul (double_power hd hde he1) (pow_le_pow_left hx hy k)
      (pow_nonneg hx k) (mul_nonneg (mul_nonneg (sub_pos.mpr hd1).le hd0.le) (sq_nonneg _))
    linarith only [mul_le_mul_of_nonneg_right h
      (Nat.cast_nonneg (α := ℝ) (k+2).centralBinom)]
  · rw [inc_odd he.le he1.le, inc_odd hd0.le hd1.le, mul_zero, mul_zero]

private theorem fr_two (hd : 0 < d) (h1 : d < 1) :
    fr d 2 - 1 = 2*d - d*((1-d)/2) := by
  have h := curvature hd.le h1.le 0
  rw [Nat.cast_zero, inc_zero hd.le h1.le, inc, inc, (FlipClosed.flip_rec hd.le h1.le).1] at h
  linarith only [h, fr_one hd.le h1.le]

/-- The marginal residual at index two has a decreasing numerator
and an increasing denominator on the range needed here. -/
private theorem third_step (hd : 0 < d) (h1 : d < 1) :
    fr d 3 - fr d 2 - C d = d*(1-d)^2 / (2*(1+d)) := by
  have h := curvature hd.le h1.le 1
  rw [show inc (fv d) 1 = 0 from inc_odd hd.le h1.le 0, mul_zero, inc, inc, Nat.cast_one] at h
  have hj : fr d 3 - fr d 2 = d - d*((1-d)/2) := by
    linarith only [h, fr_one hd.le h1.le, fr_two hd h1]
  rw [hj, C]
  field_simp
  ring

/-- For means at least one third, the change in residual over lengths
at least two is largest at two. The difference is convex from index
three onwards. The marginal at index two is compared directly. -/
theorem residual_difference (hthird : (1:ℝ)/3 ≤ d) (hde : d ≤ e) (he1 : e < 1)
    (n : ℕ) (hn : 2 ≤ n) :
    (fr e n - 1 - n * C e) - (fr d n - 1 - n * C d) ≤
    (fr e 2 - 1 - 2 * C e) - (fr d 2 - 1 - 2 * C d) := by
  have hd : 0 < d := by linarith
  have he := hd.trans_le hde
  have hd1 := hde.trans_lt he1
  let f (k : ℕ) := (fr e k - 1 - k * C e) - (fr d k - 1 - k * C d)
  have hb (k : ℕ) : f k ≤ r e := by
    have hu : fr e k - 1 - k * C e ≤ r e := (flip_residual_bounds he.le he1.le k).2
    exact (sub_le_self _ (flip_residual_bounds hd.le hd1.le k).1).trans hu
  have hc (k : ℕ) (hk : 3 ≤ k) : f (k+1) - f k ≤ f (k+2) - f (k+1) := by
    have h := curvature_le hthird hde he1 k hk
    rw [← curvature he.le he1.le, ← curvature hd.le hd1.le] at h
    have ht := le_of_mul_le_mul_left h (by positivity : 0 < (k : ℝ) + 2)
    dsimp [f, inc] at ht ⊢
    push_cast
    linarith only [ht]
  change f n ≤ _
  rcases hn.eq_or_lt with rfl | h3
  · simp [f]
  clear hn
  induction n, h3 using Nat.le_induction with
  | base =>
    have hm := div_le_div (mul_nonneg hd.le (sq_nonneg _))
      (cubic_le hthird hde he1) (by positivity : 0 < 2*(1+d))
      (show 2*(1+d) ≤ 2*(1+e) by linarith)
    dsimp only [f]
    push_cast
    linarith only [hm, third_step hd hd1, third_step he he1]
  | succ n hn ih => exact (bounded_convex f _ hb hc n hn).trans ih

/-- The polynomial condition is the sign condition on the derivative of
the residual at length two. It holds in particular from 3/8 onwards. -/
theorem cutoff_of_three_eighths (hd : (3:ℝ)/8 ≤ d) (h1 : d < 1) :
    3 ≤ 8*d + d^2 - 2*d^3 := by
  rcases le_total d (1/2) with h | h
  · linarith only [hd, mul_nonneg (sub_nonneg.mpr h) (sq_nonneg d)]
  · have hs : 0 ≤ d^2 - d^3 := by nlinarith only [mul_nonneg (sq_nonneg d) (sub_pos.mpr h1).le]
    nlinarith only [hs, h, h1]

private theorem residual_two_lt (hd : 0 < d) (hde : d < e) (he1 : e < 1)
    (hcut : 3 ≤ 8*d + d^2 - 2*d^3) :
    fr e 2 - 1 - 2 * C e < fr d 2 - 1 - 2 * C d := by
  have he := hd.trans hde
  have hd1 := hde.trans he1
  have hp : 0 < 4 + 2*d - 2*d^2 - e - d*e := by nlinarith
  have hq := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hcut) (mul_pos (sub_pos.mpr hde) hp)
  have hr (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
      fr x 2 - 1 - 2 * C x = x*(1-x)*(3-x) / (2*(1+x)) := by
    rw [fr_two hx hx1, C]
    field_simp
    ring
  rw [hr e he he1, hr d hd hd1, div_lt_div_iff (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr hde) hq]

/-- At and above the stated threshold, keeping the exact flip remainder
is valid. Equality holds precisely on the zero-dispersion family. -/
theorem exact_flip (hd : 0 < d) (h1 : d < 1) (hm : Mean w d)
    (hcut : 3 ≤ 8*d + d^2 - 2*d^3) :
    J w - (fr d w.length - 1) ≤ Real.sqrt (d / p d) * Real.sqrt (w.length * D w d) ∧
    (J w - (fr d w.length - 1) = Real.sqrt (d / p d) * Real.sqrt (w.length * D w d)
      ↔ D w d = 0) := by
  by_cases hz : D w d = 0
  · have ha := comparison hd h1 hm
    rw [hz, mul_zero, Real.sqrt_zero, mul_zero, abs_nonpos_iff] at ha
    simp only [hz, mul_zero, Real.sqrt_zero, ha, le_refl, iff_self]
    trivial
  have hD := lt_of_le_of_ne (D_nn w d) (Ne.symm hz)
  have hn : 0 < w.length := by
    by_contra! h
    have hu := dispersion_bound hd hm
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul, zero_mul] at hu
    exact hD.not_le hu
  by_cases hlen : w.length = 1
  · have hj := ceiling w
    rw [show tally tv _ = _ from hm, hlen, Nat.cast_one, one_mul] at hj
    rw [hlen, fr_one hd.le h1.le, Nat.cast_one, one_mul]
    have hpos := mul_pos (Real.sqrt_pos.mpr (div_pos hd (p_pos hd))) (Real.sqrt_pos.mpr hD)
    have hlt := (sub_nonpos.mpr hj).trans_lt hpos
    exact ⟨hlt.le, iff_of_false hlt.ne hz⟩
  obtain ⟨e, hde, he1, hr, hu⟩ := shifted_comparison hd h1 hm
  have hlt : d < e := by
    refine lt_of_le_of_ne hde ?_
    rintro rfl
    have ht := Real.sqrt_pos.mpr (div_pos hD
      (mul_pos (show 0 < (w.length : ℝ) by exact_mod_cast hn) (div_pos hd (p_pos hd))))
    linarith only [hr, mul_pos (r_range hd h1).1 ht]
  have hthird : (1:ℝ)/3 ≤ d := by
    nlinarith only [hcut, pow_pos hd 3, mul_lt_mul_of_pos_right h1 hd]
  have hgap := residual_two_lt hd hlt he1 hcut
  have hdif := residual_difference hthird hde he1 w.length (by omega)
  have hs : J w - (fr d w.length - 1) <
      Real.sqrt (d / p d) * Real.sqrt (w.length * D w d) := by
    linarith only [hu, hdif, hgap]
  exact ⟨hs.le, iff_of_false hs.ne hz⟩

/-- Even with this smaller, length-dependent intercept the coefficient
is still optimal on the high-mean range. -/
theorem exact_flip_constants (hd : 0 < d) (h1 : d < 1) (hcut : 3 ≤ 8*d + d^2 - 2*d^3)
    (c : ℝ) :
    (∀ w : List Sensor, 0 < w.length → Mean w d →
      J w - (fr d w.length - 1) ≤ c * Real.sqrt (w.length * D w d)) ↔
    Real.sqrt (d / p d) ≤ c := by
  constructor
  · intro H
    suffices hb : ∀ w : List Sensor, 0 < w.length → Mean w d →
        J w - w.length * C d ≤ r d + c * Real.sqrt (w.length * D w d) from
      ((sharp_constants hd h1 _ c).mp hb).2
    intro w hn hm
    have hu : fr d w.length - 1 ≤ w.length * C d + r d := flip_cap hd.le h1.le _
    linarith only [hu, H w hn hm]
  · intro hc w _ hm
    exact (exact_flip hd h1 hm hcut).1.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))

/-- The review's sufficient cutoff is contained in the larger range. -/
theorem review_cutoff (hcut : Real.sqrt 2 - 1 ≤ d) (h1 : d < 1) :
    3 ≤ 8*d + d^2 - 2*d^3 := by
  apply cutoff_of_three_eighths _ h1
  have h : (11:ℝ)/8 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

private theorem singleton_flip (hd : 0 ≤ d) (h1 : d ≤ 1) :
    let s := sensor (flip d hd h1)
    tv s = d ∧ cost s = C d ∧ J [s] = d := by
  obtain ⟨hm, hz, hj⟩ := flip_witness hd h1 1
  have ht := tangent (List.replicate 1 (sensor (flip d hd h1))) hd
  rw [show tally tv _ = _ from hm, sub_self, mul_zero, add_zero, hz, add_zero] at ht
  rw [fr_one hd h1] at hj
  simp only [Mean, replicated, List.length_replicate, Nat.cast_one, one_mul] at hm ht
  exact ⟨hm, ht, hj⟩

private theorem small_scale (hd : 0 < d) (hs : d ≤ 1/100) :
    Real.sqrt (d / p d) * Real.sqrt (2 * (4*d^2 / ((1+d)*(1+2*d)))) < d*((1-d)/2) := by
  have hq : 0 < d*((1-d)/2) := mul_pos hd (by linarith)
  rw [← Real.sqrt_mul (div_pos hd (p_pos hd)).le, Real.sqrt_lt' hq]
  have ha : 64*d < (1-d)^2 * ((1+d)^2 * (1+2*d)) := by
    calc
      64*d < (1-d)^2 := by nlinarith
      _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _)
        (one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith))
  have he : d / p d * (2 * (4*d^2 / ((1+d)*(1+2*d)))) =
      16*d^3 / ((1+d)^2 * (1+2*d)) := by
    unfold p
    field_simp
    ring
  rw [he, div_lt_iff (by positivity)]
  linarith only [mul_lt_mul_of_pos_left ha (sq_pos_of_pos hd)]

/-- The two flips with variations 0 and 2d refute the exact-remainder
substitution on an interval of means, including the review's example. -/
theorem small_mean_obstruction (hd : 0 < d) (hs : d ≤ 1/100) :
    ∃ w : List Sensor, w.length = 2 ∧ Mean w d ∧ J w = 2*d ∧
      D w d = 4*d^2 / ((1+d)*(1+2*d)) ∧
      Real.sqrt (d / p d) * Real.sqrt (w.length * D w d) <
        J w - (fr d w.length - 1) := by
  have ht : 0 ≤ 2*d := by positivity
  have ht1 : 2*d ≤ 1 := by linarith
  let s := sensor (flip 0 le_rfl zero_le_one)
  let t := sensor (flip (2*d) ht ht1)
  obtain ⟨hs0, hc0, _⟩ := singleton_flip (d := 0) le_rfl zero_le_one
  obtain ⟨hs2, hc2, hj2⟩ := singleton_flip ht ht1
  have hm : Mean [s,t] d := by
    simp [Mean, s, t, hs0, hs2]
  have hj : J [s,t] = 2*d := by
    have heq (z : s.Z) : s.dev.a z = 0 ∨ s.dev.b z ≤ s.dev.a z := by
      right
      simp [s, sensor, flip]
    rw [prepend _ _ heq, hs0, hj2, zero_add]
  have hD : D [s,t] d = 4*d^2 / ((1+d)*(1+2*d)) := by
    have h := tangent [s,t] hd.le
    rw [show tally tv _ = _ from hm, sub_self, mul_zero, add_zero] at h
    simp only [tally_cons, tally_nil, add_zero, hc0, hc2, List.length_cons,
      List.length_nil, Nat.cast_succ, Nat.cast_zero] at h
    have hcost : C 0 + C (2*d) = 2 * C d + 4*d^2 / ((1+d)*(1+2*d)) := by
      unfold C
      field_simp
      ring
    linarith only [h, hcost]
  refine ⟨[s,t], rfl, hm, hj, hD, ?_⟩
  rw [show [s,t].length = 2 from rfl, Nat.cast_ofNat, hj, hD, fr_two hd (by linarith),
    sub_sub_cancel]
  exact small_scale hd hs

#print axioms comparison_at
#print axioms defect_shift
#print axioms shifted_cauchy
#print axioms shifted_comparison
#print axioms shifted_strict
#print axioms sharp_strict
#print axioms sharp_stability
#print axioms sided_witness
#print axioms flip_witness
#print axioms sharp_constants
#print axioms coefficient_lt
#print axioms uniform_constants
#print axioms residual_difference
#print axioms cutoff_of_three_eighths
#print axioms review_cutoff
#print axioms exact_flip
#print axioms exact_flip_constants
#print axioms small_mean_obstruction

end Switch.Cut.SharpCoefficient
