import CutKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic overlap and single-site stability for finite cut laws

* `overlap_log` controls the positive overlap at ordered scales.
* `overlap_log_skew` controls both orientations in one signed expression.
* `mid_flip_log` uses this cancellation to compare a device to a flip.
* `dyadic_log_example` and `no_uniform_mid_coefficient` test the contrast
  dependence on a sequence of finite words built by `step`.
-/

noncomputable section
open Finset
namespace Switch.Cut

variable {I J : Type} [Fintype I] [Fintype J]

/- Split an interval at a finite set of levels. No ordering on the sample
   space and no regularity of the two functions are needed. -/
private lemma split_levels {F G : ℝ → ℝ} (levels : Finset ℝ) {l r : ℝ} (hlr : l ≤ r)
    (step_le : ∀ s t, l ≤ s → s ≤ t → t ≤ r →
      (∀ z ∈ levels, z ≤ s ∨ t ≤ z) → F t - F s ≤ G t - G s) :
    F r - F l ≤ G r - G l := by
  induction levels using Finset.induction_on generalizing l r with
  | empty => exact step_le l r le_rfl hlr le_rfl (by simp)
  | @insert z S _ ih =>
    have subinterval : ∀ x y, l ≤ x → x ≤ y → y ≤ r →
        (z ≤ x ∨ y ≤ z) → F y - F x ≤ G y - G x := by
      intro x y hx hxy hy hz
      apply ih hxy
      intro s t hs hst ht gap
      apply step_le s t (hx.trans hs) hst (ht.trans hy)
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hz.imp (fun h => h.trans hs) (fun h => ht.trans h)
      · exact gap u hu
    rcases le_total z l with hz | hz
    · exact subinterval l r le_rfl hlr le_rfl (.inl hz)
    rcases le_total r z with hr | hr
    · exact subinterval l r le_rfl hlr le_rfl (.inr hr)
    linarith [subinterval l z le_rfl hz hr (.inr le_rfl),
      subinterval z r hz hr le_rfl (.inl le_rfl)]

private lemma mapped_increment (w u : I → ℝ) (f G : ℝ → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (h : ∀ s t, l ≤ s → s ≤ t → t ≤ r →
      (f t - f s) * (∑ i, if t ≤ u i then w i else 0) ≤ G t - G s) :
    (∑ i, w i * f (min r (u i))) - (∑ i, w i * f (min l (u i))) ≤ G r - G l := by
  apply split_levels (F := fun t => ∑ i, w i * f (min t (u i))) (univ.image u) hlr
  intro s t hs hst ht gap
  refine le_trans ?_ (h s t hs hst ht)
  rw [← sum_sub_distrib, mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  by_cases hti : t ≤ u i
  · rw [if_pos hti, min_eq_left hti, min_eq_left (hst.trans hti)]
    ring
  · have hi := (gap (u i) (mem_image_of_mem u (mem_univ i))).resolve_right hti
    rw [if_neg hti, min_eq_right hi, min_eq_right (hi.trans hst), mul_zero, sub_self]

/-- A discrete layer comparison. A bound on the weighted *closed* tail
times the interval length suffices to control the change of the capped sum.
The weights need not be normalized. -/
theorem capped_sum_le_increment (w u : I → ℝ) (G : ℝ → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (h : ∀ s t, l ≤ s → s ≤ t → t ≤ r →
      (t - s) * (∑ i, if t ≤ u i then w i else 0) ≤ G t - G s) :
    (∑ i, w i * min r (u i)) - (∑ i, w i * min l (u i)) ≤ G r - G l :=
  mapped_increment w u id G hlr h

/- A level is only used under the endpoint weight. The next two lemmas
   verify that total division on a null record loses no overlap or tail. -/
private def level (p : EndLaw I) (c : ℝ) (i : I) : ℝ := c * p.M i / p.A i

private def tail (p : EndLaw I) (c t : ℝ) : ℝ :=
  ∑ i, if t ≤ level p c i then p.A i else 0

private lemma term_eq (p : EndLaw I) (q : EndLaw J) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (i : I) (j : J) :
    min (b * p.M i * q.A j) (a * p.A i * q.M j) =
      (p.A i * q.A j) * min (level p b i) (level q a j) := by
  have hi := p.prob.nn i
  have hj := q.prob.nn j
  have hmi := hi.trans (p.dom i)
  have hmj := hj.trans (q.dom j)
  rcases hi.eq_or_lt with hi | hi
  · rw [← hi, mul_zero, zero_mul, zero_mul, zero_mul, min_eq_right (by positivity)]
  rcases hj.eq_or_lt with hj | hj
  · rw [← hj, mul_zero, mul_zero, zero_mul, min_eq_left (by positivity)]
  rw [mul_min_of_nonneg _ _ (mul_nonneg hi.le hj.le)]
  unfold level
  congr 1 <;> field_simp <;> ring

private lemma tail_le_one (p : EndLaw I) (c t : ℝ) : tail p c t ≤ 1 := by
  calc
    _ ≤ ∑ i, p.A i := sum_le_sum fun i _ => by split <;> first | exact le_rfl | exact p.prob.nn i
    _ = 1 := p.prob.total

private lemma tail_nonneg (p : EndLaw I) (c t : ℝ) : 0 ≤ tail p c t :=
  sum_nonneg fun i _ => by split <;> first | exact le_rfl | exact p.prob.nn i

private lemma scaled_tail_le {p : EndLaw I} (hp : controlled p) {c t : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) : t * tail p c t ≤ c := by
  have heq : tail p c t = ∑ i, if t / c * p.A i ≤ p.M i then p.A i else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rcases (p.prob.nn i).eq_or_lt with hi | hi
    · simp [← hi]
    simp only [level, le_div_iff hi, div_mul_eq_mul_div, div_le_iff hc, mul_comm c]
  have h := hp (t / c) (div_nonneg ht hc.le)
  rw [← heq, div_mul_eq_mul_div, div_le_iff hc, one_mul] at h
  exact h

private lemma pair_tail (p : EndLaw I) (q : EndLaw J) (a b t : ℝ) :
    (∑ k : I × J, if t ≤ min (level p b k.1) (level q a k.2)
      then p.A k.1 * q.A k.2 else 0) = tail p b t * tail q a t := by
  rw [Fintype.sum_prod_type]
  unfold tail
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : t ≤ level p b i <;> by_cases hj : t ≤ level q a j <;>
    simp [le_min_iff, hi, hj]

private lemma log_increment {s t b m : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hst : s ≤ t) (h : t * m ≤ b) :
    (t - s) * m ≤ b * Real.log t - b * Real.log s := by
  have ht := hs.trans_le hst
  have hl := Real.log_le_sub_one_of_pos (div_pos hs ht)
  rw [Real.log_div hs.ne' ht.ne'] at hl
  calc
    _ ≤ (t - s) * (b / t) :=
      mul_le_mul_of_nonneg_left ((le_div_iff ht).mpr (by rwa [mul_comm])) (sub_nonneg.mpr hst)
    _ = b * (1 - s / t) := by field_simp; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hl hb.le]

private lemma reciprocal_increment {s t c m : ℝ} (hc : 0 ≤ c) (hs : 0 < s)
    (hst : s ≤ t) (h : t ^ 2 * m ≤ c) :
    (t - s) * m ≤ -(c / t) - -(c / s) := by
  have ht := hs.trans_le hst
  calc
    _ ≤ (t - s) * (c / (s * t)) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hst)
      trans c / t ^ 2
      · apply (le_div_iff (pow_pos ht 2)).mpr
        rwa [mul_comm]
      · apply div_le_div_of_nonneg_left hc (mul_pos hs ht)
        rw [sq]
        exact mul_le_mul_of_nonneg_right hst ht.le
    _ = _ := by field_simp; ring

/-- A finite law with tails bounded by b/t up to a and ab/t² beyond a.
The last term records a strictly positive saving for a finite cap T. -/
theorem finite_tail_log_bound (w u : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i ≤ 1)
    {a b T : ℝ} (hb : 0 < b) (hle : b ≤ a) (haT : a ≤ T) (hT : ∀ i, u i ≤ T)
    (hlo : ∀ t, b ≤ t → t ≤ a → t * (∑ i, if t ≤ u i then w i else 0) ≤ b)
    (hhi : ∀ t, a ≤ t → t ≤ T → t ^ 2 * (∑ i, if t ≤ u i then w i else 0) ≤ a * b) :
    (∑ i, w i * u i) ≤ b * (2 + Real.log (a / b)) - a * b / T := by
  have ha := hb.trans_le hle
  have hbase : (∑ i, w i * min b (u i)) ≤ b := by
    calc
      _ ≤ ∑ i, w i * b :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i)
      _ ≤ b := by rw [← sum_mul]; simpa using mul_le_mul_of_nonneg_right hm hb.le
  have hlog := capped_sum_le_increment w u (fun t => b * Real.log t) hle
    (fun s t hs hst ht => log_increment hb (hb.trans_le hs) hst (hlo t (hs.trans hst) ht))
  have hrecip := capped_sum_le_increment w u (fun t => -(a * b / t)) haT
    (fun s t hs hst ht => reciprocal_increment (mul_pos ha hb).le (ha.trans_le hs) hst
      (hhi t (hs.trans hst) ht))
  simp_rw [show ∀ i, min T (u i) = u i from fun i => min_eq_right (hT i),
    mul_div_cancel_left₀ b ha.ne'] at hrecip
  rw [Real.log_div ha.ne' hb.ne']
  dsimp only at hlog
  linarith only [hbase, hlog, hrecip]

/-- Finite support forces strict inequality, including at equal scales. -/
theorem overlap_log_lt {p : EndLaw I} {q : EndLaw J} (hp : controlled p) (hq : controlled q)
    {a b : ℝ} (hb : 0 < b) (hle : b ≤ a) :
    overlap p q a b < b * (2 + Real.log (a / b)) := by
  have ha := hb.trans_le hle
  let w : I × J → ℝ := fun k => p.A k.1 * q.A k.2
  let u : I × J → ℝ := fun k => min (level p b k.1) (level q a k.2)
  have hw : ∀ k, 0 ≤ w k := fun k => mul_nonneg (p.prob.nn k.1) (q.prob.nn k.2)
  have hm : ∑ k, w k ≤ 1 := by
    dsimp only [w]
    rw [Fintype.sum_prod_type]
    simp [← mul_sum, q.prob.total, p.prob.total]
  obtain ⟨R, hR⟩ := (Set.finite_range u).bddAbove
  have hu : ∀ k, u k ≤ max a R := fun k => (hR (Set.mem_range_self k)).trans (le_max_right _ _)
  have hsum : overlap p q a b = ∑ k, w k * u k := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => term_eq p q ha.le hb.le i j
  rw [hsum]
  refine lt_of_le_of_lt (finite_tail_log_bound w u hw hm hb hle (le_max_left a R) hu ?_ ?_)
    (sub_lt_self _ (div_pos (mul_pos ha hb) (ha.trans_le (le_max_left _ _))))
  · intro t ht _
    dsimp only [w, u]
    rw [pair_tail, ← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg (hb.le.trans ht) (tail_nonneg p b t))
      (tail_le_one q a t)).trans (scaled_tail_le hp hb (hb.le.trans ht))
  · intro t ht _
    have ht0 := ha.le.trans ht
    dsimp only [w, u]
    rw [pair_tail, sq, mul_mul_mul_comm, mul_comm a b]
    exact mul_le_mul (scaled_tail_le hp hb ht0) (scaled_tail_le hq ha ht0)
      (mul_nonneg ht0 (tail_nonneg q a t)) hb.le

/-- For b ≤ a the smaller scale multiplies the entire logarithmic bound. -/
theorem overlap_log {p : EndLaw I} {q : EndLaw J} (hp : controlled p) (hq : controlled q)
    {a b : ℝ} (hb : 0 < b) (hle : b ≤ a) :
    overlap p q a b ≤ b * (2 + Real.log (a / b)) :=
  (overlap_log_lt hp hq hb hle).le

/-! ## The signed difference of the two orientations

Bounding each orientation separately discards information. At fixed right
level y the signed difference is an increment of the left capped sum. -/

private def cap (p : EndLaw I) (t : ℝ) : ℝ :=
  ∑ i, p.A i * min t (level p 1 i)

private lemma slice_eq (p : EndLaw I) (q : EndLaw J) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    overlap p q a b = ∑ j, q.A j * (b * cap p (a * level q 1 j / b)) := by
  unfold overlap
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold cap
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [term_eq p q ha hb.le, mul_left_comm b (p.A i),
    mul_min_of_nonneg _ _ hb.le, mul_div_cancel₀ _ hb.ne', min_comm]
  have scale : ∀ {K : Type} [Fintype K] (v : EndLaw K) (c : ℝ) (k : K),
      c * level v 1 k = level v c k := by
    intros
    unfold level
    rw [one_mul, ← mul_div_assoc]
  rw [scale, scale, ← mul_assoc, mul_comm (q.A j)]

private lemma cap_short (p : EndLaw I) {s t : ℝ} (hst : s ≤ t) :
    cap p t - cap p s ≤ t - s := by
  apply capped_sum_le_increment p.A (level p 1) id hst
  intro x y _ hxy _
  exact mul_le_of_le_one_right (sub_nonneg.mpr hxy) (tail_le_one p 1 y)

private lemma cap_long {p : EndLaw I} (hp : controlled p) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) : cap p t - cap p s ≤ Real.log t - Real.log s := by
  apply capped_sum_le_increment p.A (level p 1) Real.log hst
  intro x y hx hxy _
  simpa only [one_mul] using log_increment zero_lt_one (hs.trans_le hx) hxy
    (scaled_tail_le hp zero_lt_one (hs.le.trans (hx.trans hxy)))

/- After capping the left law, only this function of min(r,y) depends on
   the right level y. The constant term is r * (1 + log r). -/
private def profile (r y : ℝ) := r * Real.log y - y

private lemma slice_upper {p : EndLaw I} (hp : controlled p) {r y : ℝ}
    (hr : 1 ≤ r) (hy : 1 ≤ y) :
    r * (cap p (r * y) - cap p (y / r)) ≤
      r * (1 + Real.log r) + profile r (min r y) := by
  have hr0 := zero_lt_one.trans_le hr
  have hy0 := zero_lt_one.trans_le hy
  have ht := one_le_mul_of_one_le_of_one_le hr hy
  unfold profile
  rcases le_total y r with h | h
  · have h₁ := cap_short p ((div_le_one hr0).mpr h)
    have h₂ := cap_long hp zero_lt_one ht
    rw [Real.log_one, Real.log_mul hr0.ne' hy0.ne'] at h₂
    rw [min_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hr0.le, mul_div_cancel₀ y hr0.ne']
  · have h₁ := cap_long hp (div_pos hy0 hr0)
      ((div_le_self hy0.le hr).trans (le_mul_of_one_le_left hy0.le hr))
    rw [Real.log_div hy0.ne' hr0.ne', Real.log_mul hr0.ne' hy0.ne'] at h₁
    rw [min_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left h₁ hr0.le]

/-- On [s,t] the integral of 1/x lies below its trapezoid. -/
private lemma log_trapezoid {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    2 * (Real.log t - Real.log s) ≤ t / s - s / t := by
  have ht := hs.trans_le hst
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg ((one_le_div hs).mpr hst))
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos ht hs), inv_div,
    Real.log_div ht.ne' hs.ne'] at h
  linarith only [h]

/- The comparison function is -r/t - log t. To check its increment,
   multiply by t and split (r+t) * log(t/s) into pieces with coefficients
   r-t and 2t. Use the tangent bound on the first and the trapezoid on the second. -/
private lemma profile_increment {r s t m : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (htr : t ≤ r) (hm : t * m ≤ 1) :
    (profile r t - profile r s) * m ≤
      (-(r / t) - Real.log t) - (-(r / s) - Real.log s) := by
  have ht := hs.trans_le hst
  have hlog := Real.log_le_log hs hst
  have h₁ := log_increment ht hs hst (m := 1) (mul_one t).le
  have hpos : 0 ≤ profile r t - profile r s := by
    unfold profile
    linarith only [h₁, mul_nonneg (sub_nonneg.mpr htr) (sub_nonneg.mpr hlog)]
  have hl := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div ht.ne' hs.ne'] at hl
  have h₂ := add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr htr))
    (mul_le_mul_of_nonneg_left (log_trapezoid hs hst) ht.le)
  apply (mul_le_mul_left ht).mp
  rw [mul_left_comm t]
  refine (mul_le_of_le_one_right hpos hm).trans ?_
  unfold profile
  rw [show t * (-(r / t) - Real.log t - (-(r / s) - Real.log s)) =
    r * (t / s) - r - t * (Real.log t - Real.log s) by field_simp; ring]
  linarith only [h₂, mul_div_cancel₀ s ht.ne']

private lemma profile_mean {q : EndLaw J} (hq : controlled q) {r : ℝ} (hr : 1 ≤ r) :
    (∑ j, q.A j * profile r (min r (level q 1 j))) ≤ r - 2 - Real.log r := by
  have h₀ : (∑ j, q.A j * profile r (min 1 (level q 1 j))) = -1 := by
    calc
      _ = ∑ j, -(q.A j) := by
        refine sum_congr rfl fun j _ => ?_
        rcases (q.prob.nn j).eq_or_lt with hj | hj
        · simp [← hj]
        have hy : 1 ≤ level q 1 j := (le_div_iff hj).mpr (by simpa using q.dom j)
        simp [min_eq_left hy, profile]
      _ = _ := by rw [sum_neg_distrib, q.prob.total]
  have h := mapped_increment q.A (level q 1) (profile r)
    (fun x => -(r / x) - Real.log x) hr (fun s t hs hst ht =>
      profile_increment (zero_lt_one.trans_le hs) hst ht
        (scaled_tail_le hq zero_lt_one (zero_le_one.trans (hs.trans hst))))
  dsimp only at h
  rw [h₀, div_self (zero_lt_one.trans_le hr).ne', div_one, Real.log_one] at h
  linarith only [h]

/-- A joint bound on the two orientations. Applying the unsigned estimate
to the positive term alone would lose a factor at small contrast. -/
theorem overlap_log_skew {p : EndLaw I} {q : EndLaw J} (hp : controlled p) (hq : controlled q)
    {r : ℝ} (hr : 1 ≤ r) :
    r * overlap p q r 1 - overlap p q 1 r ≤ (r - 1) * (2 + Real.log r) := by
  have hr0 := zero_lt_one.trans_le hr
  rw [slice_eq p q hr0.le zero_lt_one, slice_eq p q zero_le_one hr0, mul_sum,
    ← sum_sub_distrib]
  calc
    _ ≤ ∑ j, q.A j * (r * (1 + Real.log r) + profile r (min r (level q 1 j))) := by
      refine sum_le_sum fun j _ => ?_
      rcases (q.prob.nn j).eq_or_lt with hj | hj
      · simp [← hj]
      have hy : 1 ≤ level q 1 j := (le_div_iff hj).mpr (by simpa using q.dom j)
      simp only [div_one, one_mul]
      linarith only [mul_le_mul_of_nonneg_left (slice_upper hp hr hy) hj.le]
    _ ≤ _ := by
      simp_rw [mul_add (q.A _), sum_add_distrib, ← sum_mul, q.prob.total]
      linarith only [profile_mean hq hr]

/-! ## Stability for an arbitrary device

Interpolate at (r,1) and (1,r) by a linear form L*a + R*b. Summing
this form over a device gives exactly L+R by row normalization. -/

private lemma swap_overlap (p : EndLaw I) (q : EndLaw J) (a b : ℝ) :
    overlap q p b a = overlap p q a b := by
  unfold overlap
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [min_comm, mul_right_comm b, mul_right_comm a]

private lemma scale_overlap (p : EndLaw I) (q : EndLaw J) (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    overlap p q (c * a) (c * b) = c * overlap p q a b := by
  unfold overlap
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_min_of_nonneg _ _ hc]
  simp only [mul_assoc]

private lemma mono_overlap (p : EndLaw I) (q : EndLaw J) {a b c d : ℝ}
    (hac : a ≤ c) (hbd : b ≤ d) : overlap p q a b ≤ overlap p q c d := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hi := p.prob.nn i
  have hj := q.prob.nn j
  exact min_le_min
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbd (hi.trans (p.dom i))) hj)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hac hi) (hj.trans (q.dom j)))

/- For r > 1 the interpolation system has determinant r²-1. The signed
   bound controls the numerator of each coefficient by (r-1) * (2 + log r).
   At r = 1 take equal coefficients. -/
private lemma fit_coefficients {p : EndLaw I} {q : EndLaw J}
    (hp : controlled p) (hq : controlled q) {r : ℝ} (hr : 1 ≤ r) :
    ∃ L R : ℝ, overlap p q r 1 = r * L + R ∧ overlap p q 1 r = r * R + L ∧
      L ≤ (2 + Real.log r) / (r + 1) ∧ R ≤ (2 + Real.log r) / (r + 1) := by
  rcases hr.eq_or_lt with h | h
  · subst r
    have h₁ := overlap_log hp hq zero_lt_one (le_refl 1)
    refine ⟨overlap p q 1 1 / 2, overlap p q 1 1 / 2, ?_, ?_, ?_, ?_⟩ <;>
      simp only [div_one, mul_one, one_mul, Real.log_one, one_add_one_eq_two] at * <;> linarith
  have h₁ := overlap_log_skew hp hq h.le
  have h₂ := overlap_log_skew hq hp h.le
  rw [swap_overlap p q, swap_overlap p q] at h₂
  have hp1 : 0 < r + 1 := by linarith
  have hm1 : 0 < r - 1 := sub_pos.mpr h
  have hd := mul_pos hm1 hp1
  let P := overlap p q r 1
  let N := overlap p q 1 r
  have bound : ∀ x : ℝ, x ≤ (r - 1) * (2 + Real.log r) →
      x / ((r - 1) * (r + 1)) ≤ (2 + Real.log r) / (r + 1) := by
    intro x hx
    apply (div_le_iff hd).mpr
    rw [mul_left_comm, div_mul_cancel₀ _ hp1.ne']
    exact hx
  refine ⟨(r * P - N) / ((r - 1) * (r + 1)), (r * N - P) / ((r - 1) * (r + 1)),
    ?_, ?_, bound _ h₁, bound _ h₂⟩ <;>
    dsimp only [P, N] <;> field_simp <;> ring

/-- Compare with the ray through (r,1) at the same first or second coordinate. -/
private lemma fit_error (p : EndLaw I) (q : EndLaw J) {r L R M a b : ℝ}
    (hr : 1 ≤ r) (hf : overlap p q r 1 = r * L + R)
    (hL : L ≤ M) (hR : R ≤ M) (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |overlap p q a b - (a * L + b * R)| ≤ |a - r * b| * M := by
  have hr0 := zero_lt_one.trans_le hr
  have hx : overlap p q a (a / r) = a / r * (r * L + R) := by
    rw [← hf, ← scale_overlap _ _ _ _ (div_nonneg ha hr0.le), mul_one, div_mul_cancel₀ _ hr0.ne']
  have hy : overlap p q (r * b) b = b * (r * L + R) := by
    rw [← hf, ← scale_overlap _ _ _ _ hb, mul_one, mul_comm b]
  have hrM := hR.trans (le_mul_of_one_le_left hM hr)
  rw [abs_le]
  rcases le_total (r * b) a with h | h
  · have h' : b ≤ a / r := (le_div_iff hr0).mpr (by rwa [mul_comm])
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor
    · have he := mono_overlap p q h (le_refl b)
      rw [hy] at he
      linarith only [he, mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr h)]
    · have he := mono_overlap p q (le_refl a) h'
      rw [hx] at he
      have he' := mul_le_mul_of_nonneg_left hrM (sub_nonneg.mpr h')
      rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hr0.ne'] at he
      rw [sub_mul _ _ (r * M), ← mul_assoc (a / r), div_mul_cancel₀ _ hr0.ne'] at he'
      linarith only [he, he']
  · have h' : a / r ≤ b := (div_le_iff hr0).mpr (by rwa [mul_comm])
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor
    · have he := mono_overlap p q (le_refl a) h'
      rw [hx] at he
      have he' := mul_le_mul_of_nonneg_left hrM (sub_nonneg.mpr h')
      rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hr0.ne'] at he
      rw [sub_mul _ _ (r * M), ← mul_assoc (a / r), div_mul_cancel₀ _ hr0.ne'] at he'
      linarith only [he, he']
    · have he := mono_overlap p q h (le_refl b)
      rw [hy] at he
      linarith only [he, mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr h)]

/- The distance to the closer ray, divided by r+1, is exactly the
   contribution to deviation. A common null output has zero weight. -/
private lemma deviation_eq {a b d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : b ≤ a)
    (hr : 1 ≤ r) (hd : 1 + d = r * (1 - d)) :
    (a + b) / 2 * |(|a - b| / (a + b)) - d| = |a - r * b| / (r + 1) := by
  have hpos : 0 < r + 1 := by linarith
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  rw [abs_of_nonneg (sub_nonneg.mpr hle), ← abs_of_pos (half_pos h), ← abs_mul,
    ← abs_of_pos hpos, ← abs_div]
  congr 1
  rw [div_mul_eq_mul_div, mul_sub, mul_div_cancel₀ _ h.ne']
  field_simp
  have he := congrArg (fun z => (a + b) * z) hd
  dsimp only at he
  linarith only [he]

private lemma fit_device {Z : Type} [Fintype Z] (p : EndLaw I) (q : EndLaw J) (e : Device Z)
    {d r L R : ℝ} (hr : 1 ≤ r) (hd : 1 + d = r * (1 - d))
    (hp : overlap p q r 1 = r * L + R) (hn : overlap p q 1 r = r * R + L)
    (hL : L ≤ (2 + Real.log r) / (r + 1)) (hR : R ≤ (2 + Real.log r) / (r + 1)) :
    |(∑ z, overlap p q (e.a z) (e.b z)) - (L + R)| ≤ (2 + Real.log r) * deviation e d := by
  have hM : 0 ≤ (2 + Real.log r) / (r + 1) :=
    div_nonneg (by linarith [Real.log_nonneg hr]) (by linarith)
  have hsum : L + R = ∑ z, (e.a z * L + e.b z * R) := by
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, e.ha.total, e.hb.total, one_mul, one_mul]
  rw [hsum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold deviation mu width
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have ha := e.ha.nn z
  have hb := e.hb.nn z
  rcases le_total (e.b z) (e.a z) with h | h
  · rw [deviation_eq ha hb h hr hd, mul_div_assoc', mul_comm (2 + Real.log r),
      mul_div_assoc]
    exact fit_error p q hr hp hL hR hM ha hb
  · rw [add_comm (e.a z) (e.b z), abs_sub_comm (e.a z), deviation_eq hb ha h hr hd,
      mul_div_assoc', mul_comm (2 + Real.log r), mul_div_assoc, add_comm (e.a z * L),
      ← swap_overlap p q]
    rw [← swap_overlap p q] at hn
    exact fit_error q p hr hn hR hL hM hb ha

private lemma flip_sum (p : EndLaw I) (q : EndLaw J) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    (∑ z, overlap p q ((flip d hd hd1).a z) ((flip d hd hd1).b z)) =
      overlap p q ((1 + d) / 2) ((1 - d) / 2) +
      overlap p q ((1 - d) / 2) ((1 + d) / 2) := by
  simp only [flip, Fintype.sum_bool, Repeat.bern, Bool.false_eq_true, ↓reduceIte]
  rw [show 1 - (1 + d) / 2 = (1 - d) / 2 by ring,
      show 1 - (1 - d) / 2 = (1 + d) / 2 by ring]

private lemma flip_scaled (p : EndLaw I) (q : EndLaw J) {d r : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (he : 1 + d = r * (1 - d)) :
    (∑ z, overlap p q ((flip d hd hd1).a z) ((flip d hd hd1).b z)) =
      (1 - d) / 2 * (overlap p q r 1 + overlap p q 1 r) := by
  have hc : 0 ≤ (1 - d) / 2 := by linarith
  rw [flip_sum, mul_add, ← scale_overlap _ _ _ _ hc, ← scale_overlap _ _ _ _ hc,
    mul_one, show (1 - d) / 2 * r = (1 + d) / 2 by linarith only [he]]

/-- Stability of the full single-site overlap. The same coefficient works
for both signs, arbitrary output alphabets and common or one-sided zeros. -/
theorem device_overlap_log {Z : Type} [Fintype Z] {p : EndLaw I} {q : EndLaw J}
    (hp : controlled p) (hq : controlled q) (e : Device Z) {d : ℝ}
    (hd : 0 ≤ d) (hd1 : d < 1) :
    |(∑ z, overlap p q (e.a z) (e.b z)) -
      (∑ z, overlap p q ((flip d hd hd1.le).a z) ((flip d hd hd1.le).b z))| ≤
      (2 + Real.log ((1 + d) / (1 - d))) * deviation e d := by
  let r := (1 + d) / (1 - d)
  have hr : 1 ≤ r := (one_le_div (sub_pos.mpr hd1)).mpr (by linarith)
  have he : 1 + d = r * (1 - d) := (div_mul_cancel₀ _ (sub_pos.mpr hd1).ne').symm
  obtain ⟨L, R, hP, hN, hL, hR⟩ := fit_coefficients hp hq hr
  have hfit : (1 - d) / 2 * (overlap p q r 1 + overlap p q 1 r) = L + R := by
    rw [hP, hN]
    calc
      _ = ((1 - d) + r * (1 - d)) / 2 * (L + R) := by ring
      _ = _ := by rw [← he]; ring
  rw [flip_scaled p q hd hd1.le he, hfit]
  exact fit_device p q e hr he hP hN hL hR

/-- Local change in the cut cost, uniform in both surrounding words. -/
theorem mid_flip_log {Z : Type} [Fintype Z] {p : EndLaw I} {q : EndLaw J}
    (hp : controlled p) (hq : controlled q) (e : Device Z) {d : ℝ}
    (hd : 0 ≤ d) (hd1 : d < 1) :
    |mid p q e - mid p q (flip d hd hd1.le)| ≤
      (2 + Real.log ((1 + d) / (1 - d))) * deviation e d := by
  unfold mid
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact device_overlap_log hp hq e hd hd1

/-- Singular multipliers give exactly zero, even for singular record laws. -/
theorem overlap_of_zero_scale (p : EndLaw I) (q : EndLaw J) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a = 0 ∨ b = 0) : overlap p q a b = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have hi := p.prob.nn i
  have hj := q.prob.nn j
  have hmi := hi.trans (p.dom i)
  have hmj := hj.trans (q.dom j)
  rcases h with h | h
  · rw [h, zero_mul, zero_mul, min_eq_right (by positivity)]
  · rw [h, zero_mul, zero_mul, min_eq_left (by positivity)]

/-! ## A family ruling out a constant independent of the contrast

Each step draws a fair bit in the first row and a deterministic true bit
in the second. The right word is empty. -/

/-- One step in the dyadic family. -/
def dyadicTest : Device Bool where
  a := fun _ => 1/2
  b := fun z => if z then 1 else 0
  ha := ⟨fun _ => by norm_num, by norm_num [Fintype.sum_bool]⟩
  hb := ⟨fun z => by cases z <;> simp, by simp [Fintype.sum_bool]⟩

def DyadicRecord : ℕ → Type
  | 0 => Unit
  | n + 1 => DyadicRecord n × Bool

instance dyadicFintype : (n : ℕ) → Fintype (DyadicRecord n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI := dyadicFintype n
    inferInstanceAs (Fintype (DyadicRecord n × Bool))

def dyadicLaw : (n : ℕ) → EndLaw (DyadicRecord n)
  | 0 => empty
  | n + 1 => step (dyadicLaw n) dyadicTest

private lemma small_level (p : EndLaw I) {t : ℝ} (ht1 : t ≤ 1) :
    t * (∑ i, if t * p.A i ≤ p.M i then p.A i else 0) ≤ 1 := by
  have h : ∀ i, t * p.A i ≤ p.M i := fun i =>
    (mul_le_of_le_one_left (p.prob.nn i) ht1).trans (p.dom i)
  simp only [if_pos (h _), p.prob.total, mul_one, ht1]

private lemma empty_bound : controlled empty := by
  intro t _
  by_cases h : t ≤ 1
  · exact small_level empty h
  simp [empty, h]

/- Under the first row, a true bit doubles M/A and a false bit resets it
   to one. Work with the raw masses to avoid any support convention. -/
private lemma dyadic_true (p : EndLaw I) (i : I) :
    (step p dyadicTest).M (i,true) = p.M i := by
  have h := (half_le_self (p.prob.nn i)).trans (p.dom i)
  simp [step, dyadicTest, ← div_eq_mul_inv, max_eq_left h]

private lemma dyadic_false (p : EndLaw I) (i : I) :
    (step p dyadicTest).M (i,false) = p.A i / 2 := by
  have h := div_nonneg (p.prob.nn i) (by norm_num : (0 : ℝ) ≤ 2)
  simp [step, dyadicTest, ← div_eq_mul_inv, max_eq_right h]

private lemma dyadic_step_bound {p : EndLaw I} (hp : controlled p) :
    controlled (step p dyadicTest) := by
  intro t _
  rcases le_or_lt t 1 with h | h
  · exact small_level _ h
  have hfalse : ∀ i, (if t * (p.A i / 2) ≤ p.A i / 2 then p.A i / 2 else 0) = 0 := by
    intro i
    split
    · rcases (p.prob.nn i).eq_or_lt with hi | hi
      · rw [← hi, zero_div]
      · nlinarith
    · rfl
  have hA : ∀ (i : I) (z : Bool), (step p dyadicTest).A (i,z) = p.A i / 2 := by
    intros
    simp [step, dyadicTest, ← div_eq_mul_inv]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hA, dyadic_true, dyadic_false, hfalse, add_zero]
  have hsum : ∀ i, (if t * (p.A i / 2) ≤ p.M i then p.A i / 2 else 0) =
      (if t / 2 * p.A i ≤ p.M i then p.A i else 0) / 2 := by
    intro i
    rw [show t * (p.A i / 2) = t / 2 * p.A i by ring]
    split <;> simp
  simp_rw [hsum]
  rw [← sum_div, ← mul_div_assoc, ← div_mul_eq_mul_div]
  exact hp (t/2) (by positivity)

private lemma dyadic_properties (n : ℕ) :
    controlled (dyadicLaw n) ∧
    (∀ i, (dyadicLaw n).M i ≤ 2 ^ n * (dyadicLaw n).A i) ∧
    (∑ i, (dyadicLaw n).M i) = 1 + (n : ℝ) / 2 := by
  induction n with
  | zero =>
    refine ⟨empty_bound, ?_, ?_⟩
    · change ∀ i, empty.M i ≤ (2 : ℝ) ^ 0 * empty.A i
      simp [empty]
    · change (∑ i, empty.M i) = _
      simp [empty]
  | succ n ih =>
    let p := dyadicLaw n
    refine ⟨dyadic_step_bound ih.1, ?_, ?_⟩
    · change ∀ i : DyadicRecord n × Bool,
        (step p dyadicTest).M i ≤ (2 : ℝ) ^ (n + 1) * (step p dyadicTest).A i
      rintro ⟨i, z⟩
      have h : p.M i ≤ 2 ^ n * p.A i := ih.2.1 i
      have h' := (half_le_self (p.prob.nn i)).trans (p.dom i)
      change (step p dyadicTest).M (i,z) ≤ (2 : ℝ) ^ (n + 1) * (p.A i * (1 / 2))
      cases z <;> rw [pow_succ] <;> simp only [dyadic_true, dyadic_false] <;>
        linarith only [h, h']
    · change (∑ i : DyadicRecord n × Bool, (step p dyadicTest).M i) = _
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, dyadic_true, dyadic_false, sum_add_distrib, ← sum_div,
        p.prob.total, Nat.cast_succ]
      have h : (∑ i, p.M i) = 1 + (n : ℝ) / 2 := ih.2.2
      linarith only [h]

/-- An asymmetric binary test of variation d. -/
def edgeTest (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : Device Bool where
  a := fun z => if z then 1 - d else d
  b := fun z => if z then 1 else 0
  ha := ⟨fun z => by cases z <;> simp [hd, hd1], by simp [Fintype.sum_bool]⟩
  hb := ⟨fun z => by cases z <;> simp, by simp [Fintype.sum_bool]⟩

private lemma edge_stats {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    variation (edgeTest d hd.le hd1.le) = d ∧
    deviation (edgeTest d hd.le hd1.le) d = d * (1 - d) := by
  have h2 : 0 < 1 - d + 1 := by linarith
  have h : d / (1 - d + 1) ≤ d := div_le_self hd.le (by linarith)
  simp only [variation, deviation, mu, width, edgeTest, Fintype.sum_bool, Bool.false_eq_true,
    ↓reduceIte, sub_right_comm 1 d 1, sub_self, zero_sub, abs_neg, abs_of_pos hd,
    sub_zero, add_zero, div_self hd.ne', abs_of_nonpos (sub_nonpos.mpr h),
    abs_of_pos (sub_pos.mpr hd1)]
  constructor <;> field_simp <;> ring

private lemma against_empty (p : EndLaw I) (a b : ℝ) :
    overlap p empty a b = ∑ i, min (b * p.M i) (a * p.A i) := by
  simp [overlap, empty]

private lemma edge_sum (p : EndLaw I) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    (∑ z, overlap p empty ((edgeTest d hd hd1).a z) ((edgeTest d hd hd1).b z)) = 1 - d := by
  simp only [Fintype.sum_bool, edgeTest, Bool.false_eq_true, ↓reduceIte]
  rw [overlap_of_zero_scale p empty hd le_rfl (.inr rfl), add_zero, against_empty]
  have h : ∀ i, (1 - d) * p.A i ≤ p.M i := fun i =>
    (mul_le_of_le_one_left (p.prob.nn i) (by linarith)).trans (p.dom i)
  simp only [one_mul, min_eq_right (h _), ← mul_sum, p.prob.total, mul_one]

private lemma dyadic_pair (n : ℕ) :
    overlap (dyadicLaw n) empty (2 ^ n) 1 = 1 + (n : ℝ) / 2 ∧
    overlap (dyadicLaw n) empty 1 (2 ^ n) = 1 := by
  obtain ⟨_, hM, hs⟩ := dyadic_properties n
  have h : ∀ i, (dyadicLaw n).A i ≤ 2 ^ n * (dyadicLaw n).M i := fun i =>
    ((dyadicLaw n).dom i).trans (le_mul_of_one_le_left
      (((dyadicLaw n).prob.nn i).trans ((dyadicLaw n).dom i))
      (one_le_pow_of_one_le (by norm_num) n))
  simp only [against_empty, one_mul, min_eq_left (hM _), min_eq_right (h _), hs,
    (dyadicLaw n).prob.total, and_self]

/-- Exact values for a family of actual words. Both central tests have
variation d. The overlap scale ratio is 2^n and the cost gap divided by
the deviation is n/(4d). -/
theorem dyadic_log_example (n : ℕ) (hn : n ≠ 0) :
    controlled (dyadicLaw n) ∧ controlled empty ∧
    overlap (dyadicLaw n) empty (2 ^ n) 1 = 1 + (n : ℝ) / 2 ∧
    ∃ (d : ℝ) (hd : 0 < d) (hd1 : d < 1),
      Real.log ((1 + d) / (1 - d)) = n * Real.log 2 ∧
      variation (edgeTest d hd.le hd1.le) = d ∧
      variation (flip d hd.le hd1.le) = d ∧
      deviation (edgeTest d hd.le hd1.le) d = d * (1 - d) ∧
      |mid (dyadicLaw n) empty (edgeTest d hd.le hd1.le) -
        mid (dyadicLaw n) empty (flip d hd.le hd1.le)| = (n : ℝ) / 4 * (1 - d) := by
  let r := (2 : ℝ) ^ n
  have hr : 1 < r := one_lt_pow (by norm_num) hn
  let d := (r - 1) / (r + 1)
  have hr1 : 0 < r + 1 := by linarith
  have hd : 0 < d := div_pos (sub_pos.mpr hr) hr1
  have hd1 : d < 1 := (div_lt_one hr1).mpr (by linarith)
  have he : 1 + d = r * (1 - d) := by
    have he' : d * (r + 1) = r - 1 := div_mul_cancel₀ _ hr1.ne'
    linarith only [he']
  obtain ⟨hP, hN⟩ := dyadic_pair n
  obtain ⟨hV, hA⟩ := edge_stats hd hd1
  refine ⟨(dyadic_properties n).1, empty_bound, hP, d, hd, hd1, ?_, hV, ?_, hA, ?_⟩
  · rw [he, mul_div_cancel_right₀ _ (sub_pos.mpr hd1).ne']
    exact Real.log_pow _ _
  · simp only [variation, mu, width, flip, Fintype.sum_bool, Repeat.bern, Bool.false_eq_true,
      ↓reduceIte]
    rw [show 1 - (1 + d) / 2 = (1 - d) / 2 by ring,
        show 1 - (1 - d) / 2 = (1 + d) / 2 by ring,
        show (1 + d) / 2 + (1 - d) / 2 = 1 by ring,
        show (1 - d) / 2 + (1 + d) / 2 = 1 by ring,
        show (1 + d) / 2 - (1 - d) / 2 = d by ring,
        show (1 - d) / 2 - (1 + d) / 2 = -d by ring, abs_neg, abs_of_pos hd]
    ring
  · unfold mid
    rw [sub_sub_sub_cancel_left, edge_sum, flip_scaled _ _ _ _ he, hP, hN]
    have hgap : (1 - d) / 2 * (1 + (n : ℝ) / 2 + 1) - (1 - d) =
        (n : ℝ) / 4 * (1 - d) := by ring
    rw [hgap, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hd1.le))]

/-- No finite coefficient independent of d works, even for equal variation
at the changed site, binary devices and an empty right word. -/
theorem no_uniform_mid_coefficient (K : ℝ) :
    ∃ (n : ℕ) (d : ℝ) (hd : 0 < d) (hd1 : d < 1),
      controlled (dyadicLaw n) ∧ controlled empty ∧
      variation (edgeTest d hd.le hd1.le) = variation (flip d hd.le hd1.le) ∧
      K * deviation (edgeTest d hd.le hd1.le) d <
        |mid (dyadicLaw n) empty (edgeTest d hd.le hd1.le) -
          mid (dyadicLaw n) empty (flip d hd.le hd1.le)| := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * max K 0)
  have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  obtain ⟨hp, hq, _, d, hd, hd1, _, hV, hF, hA, hgap⟩ :=
    dyadic_log_example n (by intro h; rw [h] at hn0; norm_num at hn0)
  refine ⟨n, d, hd, hd1, hp, hq, hV.trans hF.symm, ?_⟩
  rw [hgap, hA, ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (sub_pos.mpr hd1)
  have hkd := mul_le_mul_of_nonneg_right (le_max_left K 0) hd.le
  exact hkd.trans_lt ((mul_le_of_le_one_right (le_max_right K 0) hd1.le).trans_lt
    (by linarith only [hn]))

end Switch.Cut

#print axioms Switch.Cut.capped_sum_le_increment
#print axioms Switch.Cut.finite_tail_log_bound
#print axioms Switch.Cut.overlap_log_lt
#print axioms Switch.Cut.overlap_log
#print axioms Switch.Cut.overlap_log_skew
#print axioms Switch.Cut.device_overlap_log
#print axioms Switch.Cut.mid_flip_log
#print axioms Switch.Cut.overlap_of_zero_scale
#print axioms Switch.Cut.dyadic_log_example
#print axioms Switch.Cut.no_uniform_mid_coefficient
