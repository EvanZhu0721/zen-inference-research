import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Tight purchases on a linear piece of an additive charge

All intervals are real. A chord deficit is left unnormalized so that the
projective change of variable has an exact multiplicative law.
-/

open Set
open scoped BigOperators

set_option autoImplicit false

noncomputable section
namespace Pegaps

variable {a b t x y z : ℝ} {f g : ℝ → ℝ}

/-- The difference between the chord and the function, times the interval length. -/
def bend (f : ℝ → ℝ) (a t b : ℝ) : ℝ :=
  (b - t) * f a + (t - a) * f b - (b - a) * f t

/-- Agreement with one affine function, endpoints included. -/
def IsLine (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ m c : ℝ, ∀ t ∈ Icc a b, f t = m * t + c

theorem bend_nonneg {s : Set ℝ} (hf : ConvexOn ℝ s f)
    (ha : a ∈ s) (hb : b ∈ s) (hat : a < t) (htb : t < b) :
    0 ≤ bend f a t b := by
  have h := hf.slope_mono_adjacent ha hb hat htb
  rw [div_le_div_iff (sub_pos.mpr hat) (sub_pos.mpr htb)] at h
  unfold bend
  linarith only [h]

theorem convex_of_bend {s : Set ℝ} (hs : Convex ℝ s)
    (h : ∀ {a t b}, a ∈ s → b ∈ s → a < t → t < b → 0 ≤ bend f a t b) :
    ConvexOn ℝ s f := by
  apply convexOn_of_slope_mono_adjacent hs
  intro a t b ha hb hat htb
  rw [div_le_div_iff (sub_pos.mpr hat) (sub_pos.mpr htb)]
  have h' := h ha hb hat htb
  unfold bend at h'
  linarith only [h']

theorem IsLine.bend_zero (h : IsLine f a b) {l r : ℝ}
    (hl : l ∈ Icc a b) (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) :
    bend f l t r = 0 := by
  obtain ⟨m, c, e⟩ := h
  unfold bend
  rw [e l hl, e t ht, e r hr]
  ring

theorem line_of_bend (hab : a < b) (h : ∀ t ∈ Ioo a b, bend f a t b = 0) :
    IsLine f a b := by
  let m := (f b - f a) / (b - a)
  have hm : m * (b - a) = f b - f a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  refine ⟨m, f a - m * a, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with he | hl
  · rw [← he]
    ring
  rcases ht.2.eq_or_lt with he | hr
  · rw [he]
    linarith only [hm]
  apply mul_left_cancel₀ (sub_pos.mpr hab).ne'
  have he := h t ⟨hl, hr⟩
  unfold bend at he
  linear_combination -he - (t - a) * hm

theorem IsLine.add (hf : IsLine f a b) (hg : IsLine g a b) :
    IsLine (fun x => f x + g x) a b := by
  obtain ⟨m, c, e⟩ := hf
  obtain ⟨n, d, u⟩ := hg
  refine ⟨m + n, c + d, fun x hx => ?_⟩
  dsimp only
  rw [e x hx, u x hx]
  ring

theorem IsLine.restrict {l r : ℝ} (hf : IsLine f a b) (hl : a ≤ l) (hr : r ≤ b) :
    IsLine f l r := by
  obtain ⟨m, c, e⟩ := hf
  exact ⟨m, c, fun t ht => e t ⟨hl.trans ht.1, ht.2.trans hr⟩⟩

theorem convex_sub_line (hf : ConvexOn ℝ (Icc a b) f) (hg : IsLine g a b) :
    ConvexOn ℝ (Icc a b) (fun t => f t - g t) := by
  apply convex_of_bend (convex_Icc a b)
  intro l t r hl hr hlt htr
  have ht : t ∈ Icc a b := ⟨hl.1.trans hlt.le, htr.le.trans hr.2⟩
  have h := bend_nonneg hf hl hr hlt htr
  have e := hg.bend_zero hl ht hr
  dsimp only [bend] at *
  linarith only [h, e]


/-- The two tests also suffice on a singleton. -/
theorem nonpos_of_ends (hf : ConvexOn ℝ (Icc a b) f) (ha : f a ≤ 0) (hb : f b ≤ 0)
    (ht : t ∈ Icc a b) : f t ≤ 0 := by
  have hab := ht.1.trans ht.2
  apply le_trans _ (max_le ha hb)
  exact hf.le_on_segment (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    (by rw [segment_eq_Icc hab]; exact ht)

/-- A convex function bounded above by zero has no isolated interior maximum. -/
theorem zero_of_touch (hf : ConvexOn ℝ (Icc a b) f) (ha : f a ≤ 0) (hb : f b ≤ 0)
    (hx : x ∈ Ioo a b) (ex : f x = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  intro t ht
  have hab := hx.1.le.trans hx.2.le
  refine le_antisymm (nonpos_of_ends hf ha hb ht) ?_
  rcases lt_trichotomy t x with h | h | h
  · have hbend := bend_nonneg hf ht (right_mem_Icc.mpr hab) h hx.2
    rw [bend, ex, mul_zero, sub_zero] at hbend
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hx.2)
    linarith only [hbend, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) hb]
  · exact le_of_eq (h.symm ▸ ex.symm)
  · have hbend := bend_nonneg hf (left_mem_Icc.mpr hab) ht hx.1 h
    rw [bend, ex, mul_zero, sub_zero] at hbend
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hx.1)
    linarith only [hbend, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) ha]

theorem touch_line (hf : ConvexOn ℝ (Icc a b) f) (hg : IsLine g a b)
    (ha : f a ≤ g a) (hb : f b ≤ g b) (hx : x ∈ Ioo a b) (he : f x = g x) :
    (∀ t ∈ Icc a b, f t = g t) ∧ IsLine f a b := by
  have h : ∀ t ∈ Icc a b, f t = g t := fun t ht =>
    sub_eq_zero.mp (zero_of_touch (convex_sub_line hf hg)
      (sub_nonpos.mpr ha) (sub_nonpos.mpr hb) hx (sub_eq_zero.mpr he) t ht)
  obtain ⟨m, c, e⟩ := hg
  exact ⟨h, m, c, fun t ht => (h t ht).trans (e t ht)⟩

section Mixtures
variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {F : ι → ℝ → ℝ}

def mix (s : Finset ι) (w : ι → ℝ) (F : ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, w i * F i x

theorem bend_mix (s : Finset ι) (w : ι → ℝ) (F : ι → ℝ → ℝ) (a t b : ℝ) :
    bend (mix s w F) a t b = ∑ i ∈ s, w i * bend (F i) a t b := by
  unfold bend mix
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem convex_mix (hw : ∀ i ∈ s, 0 ≤ w i)
    (hF : ∀ i ∈ s, ConvexOn ℝ (Icc a b) (F i)) :
    ConvexOn ℝ (Icc a b) (mix s w F) := by
  apply convex_of_bend (convex_Icc a b)
  intro l t r hl hr hlt htr
  rw [bend_mix]
  exact Finset.sum_nonneg fun i hi =>
    mul_nonneg (hw i hi) (bend_nonneg (hF i hi) hl hr hlt htr)

/-- No cancellation of curvature in a finite positive mixture.
The weights need not sum to one. Only the selected branch must have positive weight. -/
theorem line_of_mix (hab : a < b) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hF : ∀ i ∈ s, ConvexOn ℝ (Icc a b) (F i)) (hm : IsLine (mix s w F) a b)
    {i : ι} (hi : i ∈ s) (hp : 0 < w i) : IsLine (F i) a b := by
  apply line_of_bend hab
  intro t ht
  have hl := left_mem_Icc.mpr hab.le
  have hr := right_mem_Icc.mpr hab.le
  have e := hm.bend_zero hl (Ioo_subset_Icc_self ht) hr
  rw [bend_mix] at e
  have hn : ∀ j ∈ s, 0 ≤ w j * bend (F j) a t b := fun j hj =>
    mul_nonneg (hw j hj) (bend_nonneg (hF j hj) hl hr ht.1 ht.2)
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp e i hi)).resolve_left hp.ne'

theorem touch_mix (hw : ∀ i ∈ s, 0 ≤ w i) (hF : ∀ i ∈ s, ConvexOn ℝ (Icc a b) (F i))
    (hg : IsLine g a b) (ha : mix s w F a ≤ g a) (hb : mix s w F b ≤ g b)
    (hx : x ∈ Ioo a b) (he : mix s w F x = g x) :
    (∀ t ∈ Icc a b, mix s w F t = g t) ∧
    ∀ i ∈ s, 0 < w i → IsLine (F i) a b := by
  obtain ⟨e, hm⟩ := touch_line (convex_mix hw hF) hg ha hb hx he
  exact ⟨e, fun _ hi hp => line_of_mix (hx.1.trans hx.2) hw hF hm hi hp⟩

end Mixtures

/-! ## The posterior change of variable -/

abbrev domain : Set ℝ := Icc (-1) 1
abbrev interior : Set ℝ := Ioo (-1) 1

def scale (y x : ℝ) : ℝ := 1 + x * y
def post (y x : ℝ) : ℝ := (x + y) / scale y x
def perspective (f : ℝ → ℝ) (y x : ℝ) : ℝ := scale y x * f (post y x)

theorem scale_pos (hy : y ∈ interior) (hx : x ∈ domain) : 0 < scale y x := by
  unfold scale
  rcases le_total 0 y with h | h
  · linarith only [hy.2, mul_le_mul_of_nonneg_right hx.1 h]
  · linarith only [hy.1, mul_le_mul_of_nonpos_right hx.2 h]

theorem reply_pos (hy : y ∈ domain) (hx : x ∈ interior) : 0 < scale y x := by
  rw [scale, mul_comm]
  exact scale_pos hx hy

theorem det_pos (hy : y ∈ interior) : 0 < 1 - y ^ 2 := by
  linarith only [mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)]

theorem scaled_post (hy : y ∈ interior) (hx : x ∈ domain) :
    scale y x * post y x = x + y :=
  mul_div_cancel₀ _ (scale_pos hy hx).ne'

theorem post_mem (hy : y ∈ interior) (hx : x ∈ domain) : post y x ∈ domain := by
  constructor
  · apply (le_div_iff (scale_pos hy hx)).mpr
    unfold scale
    linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.1.le)]
  · apply (div_le_iff (scale_pos hy hx)).mpr
    unfold scale
    linarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2.le)]

theorem post_diff (hy : y ∈ interior) (ha : a ∈ domain) (hb : b ∈ domain) :
    scale y a * scale y b * (post y b - post y a) = (b - a) * (1 - y ^ 2) := by
  calc
    _ = scale y a * (scale y b * post y b) - scale y b * (scale y a * post y a) := by ring
    _ = _ := by rw [scaled_post hy hb, scaled_post hy ha]; unfold scale; ring

theorem post_strictMono (hy : y ∈ interior) : StrictMonoOn (post y) domain := by
  intro l hl r hr h
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (mul_pos (scale_pos hy hl) (scale_pos hy hr)).le
  rw [post_diff hy hl hr]
  exact mul_pos (sub_pos.mpr h) (det_pos hy)

theorem post_pole (hy : y ^ 2 = 1) (h : scale y x ≠ 0) : post y x = y := by
  apply (div_eq_iff h).mpr
  unfold scale
  linear_combination -x * hy

theorem polar_line (f : ℝ → ℝ) (hy : y ^ 2 = 1) (a b : ℝ) :
    IsLine (perspective f y) a b := by
  refine ⟨y * f y, f y, fun t _ => ?_⟩
  unfold perspective
  by_cases h : scale y t = 0
  · rw [h, zero_mul]
    unfold scale at h
    linear_combination -f y * h
  · rw [post_pole hy h]
    unfold scale
    ring

theorem interior_or_pole (hy : y ∈ domain) : y ∈ interior ∨ y ^ 2 = 1 := by
  rcases hy.1.eq_or_lt with h | hl
  · right
    rw [← h]
    norm_num
  rcases hy.2.eq_or_lt with h | hr
  · right
    rw [h]
    norm_num
  exact Or.inl ⟨hl, hr⟩

theorem post_mono (hy : y ∈ domain) : MonotoneOn (post y) interior := by
  intro l hl r hr h
  rcases interior_or_pole hy with hi | hp
  · exact (post_strictMono hi).monotoneOn
      (Ioo_subset_Icc_self hl) (Ioo_subset_Icc_self hr) h
  · rw [post_pole hp (reply_pos hy hl).ne', post_pole hp (reply_pos hy hr).ne']

/-- The three-point identity does not need convexity, differentiability or an ordering
of the three points. It transfers strict as well as weak chord inequalities. -/
theorem bend_perspective (f : ℝ → ℝ) (hy : y ∈ interior)
    (ha : a ∈ domain) (ht : t ∈ domain) (hb : b ∈ domain) :
    (1 - y ^ 2) * bend (perspective f y) a t b =
      scale y a * scale y t * scale y b * bend f (post y a) (post y t) (post y b) := by
  unfold bend perspective
  linear_combination
    -scale y a * f (post y a) * post_diff hy ht hb
    - scale y b * f (post y b) * post_diff hy ha ht
    + scale y t * f (post y t) * post_diff hy ha hb

theorem perspective_bend_nonneg (hf : ConvexOn ℝ domain f) (hy : y ∈ domain)
    (ha : a ∈ domain) (hb : b ∈ domain) (hat : a < t) (htb : t < b) :
    0 ≤ bend (perspective f y) a t b := by
  have ht : t ∈ domain := ⟨ha.1.trans hat.le, htb.le.trans hb.2⟩
  rcases interior_or_pole hy with hi | hp
  · apply nonneg_of_mul_nonneg_right _ (det_pos hi)
    rw [bend_perspective f hi ha ht hb]
    exact mul_nonneg (mul_pos (mul_pos (scale_pos hi ha) (scale_pos hi ht))
      (scale_pos hi hb)).le (bend_nonneg hf (post_mem hi ha) (post_mem hi hb)
        (post_strictMono hi ha ht hat) (post_strictMono hi ht hb htb))
  · exact le_of_eq ((polar_line f hp (-1) 1).bend_zero ha ht hb).symm

theorem perspective_convex (hf : ConvexOn ℝ domain f) (hy : y ∈ domain) :
    ConvexOn ℝ domain (perspective f y) :=
  convex_of_bend (convex_Icc _ _) (fun ha hb hat htb =>
    perspective_bend_nonneg hf hy ha hb hat htb)

theorem neg_interior (hy : y ∈ interior) : -y ∈ interior :=
  ⟨by linarith only [hy.2], by linarith only [hy.1]⟩

theorem post_inverse (hy : y ∈ interior) (hx : x ∈ domain) :
    post (-y) (post y x) = x := by
  apply (div_eq_iff (scale_pos (neg_interior hy) (post_mem hy hx)).ne').mpr
  have e := scaled_post hy hx
  unfold scale at e ⊢
  linear_combination e

/-- A linear perspective forces the original potential to be linear on the
entire image, even between any sampled posteriors. -/
theorem line_on_image (hy : y ∈ interior) (ha : a ∈ domain) (hb : b ∈ domain)
    (hab : a < b) (h : IsLine (perspective f y) a b) :
    IsLine f (post y a) (post y b) := by
  apply line_of_bend (post_strictMono hy ha hb hab)
  intro u hu
  have hu' : u ∈ domain :=
    ⟨(post_mem hy ha).1.trans hu.1.le, hu.2.le.trans (post_mem hy hb).2⟩
  have hi := neg_interior hy
  let t := post (-y) u
  have ht : t ∈ domain := post_mem hi hu'
  have ht' : t ∈ Icc a b := by
    have hl := post_strictMono hi (post_mem hy ha) hu' hu.1
    have hr := post_strictMono hi hu' (post_mem hy hb) hu.2
    rw [post_inverse hy ha] at hl
    rw [post_inverse hy hb] at hr
    exact ⟨hl.le, hr.le⟩
  have e : post y t = u := by
    have h' := post_inverse hi hu'
    rw [neg_neg] at h'
    exact h'
  have hzero := h.bend_zero (left_mem_Icc.mpr hab.le) ht' (right_mem_Icc.mpr hab.le)
  have id := bend_perspective f hy ha ht hb
  rw [hzero, mul_zero, e] at id
  exact (mul_eq_zero.mp id.symm).resolve_left
    (mul_pos (mul_pos (scale_pos hy ha) (scale_pos hy ht)) (scale_pos hy hb)).ne'

/-! ## Genuine knots and the exact slope change -/

/-- A secant based at the middle point, usable on either side. -/
def sec (f : ℝ → ℝ) (x z : ℝ) : ℝ := (f z - f x) / (z - x)

theorem sec_perspective (f : ℝ → ℝ) (hy : y ∈ interior) (hx : x ∈ domain)
    (hz : z ∈ domain) (hne : z ≠ x) :
    sec (perspective f y) x z =
      y * f (post y x) + (1 - y ^ 2) / scale y x * sec f (post y x) (post y z) := by
  have hu : post y z ≠ post y x := fun e => hne ((post_strictMono hy).injOn hz hx e)
  have e : scale y z * (post y z - post y x) = (1 - y ^ 2) / scale y x * (z - x) := by
    rw [div_mul_eq_mul_div, eq_div_iff (scale_pos hy hx).ne']
    linear_combination post_diff hy hx hz
  have hs : sec f (post y x) (post y z) * (post y z - post y x) =
      f (post y z) - f (post y x) := div_mul_cancel₀ _ (sub_ne_zero.mpr hu)
  apply (div_eq_iff (sub_ne_zero.mpr hne)).mpr
  unfold perspective
  calc
    _ = y * f (post y x) * (z - x) + scale y z * (f (post y z) - f (post y x)) := by
      unfold scale
      ring
    _ = _ := by
      rw [← hs]
      linear_combination sec f (post y x) (post y z) * e

/-- A finite secant version of the slope jump formula. No limit is needed. -/
theorem secant_jump (f : ℝ → ℝ) (hy : y ∈ interior)
    (ha : a ∈ domain) (hx : x ∈ domain) (hb : b ∈ domain) (hal : a < x) (hbr : x < b) :
    sec (perspective f y) x b - sec (perspective f y) x a =
      (1 - y ^ 2) / scale y x * (sec f (post y x) (post y b) - sec f (post y x) (post y a)) := by
  rw [sec_perspective f hy hx hb hbr.ne', sec_perspective f hy hx ha hal.ne]
  ring

/-- Slopes on two nonempty adjacent pieces. The value at the knot belongs
to both lines, as in continuous linear interpolation. -/
def JumpAt (f : ℝ → ℝ) (k j : ℝ) : Prop :=
  ∃ l r m : ℝ, l < k ∧ k < r ∧
    (∀ z ∈ Icc l k, f z = f k + m * (z - k)) ∧
    (∀ z ∈ Icc k r, f z = f k + (m + j) * (z - k))

theorem JumpAt.not_line {k j : ℝ} (hj : JumpAt f k j) (hp : 0 < j)
    (hk : k ∈ Ioo a b) : ¬ IsLine f a b := by
  rintro ⟨n, c, hn⟩
  obtain ⟨l, r, m, hl, hr, el, er⟩ := hj
  let u := max a l
  let v := min b r
  have hu : u < k := max_lt hk.1 hl
  have hv : k < v := lt_min hk.2 hr
  have e := hn k (Ioo_subset_Icc_self hk)
  have eu := el u ⟨le_max_right _ _, hu.le⟩
  have ev := er v ⟨hv.le, min_le_right _ _⟩
  rw [hn u ⟨le_max_left _ _, hu.le.trans hk.2.le⟩, e] at eu
  rw [hn v ⟨hk.1.le.trans hv.le, min_le_left _ _⟩, e] at ev
  have h₁ : n = m := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hu.ne)
    linarith only [eu]
  have h₂ : n = m + j := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hv.ne')
    linarith only [ev]
  linarith only [h₁, h₂, hp]

/-! ## Additive charges, equations (10) and (11) -/

/-- The local argument needs no normalization or mean condition. A letter
is possible at an interior source exactly when its fair mass is positive. -/
structure Offer (ι : Type*) where
  letters : Finset ι
  mass : ι → ℝ
  reply : ι → ℝ
  price : ℝ
  nonneg : ∀ i ∈ letters, 0 ≤ mass i
  bounds : ∀ i ∈ letters, reply i ∈ domain

variable {ι : Type*} (o : Offer ι) {c : ℝ}

def after (f : ℝ → ℝ) (o : Offer ι) : ℝ → ℝ :=
  mix o.letters o.mass (fun i => perspective f (o.reply i))

def drift (f : ℝ → ℝ) (o : Offer ι) (x : ℝ) : ℝ := after f o x - f x
def bill (c : ℝ) (o : Offer ι) (x : ℝ) : ℝ := (1 + c * x) * o.price

theorem bill_line (a b c : ℝ) : IsLine (bill c o) a b := by
  refine ⟨c * o.price, o.price, fun x _ => ?_⟩
  unfold bill
  ring

theorem branch_convex (hf : ConvexOn ℝ domain f) (hs : Icc a b ⊆ domain)
    (i : ι) (hi : i ∈ o.letters) :
    ConvexOn ℝ (Icc a b) (perspective f (o.reply i)) :=
  (perspective_convex hf (o.bounds i hi)).subset hs (convex_Icc a b)

theorem drift_convex (hf : ConvexOn ℝ domain f) (hs : Icc a b ⊆ domain)
    (hpiece : IsLine f a b) : ConvexOn ℝ (Icc a b) (drift f o) :=
  convex_sub_line (convex_mix o.nonneg (branch_convex o hf hs)) hpiece

theorem test_of_ends (hf : ConvexOn ℝ domain f) (hs : Icc a b ⊆ domain)
    (hpiece : IsLine f a b) (ha : drift f o a ≤ bill c o a)
    (hb : drift f o b ≤ bill c o b) (ht : t ∈ Icc a b) :
    drift f o t ≤ bill c o t := by
  have h := nonpos_of_ends
    (convex_sub_line (drift_convex o hf hs hpiece) (bill_line o a b c))
    (sub_nonpos.mpr ha) (sub_nonpos.mpr hb) ht
  exact sub_nonpos.mp h

/-- Only the endpoint inequalities and a single interior equality are hypotheses.
In particular no tightness, strictness or linearity of individual replies is assumed. -/
theorem tight_on_piece (hf : ConvexOn ℝ domain f) (hs : Icc a b ⊆ domain)
    (hpiece : IsLine f a b) (ha : drift f o a ≤ bill c o a)
    (hb : drift f o b ≤ bill c o b) (hx : x ∈ Ioo a b)
    (he : drift f o x = bill c o x) :
    (∀ t ∈ Icc a b, drift f o t = bill c o t) ∧
    ∀ i ∈ o.letters, 0 < o.mass i → IsLine (perspective f (o.reply i)) a b := by
  have hl := (bill_line o a b c).add hpiece
  obtain ⟨e, hlin⟩ := touch_mix o.nonneg (branch_convex o hf hs) hl
    (sub_le_iff_le_add.mp ha) (sub_le_iff_le_add.mp hb) hx (sub_eq_iff_eq_add.mp he)
  exact ⟨fun t ht => sub_eq_iff_eq_add.mpr (e t ht), hlin⟩

/-! ## Section 3.4. Testing a stock multiplier only at attained extrema -/

def gap (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((1 - x) * f (-1) + (1 + x) * f 1) / 2 - f x

theorem gap_line (h : IsLine f a b) : IsLine (gap f) a b := by
  obtain ⟨m, d, e⟩ := h
  refine ⟨(f 1 - f (-1)) / 2 - m, (f 1 + f (-1)) / 2 - d, fun t ht => ?_⟩
  rw [gap, e t ht]
  ring

theorem stock_convex {d w g : ℝ → ℝ} {k : ℝ} (hd : ConvexOn ℝ (Icc a b) d)
    (hg : IsLine g a b) (hw : IsLine w a b) (hk : 1 ≤ k) :
    ConvexOn ℝ (Icc a b) (fun t => (g t - d t) - k * (w t - d t)) := by
  apply convex_of_bend (convex_Icc a b)
  intro l t r hl hr hlt htr
  have ht : t ∈ Icc a b := ⟨hl.1.trans hlt.le, htr.le.trans hr.2⟩
  have eg := hg.bend_zero hl ht hr
  have ew := hw.bend_zero hl ht hr
  have pos := mul_nonneg (sub_nonneg.mpr hk) (bend_nonneg hd hl hr hlt htr)
  dsimp only [bend] at eg ew pos ⊢
  apply le_trans pos
  apply le_of_eq
  linear_combination -eg + k * ew

/-- The cross-multiplied test works without positive denominators, including
coincident extrema and the multiplier one. -/
theorem stock_of_extrema {l r k : ℝ} (hf : ConvexOn ℝ domain f)
    (hs : Icc a b ⊆ domain) (hpiece : IsLine f a b) (hl : a ≤ l) (hr : r ≤ b)
    (hk : 1 ≤ k) (el : gap f l - drift f o l ≤ k * (bill c o l - drift f o l))
    (er : gap f r - drift f o r ≤ k * (bill c o r - drift f o r))
    (ht : t ∈ Icc l r) : gap f t - drift f o t ≤ k * (bill c o t - drift f o t) := by
  have hd := (drift_convex o hf hs hpiece).subset (Icc_subset_Icc hl hr) (convex_Icc l r)
  have hv := stock_convex hd (gap_line (hpiece.restrict hl hr)) (bill_line o l r c) hk
  have h := nonpos_of_ends hv (sub_nonpos.mpr el) (sub_nonpos.mpr er) ht
  exact sub_nonpos.mp h



/-! ## Quotient by the actual knots -/

/-- Two points have identical comparisons to every cut. This keeps singleton
states distinct from both adjacent open intervals. -/
def SameState (T : Finset ℝ) (x z : ℝ) : Prop :=
  ∀ k ∈ T, (x < k ↔ z < k) ∧ (k < x ↔ k < z)

variable {T : Finset ℝ}

theorem SameState.refl (T : Finset ℝ) (x : ℝ) : SameState T x x :=
  fun _ _ => ⟨Iff.rfl, Iff.rfl⟩

theorem SameState.symm (h : SameState T x z) : SameState T z x :=
  fun k hk => ⟨(h k hk).1.symm, (h k hk).2.symm⟩

theorem SameState.trans {u : ℝ} (h : SameState T x z) (h' : SameState T z u) :
    SameState T x u :=
  fun k hk => ⟨(h k hk).1.trans (h' k hk).1, (h k hk).2.trans (h' k hk).2⟩

theorem SameState.at_cut (h : SameState T x z) (hx : x ∈ T) : x = z := by
  obtain ⟨hl, hr⟩ := h x hx
  exact le_antisymm (le_of_not_gt (fun e => (lt_irrefl x) (hl.mpr e)))
    (le_of_not_gt (fun e => (lt_irrefl x) (hr.mpr e)))

theorem state_of_no_cut (hx : x ∈ Ioo a b) (hz : z ∈ Ioo a b)
    (h : ∀ k ∈ T, k ∉ Ioo a b) : SameState T x z := by
  intro k hk
  by_cases hl : a < k
  · have hb : b ≤ k := le_of_not_gt (fun hr => h k hk ⟨hl, hr⟩)
    have h₁ := hx.2.trans_le hb
    have h₂ := hz.2.trans_le hb
    exact ⟨iff_of_true h₁ h₂, iff_of_false (not_lt.mpr h₁.le) (not_lt.mpr h₂.le)⟩
  · have h₁ := (le_of_not_gt hl).trans_lt hx.1
    have h₂ := (le_of_not_gt hl).trans_lt hz.1
    exact ⟨iff_of_false (not_lt.mpr h₁.le) (not_lt.mpr h₂.le), iff_of_true h₁ h₂⟩

/-- Consecutive cuts. For example, the midpoint of such an interval
and every other interior point are in the same state. -/
structure Piece (T : Finset ℝ) (a b : ℝ) : Prop where
  left : a ∈ T
  right : b ∈ T
  ordered : a < b
  clear : ∀ k ∈ T, k ∉ Ioo a b

/-- A continuous broken line specified by its actual slope changes and poles.
Convexity is a separate hypothesis. No symmetry or special knot at zero is used. -/
structure Grid (f : ℝ → ℝ) (T : Finset ℝ) : Prop where
  left : -1 ∈ T
  right : 1 ∈ T
  bounds : ∀ k ∈ T, k ∈ domain
  linear : ∀ {a b}, Piece T a b → IsLine f a b
  genuine : ∀ k ∈ T, k ∈ interior → ∃ j, 0 < j ∧ JumpAt f k j

variable {o}

theorem Grid.subset (G : Grid f T) (p : Piece T a b) : Icc a b ⊆ domain :=
  Icc_subset_Icc (G.bounds a p.left).1 (G.bounds b p.right).2

theorem Grid.locate (G : Grid f T) (hx : x ∈ domain) (hne : x ∉ T) :
    ∃ a b, Piece T a b ∧ x ∈ Ioo a b := by
  let L := T.filter (fun k => k < x)
  let R := T.filter (fun k => x < k)
  have hl : (-1 : ℝ) < x := hx.1.lt_of_ne (fun e => hne (e ▸ G.left))
  have hr : x < 1 := hx.2.lt_of_ne (fun e => hne (e.symm ▸ G.right))
  have hL : L.Nonempty := ⟨-1, Finset.mem_filter.mpr ⟨G.left, hl⟩⟩
  have hR : R.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨G.right, hr⟩⟩
  have ha := Finset.mem_filter.mp (L.max'_mem hL)
  have hb := Finset.mem_filter.mp (R.min'_mem hR)
  refine ⟨L.max' hL, R.min' hR, ⟨ha.1, hb.1, ha.2.trans hb.2, ?_⟩, ha.2, hb.2⟩
  intro k hk hu
  rcases lt_trichotomy k x with h | h | h
  · exact not_le.mpr hu.1 (L.le_max' k (Finset.mem_filter.mpr ⟨hk, h⟩))
  · exact hne (h ▸ hk)
  · exact not_le.mpr hu.2 (R.min'_le k (Finset.mem_filter.mpr ⟨hk, h⟩))

theorem Grid.test_all (G : Grid f T) (hf : ConvexOn ℝ domain f)
    (tests : ∀ k ∈ T, drift f o k ≤ bill c o k) (hx : x ∈ domain) :
    drift f o x ≤ bill c o x := by
  by_cases h : x ∈ T
  · exact tests x h
  obtain ⟨l, r, p, h'⟩ := G.locate hx h
  exact test_of_ends o hf (G.subset p) (G.linear p) (tests l p.left) (tests r p.right)
    (Ioo_subset_Icc_self h')

/-- A constant polar update is used only on the open source. For every other
reply, any interior target knot would contradict linearity on the image. -/
theorem Grid.successor (G : Grid f T) (p : Piece T a b) (hy : y ∈ domain)
    (h : IsLine (perspective f y) a b) (hx : x ∈ Ioo a b) (hz : z ∈ Ioo a b) :
    SameState T (post y x) (post y z) := by
  have ha := G.bounds _ p.left
  have hb := G.bounds _ p.right
  rcases interior_or_pole hy with hi | hp
  · have hline := line_on_image hi ha hb p.ordered h
    have hu : ∀ u ∈ Ioo a b, post y u ∈ Ioo (post y a) (post y b) := by
      intro u hu
      have hu' := G.subset p (Ioo_subset_Icc_self hu)
      exact ⟨post_strictMono hi ha hu' hu.1, post_strictMono hi hu' hb hu.2⟩
    apply state_of_no_cut (hu x hx) (hu z hz)
    intro k hk hk'
    have hint : k ∈ interior :=
      ⟨(post_mem hi ha).1.trans_lt hk'.1, hk'.2.trans_le (post_mem hi hb).2⟩
    obtain ⟨j, hj, ej⟩ := G.genuine k hk hint
    exact ej.not_line hj hk' hline
  · have hu : ∀ u ∈ Ioo a b, post y u = y := fun _ e =>
      post_pole hp (reply_pos hy ⟨ha.1.trans_lt e.1, e.2.trans_le hb.2⟩).ne'
    rw [hu x hx, hu z hz]
    exact SameState.refl _ _

theorem SameState.in_piece (h : SameState T x z) (p : Piece T a b) (hx : x ∈ Ioo a b) :
    z ∈ Ioo a b :=
  ⟨(h a p.left).2.mp hx.1, (h b p.right).1.mp hx.2⟩

/-- A single knot test for each endpoint and a tight representative suffice
to transport the equality and every supported successor to the whole state. -/
theorem Grid.propagate (G : Grid f T) (hf : ConvexOn ℝ domain f)
    (tests : ∀ k ∈ T, drift f o k ≤ bill c o k)
    (hx : x ∈ domain) (hz : SameState T x z) (he : drift f o x = bill c o x) :
    drift f o z = bill c o z ∧
    ∀ i ∈ o.letters, 0 < o.mass i → SameState T (post (o.reply i) x) (post (o.reply i) z) := by
  by_cases h : x ∈ T
  · rw [← hz.at_cut h]
    exact ⟨he, fun _ _ _ => SameState.refl _ _⟩
  obtain ⟨l, r, p, hx'⟩ := G.locate hx h
  have hz' := hz.in_piece p hx'
  obtain ⟨eq, aff⟩ := tight_on_piece o hf (G.subset p) (G.linear p) (tests l p.left)
    (tests r p.right) hx' he
  exact ⟨eq z (Ioo_subset_Icc_self hz'), fun i hi hp =>
    G.successor p (o.bounds i hi) (aff i hi hp) hx' hz'⟩

theorem Grid.strict (G : Grid f T) (hf : ConvexOn ℝ domain f)
    (tests : ∀ k ∈ T, drift f o k ≤ bill c o k) (hz : z ∈ domain)
    (h : SameState T x z) (hs : drift f o x < bill c o x) :
    drift f o z < bill c o z :=
  (G.test_all hf tests hz).lt_of_ne fun e => hs.ne (G.propagate hf tests hz h.symm e).1

theorem Grid.stock (G : Grid f T) (hf : ConvexOn ℝ domain f)
    {l r k : ℝ} (hl : l ∈ domain) (h : SameState T l r) (hk : 1 ≤ k)
    (el : gap f l - drift f o l ≤ k * (bill c o l - drift f o l))
    (er : gap f r - drift f o r ≤ k * (bill c o r - drift f o r))
    (ht : t ∈ Icc l r) : gap f t - drift f o t ≤ k * (bill c o t - drift f o t) := by
  by_cases hc : l ∈ T
  · have e := le_antisymm ht.1 (ht.2.trans (h.at_cut hc).ge)
    rw [← e]
    exact el
  obtain ⟨a, b, p, h'⟩ := G.locate hl hc
  exact stock_of_extrema o hf (G.subset p) (G.linear p) h'.1.le (h.in_piece p h').2.le
    hk el er ht

def ratio (f : ℝ → ℝ) (o : Offer ι) (c x : ℝ) : ℝ :=
  (gap f x - drift f o x) / (bill c o x - drift f o x)

/-- On a strict state the clamped ratio is bounded by its values at the two
extrema. We never need convexity of the ratio. -/
theorem Grid.ratio_bound (G : Grid f T) (hf : ConvexOn ℝ domain f)
    (tests : ∀ k ∈ T, drift f o k ≤ bill c o k)
    {l r : ℝ} (hl : l ∈ domain) (hr : r ∈ domain) (h : SameState T l r)
    (hs : drift f o l < bill c o l) (ht : t ∈ Icc l r) :
    max 1 (ratio f o c t) ≤ max 1 (max (ratio f o c l) (ratio f o c r)) := by
  have hst : SameState T l t := by
    intro k hk
    obtain ⟨e₁, e₂⟩ := h k hk
    exact ⟨⟨fun h' => ht.2.trans_lt (e₁.mp h'), fun h' => ht.1.trans_lt h'⟩,
      ⟨fun h' => h'.trans_le ht.1, fun h' => e₂.mpr (h'.trans_le ht.2)⟩⟩
  have ht' : t ∈ domain := ⟨hl.1.trans ht.1, ht.2.trans hr.2⟩
  have st := G.strict hf tests ht' hst hs
  have sr := G.strict hf tests hr h hs
  refine max_le (le_max_left _ _) ((div_le_iff (sub_pos.mpr st)).mpr ?_)
  apply G.stock hf hl h (le_max_left _ _) _ _ ht
  · exact (div_le_iff (sub_pos.mpr hs)).mp ((le_max_left _ _).trans (le_max_right _ _))
  · exact (div_le_iff (sub_pos.mpr sr)).mp ((le_max_right _ _).trans (le_max_right _ _))

/-! ## Concrete and representative walks -/

structure Label (ι : Type*) where
  item : Offer ι
  letter : ι

def nextPos (q : Label ι) (x : ℝ) : ℝ := post (q.item.reply q.letter) x

/-- Actual support of the chosen letter, using its predictive mass at x. -/
def Enabled (f : ℝ → ℝ) (c : ℝ) (q : Label ι) (x : ℝ) : Prop :=
  x ∈ interior ∧ drift f q.item x = bill c q.item x ∧ q.letter ∈ q.item.letters ∧
    0 < q.item.mass q.letter * scale (q.item.reply q.letter) x

theorem enabled_iff {q : Label ι} :
    Enabled f c q x ↔ x ∈ interior ∧ drift f q.item x = bill c q.item x ∧
      q.letter ∈ q.item.letters ∧ 0 < q.item.mass q.letter := by
  constructor
  · rintro ⟨hx, he, hi, hp⟩
    exact ⟨hx, he, hi, pos_of_mul_pos_left hp (reply_pos (q.item.bounds _ hi) hx).le⟩
  · rintro ⟨hx, he, hi, hp⟩
    exact ⟨hx, he, hi, mul_pos hp (reply_pos (q.item.bounds _ hi) hx)⟩

theorem Enabled.next_mem {q : Label ι} (h : Enabled f c q x) : nextPos q x ∈ domain := by
  have hy := q.item.bounds _ h.2.2.1
  rcases interior_or_pole hy with hi | hp
  · exact post_mem hi (Ioo_subset_Icc_self h.1)
  · rw [nextPos, post_pole hp (reply_pos hy h.1).ne']
    exact hy

theorem Grid.edge (G : Grid f T) (hf : ConvexOn ℝ domain f) {q : Label ι}
    (tests : ∀ k ∈ T, drift f q.item k ≤ bill c q.item k) (h : SameState T x z)
    (e : Enabled f c q x) : Enabled f c q z ∧ SameState T (nextPos q x) (nextPos q z) := by
  obtain ⟨hx, he, hi, hp⟩ := enabled_iff.mp e
  have hz : z ∈ interior := ⟨(h _ G.left).2.mp hx.1, (h _ G.right).1.mp hx.2⟩
  obtain ⟨eq, hu⟩ := G.propagate hf tests (Ioo_subset_Icc_self hx) h he
  exact ⟨enabled_iff.mpr ⟨hz, eq, hi, hp⟩, hu q.letter hi hp⟩

/-- An exact run updates the actual posterior after every label. -/
def Run (f : ℝ → ℝ) (c : ℝ) : List (Label ι) → ℝ → ℝ → Prop
  | [], x, u => x = u
  | q :: qs, x, u => Enabled f c q x ∧ Run f c qs (nextPos q x) u

/-- A graph walk may choose a new representative inside its state before
each update. Its endpoint is a state represented by z. -/
def Walk (T : Finset ℝ) (f : ℝ → ℝ) (c : ℝ) : List (Label ι) → ℝ → ℝ → Prop
  | [], x, z => SameState T x z
  | q :: qs, x, z => ∃ r, SameState T x r ∧ Enabled f c q r ∧ Walk T f c qs (nextPos q r) z

theorem Walk.change_start {qs : List (Label ι)} {u : ℝ}
    (w : Walk T f c qs x z) (h : SameState T u x) : Walk T f c qs u z := by
  cases qs with
  | nil => exact h.trans w
  | cons q qs =>
    obtain ⟨r, e, he, hw⟩ := w
    exact ⟨r, h.trans e, he, hw⟩

/-- Support equivalence, label by label. The same result holds from any
starting posterior, in particular zero. No equality of transition laws is claimed. -/
theorem Grid.walk_iff (G : Grid f T) (hf : ConvexOn ℝ domain f) (qs : List (Label ι))
    (tests : ∀ q ∈ qs, ∀ k ∈ T, drift f q.item k ≤ bill c q.item k) :
    Walk T f c qs x z ↔ ∃ u, Run f c qs x u ∧ SameState T u z := by
  induction qs generalizing x with
  | nil =>
    simp only [Walk, Run, exists_eq_left']
  | cons q qs ih =>
    have tail := fun (v : ℝ) => ih (x := v) (fun q' hq' => tests q' (List.mem_cons_of_mem q hq'))
    constructor
    · rintro ⟨r, hr, e, w⟩
      obtain ⟨e', hn⟩ := G.edge hf (tests q (List.mem_cons_self _ _)) hr.symm e
      obtain ⟨u, hu, hz⟩ := (tail (nextPos q x)).mp (w.change_start hn.symm)
      exact ⟨u, ⟨e', hu⟩, hz⟩
    · rintro ⟨u, ⟨e, hu⟩, hz⟩
      exact ⟨x, SameState.refl _ _, e, (tail (nextPos q x)).mpr ⟨u, hu, hz⟩⟩

/-- Propagation of the two attained extrema along one supported edge. -/
theorem image_extrema {S : Set ℝ} {l r : ℝ} (hy : y ∈ domain) (hS : S ⊆ interior)
    (hl : l ∈ S) (hr : r ∈ S) (hb : ∀ t ∈ S, t ∈ Icc l r) :
    post y l ∈ post y '' S ∧ post y r ∈ post y '' S ∧
      ∀ u ∈ post y '' S, u ∈ Icc (post y l) (post y r) := by
  refine ⟨mem_image_of_mem _ hl, mem_image_of_mem _ hr, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨post_mono hy (hS hl) (hS ht) (hb t ht).1,
    post_mono hy (hS ht) (hS hr) (hb t ht).2⟩


/-! A cutoff strictly inside a linear image can split a single tight
state. The example below uses the extra cuts in the psbell review. -/
namespace ExtraCuts

def phi (x : ℝ) : ℝ := max x (-x) + 8 / 3 * max (x - 1 / 2) 0

def cuts : Finset ℝ := {-1, -2/3, -1/2, 0, 1/2, 1}

def item : Offer Bool where
  letters := {false, true}
  mass := fun i => if i then 1 / 3 else 2 / 3
  reply := fun i => if i then 1 else -1 / 2
  price := 10 / 9
  nonneg := by intro i _; cases i <;> norm_num
  bounds := by intro i _; cases i <;> norm_num [domain]

def label : Label Bool := ⟨item, false⟩

theorem fair :
    (∑ i ∈ item.letters, item.mass i) = 1 ∧
    (∑ i ∈ item.letters, item.mass i * item.reply i) = 0 ∧
    (∑ i ∈ item.letters, item.mass i * phi (item.reply i)) = item.price := by
  norm_num [item, phi, max_def, Finset.sum_insert]

theorem convex : ConvexOn ℝ domain phi := by
  have hs : Convex ℝ domain := convex_Icc _ _
  have h : ConvexOn ℝ domain id := convexOn_id hs
  have h' : ConcaveOn ℝ domain id := concaveOn_id hs
  have hh := ((h.add_const (-(1/2))).sup (convexOn_const 0 hs)).smul
    (by norm_num : (0 : ℝ) ≤ 8/3)
  unfold phi
  simp only [sub_eq_add_neg]
  exact (h.sup h'.neg).add hh

theorem negative_line : IsLine phi (-1) 0 := by
  refine ⟨-1, 0, fun t ht => ?_⟩
  have h₁ : t ≤ -t := by linarith only [ht.2]
  have h₂ : t - 1/2 ≤ 0 := by linarith only [ht.2]
  rw [phi, max_eq_right h₁, max_eq_right h₂]
  ring

theorem piece : Piece cuts (-1/2) 0 := by
  constructor
  · norm_num [cuts]
  · norm_num [cuts]
  · norm_num
  · intro k hk
    simp only [cuts, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem not_genuine : ¬ Grid phi cuts := by
  intro G
  obtain ⟨j, hj, h⟩ := G.genuine (-2/3) (by norm_num [cuts]) (by norm_num [interior])
  exact h.not_line hj (by norm_num) negative_line

theorem pieces {l r : ℝ} (p : Piece cuts l r) : IsLine phi l r := by
  have side : ∀ k ∈ cuts, r ≤ k ∨ k ≤ l := by
    intro k hk
    by_cases h : l < k
    · exact Or.inl (le_of_not_gt fun e => p.clear k hk ⟨h, e⟩)
    exact Or.inr (le_of_not_gt h)
  rcases side 0 (by norm_num [cuts]) with h | h
  · refine ⟨-1, 0, fun t ht => ?_⟩
    rw [phi, max_eq_right (by linarith only [ht.2, h] : t ≤ -t),
      max_eq_right (by linarith only [ht.2, h] : t - 1/2 ≤ 0)]
    ring
  rcases side (1/2) (by norm_num [cuts]) with hs | hs
  · refine ⟨1, 0, fun t ht => ?_⟩
    rw [phi, max_eq_left (by linarith only [ht.1, h] : -t ≤ t),
      max_eq_right (by linarith only [ht.2, hs] : t - 1/2 ≤ 0)]
    ring
  · refine ⟨11/3, -4/3, fun t ht => ?_⟩
    rw [phi, max_eq_left (by linarith only [ht.1, h] : -t ≤ t),
      max_eq_left (by linarith only [ht.1, hs] : 0 ≤ t - 1/2)]
    ring

theorem drift_formula (hx : x ∈ domain) :
    drift phi item x = 2/3 * (max (x - 1/2) (1/2 - x) + 8/3 * max (5/4*x - 1) 0)
      + 1/3 * ((1+x) * (7/3)) - phi x := by
  have hy : (-1/2 : ℝ) ∈ interior := by norm_num [interior]
  have hs := (scale_pos hy hx).le
  have hn : perspective phi (-1/2) x =
      max (x - 1/2) (1/2 - x) + 8/3 * max (5/4*x - 1) 0 := by
    rw [perspective, phi, mul_add, mul_max_of_nonneg _ _ hs, mul_neg,
      mul_left_comm (scale _ _) (8/3), mul_max_of_nonneg _ _ hs, mul_zero, mul_sub,
      scaled_post hy hx]
    unfold scale
    ring_nf
  have hp : perspective phi 1 x = (1+x) * (7/3) := by
    have h : phi 1 = 7/3 := by norm_num [phi, max_def]
    by_cases e : scale 1 x = 0
    · rw [perspective, e, zero_mul]
      simp only [scale, mul_one] at e
      rw [e, zero_mul]
    · rw [perspective, post_pole (by norm_num : (1 : ℝ)^2 = 1) e, h, scale, mul_one]
  rw [neg_div] at hn
  norm_num [drift, after, mix, item, hn, hp]

/-- Even feasibility on the full domain for this item cannot repair the
spurious cut. The failure is solely in the partition of the target. -/
theorem feasible (hx : x ∈ domain) : drift phi item x ≤ bill 1 item x := by
  have ha : max (x - 1/2) (1/2 - x) ≤ (1 + x + 3 * max x (-x)) / 2 := by
    apply max_le
    · linarith only [le_max_left x (-x), hx.1]
    · linarith only [le_max_right x (-x)]
  have hb : max (5/4*x - 1) 0 ≤ max (x - 1/2) 0 :=
    max_le_max (by linarith only [hx.2]) le_rfl
  rw [drift_formula hx, bill, phi]
  change _ ≤ (1 + 1 * x) * (10 / 9)
  linarith only [ha, hb, le_max_right (x - 1/2) 0]

theorem tight (hx : x ∈ Ioo (-1/2 : ℝ) 0) : Enabled phi 1 label x := by
  have hi : x ∈ interior := ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  refine enabled_iff.mpr ⟨hi, ?_, by simp [label, item], by norm_num [label, item]⟩
  change drift phi item x = (1 + 1 * x) * (10 / 9)
  rw [drift_formula (Ioo_subset_Icc_self hi), phi,
    max_eq_right (by linarith only [hx.2] : x - 1/2 ≤ 1/2 - x),
    max_eq_right (by linarith only [hx.2] : 5/4*x - 1 ≤ 0),
    max_eq_right (by linarith only [hx.2] : x ≤ -x),
    max_eq_right (by linarith only [hx.2] : x - 1/2 ≤ 0)]
  ring

/-- The three images lie strictly above, exactly at, and strictly below -2/3. -/
theorem split :
    SameState cuts (-1/10) (-1/4) ∧ SameState cuts (-1/4) (-2/5) ∧
    (∀ t ∈ Ioo (-1/2 : ℝ) 0, Enabled phi 1 label t) ∧
    ¬ SameState cuts (nextPos label (-1/10)) (nextPos label (-1/4)) ∧
    ¬ SameState cuts (nextPos label (-1/4)) (nextPos label (-2/5)) ∧
    ¬ SameState cuts (nextPos label (-1/10)) (nextPos label (-2/5)) := by
  have hc : (-2/3 : ℝ) ∈ cuts := by norm_num [cuts]
  have h₁ : nextPos label (-1/10) = -4/7 := by norm_num [nextPos, label, item, post, scale]
  have h₂ : nextPos label (-1/4) = -2/3 := by norm_num [nextPos, label, item, post, scale]
  have h₃ : nextPos label (-2/5) = -3/4 := by norm_num [nextPos, label, item, post, scale]
  rw [h₁, h₂, h₃]
  refine ⟨state_of_no_cut (by norm_num) (by norm_num) piece.clear,
    state_of_no_cut (by norm_num) (by norm_num) piece.clear, fun _ hx => tight hx, ?_, ?_, ?_⟩
  all_goals
    intro h
    have e := h _ hc
    norm_num at e

end ExtraCuts

/-! ## Dependency audit -/

#print axioms zero_of_touch
#print axioms touch_line
#print axioms line_of_mix
#print axioms touch_mix
#print axioms polar_line
#print axioms post_mono
#print axioms bend_perspective
#print axioms perspective_bend_nonneg
#print axioms perspective_convex
#print axioms line_on_image
#print axioms secant_jump
#print axioms JumpAt.not_line
#print axioms drift_convex
#print axioms test_of_ends
#print axioms tight_on_piece
#print axioms stock_of_extrema
#print axioms Grid.test_all
#print axioms Grid.successor
#print axioms Grid.propagate
#print axioms Grid.strict
#print axioms Grid.ratio_bound
#print axioms Grid.edge
#print axioms Grid.walk_iff
#print axioms image_extrema
#print axioms ExtraCuts.fair
#print axioms ExtraCuts.convex
#print axioms ExtraCuts.negative_line
#print axioms ExtraCuts.not_genuine
#print axioms ExtraCuts.pieces
#print axioms ExtraCuts.feasible
#print axioms ExtraCuts.split

end Pegaps
end
