import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Real Finset
open scoped BigOperators
noncomputable section
namespace EntropyCut

/-! The scalar part of the argument. All logarithms are natural.
The cutoff is a probability, parameterized later by its odds. -/

private theorem secant {u v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt u (v x) x) :
    ∃ z ∈ Set.Ioo a b, u b - u a = v z * (b - a) := by
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope u v hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
  exact ⟨z, hz, ((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩

def h (p : ℝ) := p * log p + (1-p) * log (1-p)
def f (g p : ℝ) := -log (1-p) - (2*g-1) * h p
def slope (g p : ℝ) := (1-p)⁻¹ - (2*g-1) * (log p - log (1-p))
def curvature (g p : ℝ) := (1-2*g*(1-p)) / (p * (1-p)^2)
def line (g a x : ℝ) := f g a + slope g a * (x-a)
def phi (g a x : ℝ) := if x ≤ a then 0 else f g x - line g a x

theorem f_eq_odds {p : ℝ} (hp : 0 < p) (hq : p < 1) (g : ℝ) :
    f g p = p * log (p/(1-p)) - 2*g*h p := by
  rw [log_div hp.ne' (sub_pos.mpr hq).ne']
  unfold f h
  ring

theorem f_hasDeriv {p : ℝ} (hp : 0 < p) (hq : p < 1) (g : ℝ) :
    HasDerivAt (f g) (slope g p) p := by
  have hu := (hasDerivAt_id' p).const_sub 1
  have hv := hu.log (sub_pos.mpr hq).ne'
  have hh := ((hasDerivAt_id' p).mul (hasDerivAt_log hp.ne')).add (hu.mul hv)
  convert hv.neg.sub (hh.const_mul (2*g-1)) using 1
  unfold slope
  field_simp [hp.ne', (sub_pos.mpr hq).ne']
  ring

theorem slope_hasDeriv {p : ℝ} (hp : 0 < p) (hq : p < 1) (g : ℝ) :
    HasDerivAt (slope g) (curvature g p) p := by
  have hu := (hasDerivAt_id' p).const_sub 1
  have hn := (sub_pos.mpr hq).ne'
  convert (hu.inv hn).sub (((hasDerivAt_log hp.ne').sub (hu.log hn)).const_mul
    (2*g-1)) using 1
  unfold curvature
  field_simp [hp.ne', hn]
  ring

/-- Exact threshold, including the zero-curvature boundary. -/
theorem curvature_iff {p : ℝ} (hp : 0 < p) (hq : p < 1) (g : ℝ) :
    0 ≤ curvature g p ↔ 2*g-1 ≤ p/(1-p) := by
  have hu := sub_pos.mpr hq
  unfold curvature
  rw [le_div_iff (mul_pos hp (pow_pos hu 2)), le_div_iff hu]
  constructor <;> intro ht <;> linarith

/-- Points in the convex part of the binary potential. -/
structure Good (g p : ℝ) : Prop where
  pos : 0 < p
  lt : p < 1
  band : 2*g*(1-p) ≤ 1

variable {g a p x : ℝ}

theorem Good.right (hp : Good g p) (hg : 0 ≤ g) (hl : p ≤ x) (hu : x < 1) :
    Good g x :=
  ⟨hp.pos.trans_le hl, hu, le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hl 1) (by positivity)) hp.band⟩

theorem slope_mono (hg : 0 ≤ g) (hp : Good g p) (hx : Good g x) (hl : p ≤ x) :
    slope g p ≤ slope g x := by
  rcases hl.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨z, hz, he⟩ := secant (u := slope g) (v := curvature g) hlt
    (fun _ hy => slope_hasDeriv (hp.pos.trans_le hy.1) (hy.2.trans_lt hx.lt) g)
  have hgood := hp.right hg hz.1.le (hz.2.trans hx.lt)
  have hc : 0 ≤ curvature g z := div_nonneg (sub_nonneg.mpr hgood.band)
    (mul_nonneg hgood.pos.le (sq_nonneg _))
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg hc (sub_nonneg.mpr hlt.le) :
    0 ≤ slope g x - slope g p)

theorem line_le (hg : 0 ≤ g) (hp : Good g p) (hx : Good g x) :
    line g p x ≤ f g x := by
  unfold line
  rcases lt_trichotomy p x with hlt | rfl | hgt
  · obtain ⟨z, hz, he⟩ := secant (u := f g) (v := slope g) hlt
      (fun _ hy => f_hasDeriv (hp.pos.trans_le hy.1) (hy.2.trans_lt hx.lt) g)
    have ht := slope_mono hg hp (hp.right hg hz.1.le (hz.2.trans hx.lt)) hz.1.le
    linarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hlt.le)]
  · simp
  · obtain ⟨z, hz, he⟩ := secant (u := f g) (v := slope g) hgt
      (fun _ hy => f_hasDeriv (hx.pos.trans_le hy.1) (hy.2.trans_lt hp.lt) g)
    have ht := slope_mono hg (hx.right hg hz.1.le (hz.2.trans hp.lt)) hp hz.2.le
    linarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hgt.le)]

theorem phi_nonneg (hg : 0 ≤ g) (ha : Good g a) (hx : x < 1) :
    0 ≤ phi g a x := by
  unfold phi
  split
  · exact le_rfl
  · rename_i hlt
    exact sub_nonneg.mpr (line_le hg ha (ha.right hg (le_of_not_ge hlt) hx))

/-- A supporting line for the continuation of f along its tangent.
This handles jumps across the cutoff in either direction. -/
theorem cut_support (hg : 0 ≤ g) (ha : Good g a) (hp : Good g p) (hx : Good g x) :
    phi g a x - phi g a p ≤ f g x - f g p - slope g (min p a) * (x-p) := by
  by_cases hpa : p ≤ a
  · rw [min_eq_left hpa, phi, phi, if_pos hpa]
    split
    · have hl := line_le hg hp hx
      unfold line at hl
      linarith
    · have hl := line_le hg hp ha
      have hs := slope_mono hg hp ha hpa
      rename_i hxa
      unfold line at *
      linarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (le_of_not_ge hxa))]
  · rw [min_eq_right (le_of_not_ge hpa), phi, phi, if_neg hpa]
    split
    · have hl := line_le hg ha hx
      unfold line at *
      linarith
    · unfold line
      linarith

theorem line_at_one (g a : ℝ) (ha : 0 < a) (hu : a < 1) :
    line g a 1 = log (a/(1-a)) + 1 - 2*g*log a := by
  rw [log_div ha.ne' (sub_pos.mpr hu).ne']
  unfold line f h slope
  rw [sub_mul ((1-a)⁻¹), inv_mul_cancel (sub_pos.mpr hu).ne']
  ring

theorem phi_at_cut (g a : ℝ) : phi g a a = 0 := if_pos le_rfl

theorem line_hasDeriv (g a x : ℝ) : HasDerivAt (line g a) (slope g a) x := by
  simpa only [mul_one, zero_add, line] using (hasDerivAt_const x (f g a)).add
    (((hasDerivAt_id' x).sub_const a).const_mul (slope g a))

/-- Even at the splice the correction has derivative zero. -/
theorem phi_hasDeriv_at_cut (g : ℝ) (ha : 0 < a) (hu : a < 1) :
    HasDerivAt (phi g a) 0 a := by
  have hl : HasDerivWithinAt (phi g a) 0 (Set.Iic a) a :=
    (hasDerivAt_const a (0 : ℝ)).hasDerivWithinAt.congr
      (fun _ hx => if_pos hx) (phi_at_cut g a)
  have hd := (f_hasDeriv ha hu g).sub (line_hasDeriv g a a)
  rw [sub_self] at hd
  have hr : HasDerivWithinAt (phi g a) 0 (Set.Ioi a) a :=
    hd.hasDerivWithinAt.congr (fun t hx => if_neg (not_le.mpr (show a < t from hx)))
      (by simp [phi_at_cut, line])
  have hh := hl.union hr
  have he : Set.Iic a ∪ Set.Ioi a = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact le_or_lt t a
  rw [he, hasDerivWithinAt_univ] at hh
  exact hh

/-! Finite probability laws and information, with zero weights allowed
for auxiliary priors. Rows and the actual posterior have full support. -/

variable {I Y : Type*} [Fintype I] [Fintype Y]
variable {v w : I → ℝ} {W : I → Y → ℝ} {P Q M : Y → ℝ} {b ρ C J d : ℝ}

structure Law (v : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ v i
  total : ∑ i, v i = 1

structure Positive (v : I → ℝ) extends Law v : Prop where
  pos : ∀ i, 0 < v i

def mix (v : I → ℝ) (W : I → Y → ℝ) (y : Y) := ∑ i, v i * W i y
def post (v : I → ℝ) (W : I → Y → ℝ) (y : Y) (i : I) := v i * W i y / mix v W y
def kl (P Q : Y → ℝ) := ∑ y, P y * (log (P y) - log (Q y))
def info (v : I → ℝ) (W : I → Y → ℝ) := ∑ i, v i * kl (W i) (mix v W)
def binary (p : ℝ) (P Q M : Y → ℝ) := p * kl P M + (1-p) * kl Q M

theorem Law.avg_const (hv : Law v) (c : ℝ) : ∑ i, v i * c = c := by
  rw [← sum_mul, hv.total, one_mul]

theorem Law.avg_le (hv : Law v) {u : I → ℝ} {c : ℝ} (hu : ∀ i, u i ≤ c) :
    ∑ i, v i * u i ≤ c :=
  (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hv.nn i)).trans_eq
    (hv.avg_const c)

theorem Law.exists_pos (hv : Law v) : ∃ i, 0 < v i := by
  by_contra hn
  push_neg at hn
  have hzero := sum_nonpos (s := univ) (fun i _ => hn i)
  rw [hv.total] at hzero
  exact one_pos.not_le hzero

theorem mix_positive (hv : Law v) (hw : ∀ i, Positive (W i)) :
    Positive (mix v W) := by
  have hm : ∀ y, 0 < mix v W y := by
    intro y
    obtain ⟨i, hi⟩ := hv.exists_pos
    exact (mul_pos hi ((hw i).pos y)).trans_le
      (single_le_sum (f := fun j => v j * W j y)
        (fun j _ => mul_nonneg (hv.nn j) ((hw j).nn y)) (mem_univ i))
  refine ⟨⟨fun y => (hm y).le, ?_⟩, hm⟩
  unfold mix
  rw [sum_comm]
  simp_rw [← mul_sum, fun i => (hw i).total, mul_one]
  exact hv.total

theorem post_positive (hv : Positive v) (hw : ∀ i, Positive (W i)) (y : Y) :
    Positive (post v W y) := by
  have hm := (mix_positive hv.toLaw hw).pos y
  have hp : ∀ i, 0 < post v W y i :=
    fun i => div_pos (mul_pos (hv.pos i) ((hw i).pos y)) hm
  refine ⟨⟨fun i => (hp i).le, ?_⟩, hp⟩
  unfold post
  rw [← sum_div]
  exact div_self hm.ne'

theorem log_gap {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s * (log t - log s) ≤ t - s := by
  have hh := log_le_sub_one_of_pos (div_pos ht hs)
  rw [log_div ht.ne' hs.ne'] at hh
  have hle := mul_le_mul_of_nonneg_left hh hs.le
  rw [mul_sub s (t/s), mul_div_cancel₀ _ hs.ne', mul_one] at hle
  exact hle

theorem kl_nonneg (hp : Positive P) (hq : Positive Q) : 0 ≤ kl P Q := by
  calc
    0 = ∑ y, (P y - Q y) := by rw [sum_sub_distrib, hp.total, hq.total, sub_self]
    _ ≤ kl P Q := sum_le_sum fun y _ => by
      linarith only [log_gap (hp.pos y) (hq.pos y)]

theorem avg_mix (v : I → ℝ) (W : I → Y → ℝ) (u : Y → ℝ) :
    ∑ i, v i * (∑ y, W i y * u y) = ∑ y, mix v W y * u y := by
  simp_rw [mix, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem center_identity (v : I → ℝ) (W : I → Y → ℝ) (Q : Y → ℝ) :
    ∑ i, v i * kl (W i) Q = info v W + kl (mix v W) Q := by
  unfold info kl
  rw [← avg_mix v W (fun y => log (mix v W y) - log (Q y)), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun y _ => by ring

theorem mix_bounds (hv : Law v) (hc : ∀ i j y, W i y ≤ b * W j y)
    (i : I) (y : Y) :
    W i y ≤ b * mix v W y ∧ mix v W y ≤ b * W i y := by
  refine ⟨?_, hv.avg_le (fun j => hc j i y)⟩
  unfold mix
  rw [mul_sum]
  calc
    W i y = ∑ j, v j * W i y := (hv.avg_const _).symm
    _ ≤ _ := sum_le_sum fun j _ => by
      simpa only [mul_left_comm b] using mul_le_mul_of_nonneg_left (hc i j y) (hv.nn j)

theorem kl_mix_le (hv : Law v) (hw : ∀ i, Positive (W i))
    (hp : Positive P) (hb : ∀ j, kl P (W j) ≤ J) : kl P (mix v W) ≤ J := by
  have hm := mix_positive hv hw
  refine le_trans ?_ (hv.avg_le hb)
  unfold kl
  simp_rw [mul_sum]
  rw [sum_comm (f := fun j y => v j * (P y * (log (P y) - log (W j y))))]
  refine sum_le_sum fun y _ => ?_
  have hl : ∑ j, v j * log (W j y) ≤ log (mix v W y) := by
    apply le_of_mul_le_mul_left _ (hm.pos y)
    have hh := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left
      (log_gap (hm.pos y) ((hw j).pos y)) (hv.nn j))
    simp_rw [mul_left_comm (v _) (mix v W y), mul_sub (v _),
      sum_sub_distrib, hv.avg_const, ← mul_sum] at hh
    rw [sum_sub_distrib, hv.avg_const] at hh
    change mix v W y * (_ - _) ≤ mix v W y - mix v W y at hh
    linarith only [hh]
  simp_rw [mul_left_comm (v _) (P y), ← mul_sum, mul_sub (v _), sum_sub_distrib, hv.avg_const]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) (hp.nn y)

/-! Charging a binary split of the posterior.  The two Bayes equalities
also imply the required martingale identity, by summing over the output. -/

theorem weighted_log {r : Y → ℝ} (hp : 0 < p) (hP : Positive P)
    (hM : Positive M) (hr : ∀ y, 0 < r y) (he : ∀ y, M y * r y = p * P y) :
    ∑ y, M y * (r y * log (r y)) = p * log p + p * kl P M := by
  have hl (y : Y) : log (r y) = log p + log (P y) - log (M y) := by
    have ht := congrArg log (he y)
    rw [log_mul (hM.pos y).ne' (hr y).ne', log_mul hp.ne' (hP.pos y).ne'] at ht
    linarith
  unfold kl
  conv_rhs => lhs; rw [← hP.toLaw.avg_const (p * log p)]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, he, hl]
  ring

variable {r : Y → ℝ}

/-- The uncut identity, before taking a supporting line. -/
theorem binary_identity (hp : 0 < p) (hu : p < 1)
    (hP : Positive P) (hQ : Positive Q) (hM : Positive M)
    (hr : ∀ y, 0 < r y) (hs : ∀ y, r y < 1)
    (he : ∀ y, M y * r y = p * P y)
    (ht : ∀ y, M y * (1-r y) = (1-p) * Q y) (g : ℝ) :
    (∑ y, M y * f g (r y)) - f g p = p * kl P Q - 2*g*binary p P Q M := by
  have hh : ∑ y, M y * h (r y) = h p + binary p P Q M := by
    unfold h binary
    simp_rw [mul_add, sum_add_distrib]
    rw [weighted_log hp hP hM hr he, weighted_log (sub_pos.mpr hu) hQ hM
      (r := fun y => 1-r y) (fun y => sub_pos.mpr (hs y)) ht]
    ring
  have ho : ∑ y, M y * (r y * log (r y / (1-r y))) =
      p * log (p/(1-p)) + p * kl P Q := by
    unfold kl
    conv_rhs => lhs; rw [← hP.toLaw.avg_const (p * log (p/(1-p)))]
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    have hx := congrArg log (he y)
    have hy := congrArg log (ht y)
    have hq := (sub_pos.mpr hu).ne'
    have hz := (sub_pos.mpr (hs y)).ne'
    rw [log_mul (hM.pos y).ne' (hr y).ne', log_mul hp.ne' (hP.pos y).ne'] at hx
    rw [log_mul (hM.pos y).ne' hz, log_mul hq (hQ.pos y).ne'] at hy
    have hv : log (r y / (1-r y)) = log (p/(1-p)) + (log (P y) - log (Q y)) := by
      rw [log_div (hr y).ne' hz, log_div hp.ne' hq]
      linarith
    rw [← mul_assoc, he, hv]
    ring
  simp_rw [fun y => f_eq_odds (hr y) (hs y) g, f_eq_odds hp hu g,
    mul_sub (M _), mul_left_comm (M _) (2*g), sum_sub_distrib, ← mul_sum, ho, hh]
  ring

/-- Real conditional drift from finite, normalized, positive laws. -/
theorem binary_drift (hg : 0 ≤ g) (ha : Good g a) (hp : Good g p)
    (hP : Positive P) (hQ : Positive Q) (hM : Positive M)
    (hr : ∀ y, Good g (r y)) (he : ∀ y, M y * r y = p * P y)
    (ht : ∀ y, M y * (1-r y) = (1-p) * Q y) :
    (∑ y, M y * phi g a (r y)) - phi g a p ≤ p * kl P Q - 2*g*binary p P Q M := by
  have hmart : ∑ y, M y * r y = p := by simp_rw [he, ← mul_sum, hP.total, mul_one]
  have hh := sum_le_sum (s := univ) fun y _ => mul_le_mul_of_nonneg_left
    (cut_support hg ha hp (hr y)) (hM.nn y)
  simp_rw [mul_sub (M _), mul_left_comm (M _) (slope g (min p a)), sum_sub_distrib,
    hM.toLaw.avg_const, ← mul_sum] at hh
  rw [← binary_identity hp.pos hp.lt hP hQ hM (fun y => (hr y).pos)
    (fun y => (hr y).lt) he ht g]
  simp_rw [mul_sub, sum_sub_distrib, hmart, hM.toLaw.avg_const, sub_self, mul_zero,
    sub_zero] at hh
  exact hh

/-! A direct KL comparison. Using the mixture as the first argument
gives the denominator 2 + ρ - p instead of 2 + ρ in the binary bound. -/

private def gap (ρ t : ℝ) := (1+ρ) * (t-1-log t) - (t*log t-t+1)
private def gapSlope (ρ t : ℝ) := (1+ρ) * (1-t⁻¹) - log t

private theorem gap_deriv {t : ℝ} (ht : 0 < t) (ρ : ℝ) :
    HasDerivAt (gap ρ) (gapSlope ρ t) t := by
  have hl := hasDerivAt_log ht.ne'
  have hi := hasDerivAt_id' t
  convert (((hi.sub_const 1).sub hl).const_mul (1+ρ)).sub
    (((hi.mul hl).sub hi).add_const 1) using 1
  unfold gapSlope
  rw [mul_inv_cancel ht.ne']
  ring

private theorem gap_nonneg {t : ℝ} (ht : 0 < t) (hρ : 0 ≤ ρ) (hu : t ≤ exp ρ) :
    0 ≤ gap ρ t := by
  have h1 : gap ρ 1 = 0 := by simp [gap]
  rcases lt_trichotomy t 1 with hl | rfl | hr
  · obtain ⟨z, hz, he⟩ := secant (u := gap ρ) (v := gapSlope ρ) hl
      (fun _ hx => gap_deriv (ht.trans_le hx.1) ρ)
    have hz0 := ht.trans hz.1
    have hs : gapSlope ρ z ≤ 0 := by
      have hh := log_gap hz0 one_pos
      rw [log_one] at hh
      apply le_of_mul_le_mul_left _ hz0
      unfold gapSlope
      rw [mul_sub, mul_left_comm z, mul_sub z, mul_one, mul_inv_cancel hz0.ne']
      linarith only [hh, mul_nonpos_of_nonneg_of_nonpos hρ (sub_nonpos.mpr hz.2.le)]
    linarith only [h1, he, mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hl.le)]
  · exact h1.ge
  · obtain ⟨z, hz, he⟩ := secant (u := gap ρ) (v := gapSlope ρ) hr
      (fun _ hx => gap_deriv (one_pos.trans_le hx.1) ρ)
    have hz0 := one_pos.trans hz.1
    have hs : 0 ≤ gapSlope ρ z := by
      have hh := log_le_log hz0 (hz.2.le.trans hu)
      rw [log_exp] at hh
      apply le_of_mul_le_mul_left _ hz0
      unfold gapSlope
      rw [mul_sub, mul_left_comm z, mul_sub z, mul_one, mul_inv_cancel hz0.ne']
      linarith only [log_le_sub_one_of_pos hz0,
        mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hz.1.le)]
    linarith only [h1, he, mul_nonneg hs (sub_nonneg.mpr hr.le)]

theorem kl_reverse (hP : Positive P) (hQ : Positive Q) (hρ : 0 ≤ ρ)
    (hc : ∀ y, P y ≤ exp ρ * Q y) :
    kl P Q ≤ (1+ρ) * kl Q P := by
  have h (y : Y) :
      P y * (log (P y) - log (Q y)) - P y + Q y ≤
      (1+ρ) * (Q y * (log (Q y) - log (P y)) - Q y + P y) := by
    have hp := hP.pos y
    have hq := hQ.pos y
    have hh := mul_nonneg hq.le (gap_nonneg (div_pos hp hq) hρ
      ((div_le_iff hq).mpr (hc y)))
    unfold gap at hh
    rw [log_div hp.ne' hq.ne'] at hh
    simp only [mul_sub, mul_add, mul_left_comm (Q y) (1+ρ),
      ← mul_assoc (Q y) (P y / Q y), mul_div_cancel₀ _ hq.ne'] at hh
    linarith only [hh]
  have hh := sum_le_sum (s := univ) (fun y _ => h y)
  simp_rw [← mul_sum, sum_add_distrib, sum_sub_distrib, hP.total, hQ.total,
    sub_add_cancel] at hh
  exact hh

theorem binary_center (hm : ∀ y, M y = p * P y + (1-p) * Q y) :
    p * kl P Q = binary p P Q M + kl M Q := by
  unfold binary kl
  simp_rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [hm]
  ring

theorem binary_lower (hp : 0 < p) (hu : p < 1) (hρ : 0 ≤ ρ)
    (hP : Positive P) (hQ : Positive Q) (hM : Positive M)
    (hm : ∀ y, M y = p * P y + (1-p) * Q y) (hc : ∀ y, M y ≤ exp ρ * Q y) :
    p * (1-p) * kl P Q ≤ (2+ρ-p) * binary p P Q M := by
  have h1 := mul_le_mul_of_nonneg_left (kl_reverse hM hQ hρ hc)
    (sub_nonneg.mpr hu.le)
  have h2 := mul_nonneg (add_nonneg one_pos.le hρ) (mul_nonneg hp.le (kl_nonneg hP hM))
  have h3 := congrArg (fun z => (1-p)*z) (binary_center hm)
  dsimp only at h3
  unfold binary at *
  linarith only [h1,h2,h3]

/-! The entropy drift. We keep the factor 3/4 in the elementary
exponential remainder, hence 3/2 in the final information loss. -/

theorem log_moment_bound (hρ : 0 ≤ ρ) {z : ℝ} (hu : z ≤ ρ) :
    z^2 ≤ 2 * (1+ρ) * (exp (-z) - 1 + z) := by
  let u := fun t : ℝ => 2 * (1+ρ) * (exp (-t) - 1 + t) - t^2
  let s := fun t : ℝ => 2 * (1+ρ) * (1-exp (-t)) - 2*t
  have hd (t : ℝ) : HasDerivAt u (s t) t := by
    have hi := hasDerivAt_id' t
    convert (((hi.neg.exp.sub_const 1).add hi).const_mul (2*(1+ρ))).sub
      (hi.pow 2) using 1
    dsimp only [s]
    norm_num
    ring_nf
    simp
  have h0 : u 0 = 0 := by simp [u]
  apply sub_nonneg.mp
  change 0 ≤ u z
  rcases lt_trichotomy z 0 with hl | rfl | hr
  · obtain ⟨t, ht, he⟩ := secant hl (fun x _ => hd x)
    have hs : s t ≤ 0 := by
      have hh := add_one_le_exp (-t)
      dsimp only [s]
      linarith only [hh, mul_nonpos_of_nonneg_of_nonpos hρ (show 1-exp (-t) ≤ 0 by
        linarith [ht.2])]
    linarith only [h0, he, mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hl.le)]
  · exact h0.ge
  · obtain ⟨t, ht, he⟩ := secant hr (fun x _ => hd x)
    have hs : 0 ≤ s t := by
      have hh := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_pos (-t)).le
      rw [← exp_add, add_neg_self, exp_zero] at hh
      have hn : 0 ≤ 1-exp (-t) := sub_nonneg.mpr
        ((exp_monotone (neg_nonpos.mpr ht.1.le)).trans_eq exp_zero)
      dsimp only [s]
      linarith only [hh, mul_le_mul_of_nonneg_right (ht.2.le.trans hu) hn]
    linarith only [h0, he, mul_nonneg hs (sub_nonneg.mpr hr.le)]

def eta (d ρ : ℝ) := (3/2 : ℝ) * d * (1+ρ)

theorem exp_quadratic {z : ℝ} (hz : |z| ≤ ρ) (hd : 0 ≤ d) (hsmall : d*ρ ≤ 1) :
    exp (d*z) ≤ 1 + d*z + 3/4 * (d*z)^2 := by
  have hb : |d*z| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hd]
    exact (mul_le_mul_of_nonneg_left hz hd).trans hsmall
  have ht := (le_abs_self _).trans (exp_bound hb (n := 2) (by norm_num))
  rw [sq_abs] at ht
  norm_num [sum_range_succ, Nat.factorial] at ht
  linarith only [ht]

theorem exp_remainder {z : ℝ} (hz : |z| ≤ ρ) (hd : 0 ≤ d) (hsmall : d*ρ ≤ 1) :
    exp (d*z) ≤ 1 + d*z + d * eta d ρ * (exp (-z) - 1 + z) := by
  have ht := exp_quadratic hz hd hsmall
  have hh := log_moment_bound ((abs_nonneg z).trans hz) ((le_abs_self z).trans hz)
  unfold eta
  linarith only [ht, mul_le_mul_of_nonneg_left hh (sq_nonneg d)]

theorem row_moment (hP : Positive P) (hQ : Positive Q)
    (hc : ∀ y, |log (P y) - log (Q y)| ≤ ρ) (hd : 0 ≤ d) (hs : d*ρ ≤ 1) :
    (∑ y, P y * exp (d * (log (P y) - log (Q y)))) ≤
      1 + d * (1 + eta d ρ) * kl P Q := by
  have hi (y : Y) :
      P y * exp (d * (log (P y) - log (Q y))) ≤
      P y + d * (1 + eta d ρ) * (P y * (log (P y) - log (Q y))) +
        d * eta d ρ * (Q y - P y) := by
    refine (mul_le_mul_of_nonneg_left (exp_remainder (hc y) hd hs) (hP.nn y)).trans ?_
    rw [neg_sub, exp_sub, exp_log (hQ.pos y), exp_log (hP.pos y)]
    have he := mul_div_cancel₀ (Q y) (hP.pos y).ne'
    linarith only [congrArg (fun t => d * eta d ρ * t) he]
  have hh := sum_le_sum (s := univ) (fun y _ => hi y)
  simp_rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hP.total, hQ.total,
    sub_self, mul_zero, add_zero] at hh
  exact hh

def powerSum (d : ℝ) (v : I → ℝ) := ∑ i, v i ^ (1+d)
def tilt (d : ℝ) (v : I → ℝ) (i : I) := v i ^ (1+d) / powerSum d v
def F (d : ℝ) (v : I → ℝ) :=
  if d = 0 then ∑ i, v i * log (v i) else log (powerSum d v) / d

theorem powerSum_pos (hv : Positive v) (d : ℝ) : 0 < powerSum d v := by
  obtain ⟨i, hi⟩ := hv.exists_pos
  exact (rpow_pos_of_pos hi (1+d)).trans_le
    (single_le_sum (f := fun j => v j ^ (1+d))
      (fun j _ => rpow_nonneg (hv.nn j) _) (mem_univ i))

theorem tilt_positive (hv : Positive v) (d : ℝ) : Positive (tilt d v) := by
  have hp := powerSum_pos hv d
  have ht : ∀ i, 0 < tilt d v i := fun i => div_pos (rpow_pos_of_pos (hv.pos i) _) hp
  refine ⟨⟨fun i => (ht i).le, ?_⟩, ht⟩
  unfold tilt
  rw [← sum_div]
  exact div_self hp.ne'

theorem shannon_identity (hv : Positive v) (hw : ∀ i, Positive (W i)) :
    (∑ y, mix v W y * F 0 (post v W y)) - F 0 v = info v W := by
  have hm := mix_positive hv.toLaw hw
  have hh (i : I) := weighted_log (hv.pos i) (hw i) hm
    (r := fun y => post v W y i) (fun y => (post_positive hv hw y).pos i)
    (fun y => mul_div_cancel₀ _ (hm.pos y).ne')
  simp only [F, if_true, mul_sum]
  rw [sum_comm]
  simp_rw [hh, sum_add_distrib, add_sub_cancel_left]
  rfl

theorem power_factor {s : ℝ} (hs : 0 < s) (d : ℝ) :
    s ^ (1+d) = s * exp (d * log s) := by
  rw [rpow_add hs, rpow_one, rpow_def_of_pos hs, mul_comm (log s)]

/-- Factorization at one output, with an arbitrary reference row.
Choosing the tilted mixture as reference makes the moment cost proportional
to the information under the tilted prior. -/
theorem power_update (hv : Positive v) (hw : ∀ i, Positive (W i))
    (Q : Y → ℝ) (y : Y) (d : ℝ) :
    mix v W y * (powerSum d (post v W y) / powerSum d v /
      exp (d * (log (Q y) - log (mix v W y)))) =
    ∑ i, tilt d v i * (W i y * exp (d * (log (W i y) - log (Q y)))) := by
  have hm := (mix_positive hv.toLaw hw).pos y
  have ht := (powerSum_pos hv d).ne'
  have he := (exp_pos (d * (log (Q y) - log (mix v W y)))).ne'
  conv_lhs => arg 2; lhs; lhs; unfold powerSum
  rw [sum_div, sum_div, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hy := (post_positive hv hw y).pos i
  have hl : log (post v W y i) = log (v i) + log (W i y) - log (mix v W y) := by
    rw [post, log_div (mul_pos (hv.pos i) ((hw i).pos y)).ne' hm.ne',
      log_mul (hv.pos i).ne' ((hw i).pos y).ne']
  have hx : exp (d * log (post v W y i)) = exp (d * log (v i)) *
      exp (d * (log (W i y) - log (Q y))) * exp (d * (log (Q y) - log (mix v W y))) := by
    rw [hl, ← exp_add, ← exp_add]
    congr 1
    ring
  rw [tilt, power_factor hy, hx, power_factor (hv.pos i), post]
  field_simp [hm.ne', ht, he]
  ring

theorem entropy_point (hv : Positive v) (hw : ∀ i, Positive (W i))
    (Q : Y → ℝ) (y : Y) (hd : 0 < d) :
    d * (mix v W y * (F d (post v W y) - F d v + (log (mix v W y) - log (Q y)))) ≤
      (∑ i, tilt d v i * (W i y * exp (d * (log (W i y) - log (Q y))))) - mix v W y := by
  have hp := powerSum_pos (post_positive hv hw y) d
  have ht := powerSum_pos hv d
  have he := exp_pos (d * (log (Q y) - log (mix v W y)))
  have hl := log_le_sub_one_of_pos (div_pos (div_pos hp ht) he)
  rw [log_div (div_pos hp ht).ne' he.ne', log_div hp.ne' ht.ne', log_exp] at hl
  have hle := mul_le_mul_of_nonneg_left hl ((mix_positive hv.toLaw hw).nn y)
  rw [mul_sub _ (_ / _), power_update hv hw Q, mul_one] at hle
  unfold F
  rw [if_neg hd.ne', if_neg hd.ne', mul_left_comm d, mul_add d, mul_sub d,
    mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne']
  linarith only [hle]

theorem log_range (hv : Law v) (hw : ∀ i, Positive (W i))
    (hc : ∀ i j y, W i y ≤ exp ρ * W j y) (i : I) (y : Y) :
    |log (W i y) - log (mix v W y)| ≤ ρ := by
  have hQ := mix_positive hv hw
  obtain ⟨h1,h2⟩ := mix_bounds hv hc i y
  have h3 := log_le_log ((hw i).pos y) h1
  have h4 := log_le_log (hQ.pos y) h2
  rw [log_mul (exp_pos _).ne' (hQ.pos y).ne', log_exp] at h3
  rw [log_mul (exp_pos _).ne' ((hw i).pos y).ne', log_exp] at h4
  rw [abs_le]
  constructor <;> linarith only [h3,h4]

/-- The sum of pointwise log bounds for any chosen reference. -/
theorem moment_drift (hv : Positive v) (hw : ∀ i, Positive (W i))
    (Q : Y → ℝ) (hd : 0 < d) :
    d * ((∑ y, mix v W y * F d (post v W y)) - F d v + kl (mix v W) Q) ≤
      (∑ i, tilt d v i * (∑ y, W i y * exp (d * (log (W i y) - log (Q y))))) - 1 := by
  have hm := mix_positive hv.toLaw hw
  have hh := sum_le_sum (s := univ) fun y _ => entropy_point hv hw Q y hd
  simp_rw [← mul_sum, mul_add (mix v W _), mul_sub (mix v W _)
    (F d _), sum_add_distrib, sum_sub_distrib, hm.toLaw.avg_const, hm.total] at hh
  rw [sum_comm (f := fun y i => tilt d v i *
    (W i y * exp (d * (log (W i y) - log (Q y)))))] at hh
  simp_rw [← mul_sum] at hh
  exact hh

/-- This stronger version retains the output divergence. -/
theorem renyi_drift (hv : Positive v) (hw : ∀ i, Positive (W i))
    (hc : ∀ i j y, W i y ≤ exp ρ * W j y) (hd : 0 < d) (hs : d*ρ ≤ 1) :
    (∑ y, mix v W y * F d (post v W y)) - F d v +
        kl (mix v W) (mix (tilt d v) W) ≤
      (1 + eta d ρ) * info (tilt d v) W := by
  have ht := tilt_positive hv d
  have hQ := mix_positive ht.toLaw hw
  have hz := log_range ht.toLaw hw hc
  have hu := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (row_moment (hw i) hQ (hz i) hd.le hs) (ht.nn i)
  simp_rw [mul_add (tilt d v _), mul_one, mul_left_comm (tilt d v _) (d * _),
    sum_add_distrib, ht.total, ← mul_sum] at hu
  have hh := moment_drift hv hw (mix (tilt d v) W) hd
  apply le_of_mul_le_mul_left _ hd
  unfold info
  linarith only [hh,hu]

theorem tilt_zero (hv : Law v) : tilt 0 v = v := by
  funext i
  simp [tilt, powerSum, hv.total]

theorem entropy_drift (hv : Positive v) (hw : ∀ i, Positive (W i))
    (hc : ∀ i j y, W i y ≤ exp ρ * W j y) (hd : 0 ≤ d) (hs : d*ρ ≤ 1) :
    (∑ y, mix v W y * F d (post v W y)) - F d v ≤
      (1 + eta d ρ) * info (tilt d v) W := by
  rcases hd.eq_or_lt with h | h
  · subst d
    rw [shannon_identity hv hw, tilt_zero hv.toLaw]
    simp [eta]
  · exact le_trans (le_add_of_nonneg_right
      (kl_nonneg (mix_positive hv.toLaw hw) (mix_positive (tilt_positive hv d).toLaw hw)))
      (renyi_drift hv hw hc h hs)

theorem additive_moment (hP : Positive P) (Q : Y → ℝ)
    (hc : ∀ y, |log (P y) - log (Q y)| ≤ ρ) (hd : 0 ≤ d) (hs : d*ρ ≤ 1) :
    (∑ y, P y * exp (d * (log (P y) - log (Q y)))) ≤
      (1 + 3/4 * (d*ρ)^2) + d * kl P Q := by
  have hi (y : Y) :
      P y * exp (d * (log (P y) - log (Q y))) ≤
      P y * (1 + 3/4 * (d*ρ)^2) + d * (P y * (log (P y) - log (Q y))) := by
    have hz := mul_le_mul_of_nonneg_left (hc y) hd
    rw [← abs_of_nonneg hd, ← abs_mul] at hz
    rw [abs_of_nonneg hd] at hz
    have hz2 := pow_le_pow_left (abs_nonneg _) hz 2
    rw [sq_abs] at hz2
    rw [mul_left_comm d, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [exp_quadratic (hc y) hd hs,hz2]) (hP.nn y)
  have hh := sum_le_sum (s := univ) (fun y _ => hi y)
  rw [sum_add_distrib, hP.toLaw.avg_const, ← mul_sum] at hh
  exact hh

theorem entropy_additive (hv : Positive v) (hw : ∀ i, Positive (W i))
    (hc : ∀ i j y, W i y ≤ exp ρ * W j y) (hd : 0 ≤ d) (hs : d*ρ ≤ 1) :
    (∑ y, mix v W y * F d (post v W y)) - F d v ≤
      info (tilt d v) W + 3/4*d*ρ^2 := by
  rcases hd.eq_or_lt with h | h
  · subst d
    rw [shannon_identity hv hw, tilt_zero hv.toLaw]
    simp
  have ht := tilt_positive hv d
  have hz := log_range ht.toLaw hw hc
  have hu := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (additive_moment (hw i) _ (hz i) h.le hs) (ht.nn i)
  simp_rw [mul_add (tilt d v _) (1 + _), mul_left_comm (tilt d v _) d,
    sum_add_distrib, ht.toLaw.avg_const, ← mul_sum] at hu
  have hh := moment_drift hv hw (mix (tilt d v) W) h
  have hk := mul_nonneg h.le (kl_nonneg (mix_positive hv.toLaw hw)
    (mix_positive ht.toLaw hw))
  apply le_of_mul_le_mul_left _ h
  unfold info
  linarith only [hh,hu,hk]

/-! Splitting an arbitrary message set into a distinguished message
and all its rivals. The latter form a prior with one zero weight. -/

open scoped Classical

theorem pair_le (hv : Law v) {i j : I} (hj : j ≠ i) : v i + v j ≤ 1 := by
  have hu := add_sum_erase univ v (mem_univ i)
  rw [← hv.total, ← hu]
  exact add_le_add_left (single_le_sum (f := v) (fun k _ => hv.nn k)
    (mem_erase.mpr ⟨hj, mem_univ _⟩)) _

theorem Positive.lt_one [Nontrivial I] (hv : Positive v) (i : I) : v i < 1 := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact (lt_add_of_pos_right _ (hv.pos j)).trans_le (pair_le hv.toLaw hj)

def rivals (v : I → ℝ) (i j : I) := if j = i then 0 else v j / (1-v i)

theorem split_avg [Nontrivial I] (hv : Positive v) (i : I) (u : I → ℝ) :
    (∑ j, v j * u j) = v i * u i + (1-v i) * ∑ j, rivals v i j * u j := by
  have hn := (sub_pos.mpr (hv.lt_one i)).ne'
  have hh (j : I) : v j * u j =
      (if j = i then v j * u j else 0) + (1-v i) * (rivals v i j * u j) := by
    unfold rivals
    split
    · simp
    · rw [← mul_assoc, mul_div_cancel₀ _ hn, zero_add]
  conv_lhs => arg 2; ext j; rw [hh j]
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ i), mul_sum]

theorem rivals_law [Nontrivial I] (hv : Positive v) (i : I) :
    Law (rivals v i) := by
  refine ⟨fun j => ?_, ?_⟩
  · unfold rivals
    split
    · exact le_rfl
    · exact div_nonneg (hv.nn j) (sub_nonneg.mpr (hv.lt_one i).le)
  · have hh := split_avg hv i (fun _ => 1)
    simp only [mul_one, hv.total] at hh
    apply mul_left_cancel₀ (sub_pos.mpr (hv.lt_one i)).ne'
    linarith

theorem split_mix [Nontrivial I] (hv : Positive v) (i : I) (W : I → Y → ℝ) (y : Y) :
    mix v W y = v i * W i y + (1-v i) * mix (rivals v i) W y :=
  split_avg hv i (fun j => W j y)

theorem split_info [Nontrivial I] (hv : Positive v) (i : I) (W : I → Y → ℝ) :
    info v W = binary (v i) (W i) (mix (rivals v i) W) (mix v W) +
      (1-v i) * info (rivals v i) W := by
  rw [info, split_avg hv i, center_identity]
  unfold binary
  ring

theorem post_split [Nontrivial I] (hv : Positive v) (hw : ∀ i, Positive (W i))
    (i : I) (y : Y) :
    mix v W y * post v W y i = v i * W i y ∧
    mix v W y * (1-post v W y i) = (1-v i) * mix (rivals v i) W y := by
  have he : mix v W y * post v W y i = v i * W i y :=
    mul_div_cancel₀ _ ((mix_positive hv.toLaw hw).pos y).ne'
  refine ⟨he, ?_⟩
  rw [mul_sub, mul_one, he]
  linarith only [split_mix hv i W y]

theorem tilt_bound (hv : Positive v) (hd : 0 ≤ d)
    (i : I) (hi : ∀ j, v j ≤ v i) (j : I) : v i * tilt d v j ≤ v j := by
  have hh : v i * v i ^ d ≤ powerSum d v := by
    have ht := single_le_sum (f := fun k => v k ^ (1+d))
      (fun k _ => rpow_nonneg (hv.nn k) (1+d)) (mem_univ i)
    dsimp only at ht
    rw [rpow_add (hv.pos i), rpow_one] at ht
    exact ht
  rw [tilt, ← mul_div_assoc, div_le_iff (powerSum_pos hv d)]
  rw [rpow_add (hv.pos j), rpow_one, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (rpow_le_rpow (hv.nn j) (hi j) hd) (hv.nn i)).trans hh)
    (hv.nn j)

theorem tilt_info_le (hv : Positive v) (hw : ∀ i, Positive (W i))
    (hd : 0 ≤ d) (i : I) (hi : ∀ j, v j ≤ v i) :
    v i * info (tilt d v) W ≤ info v W := by
  have hm := mix_positive hv.toLaw hw
  have ht := mix_positive (tilt_positive hv d).toLaw hw
  have hh := le_add_of_nonneg_right (a := info (tilt d v) W) (kl_nonneg ht hm)
  rw [← center_identity] at hh
  refine (mul_le_mul_of_nonneg_left hh (hv.nn i)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (tilt_bound hv hd i hi j) (kl_nonneg (hw j) hm)

/-! An odds crossing can involve only one message. We use
cross-multiplied odds to avoid divisions by small rival masses. -/

variable {R : ℝ}

def cut (R : ℝ) := R / (1+R)

theorem cut_facts (hR : 0 < R) :
    0 < cut R ∧ cut R < 1 ∧ R * (1-cut R) = cut R := by
  have ht : 0 < 1+R := by positivity
  unfold cut
  refine ⟨div_pos hR ht, (div_lt_iff ht).mpr (by linarith), ?_⟩
  field_simp

theorem from_heavy (hg : 1 ≤ g) (hp : 0 < p) (hu : p < 1)
    (hh : 4*g*(1-p) ≤ p) : Good g p ∧ 4/5 ≤ p := by
  have hh' : 4*(1-p) ≤ 4*g*(1-p) := by
    linarith only [mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hu.le)]
  exact ⟨⟨hp, hu, by linarith⟩, by linarith⟩

theorem cut_good (hg : 1 ≤ g) (hR : 4*g ≤ R) :
    Good g (cut R) ∧ 4/5 ≤ cut R := by
  obtain ⟨hp,hu,he⟩ := cut_facts (show 0 < R by linarith)
  exact from_heavy hg hp hu ((mul_le_mul_of_nonneg_right hR
    (sub_nonneg.mpr hu.le)).trans_eq he)

theorem crossing [Nontrivial I] (hv : Positive v) (hw : ∀ i, Positive (W i))
    (hc : ∀ i j y, W i y ≤ b * W j y) (hg : 1 ≤ g) (hb : 1 ≤ b)
    (hR : 4*g*b^2 ≤ R) (i : I)
    (hact : cut R < v i ∨ ∃ y, cut R < post v W y i) :
    4*g*b*(1-v i) ≤ v i ∧ ∀ y, 4*g*(1-post v W y i) ≤ post v W y i := by
  have hb0 : 0 < b := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hup {t : ℝ} (hu : t < 1) (ht : cut R < t) : 4*g*b^2*(1-t) ≤ t := by
    have hh := (div_lt_iff (show 0 < 1+R by positivity)).mp ht
    exact (mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr hu.le)).trans (by linarith)
  have hp := hv.pos i
  have hq := sub_pos.mpr (hv.lt_one i)
  have hr := rivals_law hv i
  have hm := mix_positive hv.toLaw hw
  have hQ := mix_positive hr hw
  have hpar : 4*g*b*(1-v i) ≤ v i := by
    rcases hact with ht | ⟨y,ht⟩
    · have h1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*g*b*(1-v i) by positivity)
      linarith only [h1,hup (hv.lt_one i) ht]
    · obtain ⟨he,hs⟩ := post_split hv hw i y
      have h1 := mul_le_mul_of_nonneg_left (hup ((post_positive hv hw y).lt_one i) ht)
        (hm.nn y)
      rw [mul_left_comm (mix v W y), he, hs] at h1
      have h2 := mul_le_mul_of_nonneg_left (mix_bounds hr hc i y).1 hp.le
      apply le_of_mul_le_mul_right _ (mul_pos hb0 (hQ.pos y))
      linarith only [h1,h2]
  refine ⟨hpar, fun y => ?_⟩
  obtain ⟨he,hs⟩ := post_split hv hw i y
  apply le_of_mul_le_mul_left _ (hm.pos y)
  rw [mul_left_comm (mix v W y), he, hs]
  have h1 := mul_le_mul_of_nonneg_left (mix_bounds hr hc i y).2
    (show 0 ≤ 4*g*(1-v i) by positivity)
  linarith only [h1,mul_le_mul_of_nonneg_right hpar ((hw i).nn y)]

def correction (g a : ℝ) (v : I → ℝ) := ∑ i, phi g a (v i)

theorem unique_correction (hv : Law v) (i : I) (hi : 4/5 ≤ v i) (ha : 4/5 ≤ a) :
    correction g a v = phi g a (v i) := by
  unfold correction
  refine sum_eq_single i (fun j _ hj => ?_) (fun hn => (hn (mem_univ i)).elim)
  exact if_pos (show v j ≤ a by linarith only [hi, ha, pair_le hv hj])

/-- Closing the binary charge. No assumption relating the binary
information directly to J is needed. -/
theorem charge {D B T : ℝ} (hg : 1 ≤ g) (hb : 1 ≤ b) (hJ : g*C = J)
    (hp : 4/5 ≤ p) (hu : p < 1) (ho : 4*g*b*(1-p) ≤ p)
    (hB : 0 ≤ B) (hl : p*(1-p)*D ≤ 2*b*B) (hD : D ≤ J)
    (hi : p*T ≤ B + (1-p)*C) :
    g*T + (p*D - 2*g*B) ≤ J := by
  have hp0 : 0 < p := by linarith
  have hg0 : 0 ≤ g := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hq := sub_pos.mpr hu
  have he : 2*b*(1-p) ≤ p*g*(2*p-1) := by
    have h1 := mul_le_mul_of_nonneg_right hg (mul_nonneg hb0 hq.le)
    have h2 := mul_le_mul_of_nonneg_right hg (show 0 ≤ 2*p-1 by linarith)
    have h3 : 1/2 ≤ g*(2*p-1) := by linarith
    linarith only [ho,h1,mul_le_mul_of_nonneg_left h3 hp0.le]
  have hgain : (1-p)^2*D ≤ g*(2*p-1)*B := by
    apply le_of_mul_le_mul_left _ hp0
    linarith only [mul_le_mul_of_nonneg_right he hB, mul_le_mul_of_nonneg_left hl hq.le]
  have hcost : g*((1-p)*C) = (1-p)*J := by rw [mul_left_comm, hJ]
  apply le_of_mul_le_mul_left _ hp0
  linarith only [hcost,hgain, mul_le_mul_of_nonneg_left hi hg0,
    mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*p-1 by linarith)]

/-! The one-step statement. The experiment hypotheses mention only
rows, prior-independent caps, and ordinary Shannon information. -/

structure Experiment (W : I → Y → ℝ) (ρ C J : ℝ) : Prop where
  rows : ∀ i, Positive (W i)
  rho : 0 ≤ ρ
  ratio : ∀ i j y, W i y ≤ exp ρ * W j y
  diameter : ∀ i j, kl (W i) (W j) ≤ J
  capacity : ∀ u : I → ℝ, Law u → info u W ≤ C
  cost : 0 < C
  ordered : C ≤ J

def U (g a d : ℝ) (v : I → ℝ) := g * F d v + correction g a v

theorem Experiment.width (hw : Experiment W ρ C J) : 1 ≤ exp ρ :=
  (exp_zero.symm.le.trans (exp_monotone hw.rho))

theorem large_cut (hg : 1 ≤ g) (hb : 1 ≤ b) (hR : 4*g*b^2 ≤ R) : 4*g ≤ R := by
  have h1 := one_le_pow_of_one_le hb 2
  exact le_trans (le_mul_of_one_le_right (by linarith) h1) hR

theorem leading_charge [Nontrivial I] (hv : Positive v) (hw : Experiment W ρ C J)
    (hg : 1 ≤ g) (hJ : g*C = J) (hd : 0 ≤ d)
    (hR : 4*g*(exp ρ)^2 ≤ R) (i : I)
    (hact : cut R < v i ∨ ∃ y, cut R < post v W y i) :
    g * info (tilt d v) W + ((∑ y, mix v W y * correction g (cut R) (post v W y)) -
      correction g (cut R) v) ≤ J := by
  have hg0 : 0 ≤ g := by linarith
  have hp := hv.pos i
  have hu := hv.lt_one i
  have hq := sub_pos.mpr hu
  have hm := mix_positive hv.toLaw hw.rows
  have hr := rivals_law hv i
  have hQ := mix_positive hr hw.rows
  have hrp := post_positive hv hw.rows
  obtain ⟨hpar,hchi⟩ := crossing hv hw.rows hw.ratio hg hw.width hR i hact
  obtain ⟨hcut,hca⟩ := cut_good hg (large_cut hg hw.width hR)
  have hpp : 4*g*(1-v i) ≤ v i := by
    linarith only [hpar, mul_le_mul_of_nonneg_left hw.width
      (show 0 ≤ 4*g*(1-v i) by positivity)]
  obtain ⟨hgp,hpa⟩ := from_heavy hg hp hu hpp
  have hchild (y : Y) := from_heavy hg ((hrp y).pos i) ((hrp y).lt_one i) (hchi y)
  have hφ := binary_drift hg0 hcut hgp (hw.rows i) hQ hm
    (r := fun y => post v W y i) (fun y => (hchild y).1)
    (fun y => (post_split hv hw.rows i y).1) (fun y => (post_split hv hw.rows i y).2)
  simp_rw [unique_correction hv.toLaw i hpa hca,
    fun y => unique_correction (g := g) (hrp y).toLaw i (hchild y).2 hca]
  refine le_trans (add_le_add_left hφ _) ?_
  have hB : 0 ≤ binary (v i) (W i) (mix (rivals v i) W) (mix v W) :=
    add_nonneg (mul_nonneg hp.le (kl_nonneg (hw.rows i) hm))
      (mul_nonneg hq.le (kl_nonneg hQ hm))
  have hcap (y : Y) : mix v W y ≤ exp ρ * mix (rivals v i) W y := by
    rw [split_mix hv i W]
    have h1 := mul_le_mul_of_nonneg_left (mix_bounds hr hw.ratio i y).1 hp.le
    have h2 := mul_le_mul_of_nonneg_left hw.width (mul_nonneg hq.le (hQ.nn y))
    linarith only [h1,h2]
  have hlow := binary_lower hp hu hw.rho (hw.rows i) hQ hm (split_mix hv i W) hcap
  have hden : 2+ρ-v i ≤ 2*exp ρ := by
    linarith only [hp, add_one_le_exp ρ, hw.width]
  have hD := kl_mix_le hr hw.rows (hw.rows i) (hw.diameter i)
  have hmax (j : I) : v j ≤ v i := by
    by_cases he : j = i
    · exact le_of_eq (congrArg v he)
    · linarith only [pair_le hv.toLaw he,hpa]
  refine charge hg hw.width hJ hpa hu hpar hB
    (hlow.trans (mul_le_mul_of_nonneg_right hden hB)) hD ?_
  refine (tilt_info_le hv hw.rows hd i hmax).trans ?_
  rw [split_info hv i W]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (hw.capacity _ hr) hq.le) _

theorem total_charge [Nontrivial I] (hv : Positive v) (hw : Experiment W ρ C J)
    (hg : 1 ≤ g) (hJ : g*C = J) (hd : 0 ≤ d) (hR : 4*g*(exp ρ)^2 ≤ R) :
    g * info (tilt d v) W + ((∑ y, mix v W y * correction g (cut R) (post v W y)) -
      correction g (cut R) v) ≤ J := by
  by_cases hact : ∃ i, cut R < v i ∨ ∃ y, cut R < post v W y i
  · obtain ⟨i, hi⟩ := hact
    exact leading_charge hv hw hg hJ hd hR i hi
  push_neg at hact
  have h1 (i : I) : phi g (cut R) (v i) = 0 := if_pos (hact i).1
  have h2 (y : Y) (i : I) : phi g (cut R) (post v W y i) = 0 :=
    if_pos ((hact i).2 y)
  simp only [correction, h1, h2, sum_const_zero, mul_zero, sub_zero, add_zero]
  exact (mul_le_mul_of_nonneg_left (hw.capacity _ (tilt_positive hv d).toLaw)
    (by linarith : 0 ≤ g)).trans_eq hJ

/-- General odds threshold. The excess is charged to the actual tilted
information and can be strictly smaller than the capacity surcharge. -/
theorem drift_general [Nontrivial I] (hv : Positive v) (hw : Experiment W ρ C J)
    (hg : 1 ≤ g) (hJ : g*C = J) (hd : 0 ≤ d) (hs : d*ρ ≤ 1)
    (hR : 4*g*(exp ρ)^2 ≤ R) :
    (∑ y, mix v W y * U g (cut R) d (post v W y)) - U g (cut R) d v ≤
      J + g * eta d ρ * info (tilt d v) W := by
  have hh := total_charge hv hw hg hJ hd hR
  have hdF := mul_le_mul_of_nonneg_left
    (entropy_drift hv hw.rows hw.ratio hd hs) (show 0 ≤ g by linarith)
  simp_rw [U, mul_add (mix v W _), mul_left_comm (mix v W _) g,
    sum_add_distrib, ← mul_sum]
  linarith only [hh,hdF]

def threshold (g ρ : ℝ) := cut (4*g*(exp ρ)^2)

/-- One active history of the feedback converse, with g = J/C and the
paper's smaller cutoff. This covers both d = 0 and the positive orders. -/
theorem local_drift [Nontrivial I] (hv : Positive v) (hw : Experiment W ρ C J)
    (hd : 0 ≤ d) (hs : d*ρ ≤ 1) :
    (∑ y, mix v W y * U (J/C) (threshold (J/C) ρ) d (post v W y)) -
      U (J/C) (threshold (J/C) ρ) d v ≤ (1 + 3/2*d*(1+ρ)) * J := by
  have hg := (one_le_div hw.cost).mpr hw.ordered
  have hJ := div_mul_cancel₀ J hw.cost.ne'
  refine (drift_general hv hw hg hJ hd hs le_rfl).trans ?_
  have h0 : 0 ≤ (J/C) * eta d ρ :=
    mul_nonneg (zero_le_one.trans hg) (by have := hw.rho; unfold eta; positivity)
  have hi := mul_le_mul_of_nonneg_left (hw.capacity _ (tilt_positive hv d).toLaw) h0
  rw [mul_right_comm (J/C) _ C, hJ] at hi
  unfold eta at *
  linarith only [hi]

/-- Alternative additive form for every admissible cutoff. -/
theorem additive_drift [Nontrivial I] (hv : Positive v) (hw : Experiment W ρ C J)
    (hg : 1 ≤ g) (hJ : g*C = J) (hd : 0 ≤ d) (hs : d*ρ ≤ 1)
    (hR : 4*g*(exp ρ)^2 ≤ R) :
    (∑ y, mix v W y * U g (cut R) d (post v W y)) - U g (cut R) d v ≤
      J + 3/4*g*d*ρ^2 := by
  have hh := total_charge hv hw hg hJ hd hR
  have hdF := mul_le_mul_of_nonneg_left
    (entropy_additive hv hw.rows hw.ratio hd hs) (show 0 ≤ g by linarith)
  simp_rw [U, mul_add (mix v W _), mul_left_comm (mix v W _) g,
    sum_add_distrib, ← mul_sum]
  linarith only [hh,hdF]

/-- The earlier odds 16 g b^3 also work. -/
theorem candidate_drift [Nontrivial I] (hv : Positive v) (hw : Experiment W ρ C J)
    (hd : 0 ≤ d) (hs : d*ρ ≤ 1) :
    (∑ y, mix v W y * U (J/C) (cut (16*(J/C)*(exp ρ)^3)) d (post v W y)) -
      U (J/C) (cut (16*(J/C)*(exp ρ)^3)) d v ≤ J + 3/4*(J/C)*d*ρ^2 := by
  have hg := (one_le_div hw.cost).mpr hw.ordered
  refine additive_drift hv hw hg (div_mul_cancel₀ J hw.cost.ne') hd hs ?_
  have h1 : 1 ≤ 4*exp ρ := by linarith only [hw.width]
  have h2 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ 4*(J/C)*(exp ρ)^2 from
      mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hg)) (sq_nonneg _))
  linarith only [h2]

/-! Pointwise bounds for the terminal correction. -/

theorem h_bounds (hp : 0 < p) (hu : p < 1) : -log 2 ≤ h p ∧ h p ≤ 0 := by
  have hq := sub_pos.mpr hu
  constructor
  · have h1 := log_gap hp (show (0 : ℝ) < 2⁻¹ by norm_num)
    have h2 := log_gap hq (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [log_inv, ← one_div] at h1 h2
    unfold h
    linarith only [h1,h2]
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le (log_nonpos hp.le hu.le))
      (mul_nonpos_of_nonneg_of_nonpos hq.le (log_nonpos hq.le (by linarith)))

def K (g R : ℝ) := log (1+R) + 1 + (2*g-1) * log 2

theorem cut_log (hR : 0 < R) : -log (1-cut R) = log (1+R) := by
  have he : 1-cut R = (1+R)⁻¹ := by
    unfold cut
    field_simp
  rw [he, log_inv, neg_neg]

theorem line_bound (hg : 1 ≤ g) (hR : 4*g ≤ R) (hx : x < 1) (hl : cut R ≤ x) :
    line g (cut R) x ≤ K g R := by
  have hR0 : 0 < R := by linarith
  obtain ⟨ha,hage⟩ := cut_good hg hR
  have hq := sub_pos.mpr ha.lt
  have h1 : (1-cut R)⁻¹ * (x-cut R) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.le (cut R))
      (inv_nonneg.mpr hq.le)) ?_
    exact (inv_mul_cancel hq.ne').le
  have h2 := mul_nonneg
    (sub_nonneg.mpr (log_le_log hq (show 1-cut R ≤ cut R by linarith)))
    (sub_nonneg.mpr hl)
  have h3 := (h_bounds ha.pos ha.lt).1
  have hg' : 0 ≤ 2*g-1 := by linarith
  unfold line f slope K
  rw [cut_log hR0]
  linarith only [h1, mul_nonneg hg' h2, mul_le_mul_of_nonneg_left h3 hg']

theorem phi_lower (hg : 1 ≤ g) (hR : 4*g ≤ R) (hx : 0 < x) (hu : x < 1) :
    -log (1-x) - K g R ≤ phi g (cut R) x := by
  have hg' : 0 ≤ 2*g-1 := by linarith
  unfold phi
  split
  · rename_i ht
    have hR0 : 0 < R := by linarith
    have hq := sub_pos.mpr (cut_good hg hR).1.lt
    have hh := log_le_log hq (sub_le_sub_left ht 1)
    have hl := log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    unfold K
    linarith only [cut_log hR0,hh,mul_nonneg hg' hl]
  · rename_i ht
    have hl := line_bound hg hR hu (le_of_not_ge ht)
    unfold f
    linarith only [hl, mul_nonpos_of_nonneg_of_nonpos hg' (h_bounds hx hu).2]

theorem K_bound (hg : 1 ≤ g) (hρ : 0 ≤ ρ) :
    K g (4*g*(exp ρ)^2) ≤ 4*g + 2*ρ := by
  have hg0 : 0 < g := by linarith
  have hb1 : 1 ≤ exp ρ := exp_zero.symm.le.trans (exp_monotone hρ)
  have h5 : log 5 ≤ 2 := by
    have hh := log_le_log (show (0 : ℝ) < 5 by norm_num)
      (show (5 : ℝ) ≤ (3/2 : ℝ)^4 by norm_num)
    rw [log_pow] at hh
    norm_num at hh
    linarith only [hh, log_le_sub_one_of_pos (show (0 : ℝ) < 3/2 by norm_num)]
  have h1 : 1+4*g*(exp ρ)^2 ≤ 5*g*(exp ρ)^2 := by
    linarith only [one_le_mul_of_one_le_of_one_le hg (one_le_pow_of_one_le hb1 2)]
  have h2 := log_le_log (by positivity) h1
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) hg0.ne',
    log_pow, log_exp] at h2
  norm_num at h2
  have h3 := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)) (show 0 ≤ 2*g-1 by linarith)
  unfold K
  linarith only [hg,h2,h3,h5,log_le_sub_one_of_pos hg0]

theorem terminal_correction (hg : 1 ≤ g) (hρ : 0 ≤ ρ) (hx : 0 < x) (hu : x < 1) :
    0 ≤ phi g (threshold g ρ) x ∧
    -log (1-x) - (4*g+2*ρ) ≤ phi g (threshold g ρ) x := by
  have hb : 1 ≤ exp ρ := exp_zero.symm.le.trans (exp_monotone hρ)
  have hR := large_cut hg hb (R := 4*g*(exp ρ)^2) le_rfl
  exact ⟨phi_nonneg (zero_le_one.trans hg) (cut_good hg hR).1 hu,
    (sub_le_sub_left (K_bound hg hρ) _).trans (phi_lower hg hR hx hu)⟩

/-! Why the curvature condition in the binary charge matters. -/

/-- Strict reverse midpoint inequality below the curvature threshold. -/
theorem concave_midpoint {l u : ℝ} (hg : 0 ≤ g) (hl : 0 < l)
    (hlp : l < p) (hpu : p < u) (hu : u < 1)
    (hmid : p-l = u-p) (hband : 1 < 2*g*(1-u)) :
    f g l + f g u < 2 * f g p := by
  obtain ⟨s,hs,he⟩ := secant (u := f g) (v := slope g) hlp
    (fun _ hy => f_hasDeriv (hl.trans_le hy.1) (hy.2.trans_lt (hpu.trans hu)) g)
  obtain ⟨t,ht,hf⟩ := secant (u := f g) (v := slope g) hpu
    (fun _ hy => f_hasDeriv ((hl.trans hlp).trans_le hy.1) (hy.2.trans_lt hu) g)
  have hst := hs.2.trans ht.1
  have hs0 := hl.trans hs.1
  have ht1 := ht.2.trans hu
  obtain ⟨z,hz,hk⟩ := secant (u := slope g) (v := curvature g) hst
    (fun _ hy => slope_hasDeriv (hs0.trans_le hy.1) (hy.2.trans_lt ht1) g)
  have hn := hband.trans_le (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (hz.2.trans ht.2).le 1) (by positivity))
  have hc : curvature g z < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hn)
    (mul_pos (hs0.trans hz.1) (pow_pos (sub_pos.mpr (hz.2.trans ht1)) 2))
  have hr : slope g t < slope g s := sub_neg.mp
    (hk.symm ▸ mul_neg_of_neg_of_pos hc (sub_pos.mpr hst) : slope g t - slope g s < 0)
  rw [hmid] at he
  linarith only [he,hf,mul_lt_mul_of_pos_right hr (sub_pos.mpr hpu)]

/-- A genuine positive two-output experiment disproves the unqualified
binary correction bound. All three correction values vanish here. -/
theorem failure_away (hg : 1 ≤ g) (ha : 3/8 ≤ a) :
    ∃ P Q M r : Bool → ℝ, Positive P ∧ Positive Q ∧ Positive M ∧
      (∀ y, 0 < r y ∧ r y < 1) ∧
      (∀ y, M y * r y = (1/4) * P y) ∧
      (∀ y, M y * (1-r y) = (1-1/4) * Q y) ∧
      (1/4)*kl P Q - 2*g*binary (1/4) P Q M <
        (∑ y, M y * phi g a (r y)) - phi g a (1/4) := by
  let P : Bool → ℝ := fun y => if y then 1/4 else 3/4
  let Q : Bool → ℝ := fun y => if y then 7/12 else 5/12
  let M : Bool → ℝ := fun _ => 1/2
  let r : Bool → ℝ := fun y => if y then 1/8 else 3/8
  have hP : Positive P := by
    refine ⟨⟨fun y => ?_, ?_⟩, fun y => ?_⟩
    · cases y <;> norm_num [P]
    · norm_num [P, Fintype.sum_bool]
    · cases y <;> norm_num [P]
  have hQ : Positive Q := by
    refine ⟨⟨fun y => ?_, ?_⟩, fun y => ?_⟩
    · cases y <;> norm_num [Q]
    · norm_num [Q, Fintype.sum_bool]
    · cases y <;> norm_num [Q]
  have hM : Positive M := by
    refine ⟨⟨fun _ => ?_, ?_⟩, fun _ => ?_⟩ <;> norm_num [M, Fintype.sum_bool]
  have hr (y : Bool) : 0 < r y ∧ r y < 1 := by cases y <;> norm_num [r]
  have he (y : Bool) : M y * r y = (1/4) * P y := by cases y <;> norm_num [M,r,P]
  have ht (y : Bool) : M y * (1-r y) = (1-1/4) * Q y := by cases y <;> norm_num [M,r,Q]
  refine ⟨P,Q,M,r,hP,hQ,hM,hr,he,ht,?_⟩
  have hh := concave_midpoint (p := 1/4) (l := 1/8) (u := 3/8) (zero_le_one.trans hg)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hz (y : Bool) : phi g a (r y) = 0 :=
    if_pos (by cases y <;> simp only [r, if_true, Bool.false_eq_true, if_false] <;> linarith)
  have h0 : phi g a (1/4) = 0 := if_pos (by linarith)
  rw [← binary_identity (p := 1/4) (by norm_num) (by norm_num) hP hQ hM
    (r := r) (fun y => (hr y).1) (fun y => (hr y).2) he ht g]
  simp only [hz,h0,mul_zero,sum_const_zero,sub_self,Fintype.sum_bool,M,r,
    if_true, Bool.false_eq_true, if_false]
  linarith only [hh]

-- Kernel dependency checks for the scalar, probabilistic and final results.
#print axioms f_hasDeriv
#print axioms slope_hasDeriv
#print axioms curvature_iff
#print axioms line_at_one
#print axioms phi_hasDeriv_at_cut
#print axioms cut_support
#print axioms binary_identity
#print axioms binary_drift
#print axioms kl_reverse
#print axioms binary_lower
#print axioms shannon_identity
#print axioms renyi_drift
#print axioms entropy_additive
#print axioms drift_general
#print axioms local_drift
#print axioms candidate_drift
#print axioms terminal_correction
#print axioms failure_away

end EntropyCut
