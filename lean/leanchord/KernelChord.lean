import CutKernel
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-! A chord comparison for the overlap of two finite cut laws. -/

noncomputable section
open Finset
namespace Switch.Cut

variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]

namespace Chord

/-- The same order comparison in both coordinates suffices for a sum of
weighted overlaps. Equality in the coordinates gives the concavity step. -/
def Mixing (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ {r s t a b x y A B : ℝ}, 0 ≤ r → 0 ≤ s → 0 ≤ t →
    r*a + s*x ≤ t*A → r*b + s*y ≤ t*B →
    r * G a b + s * G x y ≤ t * G A B

theorem mixing_overlap (p : EndLaw I) (q : EndLaw J) : Mixing (overlap p q) := by
  intro r s t a b x y A B hr hs ht ha hb
  unfold overlap
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_min_of_nonneg _ _ ht]
  have hM := (p.prob.nn i).trans (p.dom i)
  have hN := (q.prob.nn j).trans (q.dom j)
  refine le_min ?_ ?_
  · apply (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hr)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)).trans
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hM)
      (q.prob.nn j)]
  · apply (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hr)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)).trans
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (p.prob.nn i))
      hN]

variable {G : ℝ → ℝ → ℝ}

theorem Mixing.swap (h : Mixing G) : Mixing (fun a b => G b a) := by
  intro r s t a b x y A B hr hs ht ha hb
  exact h hr hs ht hb ha

theorem Mixing.scale_le (h : Mixing G) {r t a b A B : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (ha : r*a ≤ t*A) (hb : r*b ≤ t*B) :
    r * G a b ≤ t * G A B := by
  simpa only [zero_mul, add_zero] using
    h (x := 0) (y := 0) hr (le_refl 0) ht
      (by simpa only [zero_mul, add_zero] using ha : r*a + 0*0 ≤ t*A)
      (by simpa only [zero_mul, add_zero] using hb : r*b + 0*0 ≤ t*B)

/-- The endpoint comparison v G(u,v) ≤ u G(v,u) forces the other
coefficient k to be nonnegative. Hence u*c ≤ G(u,v). -/
theorem coeff_le (h : Mixing G) {u v c k C : ℝ} (hv : 0 < v) (hvu : v < u)
    (hP : G u v = u*c + v*k) (hN : G v u = v*c + u*k)
    (hcap : G u v ≤ u*v*C) : c ≤ v*C := by
  have hu := hv.trans hvu
  have hdet : 0 < u^2 - v^2 := by nlinarith
  have hcomp := h.scale_le (a := u) (b := v) (A := v) (B := u)
    hv.le hu.le (mul_comm v u).le (mul_le_mul hvu.le hvu.le hv.le hu.le)
  rw [hP, hN] at hcomp
  have hk : 0 ≤ k := by
    apply le_of_mul_le_mul_left _ hdet
    linarith only [hcomp]
  rw [hP] at hcap
  apply le_of_mul_le_mul_left _ hu
  linarith only [hcap, mul_nonneg hv.le hk]

/-- Solve for the line on two distinct rays. -/
theorem line (G : ℝ → ℝ → ℝ) {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
    ∃ c k : ℝ, G u v = u*c + v*k ∧ G v u = v*c + u*k := by
  have hdet : 0 < u^2 - v^2 := by nlinarith
  refine ⟨(u * G u v - v * G v u) / (u^2 - v^2),
          (u * G v u - v * G u v) / (u^2 - v^2), ?_, ?_⟩ <;>
    field_simp [hdet.ne'] <;> ring

/-- Work on the half-plane a ≥ b. The two rays (u,v), (v,u) determine
the linear form a*c + b*k. Only its first coefficient needs an upper bound.
Inside the rays G is above the chord. Outside, the nearer ray lies between
(a,b) and the other ray, so the comparison reverses. -/
theorem oriented (h : Mixing G) {u v a b c k C : ℝ}
    (hv : 0 < v) (hvu : v < u) (hb : 0 ≤ b) (hba : b ≤ a)
    (hP : G u v = u*c + v*k) (hN : G v u = v*c + u*k) (hc : c ≤ v*C) :
    -(C * max (u*b - v*a) 0) ≤ a*c + b*k - G a b ∧
      a*c + b*k - G a b ≤ C * max (v*a - u*b) 0 := by
  have hu := hv.trans hvu
  have hdet : 0 < u^2 - v^2 := by nlinarith
  have hr : 0 ≤ u*a - v*b :=
    sub_nonneg.mpr (mul_le_mul hvu.le hba hb hu.le)
  rcases le_total (v*a) (u*b) with hi | ho
  · have hs := sub_nonneg.mpr hi
    rw [max_eq_left hs, max_eq_right (sub_nonpos.mpr hi), mul_zero]
    have lower := h (a := u) (b := v) (x := v) (y := u) (A := a) (B := b)
      hr hs hdet.le (by apply le_of_eq; ring) (by apply le_of_eq; ring)
    have upper := h.scale_le (a := a) (b := b) (A := u) (B := v)
      hv.le hb (hi.trans_eq (mul_comm u b)) (mul_comm v b).le
    rw [hP, hN] at lower
    rw [hP] at upper
    constructor
    · apply le_of_mul_le_mul_left _ hv
      linarith only [upper, mul_le_mul_of_nonneg_right hc hs]
    · apply le_of_mul_le_mul_left _ hdet
      linarith only [lower]
  · have hs := sub_nonneg.mpr ho
    rw [max_eq_right (sub_nonpos.mpr ho), mul_zero, neg_zero, max_eq_left hs]
    have upper := h (a := a) (b := b) (x := v) (y := u) (A := u) (B := v)
      hdet.le hs hr (by apply le_of_eq; ring) (by apply le_of_eq; ring)
    have lower := h.scale_le (a := u) (b := v) (A := a) (B := b)
      hb hv.le ((mul_comm b u).trans_le ho) (mul_comm b v).le
    rw [hP, hN] at upper
    rw [hP] at lower
    constructor
    · apply le_of_mul_le_mul_left _ hdet
      linarith only [upper]
    · apply le_of_mul_le_mul_left _ hv
      linarith only [lower, mul_le_mul_of_nonneg_right hc hs]

/-- Clear the mixture denominator, including a common zero of the rows. -/
theorem mass_width (e : Device Z) (z : Z) :
    (e.a z + e.b z) * width e z = |e.a z - e.b z| := by
  have ha := e.ha.nn z
  have hb := e.hb.nn z
  rcases (add_nonneg ha hb).eq_or_lt with he | hp
  · rw [← he, zero_mul, show e.a z - e.b z = 0 by linarith, abs_zero]
  · exact mul_div_cancel₀ _ hp.ne'

/-- The error is signed. The inner and outer parts of the width deviation
pay for opposite directions of the replacement. -/
theorem row (h : Mixing G) (e : Device Z) (z : Z) {d c k C : ℝ}
    (hd : 0 < d) (hd1 : d < 1)
    (hP : G (1+d) (1-d) = (1+d)*c + (1-d)*k)
    (hN : G (1-d) (1+d) = (1-d)*c + (1+d)*k)
    (hc : c ≤ (1-d)*(C/2)) (hk : k ≤ (1-d)*(C/2)) :
    -(C * (mu e z * max (d - width e z) 0)) ≤
      e.a z*c + e.b z*k - G (e.a z) (e.b z) ∧
    e.a z*c + e.b z*k - G (e.a z) (e.b z) ≤
      C * (mu e z * max (width e z - d) 0) := by
  have hv := sub_pos.mpr hd1
  have hvu : 1-d < 1+d := by linarith
  have ha := e.ha.nn z
  have hb := e.hb.nn z
  have scale (x : ℝ) : C * (mu e z * max x 0) =
      C/2 * max ((e.a z + e.b z)*x) 0 := by
    calc
      _ = C/2 * ((e.a z + e.b z) * max x 0) := by unfold mu; ring
      _ = _ := by rw [mul_max_of_nonneg _ _ (add_nonneg ha hb), mul_zero]
  rw [scale, scale, mul_sub, mul_sub, mass_width]
  rcases le_total (e.b z) (e.a z) with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba),
      show (e.a z + e.b z)*d - (e.a z - e.b z) =
        (1+d)*e.b z - (1-d)*e.a z by ring,
      show e.a z - e.b z - (e.a z + e.b z)*d =
        (1-d)*e.a z - (1+d)*e.b z by ring]
    exact oriented h hv hvu hb hba hP hN hc
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab),
      show (e.a z + e.b z)*d - (e.b z - e.a z) =
        (1+d)*e.a z - (1-d)*e.b z by ring,
      show e.b z - e.a z - (e.a z + e.b z)*d =
        (1-d)*e.b z - (1+d)*e.a z by ring, add_comm (e.a z*c)]
    exact oriented h.swap hv hvu ha hab (hN.trans (add_comm _ _)) (hP.trans (add_comm _ _)) hk

theorem Mixing.half (h : Mixing G) (x y : ℝ) :
    G (x/2) (y/2) = G x y / 2 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have lo := h.scale_le (a := x) (b := y) (A := x/2) (B := y/2)
    zero_le_one h2 (by linarith) (by linarith)
  have hi := h.scale_le (a := x/2) (b := y/2) (A := x) (B := y)
    h2 zero_le_one (by linarith) (by linarith)
  linarith

/-- Each row has mass one, so its linear contribution is one coefficient.
The two actual outputs of the flip give their sum as well. -/
theorem difference (p : EndLaw I) (q : EndLaw J) (e : Device Z) {d c k : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hP : overlap p q (1+d) (1-d) = (1+d)*c + (1-d)*k)
    (hN : overlap p q (1-d) (1+d) = (1-d)*c + (1+d)*k) :
    mid p q e - mid p q (flip d hd hd1) =
      ∑ z, (e.a z*c + e.b z*k - overlap p q (e.a z) (e.b z)) := by
  have hm : Mixing (overlap p q) := mixing_overlap p q
  unfold mid
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, e.ha.total, e.hb.total]
  simp only [Fintype.sum_bool, flip, Repeat.bern, Bool.false_eq_true, ↓reduceIte]
  rw [show 1 - (1+d)/2 = (1-d)/2 by ring, show 1 - (1-d)/2 = (1+d)/2 by ring,
    hm.half, hm.half, hP, hN]
  ring

/-- Only the overlap at the two reference rays needs a square-root cap. -/
theorem of_endpoints (p : EndLaw I) (q : EndLaw J) (e : Device Z) {d : ℝ}
    (hd : 0 < d) (hd1 : d < 1)
    (hp : overlap p q (1+d) (1-d) ≤ 2 * Real.sqrt (1-d^2))
    (hn : overlap p q (1-d) (1+d) ≤ 2 * Real.sqrt (1-d^2)) :
    -((4 / Real.sqrt (1-d^2)) * (∑ z, mu e z * max (d - width e z) 0)) ≤
      mid p q e - mid p q (flip d hd.le hd1.le) ∧
    mid p q e - mid p q (flip d hd.le hd1.le) ≤
      (4 / Real.sqrt (1-d^2)) * (∑ z, mu e z * max (width e z - d) 0) := by
  have hv := sub_pos.mpr hd1
  have hvu : 1-d < 1+d := by linarith
  have ht : 0 < 1-d^2 := by nlinarith
  have cap : 2 * Real.sqrt (1-d^2) = (1+d)*(1-d)*(4 / Real.sqrt (1-d^2) / 2) := by
    field_simp [(Real.sqrt_pos.mpr ht).ne']
    nlinarith only [Real.sq_sqrt ht.le]
  have hm : Mixing (overlap p q) := mixing_overlap p q
  obtain ⟨c, k, hP, hN⟩ := line (overlap p q) hv hvu
  have hc := coeff_le hm hv hvu hP hN (hp.trans_eq cap)
  have hk : k ≤ (1-d)*(4 / Real.sqrt (1-d^2) / 2) := coeff_le hm.swap hv hvu
    (hN.trans (add_comm _ _)) (hP.trans (add_comm _ _)) (hn.trans_eq cap)
  have hz (z : Z) := row hm e z hd hd1 hP hN hc hk
  rw [difference p q e hd.le hd1.le hP hN, mul_sum, mul_sum, ← sum_neg_distrib]
  exact ⟨sum_le_sum fun z _ => (hz z).1, sum_le_sum fun z _ => (hz z).2⟩

end Chord

/-- A signed version of (B), using the overlap estimate from the two
surrounding laws. The reference variation need not equal this site's. -/
theorem replace_site_bounds (p : EndLaw I) (q : EndLaw J) (e : Device Z) {d : ℝ}
    (hd : 0 < d) (hd1 : d < 1)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → overlap p q a b ≤ 2 * Real.sqrt (a*b)) :
    -((4 / Real.sqrt (1-d^2)) * (∑ z, mu e z * max (d - width e z) 0)) ≤
      mid p q e - mid p q (flip d hd.le hd1.le) ∧
    mid p q e - mid p q (flip d hd.le hd1.le) ≤
      (4 / Real.sqrt (1-d^2)) * (∑ z, mu e z * max (width e z - d) 0) := by
  have hu : 0 ≤ 1+d := by linarith
  have hv := sub_nonneg.mpr hd1.le
  apply Chord.of_endpoints p q e hd hd1
  · simpa only [show (1+d)*(1-d) = 1-d^2 by ring] using h _ _ hu hv
  · simpa only [show (1-d)*(1+d) = 1-d^2 by ring] using h _ _ hv hu

/-- Only widths above d can increase the cost relative to the flip. -/
theorem replace_site (p : EndLaw I) (q : EndLaw J) (e : Device Z) {d : ℝ}
    (hd : 0 < d) (hd1 : d < 1)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → overlap p q a b ≤ 2 * Real.sqrt (a*b)) :
    mid p q e - mid p q (flip d hd.le hd1.le) ≤
      (4 / Real.sqrt (1-d^2)) * (∑ z, mu e z * max (width e z - d) 0) :=
  (replace_site_bounds p q e hd hd1 h).2

/-- The original absolute-deviation comparison (B). -/
theorem replace_site_abs (p : EndLaw I) (q : EndLaw J) (e : Device Z) {d : ℝ}
    (hd : 0 < d) (hd1 : d < 1)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → overlap p q a b ≤ 2 * Real.sqrt (a*b)) :
    |mid p q e - mid p q (flip d hd.le hd1.le)| ≤
      (4 / Real.sqrt (1-d^2)) * deviation e d := by
  obtain ⟨lo, hi⟩ := replace_site_bounds p q e hd hd1 h
  have hC : 0 ≤ 4 / Real.sqrt (1-d^2) := by positivity
  have hmu (z : Z) : 0 ≤ mu e z :=
    div_nonneg (add_nonneg (e.ha.nn z) (e.hb.nn z)) (by norm_num)
  unfold deviation
  apply abs_le.mpr
  constructor
  · refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left
      (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hmu z)) hC)) lo
    rw [abs_sub_comm]
    exact max_le (le_abs_self _) (abs_nonneg _)
  · exact hi.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (hmu z)) hC)

/-- An exact accounting identity. The correction to half the absolute
deviation is linear in the difference between site and reference variations. -/
theorem Chord.twice_above (e : Device Z) (d : ℝ) :
    2 * (∑ z, mu e z * max (width e z - d) 0) =
      deviation e d + (variation e - d) := by
  have total : ∑ z, mu e z = 1 := by
    unfold mu
    rw [← sum_div, sum_add_distrib, e.ha.total, e.hb.total]
    norm_num
  calc
    _ = ∑ z, (mu e z * |width e z - d| +
        (mu e z * width e z - mu e z * d)) := by
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rcases le_total 0 (width e z - d) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]
        ring
      · rw [max_eq_right h, abs_of_nonpos h]
        ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, total, one_mul]
      rfl

/-- On a singleton record space, the two row probabilities of the flip
determine the overlap exactly, with the envelope as a common multiplier. -/
theorem Chord.singleton_flip (p : EndLaw Unit) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    mid p p (flip d hd hd1) = 2 * excess p + 1 - (1-d) * p.M () := by
  have ha : p.A () = 1 := by simpa using p.prob.total
  have hm := (p.prob.nn ()).trans (p.dom ())
  have h := mul_le_mul_of_nonneg_right (show (1-d)/2 ≤ (1+d)/2 by linarith) hm
  simp only [mid, overlap, Fintype.sum_bool, Fintype.sum_unique, flip, Repeat.bern,
    Bool.false_eq_true, ↓reduceIte, ha, mul_one]
  rw [show 1 - (1+d)/2 = (1-d)/2 by ring, show 1 - (1-d)/2 = (1+d)/2 by ring,
    min_eq_left h, min_eq_right h]
  ring

/-- Without a bound on the surrounding laws, even fixing both devices
leaves the cost increase unbounded over the raw EndLaw interface. -/
theorem Chord.unbounded_without_cap {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (L : ℝ) :
    ∃ p : EndLaw Unit, L <
      mid p p (flip 1 zero_le_one le_rfl) - mid p p (flip d hd.le hd1.le) := by
  obtain ⟨m, hm⟩ := exists_gt (max 1 (L / (1-d)))
  have h₁ := (le_max_left _ _).trans hm.le
  have h₂ := (div_lt_iff (sub_pos.mpr hd1)).mp ((le_max_right _ _).trans_lt hm)
  let p : EndLaw Unit := ⟨empty.A, fun _ => m, empty.prob, fun _ => h₁⟩
  refine ⟨p, ?_⟩
  rw [Chord.singleton_flip, Chord.singleton_flip, show p.M () = m from rfl]
  linarith only [h₂]

/-- The positive part alone cannot bound the absolute error, even with
empty contexts, a single output and the full overlap estimate. -/
theorem Chord.positive_part_fails {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      overlap empty empty a b ≤ 2 * Real.sqrt (a*b)) ∧
    ∃ e : Device Unit, (4 / Real.sqrt (1-d^2)) * (∑ z, mu e z * max (width e z - d) 0) <
      |mid empty empty e - mid empty empty (flip d hd.le hd1.le)| := by
  constructor
  · intro a b ha hb
    have hs : (min b a)^2 ≤ a*b := by
      rw [sq]
      exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (le_min hb ha) ha
    simp only [overlap, empty, Fintype.sum_unique, mul_one]
    linarith only [Real.le_sqrt_of_sq_le hs, Real.sqrt_nonneg (a*b)]
  · have hf : mid empty empty (flip d hd.le hd1.le) = d := by
      rw [Chord.singleton_flip]
      simp [excess, empty]
    refine ⟨⟨empty.A, empty.A, empty.prob, empty.prob⟩, ?_⟩
    rw [hf]
    simp [width, mu, mid, excess, overlap, empty, max_eq_right (neg_nonpos.mpr hd.le),
      abs_of_pos hd, hd]

#print axioms replace_site
#print axioms replace_site_abs
#print axioms replace_site_bounds
#print axioms Chord.of_endpoints
#print axioms Chord.twice_above
#print axioms Chord.positive_part_fails
#print axioms Chord.unbounded_without_cap

end Switch.Cut
