import Replacement

/-! The lower side of a single substitution, uniform in the reference width.
The overlap caps are inputs. No relation between the site's TV and d is needed. -/

noncomputable section
open Finset
namespace Switch.Cut

variable {I O Z : Type} [Fintype I] [Fintype O] [Fintype Z]

namespace Chord

variable {G : ℝ → ℝ → ℝ}

/-- Between the two rays, the gap above the interpolating line is at most
(d² - w²) / (d (1 - w²)) times the overlap. Keep the denominator cleared. -/
theorem Mixing.inner_chord_gap (h : Mixing G) {d w c k : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hw : 0 ≤ w) (hwd : w ≤ d)
    (hP : G (1+d) (1-d) = (1+d)*c + (1-d)*k)
    (hN : G (1-d) (1+d) = (1-d)*c + (1+d)*k) :
    0 ≤ G (1+w) (1-w) - ((1+w)*c + (1-w)*k) ∧
    d*(1-w^2) * (G (1+w) (1-w) - ((1+w)*c + (1-w)*k)) ≤
      (d^2-w^2) * G (1+w) (1-w) := by
  have hp := add_nonneg hd.le hw
  have hn := sub_nonneg.mpr hwd
  constructor
  · have hl := h (a := 1+d) (b := 1-d) (x := 1-d) (y := 1+d) (A := 1+w) (B := 1-w)
      hp hn (show 0 ≤ 2*d by linarith) (by apply le_of_eq; ring) (by apply le_of_eq; ring)
    rw [hP, hN] at hl
    apply le_of_mul_le_mul_left _ hd
    linarith only [hl]
  · -- Scale the interior ray into each endpoint, then interpolate the lower bounds.
    have hv := sub_nonneg.mpr hd1.le
    have hvw := sub_nonneg.mpr (hwd.trans hd1.le)
    have huw := add_nonneg zero_le_one hw
    have hp' := h.scale_le (a := 1+w) (b := 1-w) (A := 1+d) (B := 1-d)
      hv hvw (by linarith only [hwd]) (mul_comm _ _).le
    have hn' := h.scale_le (a := 1+w) (b := 1-w) (A := 1-d) (B := 1+d)
      hv huw (mul_comm _ _).le (by linarith only [hp])
    rw [hP] at hp'
    rw [hN] at hn'
    linarith only [mul_le_mul_of_nonneg_left hp' (mul_nonneg hp huw),
      mul_le_mul_of_nonneg_left hn' (mul_nonneg hn hvw)]

/-- The factor d-w absorbs the excess in the neighboring report's cap
before any division by 1-w². -/
private theorem inner_estimate {d w r g l : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hw : 0 ≤ w) (hwd : w ≤ d) (hr : 0 ≤ r)
    (hgap : d*(1-w^2)*(g-l) ≤ (d^2-w^2)*g)
    (hcap : g ≤ (1-w)+2*(1-w^2)+max (w^2-r^2) 0) :
    g-l ≤ 6*(d-w) + 2*max (d-r) 0 := by
  have hw1 := hwd.trans_lt hd1
  have hv : 0 < 1-w^2 := by nlinarith only [hw, hw1]
  have hdw := sub_nonneg.mpr hwd
  have hm := le_max_right (d-r) 0
  have he : (d-w) * max (w^2-r^2) 0 ≤ (1-w^2) * max (d-r) 0 := by
    rcases le_total r w with hrw | hwr
    · have hf : (d-w)*(w+r) ≤ (1-w)*(1+w) :=
        mul_le_mul (by linarith) (by linarith) (add_nonneg hw hr) (sub_nonneg.mpr hw1.le)
      rw [show w^2-r^2 = (w+r)*(w-r) by ring,
        max_eq_left (mul_nonneg (add_nonneg hw hr) (sub_nonneg.mpr hrw)), ← mul_assoc,
        show 1-w^2 = (1-w)*(1+w) by ring]
      exact mul_le_mul hf ((sub_le_sub_right hwd r).trans (le_max_left _ _))
        (sub_nonneg.mpr hrw) (mul_nonneg (sub_nonneg.mpr hw1.le) (add_nonneg zero_le_one hw))
    · rw [max_eq_right (show w^2-r^2 ≤ 0 by nlinarith), mul_zero]
      exact mul_nonneg hv.le hm
  have hb : g ≤ 3*(1-w^2) + max (w^2-r^2) 0 := by
    linarith only [hcap, mul_nonneg hw (sub_nonneg.mpr hw1.le)]
  have hg : (d-w)*g ≤ (1-w^2)*(3*(d-w) + max (d-r) 0) := by
    linarith only [mul_le_mul_of_nonneg_left hb hdw, he]
  apply le_of_mul_le_mul_left _ (mul_pos hd hv)
  calc
    _ ≤ (d^2-w^2)*g := hgap
    _ = (d+w)*((d-w)*g) := by ring
    _ ≤ (d+w)*((1-w^2)*(3*(d-w) + max (d-r) 0)) :=
      mul_le_mul_of_nonneg_left hg (add_nonneg hd.le hw)
    _ ≤ (2*d)*((1-w^2)*(3*(d-w) + max (d-r) 0)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hwd])
        (mul_nonneg hv.le (add_nonneg (mul_nonneg (by norm_num) hdw) hm))
    _ = _ := by ring

/-- One orientation of a symbol with mass m and absolute width w. Only an
interior symbol needs a cap, and only at its own width. Scaling toward the
normalized ray avoids dividing by m, even for a common zero of the rows. -/
theorem Mixing.near_symbol (h : Mixing G) {d r w c k a b m : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hr : 0 ≤ r) (hw : 0 ≤ w) (hm : 0 ≤ m)
    (ha : a = m*(1+w)) (hb : b = m*(1-w))
    (hP : G (1+d) (1-d) = (1+d)*c + (1-d)*k)
    (hN : G (1-d) (1+d) = (1-d)*c + (1+d)*k)
    (hcap : w ≤ d → G (1+w) (1-w) ≤ (1-w)+2*(1-w^2)+max (w^2-r^2) 0) :
    G a b - (a*c + b*k) ≤ 6 * (m * max (d-w) 0) + m * (2 * max (d-r) 0) := by
  have hg : G (1+w) (1-w) - ((1+w)*c + (1-w)*k) ≤
      6 * max (d-w) 0 + 2 * max (d-r) 0 := by
    rcases le_total w d with hwd | hdw
    · rw [max_eq_left (sub_nonneg.mpr hwd)]
      exact inner_estimate hd hd1 hw hwd hr
        (h.inner_chord_gap hd hd1 hw hwd hP hN).2 (hcap hwd)
    · -- The positive endpoint now lies between this ray and the opposite endpoint.
      have hu := h (a := 1+w) (b := 1-w) (x := 1-d) (y := 1+d) (A := 1+d) (B := 1-d)
        (show 0 ≤ 2*d by linarith) (sub_nonneg.mpr hdw) (add_nonneg hd.le hw)
        (by apply le_of_eq; ring) (by apply le_of_eq; ring)
      rw [hP, hN] at hu
      refine le_trans ?_ (add_nonneg (mul_nonneg (by norm_num) (le_max_right _ _))
        (mul_nonneg (by norm_num) (le_max_right _ _)))
      apply le_of_mul_le_mul_left _ hd
      linarith only [hu]
  have hs := h.scale_le (a := a) (b := b) (A := 1+w) (B := 1-w)
    zero_le_one hm (by rw [one_mul, ha]) (by rw [one_mul, hb])
  rw [one_mul] at hs
  calc
    _ ≤ m * G (1+w) (1-w) - (a*c + b*k) := sub_le_sub_right hs _
    _ = m * (G (1+w) (1-w) - ((1+w)*c + (1-w)*k)) := by rw [ha, hb]; ring
    _ ≤ m * (6 * max (d-w) 0 + 2 * max (d-r) 0) := mul_le_mul_of_nonneg_left hg hm
    _ = _ := by ring

end Chord

/-- The loss of replacing one device by the reference flip. Both orientations
may use the same relaxed neighboring width r. The correction is paid once. -/
theorem near_lower (p : EndLaw I) (q : EndLaw O) (e : Device Z) {d r : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hr : 0 ≤ r)
    (hp : ∀ u : ℝ, 0 ≤ u → u ≤ d →
      overlap p q (1+u) (1-u) ≤ (1-u)+2*(1-u^2)+max (u^2-r^2) 0)
    (hn : ∀ u : ℝ, 0 ≤ u → u ≤ d →
      overlap p q (1-u) (1+u) ≤ (1-u)+2*(1-u^2)+max (u^2-r^2) 0) :
    mid p q (flip d hd.le hd1.le) - mid p q e ≤
      6 * (∑ z, mu e z * max (d-width e z) 0) + 2 * max (d-r) 0 := by
  have h : Chord.Mixing (overlap p q) := Chord.mixing_overlap p q
  obtain ⟨c, k, hP, hN⟩ := Chord.line (overlap p q) (sub_pos.mpr hd1)
    (show 1-d < 1+d by linarith)
  rw [← neg_sub, Chord.difference p q e hd.le hd1.le hP hN, ← sum_neg_distrib]
  calc
    _ ≤ ∑ z, (6 * (mu e z * max (d-width e z) 0) + mu e z * (2 * max (d-r) 0)) := by
      apply sum_le_sum
      intro z _
      rw [neg_sub]
      have hw := (width_bounds e z).1
      have hm := mu_nn e z
      have hwz := Chord.mass_width e z
      rcases le_total (e.b z) (e.a z) with hba | hab
      · rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hwz
        exact h.near_symbol hd hd1 hr hw hm
          (by unfold mu; linarith only [hwz]) (by unfold mu; linarith only [hwz])
          hP hN (hp _ hw)
      · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hwz
        rw [add_comm (e.a z*c)]
        exact Chord.Mixing.near_symbol h.swap hd hd1 hr hw hm
          (by unfold mu; linarith only [hwz]) (by unfold mu; linarith only [hwz])
          (hN.trans (add_comm _ _)) (hP.trans (add_comm _ _)) (hn _ hw)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← sum_mul, mu_total, one_mul]

/-- For raw end laws the negative cap cannot just be tested at d.
Even the stronger positive cap on the whole interval does not suffice.
Here r = 0 and the two surrounding laws fall outside the controlled class. -/
theorem near_lower_endpoint_test_fails :
    ∃ (p q : EndLaw Unit) (e : Device Bool) (d : ℝ) (hd : 0 < d) (hd1 : d < 1),
      ¬ controlled p ∧ ¬ controlled q ∧
      (∀ u : ℝ, 0 ≤ u → u ≤ d → overlap p q (1+u) (1-u) ≤ (1-u)+2*(1-u^2)) ∧
      overlap p q (1-d) (1+d) ≤ (1-d)+2*(1-d^2)+max (d^2-0^2) 0 ∧
      6 * (∑ z, mu e z * max (d-width e z) 0) + 2 * max (d-0) 0 <
        mid p q (flip d hd.le hd1.le) - mid p q e := by
  let p : EndLaw Unit := ⟨empty.A, fun _ => 3, empty.prob, by intro i; norm_num [empty]⟩
  let q : EndLaw Unit := ⟨empty.A, fun _ => 100, empty.prob, by intro i; norm_num [empty]⟩
  refine ⟨p, q, flip (47/50) (by norm_num) (by norm_num), 99/100,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro hc
    have := hc 2 (by norm_num)
    norm_num [p, empty] at this
  · intro hc
    have := hc 2 (by norm_num)
    norm_num [q, empty] at this
  · intro u hu hud
    simp only [overlap, p, q, empty, Fintype.sum_unique, mul_one]
    exact (min_le_left _ _).trans (by nlinarith)
  · norm_num [overlap, p, q, empty, min_def, max_def]
  · calc
      _ = (57 : ℝ)/25 := by
        norm_num [mu, width, flip, Repeat.bern, Fintype.sum_bool, max_def, abs_eq_max_neg]
      _ < 497/200 := by norm_num
      _ = _ := by
        norm_num [mid, flip, Repeat.bern, Fintype.sum_bool, overlap, p, q, empty, min_def]

end Switch.Cut

#print axioms Switch.Cut.Chord.Mixing.inner_chord_gap
#print axioms Switch.Cut.Chord.Mixing.near_symbol
#print axioms Switch.Cut.near_lower
#print axioms Switch.Cut.near_lower_endpoint_test_fails
