import Promise

/-!
One-color estimates for two-by-two promises.

A centered product tests the interaction left after removing row and column
terms. Adding s(1 - s) to the product of the centered split indicators
annuls both mixed blocks. Neither argument divides by a block mass.
-/

noncomputable section
open Finset

namespace Matched.Promise

variable {X : Type} [Fintype X] {p : X → ℝ} {W : X → X → ℝ} {D : ℝ}

namespace EdgeVariance

private def mean (p f : X → ℝ) : ℝ := ∑ a, p a * f a

private lemma iterated (p : X → ℝ) (F : X → X → ℝ) :
    average p F = mean p (fun a => mean p (F a)) := rfl

private lemma mean_const (hm : ∑ a, p a = 1) (r : ℝ) :
    mean p (fun _ => r) = r := by
  unfold mean
  rw [← sum_mul, hm, one_mul]

private lemma mean_add (p f g : X → ℝ) :
    mean p (fun a => f a + g a) = mean p f + mean p g := by
  simp only [mean, mul_add, sum_add_distrib]

private lemma mean_sub (p f g : X → ℝ) :
    mean p (fun a => f a - g a) = mean p f - mean p g := by
  simp only [mean, mul_sub, sum_sub_distrib]

private lemma mean_scale (p f : X → ℝ) (r : ℝ) :
    mean p (fun a => r * f a) = r * mean p f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

private lemma mean_scale_right (p f : X → ℝ) (r : ℝ) :
    mean p (fun a => f a * r) = mean p f * r := by
  simp only [mean, sum_mul, mul_assoc]

private lemma mean_mono (hp : ∀ a, 0 ≤ p a) {f g : X → ℝ}
    (h : ∀ a, 0 < p a → f a ≤ g a) : mean p f ≤ mean p g := by
  refine sum_le_sum fun a _ => ?_
  rcases (hp a).eq_or_lt with ha | ha
  · simp [← ha]
  · exact mul_le_mul_of_nonneg_left (h a ha) ha.le

private lemma abs_mean (hp : ∀ a, 0 ≤ p a) (f : X → ℝ) :
    |mean p f| ≤ mean p (fun a => |f a|) := by
  unfold mean
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (hp a)]

private lemma pair_scale (p : X → ℝ) (F : X → X → ℝ) (r : ℝ) :
    average p (fun a b => r * F a b) = r * average p F := by
  simp only [iterated, mean_scale]

/-- Symmetrize only under the product law. The kernel need not be symmetric. -/
private lemma pair_le (hp : ∀ a, 0 ≤ p a) {F G : X → X → ℝ}
    (h : ∀ a b, 0 < p a → 0 < p b → F a b + F b a ≤ G a b + G b a) :
    average p F ≤ average p G := by
  have symm (H : X → X → ℝ) :
      mean p (fun a => mean p (fun b => H a b + H b a)) = 2 * average p H := by
    rw [two_mul]
    simp only [mean_add]
    congr 1
    unfold mean average
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [← symm, ← symm]
  exact mean_mono hp fun a ha => mean_mono hp fun b hb => h a b ha hb

/-- The independent-copy identity in one variable. -/
private lemma diff_pair (hm : ∑ a, p a = 1) (f g : X → ℝ) :
    average p (fun a b => (f a - f b) * (g a - g b)) =
      2 * mean p (fun a => (f a - mean p f) * g a) := by
  simp only [iterated, sub_mul, mul_sub, mean_sub, mean_const hm, mean_scale, mean_scale_right]
  ring

/-- Apply the independent-copy identity first to the columns, then to the rows. -/
private lemma signed_cross (hm : ∑ a, p a = 1) (f : X → ℝ) (W : X → X → ℝ) :
    average p (fun a b => average p (fun c d =>
      (f a - f b) * ((f c - f d) * cross W a b c d))) =
    4 * average p (fun a b => (f a - mean p f) * ((f b - mean p f) * W a b)) := by
  let G (a : X) := mean p (fun c => (f c - mean p f) * W a c)
  have inner (a b : X) :
      average p (fun c d => (f a - f b) * ((f c - f d) * cross W a b c d)) =
      2 * ((f a - f b) * (G a - G b)) := by
    have rect (c d : X) : cross W a b c d = (W a c - W b c) - (W a d - W b d) := by
      unfold cross
      ring
    simp_rw [rect]
    rw [pair_scale, diff_pair hm f (fun c => W a c - W b c)]
    simp only [mul_sub, mean_sub, G]
    ring
  simp_rw [inner]
  rw [pair_scale, diff_pair hm f G]
  simp only [iterated, mean_scale, G]
  ring

private lemma abs_pair_le (hp : ∀ a, 0 ≤ p a) {F G : X → X → ℝ}
    (h : ∀ a b, |F a b| ≤ G a b) : |average p F| ≤ average p G := by
  refine (abs_mean hp (fun a => mean p (F a))).trans (mean_mono hp fun a _ => ?_)
  exact (abs_mean hp (F a)).trans (mean_mono hp fun b _ => h a b)

/-- A bounded difference in each coordinate tests the four-point contrast.
This holds for every real kernel, even without an edge law. -/
theorem centered_bound (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1)
    (f : X → ℝ) (hf : ∀ a b, |f a - f b| ≤ 1) (W : X → X → ℝ) :
    let s := ∑ a, p a * f a
    4 * |average p (fun a b => (f a - s) * ((f b - s) * W a b))| ≤ variation p W := by
  change 4 * |average p (fun a b => (f a - mean p f) * ((f b - mean p f) * W a b))| ≤ _
  rw [← show |(4 : ℝ)| = 4 by norm_num, ← abs_mul, ← signed_cross hm f W]
  change _ ≤ average p (fun a b => average p (fun c d => |cross W a b c d|))
  refine abs_pair_le hp fun a b => abs_pair_le hp fun c d => ?_
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hf a b)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (hf c d))

private def flag (W : X → X → ℝ) (a : X) : ℝ := if 0 < W a a then 1 else 0

private lemma flag_range (W : X → X → ℝ) (a : X) :
    0 ≤ flag W a ∧ flag W a ≤ 1 := by
  unfold flag
  split <;> simp

/-- Two pointwise bounds on the support. The first allows an extra D only
for unlike types. The second gives those pairs weight zero, leaving weights
s and 1 - s on the direct and split blocks respectively. -/
private lemma block_bounds (h : EdgeLaw p W D) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (a b : X) (ha : 0 < p a) (hb : 0 < p b) :
    let u := flag W a
    let v := flag W b
    W a b + W b a ≤ (D + u * (1 - v) * D) + (D + v * (1 - u) * D) ∧
      (s * (1 - s) + (u - s) * (v - s)) * (W a b + W b a - 2 * D) ≤ 0 := by
  have hm := h.mixed a b
  dsimp only [flag]
  by_cases ha' : 0 < W a a <;> by_cases hb' : 0 < W b b <;>
    simp only [ha', hb', if_true, if_false]
  · have cap := add_le_add (h.split a b ha hb ha' hb') (h.split b a hb ha hb' ha')
    constructor
    · linarith only [cap]
    · rw [show s * (1 - s) + (1 - s) * (1 - s) = 1 - s by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (by linarith only [cap])
  · constructor
    · linarith only [hm, hb', h.split a a ha ha ha' ha']
    · exact le_of_eq (by ring)
  · constructor
    · linarith only [hm, ha', h.split b b hb hb hb' hb']
    · exact le_of_eq (by ring)
  · constructor
    · linarith only [hm, ha', hb']
    · rw [show s * (1 - s) + (0 - s) * (0 - s) = s by ring]
      exact mul_nonpos_of_nonneg_of_nonpos hs (by linarith only [hm, ha', hb'])

end EdgeVariance

open EdgeVariance

/-- The probability q of a direct draw followed by a split draw controls
the excess e. The four-point contrast controls the product q * e. -/
theorem EdgeLaw.split_bounds (h : EdgeLaw p W D) (hd : 0 ≤ D) :
    let s := ∑ a, p a * (if 0 < W a a then (1 : ℝ) else 0)
    let q := s * (1 - s)
    let e := max (average p W - D) 0
    0 ≤ q ∧ q ≤ 1 / 4 ∧ e ≤ q * D ∧ 4 * q * e ≤ variation p W := by
  let f := flag W
  let s := mean p f
  let q := s * (1 - s)
  have hs : 0 ≤ s := by
    calc
      0 = mean p (fun _ => 0) := (mean_const h.mass 0).symm
      _ ≤ s := mean_mono h.nonneg fun a _ => (flag_range W a).1
  have ht : s ≤ 1 := by
    calc
      s ≤ mean p (fun _ => 1) := mean_mono h.nonneg fun a _ => (flag_range W a).2
      _ = 1 := mean_const h.mass 1
  have hq : 0 ≤ q := mul_nonneg hs (sub_nonneg.mpr ht)
  have hq' : q ≤ 1 / 4 := by
    change s * (1 - s) ≤ 1 / 4
    linarith only [sq_nonneg (s - 1 / 2)]
  have caps := block_bounds h hs ht
  -- Without reweighting, the extra D on mixed pairs contributes q * D.
  have hμ : average p W ≤ D + q * D := by
    calc
      _ ≤ average p (fun a b => D + f a * (1 - f b) * D) :=
        pair_le h.nonneg fun a b ha hb => (caps a b ha hb).1
      _ = D + q * D := by
        simp only [iterated, mean_add, mean_sub, mean_const h.mass, mean_scale, mean_scale_right]
  refine ⟨hq, hq', max_le (sub_le_iff_le_add'.mpr hμ) (mul_nonneg hq hd), ?_⟩
  -- The shifted product has mean q and discards both mixed blocks.
  let C := average p (fun a b => (f a - s) * ((f b - s) * W a b))
  have hC : q * average p W + C ≤ q * D := by
    calc
      _ = average p (fun a b => (q + (f a - s) * (f b - s)) * W a b) := by
        simp only [C, iterated, add_mul, mul_assoc, mean_add, mean_scale]
      _ ≤ average p (fun a b => (q + (f a - s) * (f b - s)) * D) := by
        refine pair_le h.nonneg fun a b ha hb => ?_
        have cap : (q + (f a - s) * (f b - s)) * (W a b + W b a - 2 * D) ≤ 0 :=
          (caps a b ha hb).2
        linarith only [cap]
      _ = q * D := by
        have hz : mean p f - s = 0 := sub_self s
        simp only [iterated, mean_const h.mass, mean_add, mean_sub, mean_scale,
          mean_scale_right, hz, mul_zero, add_zero]
  have hf (a b : X) : |f a - f b| ≤ 1 := by
    have ha : 0 ≤ f a ∧ f a ≤ 1 := flag_range W a
    have hb : 0 ≤ f b ∧ f b ≤ 1 := flag_range W b
    exact abs_le.mpr ⟨by linarith only [ha, hb], by linarith only [ha, hb]⟩
  have hv : 4 * |C| ≤ variation p W := centered_bound h.nonneg h.mass f hf W
  change 4 * q * max (average p W - D) 0 ≤ variation p W
  rw [mul_assoc, mul_max_of_nonneg _ _ hq, mul_zero]
  apply le_trans _ hv
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact max_le (le_trans (by linarith only [hC] : q * (average p W - D) ≤ -C)
    (neg_le_abs C)) (abs_nonneg C)

/-- Squaring the positive excess uses both estimates with the same q.
The proof also applies when D = 0 or one of the two blocks has mass zero. -/
theorem EdgeLaw.variance (h : EdgeLaw p W D) (hd : 0 ≤ D) :
    4 * (max (average p W - D) 0)^2 ≤ D * variation p W := by
  let s := mean p (flag W)
  let q := s * (1 - s)
  let e := max (average p W - D) 0
  obtain ⟨_, _, he, hv⟩ := h.split_bounds hd
  have he0 : 0 ≤ e := le_max_right _ _
  calc
    4 * e^2 = (4 * e) * e := by ring
    _ ≤ (4 * e) * (q * D) := mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) he0)
    _ = D * (4 * q * e) := by ring
    _ ≤ D * variation p W := mul_le_mul_of_nonneg_left hv hd

/-- The uniform one-color estimate from the mass of the two blocks. -/
theorem EdgeLaw.quarter (h : EdgeLaw p W D) (hd : 0 ≤ D) :
    average p W ≤ 5 * D / 4 := by
  obtain ⟨_, hq, he, _⟩ := h.split_bounds hd
  have hμ := (le_max_left _ _).trans (he.trans (mul_le_mul_of_nonneg_right hq hd))
  linarith only [hμ]

#print axioms EdgeVariance.centered_bound
#print axioms EdgeLaw.split_bounds
#print axioms EdgeLaw.variance
#print axioms EdgeLaw.quarter

end Matched.Promise
