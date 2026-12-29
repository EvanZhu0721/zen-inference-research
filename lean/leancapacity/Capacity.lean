import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Algebra.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The two-level capacity bound

We use closed quadrants throughout. The two output weights are specified in
advance and need not sum to one. Thus counts and probabilities use the same proof.
-/

noncomputable section
open Finset
namespace Capacity

def quadrant : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.Ici 0

abbrev Joint (f : ℝ → ℝ → ℝ) : Prop :=
  ConvexOn ℝ quadrant (fun p => f p.1 p.2)

def Falls (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ {x z v : ℝ}, 0 ≤ x → 0 ≤ z → z ≤ v → f x v ≤ f x z

variable {f : ℝ → ℝ → ℝ} {ι : Type*}

/-- Unnormalized Jensen, including an empty group or a group of weight zero.
The coordinates of a massless group are never used as conditional means. -/
private theorem group_mean (hf : Joint f) (s : Finset ι) (w x z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
      (∑ i ∈ s, w i) * u = ∑ i ∈ s, w i * x i ∧
      (∑ i ∈ s, w i) * v = ∑ i ∈ s, w i * z i ∧
      (∑ i ∈ s, w i) * f u v ≤ ∑ i ∈ s, w i * f (x i) (z i) := by
  rcases (sum_nonneg hw).eq_or_lt with h | h
  · have h0 := (sum_eq_zero_iff_of_nonneg hw).mp h.symm
    have vanish (g : ι → ℝ) : ∑ i ∈ s, w i * g i = 0 :=
      sum_eq_zero fun i hi => by rw [h0 i hi, zero_mul]
    refine ⟨0, 0, le_rfl, le_rfl, ?_, ?_, ?_⟩ <;>
      simp only [← h, zero_mul, vanish, le_refl]
  let p := fun i => (x i, z i)
  have hp : ∀ i ∈ s, p i ∈ quadrant := fun i hi => ⟨hx i hi, hz i hi⟩
  have hm := hf.1.centerMass_mem hw h hp
  have hj := hf.map_centerMass_le hw h hp
  refine ⟨(s.centerMass w p).1, (s.centerMass w p).2, hm.1, hm.2, ?_, ?_, ?_⟩
  · simp only [centerMass, Prod.smul_fst, Prod.fst_sum, smul_eq_mul, p]
    rw [mul_inv_cancel_left₀ h.ne']
  · simp only [centerMass, Prod.smul_snd, Prod.snd_sum, smul_eq_mul, p]
    rw [mul_inv_cancel_left₀ h.ne']
  · apply (le_div_iff' h).mp
    simpa only [centerMass, Function.comp_apply, smul_eq_mul, div_eq_inv_mul, p] using hj



private def mix (x y t : ℝ) := (1 - t) * x + t * y

/-- Intersect a segment with a horizontal line, retaining the parameter
so the very same interpolation can be used for the cost. -/
private theorem crossing (hf : Joint f) {x y u v k : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (huv : u < v)
    (huk : u ≤ k) (hkv : k ≤ v) :
    ∃ t, mix u v t = k ∧ 0 ≤ mix x y t ∧
      f (mix x y t) k ≤ mix (f x u) (f y v) t := by
  let t := (k - u) / (v - u)
  have hd := sub_pos.mpr huv
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr huk) hd.le
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hd).mpr (sub_le_sub_right hkv u))
  have hk : mix u v t = k := by
    unfold mix
    have ht' : t * (v - u) = k - u := div_mul_cancel₀ _ hd.ne'
    linarith only [ht']
  refine ⟨t, hk, add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy), ?_⟩
  rw [← hk]
  exact hf.2 (x := (x,u)) (y := (y,v)) ⟨hx,hu⟩ ⟨hy,hu.trans huv.le⟩ hs ht (sub_add_cancel 1 t)

/-- After the high point has been raised, the two crossings preserve
the weighted sum of *every* affine coordinate on the segment. -/
private theorem cut_segment (hf : Joint f) {l h L H p q x y u v : ℝ}
    (hl : 0 < l) (hh : 0 < h) (hgap : L < H) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (huL : u ≤ L) (hHv : H ≤ v)
    (hm : p + q = l + h) (hb : p*u + q*v = l*L + h*H) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ l*a + h*b = p*x + q*y ∧
      l*f a L + h*f b H ≤ p*f x u + q*f y v := by
  have huv := (lt_of_le_of_lt huL hgap).trans_le hHv
  obtain ⟨s, hs, hxs, hfs⟩ := crossing hf hx hy hu huv huL (hgap.le.trans hHv)
  obtain ⟨t, ht, hxt, hft⟩ := crossing hf hx hy hu huv (huL.trans hgap.le) hHv
  have hq : l*s + h*t = q := by
    apply mul_right_cancel₀ (sub_pos.mpr huv).ne'
    unfold mix at hs ht
    linear_combination l * hs + h * ht + u * hm - hb
  have coordinate (a b : ℝ) : l*mix a b s + h*mix a b t = p*a + q*b := by
    unfold mix
    linear_combination (b - a) * hq - a * hm
  refine ⟨_, _, hxs, hxt, coordinate x y, ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hfs hl.le)
    (mul_le_mul_of_nonneg_left hft hh.le)).trans_eq (coordinate _ _)

/-- If the high group has zero weight, both endpoints get the low group's
mean first coordinate. Otherwise raise the high mean and cut the segment. -/
private theorem compress (hf : Joint f) (hfz : Falls f) {l h L H p q x y u v : ℝ}
    (hl : 0 < l) (hh : 0 < h) (hgap : L < H) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hlo : p*u ≤ p*L) (hhi : q*H ≤ q*v)
    (hm : p + q = l + h) (hb : p*u + q*v ≤ l*L + h*H) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ l*a + h*b = p*x + q*y ∧
      l*f a L + h*f b H ≤ p*f x u + q*f y v := by
  have hp' : 0 < p := by
    by_contra! hn
    have he := le_antisymm hn hp
    rw [he, zero_mul, zero_add] at hb
    rw [he, zero_add] at hm
    rw [hm] at hb
    rw [hm, add_mul] at hhi
    linarith only [hhi, hb, mul_lt_mul_of_pos_left hgap hl]
  have huL := (mul_le_mul_left hp').mp hlo
  rcases hq.eq_or_lt with he | hq'
  · subst q
    rw [add_zero] at hm
    subst p
    refine ⟨x, x, hx, hx, by ring, ?_⟩
    rw [zero_mul, add_zero, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hfz hx hu huL) hl.le)
      (mul_le_mul_of_nonneg_left (hfz hx hu (huL.trans hgap.le)) hh.le)
  let v' := (l*L + h*H - p*u) / q
  have hv' : v ≤ v' := (le_div_iff' hq').mpr (by linarith only [hb])
  have hHv' := ((mul_le_mul_left hq').mp hhi).trans hv'
  have hb' : p*u + q*v' = l*L + h*H := by
    dsimp only [v']
    rw [mul_div_cancel₀ _ hq'.ne']
    ring
  obtain ⟨a, b, ha, hb₀, he, hc⟩ :=
    cut_segment hf hl hh hgap hx hy hu huL hHv' hm hb'
  exact ⟨a, b, ha, hb₀, he, hc.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hfz hy hv hv') hq) _)⟩

/-- Gap theorem in count form. The hypotheses force a positive low mass,
so even nonnegativity of L need not be stipulated. -/
theorem gap_counts (hf : Joint f) (hfz : Falls f) (s : Finset ι) (w x z : ι → ℝ)
    {l h L H : ℝ} (hl : 0 < l) (hh : 0 < h) (hgap : L < H)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) (hz : ∀ i ∈ s, 0 ≤ z i)
    (hout : ∀ i ∈ s, z i ≤ L ∨ H ≤ z i)
    (hm : ∑ i ∈ s, w i = l + h) (hb : ∑ i ∈ s, w i * z i ≤ l*L + h*H) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ l*a + h*b = ∑ i ∈ s, w i * x i ∧
      l*f a L + h*f b H ≤ ∑ i ∈ s, w i * f (x i) (z i) := by
  let lo := s.filter fun i => z i ≤ L
  let hi := s.filter fun i => ¬z i ≤ L
  have split (g : ι → ℝ) : ∑ i ∈ lo, g i + ∑ i ∈ hi, g i = ∑ i ∈ s, g i :=
    sum_filter_add_sum_filter_not s (fun i => z i ≤ L) g
  have wl : ∀ i ∈ lo, 0 ≤ w i := fun i e => hw i (mem_filter.mp e).1
  have wh : ∀ i ∈ hi, 0 ≤ w i := fun i e => hw i (mem_filter.mp e).1
  obtain ⟨a, u, ha, hu, hxa, hzu, hfa⟩ := group_mean hf lo w x z wl
    (fun i e => hx i (mem_filter.mp e).1) (fun i e => hz i (mem_filter.mp e).1)
  obtain ⟨b, v, hbb, hv, hxb, hzv, hfb⟩ := group_mean hf hi w x z wh
    (fun i e => hx i (mem_filter.mp e).1) (fun i e => hz i (mem_filter.mp e).1)
  have low : (∑ i ∈ lo, w i) * u ≤ (∑ i ∈ lo, w i) * L := by
    rw [hzu, sum_mul]
    exact sum_le_sum fun i e => mul_le_mul_of_nonneg_left (mem_filter.mp e).2 (wl i e)
  have high : (∑ i ∈ hi, w i) * H ≤ (∑ i ∈ hi, w i) * v := by
    rw [hzv, sum_mul]
    apply sum_le_sum
    intro i e
    obtain ⟨e₁,e₂⟩ := mem_filter.mp e
    exact mul_le_mul_of_nonneg_left ((hout i e₁).resolve_left e₂) (wh i e)
  have budget : (∑ i ∈ lo, w i) * u + (∑ i ∈ hi, w i) * v ≤ l*L + h*H := by
    rw [hzu, hzv, split]
    exact hb
  obtain ⟨a', b', ha', hb', he, hc⟩ := compress hf hfz hl hh hgap (sum_nonneg wl)
    (sum_nonneg wh) ha hbb hu hv low high ((split w).trans hm) budget
  rw [hxa, hxb, split] at he
  exact ⟨_, _, ha', hb', he, (hc.trans (add_le_add hfa hfb)).trans_eq (split _)⟩

/-- Probability form. The explicit masses have the requested barycenter,
independently of whether the old mean constraint was tight. -/
theorem gap_probability (hf : Joint f) (hfz : Falls f) (s : Finset ι) (w x z : ι → ℝ)
    {L H target : ℝ} (hl : L < target) (hh : target < H)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) (hz : ∀ i ∈ s, 0 ≤ z i)
    (hout : ∀ i ∈ s, z i ≤ L ∨ H ≤ z i)
    (hm : ∑ i ∈ s, w i = 1) (hb : ∑ i ∈ s, w i * z i ≤ target) :
    let l := (H - target) / (H - L)
    let h := (target - L) / (H - L)
    0 < l ∧ 0 < h ∧ l + h = 1 ∧ l*L + h*H = target ∧
      ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ l*a + h*b = ∑ i ∈ s, w i * x i ∧
        l*f a L + h*f b H ≤ ∑ i ∈ s, w i * f (x i) (z i) := by
  intro l h
  have hd := sub_pos.mpr (hl.trans hh)
  have h₁ : 0 < l := div_pos (sub_pos.mpr hh) hd
  have h₂ : 0 < h := div_pos (sub_pos.mpr hl) hd
  have m : l + h = 1 := by dsimp only [l, h]; field_simp [hd.ne']
  have b : l*L + h*H = target := by dsimp only [l, h]; field_simp [hd.ne']; ring
  exact ⟨h₁, h₂, m, b, gap_counts hf hfz s w x z h₁ h₂ (hl.trans hh) hw hx hz hout
    (hm.trans m.symm) (hb.trans_eq b.symm)⟩

/-! ## A first-order proof of joint convexity, without logarithms -/

/-- The three terms have product one. Reduce the arithmetic-geometric
mean inequality to two polynomial squares using their first two terms. -/
private theorem three_terms {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    3 ≤ x + y + 1 / (x*y) := by
  let s := (x + y) / 2
  have hs : 0 < s := by dsimp only [s]; positivity
  have hxy : x*y ≤ s^2 := by
    dsimp only [s]
    nlinarith only [sq_nonneg (x - y)]
  have h : 3 - (x + y) ≤ 1 / s^2 := by
    apply (le_div_iff (pow_pos hs 2)).mpr
    have he : x + y = 2*s := by dsimp only [s]; ring
    rw [he]
    nlinarith only [mul_nonneg (sq_nonneg (s - 1)) (show 0 ≤ 2*s + 1 by positivity)]
  linarith only [h, one_div_le_one_div_of_le (mul_pos hx hy) hxy]

private theorem support {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) :
    3 ≤ x/u + y/v + (u*v)/(x*y) := by
  have h := three_terms (div_pos hx hu) (div_pos hy hv)
  rwa [div_mul_div_comm, one_div_div] at h

/-- A supporting plane at the barycenter bounds both endpoints. -/
theorem reciprocal_jensen {x y z w a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    1 / ((a*x + b*z)*(a*y + b*w)) ≤ a * (1 / (x*y)) + b * (1 / (z*w)) := by
  let u := a*x + b*z
  let v := a*y + b*w
  have pos {i j : ℝ} (hi : 0 < i) (hj : 0 < j) : 0 < a*i + b*j := by
    rcases ha.eq_or_lt with e | e
    · have h : 0 < b := by linarith only [e, hab]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hi.le) (mul_pos h hj)
    exact add_pos_of_pos_of_nonneg (mul_pos e hi) (mul_nonneg hb hj.le)
  have hu : 0 < u := pos hx hz
  have hv : 0 < v := pos hy hw
  have h₁ : a*(x/u) + b*(z/u) = 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_self hu.ne'
  have h₂ : a*(y/v) + b*(w/v) = 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_self hv.ne'
  have h₃ := mul_le_mul_of_nonneg_left (support hx hy hu hv) ha
  have h₄ := mul_le_mul_of_nonneg_left (support hz hw hu hv) hb
  apply (div_le_iff' (mul_pos hu hv)).mpr
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ ⊢
  linarith only [hab, h₁, h₂, h₃, h₄]

private theorem convex_quadrant : Convex ℝ quadrant :=
  (convex_Ici (0 : ℝ)).prod (convex_Ici (0 : ℝ))

private theorem denom_pos {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) : 0 < 1 + q*x :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hq hx)

theorem reciprocal_pair {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Joint (fun x z => 1 / ((1 + q*x)*(1 + r*z))) := by
  refine ⟨convex_quadrant, ?_⟩
  rintro ⟨x, y⟩ ⟨hx,hy⟩ ⟨z, w⟩ ⟨hz,hw⟩ a b ha hb hab
  have affine (u i j : ℝ) :
      1 + u*(a*i + b*j) = a*(1 + u*i) + b*(1 + u*j) := by
    linear_combination -hab
  change 1 / ((1 + q*(a*x + b*z))*(1 + r*(a*y + b*w))) ≤ _
  rw [affine q, affine r]
  exact reciprocal_jensen (denom_pos hq hx) (denom_pos hr hy)
    (denom_pos hq hz) (denom_pos hr hw) ha hb hab

/-- The factor in Theorem 5. -/
def B (q δ t : ℝ) := 1 - δ + δ / (1 + q*t)

def kernel (q α β u v : ℝ) := B q α u * B q β v

/-- Expansion gives a nonnegative sum of four convex functions, including
the constant and the two one-coordinate reciprocal functions. -/
theorem kernel_joint {q α β : ℝ} (hq : 0 ≤ q)
    (ha : α ∈ Set.Icc (0 : ℝ) 1) (hb : β ∈ Set.Icc (0 : ℝ) 1) :
    Joint (kernel q α β) := by
  have ca := sub_nonneg.mpr ha.2
  have cb := sub_nonneg.mpr hb.2
  have h₀ := convexOn_const ((1-α)*(1-β)) convex_quadrant
  have h₁ := (reciprocal_pair hq (le_refl 0)).smul (mul_nonneg ha.1 cb)
  have h₂ := (reciprocal_pair (le_refl 0) hq).smul (mul_nonneg ca hb.1)
  have h₃ := (reciprocal_pair hq hq).smul (mul_nonneg ha.1 hb.1)
  unfold Joint
  convert ((h₀.add h₁).add h₂).add h₃ using 1
  funext p
  simp only [kernel, B, Pi.add_apply, smul_eq_mul, zero_mul, add_zero, mul_one,
    one_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem B_bounds {q δ t : ℝ} (hq : 0 ≤ q) (hd : δ ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) : B q δ t ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := denom_pos hq ht
  refine ⟨add_nonneg (sub_nonneg.mpr hd.2) (div_nonneg hd.1 hp.le), ?_⟩
  have h : δ / (1 + q*t) ≤ δ := by
    apply (div_le_iff hp).mpr
    nlinarith only [mul_nonneg hd.1 (mul_nonneg hq ht)]
  unfold B
  linarith only [h]

theorem B_falls {q δ u v : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ δ) (hu : 0 ≤ u) (h : u ≤ v) :
    B q δ v ≤ B q δ u :=
  add_le_add_left (div_le_div_of_nonneg_left hd (denom_pos hq hu)
    (add_le_add_left (mul_le_mul_of_nonneg_left h hq) _)) _

def Decreases (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ {u v s t : ℝ}, 0 ≤ u → 0 ≤ v → u ≤ s → v ≤ t → g s t ≤ g u v

theorem kernel_decreases {q α β : ℝ} (hq : 0 ≤ q)
    (ha : α ∈ Set.Icc (0 : ℝ) 1) (hb : β ∈ Set.Icc (0 : ℝ) 1) :
    Decreases (kernel q α β) := by
  intro u v s t hu hv hs ht
  exact mul_le_mul (B_falls hq ha.1 hu hs) (B_falls hq hb.1 hv ht)
    (B_bounds hq hb (hv.trans ht)).1 (B_bounds hq ha hu).1

/-! ## Perspective including the closed face -/

/-- Lean's total division at zero is harmless here. The external multiplier
forces the value to zero, and the convexity proof checks this case explicitly. -/
def perspective (g : ℝ → ℝ → ℝ) (x z : ℝ) := x * g (1/x) (z/x)

/-- A point with x = 0 contributes nothing after reweighting. Its old
numerator may be positive, hence the weak inequality. -/
private theorem reweight {x z y w a b t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    (a*x/t)*(z/x) + (b*y/t)*(w/y) ≤ (a*z + b*w)/t := by
  have term {i j c : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hc : 0 ≤ c) :
      (c*i/t)*(j/i) ≤ c*j/t := by
    rcases hi.eq_or_lt with e | e
    · subst i
      simp only [mul_zero, zero_div, zero_mul]
      exact div_nonneg (mul_nonneg hc hj) ht.le
    apply le_of_eq
    field_simp [e.ne', ht.ne']
    ring
  rw [add_div]
  exact add_le_add (term hx hz ha) (term hy hw hb)

/-- Joint convexity of the perspective with first numerator fixed to one.
No derivative, limit, or positivity of the kernel is required. -/
theorem perspective_joint (hf : Joint f) (hm : Decreases f) : Joint (perspective f) := by
  refine ⟨convex_quadrant, ?_⟩
  rintro ⟨x, z⟩ ⟨hx,hz⟩ ⟨y, w⟩ ⟨hy,hw⟩ a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change 0 ≤ z at hz
  change 0 ≤ w at hw
  let t := a*x + b*y
  have ax := mul_nonneg ha hx
  have by' := mul_nonneg hb hy
  change t * f (1/t) ((a*z+b*w)/t) ≤ a*(x*f (1/x) (z/x)) + b*(y*f (1/y) (w/y))
  rw [← mul_assoc, ← mul_assoc b]
  rcases (add_nonneg ax by').eq_or_lt with he | ht
  · have e₁ : a*x = 0 := by linarith only [ax, by', he]
    have e₂ : b*y = 0 := by linarith only [ax, by', he]
    have et : t = 0 := he.symm
    rw [et, e₁, e₂, zero_mul, zero_mul, zero_mul, add_zero]
  let c := a*x/t
  let d := b*y/t
  have hc : 0 ≤ c := div_nonneg ax ht.le
  have hd : 0 ≤ d := div_nonneg by' ht.le
  have hcd : c + d = 1 := by
    dsimp only [c, d]
    rw [← add_div]
    exact div_self ht.ne'
  have x₁ := div_nonneg one_pos.le hx
  have x₂ := div_nonneg hz hx
  have y₁ := div_nonneg one_pos.le hy
  have y₂ := div_nonneg hw hy
  have first : c*(1/x) + d*(1/y) ≤ 1/t := by
    have h := reweight hx hy one_pos.le one_pos.le ha hb ht
    rw [mul_one, mul_one, hab] at h
    exact h
  have second : c*(z/x) + d*(w/y) ≤ (a*z + b*w)/t :=
    reweight hx hy hz hw ha hb ht
  have hmono := hm (add_nonneg (mul_nonneg hc x₁) (mul_nonneg hd y₁))
    (add_nonneg (mul_nonneg hc x₂) (mul_nonneg hd y₂)) first second
  have hj := hf.2 (x := (1/x,z/x)) (y := (1/y,w/y)) ⟨x₁,x₂⟩ ⟨y₁,y₂⟩ hc hd hcd
  calc
    _ ≤ t * (c * f (1/x) (z/x) + d * f (1/y) (w/y)) :=
      mul_le_mul_of_nonneg_left (hmono.trans hj) ht.le
    _ = _ := by
      dsimp only [c,d]
      rw [mul_add, ← mul_assoc, ← mul_assoc t, mul_div_cancel₀ _ ht.ne',
        mul_div_cancel₀ _ ht.ne']

/-- The cost in equation (8), with q and both variations explicit. -/
def F (q α β : ℝ) := perspective (kernel q α β)

theorem F_formula (q α β x z : ℝ) :
    F q α β x z = x * B q α (1/x) * B q β (z/x) := (mul_assoc _ _ _).symm

@[simp] theorem F_zero (q α β z : ℝ) : F q α β 0 z = 0 := by
  rw [F_formula, zero_mul, zero_mul]

section Cost
variable {q α β : ℝ} (hq : 0 ≤ q)
  (ha : α ∈ Set.Icc (0 : ℝ) 1) (hb : β ∈ Set.Icc (0 : ℝ) 1)

theorem F_joint : Joint (F q α β) :=
  perspective_joint (kernel_joint hq ha hb) (kernel_decreases hq ha hb)

theorem F_falls : Falls (F q α β) := by
  intro x z v hx hz hv
  exact mul_le_mul_of_nonneg_left (kernel_decreases hq ha hb
    (div_nonneg one_pos.le hx) (div_nonneg hz hx) le_rfl
    (div_le_div_of_nonneg_right hv hx)) hx

theorem F_bounds {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    F q α β x z ∈ Set.Icc 0 x := by
  have a := B_bounds hq ha (div_nonneg one_pos.le hx)
  have b := B_bounds hq hb (div_nonneg hz hx)
  have m := mul_le_mul a.2 b.2 b.1 one_pos.le
  rw [one_mul] at m
  exact ⟨mul_nonneg hx (mul_nonneg a.1 b.1), (mul_le_mul_of_nonneg_left m hx).trans_eq
    (mul_one x)⟩

open Filter Topology

/-- Joint continuity on the whole quadrant, including approach to (0,0)
along varying second coordinates. -/
theorem F_continuous : ContinuousOn (fun p : ℝ × ℝ => F q α β p.1 p.2) quadrant := by
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  change 0 ≤ x at hx
  change 0 ≤ z at hz
  rcases hx.eq_or_lt with e | e
  · subst x
    change Tendsto _ (𝓝[quadrant] ((0,z) : ℝ × ℝ)) (𝓝 (F q α β 0 z))
    rw [F_zero]
    have h : Tendsto Prod.fst (𝓝[quadrant] ((0,z) : ℝ × ℝ)) (𝓝 (0 : ℝ)) :=
      continuous_fst.continuousWithinAt
    have ev : ∀ᶠ p in 𝓝[quadrant] ((0,z) : ℝ × ℝ), F q α β p.1 p.2 ∈ Set.Icc 0 p.1 :=
      eventually_nhdsWithin_of_forall fun _ hp => F_bounds hq ha hb hp.1 hp.2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (ev.mono fun _ he => he.1) (ev.mono fun _ he => he.2)
  · apply ContinuousAt.continuousWithinAt
    have cx : ContinuousAt Prod.fst (x,z) := continuous_fst.continuousAt
    have cz : ContinuousAt Prod.snd (x,z) := continuous_snd.continuousAt
    have ca : ContinuousAt (fun p : ℝ × ℝ => 1 / p.1) (x,z) :=
      continuousAt_const.div cx e.ne'
    have cb := cz.div cx e.ne'
    have d₁ := (denom_pos hq (div_nonneg one_pos.le hx)).ne'
    have d₂ := (denom_pos hq (div_nonneg hz hx)).ne'
    unfold F perspective kernel B
    exact cx.mul ((continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.add (continuousAt_const.mul ca)) d₁)).mul
      (continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.add (continuousAt_const.mul cb)) d₂)))

end Cost

/-! ## Existence of a single optimal split, independent of the input law -/

/-- The compact parameter is the *total* first-coordinate mass sent left.
The interval still works when the budget is zero. -/
theorem split_minimum (hc : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) quadrant)
    {l h L H r : ℝ} (hl : 0 < l) (hh : 0 < h)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hr : 0 ≤ r) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ l*a + h*b = r ∧
      ∀ u v, 0 ≤ u → 0 ≤ v → l*u + h*v = r →
        l*f a L + h*f b H ≤ l*f u L + h*f v H := by
  let I := Set.Icc 0 r
  let g (t : ℝ) := l*f (t/l) L + h*f ((r-t)/h) H
  have left : Set.MapsTo (fun t => (t/l,L)) I quadrant :=
    fun _ ht => ⟨div_nonneg ht.1 hl.le, hL⟩
  have right : Set.MapsTo (fun t => ((r-t)/h,H)) I quadrant :=
    fun _ ht => ⟨div_nonneg (sub_nonneg.mpr ht.2) hh.le, hH⟩
  have cl : Continuous (fun t : ℝ => (t/l,L)) :=
    (continuous_id.div_const l).prod_mk continuous_const
  have cr : Continuous (fun t : ℝ => ((r-t)/h,H)) :=
    ((continuous_const.sub continuous_id).div_const h).prod_mk continuous_const
  have cg : ContinuousOn g I :=
    (continuousOn_const.mul (hc.comp cl.continuousOn left)).add
      (continuousOn_const.mul (hc.comp cr.continuousOn right))
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hr⟩ cg
  refine ⟨_, _, (left ht).1, (right ht).1, ?_, ?_⟩
  · change l*(t/l) + h*((r-t)/h) = r
    rw [mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hh.ne']
    ring
  intro u v hu hv he
  have hm : l*u ∈ I :=
    ⟨mul_nonneg hl.le hu, by linarith only [he, mul_nonneg hh.le hv]⟩
  have hmin' : g t ≤ g (l*u) := hmin hm
  have e : r - l*u = h*v := by linarith only [he]
  dsimp only [g] at hmin'
  rw [e, mul_div_cancel_left₀ _ hl.ne', mul_div_cancel_left₀ _ hh.ne'] at hmin'
  exact hmin'

/-- The analytic optimization in (8). One feasible pair minimizes among
all endpoint splits and beats every finite admissible competitor. -/
theorem F_gap_minimum {q α β : ℝ} (hq : 0 ≤ q)
    (ha : α ∈ Set.Icc (0 : ℝ) 1) (hb : β ∈ Set.Icc (0 : ℝ) 1)
    {l h L H r : ℝ} (hl : 0 < l) (hh : 0 < h)
    (hL : 0 ≤ L) (hgap : L < H) (hr : 0 ≤ r) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ l*a + h*b = r ∧
      (∀ u v, 0 ≤ u → 0 ≤ v → l*u + h*v = r →
        l*F q α β a L + h*F q α β b H ≤ l*F q α β u L + h*F q α β v H) ∧
      ∀ (ι : Type*) (s : Finset ι) (w x z : ι → ℝ),
        (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, 0 ≤ x i) → (∀ i ∈ s, 0 ≤ z i) →
        (∀ i ∈ s, z i ≤ L ∨ H ≤ z i) →
        ∑ i ∈ s, w i = l + h → ∑ i ∈ s, w i * x i = r →
        ∑ i ∈ s, w i * z i ≤ l*L + h*H →
        l*F q α β a L + h*F q α β b H ≤ ∑ i ∈ s, w i * F q α β (x i) (z i) := by
  obtain ⟨a,b,h₁,h₂,he,hmin⟩ :=
    split_minimum (f := F q α β) (F_continuous hq ha hb) hl hh hL (hL.trans hgap.le) hr
  refine ⟨a,b,h₁,h₂,he,hmin,?_⟩
  intro ι s w x z hw hx hz hout hm hxsum hzsum
  obtain ⟨u,v,hu,hv,he',hc⟩ := gap_counts (F_joint hq ha hb) (F_falls hq ha hb)
    s w x z hl hh hgap hw hx hz hout hm hzsum
  exact (hmin u v hu hv (he'.trans hxsum)).trans hc

/-- Arithmetic interface to the counts of Theorem 5, after casting to ℝ.
The graph argument supplying the gap is separate. -/
theorem counts {b d s e : ℝ} (hb : 1 ≤ b) (hd : 0 < d) (he : 0 < e) (hs : e < s) :
    let N := s*d + e
    let m := (b-1)*N + s
    let l := e*(d+1)
    let h := (s-e)*d
    let L := b-1 + 1/(d+1)
    let H := b-1 + 1/d
    0 < l ∧ 0 < h ∧ 0 ≤ L ∧ L < H ∧ l+h = N ∧ l*L+h*H = m ∧ L < m/N ∧ m/N < H := by
  intro N m l h L H
  have hd' : 0 < d + 1 := by positivity
  have hl : 0 < l := mul_pos he hd'
  have hh : 0 < h := mul_pos (sub_pos.mpr hs) hd
  have hL : 0 ≤ L := add_nonneg (sub_nonneg.mpr hb) (div_nonneg one_pos.le hd'.le)
  have hgap : L < H := add_lt_add_left (one_div_lt_one_div_of_lt hd (lt_add_one d)) _
  have hm : l+h = N := by dsimp only [l,h,N]; ring
  have hN : 0 < N := (add_pos hl hh).trans_eq hm
  have hz : l*L+h*H = m := by
    dsimp only [l,h,L,H,m,N]
    field_simp [hd.ne', hd'.ne']
    ring
  refine ⟨hl,hh,hL,hgap,hm,hz,(lt_div_iff' hN).mpr ?_,(div_lt_iff' hN).mpr ?_⟩
  · rw [← hm, ← hz, add_mul]
    exact add_lt_add_left (mul_lt_mul_of_pos_left hgap hh) _
  · rw [← hm, ← hz, add_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_left hgap hl) _

/-! ## Three exact evaluations certify the eight-input example -/

/-- A convex function dips at c between two higher samples u and v.
Every point no worse than c is bracketed. Reflection about c gives
a lower bound on its value without evaluating a derivative. -/
theorem bracket {s : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ s g)
    {u c v t : ℝ} (hu : u ∈ s) (hc : c ∈ s) (hv : v ∈ s) (ht : t ∈ s)
    (huc : u < c) (hcv : c < v) (he : u + v = 2*c)
    (h₁ : g c < g u) (h₂ : g c < g v) (h : g t ≤ g c) :
    u < t ∧ t < v ∧ 2*g c - max (g u) (g v) ≤ g t := by
  have lo : u < t := by
    by_contra! hn
    exact h₁.not_le ((hg.le_left_of_right_le'' ht hc hn huc h₁.le).trans h)
  have hi : t < v := by
    by_contra! hn
    exact h₂.not_le ((hg.le_right_of_left_le'' hc ht hcv hn h₂.le).trans h)
  let y := 2*c - t
  have hy : y ∈ segment ℝ u v :=
    Icc_subset_segment ⟨by dsimp only [y]; linarith only [hi,he],
      by dsimp only [y]; linarith only [lo,he]⟩
  have hmax := hg.le_on_segment hu hv hy
  have hmid := hg.2 ht (hg.1.segment_subset hu hv hy)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have e : (1/2 : ℝ)*t + (1/2 : ℝ)*y = c := by dsimp only [y]; ring
  simp only [smul_eq_mul, e] at hmid
  exact ⟨lo, hi, by linarith only [hmax, hmid]⟩

namespace Eight

def term (t z : ℝ) : ℝ := t^3 / ((t+1)*(t+z))

/-- The survival cost, not the reading probability. -/
def cost (t : ℝ) :=
  2 * F (1/2) 1 1 (t/2) (5/2) + F (1/2) 1 1 ((1-2*t)/2) 3

theorem scaled_term {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    F (1/2) 1 1 (t/2) z = term t z / 2 := by
  rcases ht.eq_or_lt with e | e
  · subst t
    simp [term]
  have h₁ : 0 < t + 1 := by positivity
  have h₂ : 0 < t + z := by positivity
  rw [F_formula]
  simp only [B, term, sub_self, zero_add]
  have a : 1 + (1/2 : ℝ)*(1/(t/2)) = (t+1)/t := by field_simp [e.ne']
  have b : 1 + (1/2 : ℝ)*(z/(t/2)) = (t+z)/t := by field_simp [e.ne']
  rw [a, b, one_div_div, one_div_div]
  field_simp [h₁.ne', h₂.ne']
  ring

theorem cost_formula {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1/2)) :
    cost t = (2*term t (5/2) + term (1-2*t) 3)/2 := by
  have h : 0 ≤ 1-2*t := by linarith only [ht.2]
  rw [cost, scaled_term ht.1 (by norm_num), scaled_term h (by norm_num)]
  ring

private theorem slice {g : ℝ → ℝ → ℝ} (hg : Joint g)
    {x y z a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    g (a*x + b*y) z ≤ a*g x z + b*g y z := by
  have h := hg.2 (x := (x,z)) (y := (y,z)) ⟨hx,hz⟩ ⟨hy,hz⟩ ha hb hab
  change g (a*x + b*y) (a*z + b*z) ≤ _ at h
  rw [← add_mul, hab, one_mul] at h
  exact h

theorem cost_convex : ConvexOn ℝ (Set.Icc 0 (1/2)) cost := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hf : Joint (F (1/2) 1 1) := F_joint (by norm_num) ⟨zero_le_one, le_rfl⟩
    ⟨zero_le_one, le_rfl⟩
  have left := slice hf (x := x/2) (y := y/2) (z := 5/2)
    (by linarith only [hx.1]) (by linarith only [hy.1]) (by norm_num) ha hb hab
  have right := slice hf (x := (1-2*x)/2) (y := (1-2*y)/2) (z := 3)
    (by linarith only [hx.2]) (by linarith only [hy.2]) (by norm_num) ha hb hab
  have e : (1-2*(a*x+b*y))/2 = a*((1-2*x)/2) + b*((1-2*y)/2) := by
    linear_combination -hab / 2
  simp only [smul_eq_mul, cost]
  rw [e, show (a*x+b*y)/2 = a*(x/2)+b*(y/2) by ring]
  linarith only [left, right]

private theorem cost_split {a b : ℝ} (he : 2*a+b = 1/2) :
    cost (2*a) = 2*F (1/2) 1 1 a (5/2) + F (1/2) 1 1 b 3 := by
  rw [cost, show 2*a/2 = a by ring, show (1-2*(2*a))/2 = b by linarith only [he]]

theorem minimum :
    ∃ t ∈ Set.Icc (0 : ℝ) (1/2), IsMinOn cost (Set.Icc 0 (1/2)) t := by
  obtain ⟨a,b,ha,hb,he,hmin,_⟩ := F_gap_minimum.{0} (q := 1/2) (α := 1) (β := 1)
    (l := 2) (h := 1) (L := 5/2) (H := 3) (r := 1/2)
    (by norm_num) ⟨zero_le_one,le_rfl⟩ ⟨zero_le_one,le_rfl⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨2*a, ⟨by linarith only [ha], by linarith only [hb,he]⟩, ?_⟩
  intro t ht
  have h := hmin (t/2) ((1-2*t)/2) (by linarith only [ht.1]) (by linarith only [ht.2])
    (by ring)
  change cost (2*a) ≤ cost t
  rw [cost_split (a := a) (b := b) (by simpa only [one_mul] using he)]
  simpa only [one_mul] using h

/-- Enclosures for *every* minimizer. The decimals denote exact rationals.
Each evaluation is reduced by arithmetic in Lean. -/
theorem enclose {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1/2))
    (hm : IsMinOn cost (Set.Icc 0 (1/2)) t) :
    0.32184309676 < t ∧ t < 0.32184309678 ∧
    0.9860936944935981780395 < 1 - cost t ∧ 1 - cost t < 0.9860936944935981780397 := by
  let u : ℝ := 0.32184309676
  let c : ℝ := 0.32184309677
  let v : ℝ := 0.32184309678
  have hu : u ∈ Set.Icc (0 : ℝ) (1/2) := by norm_num [Set.mem_Icc,u]
  have hc : c ∈ Set.Icc (0 : ℝ) (1/2) := by norm_num [Set.mem_Icc,c]
  have hv : v ∈ Set.Icc (0 : ℝ) (1/2) := by norm_num [Set.mem_Icc,v]
  have left : cost u ∈ Set.Ioo 0.01390630550640182196047 0.01390630550640182196055 := by
    rw [cost_formula hu]
    norm_num [Set.mem_Ioo, term, u]
  have center : cost c ∈ Set.Ioo 0.01390630550640182196046 0.01390630550640182196047 := by
    rw [cost_formula hc]
    norm_num [Set.mem_Ioo, term, c]
  have right : cost v ∈ Set.Ioo 0.01390630550640182196047 0.01390630550640182196055 := by
    rw [cost_formula hv]
    norm_num [Set.mem_Ioo, term, v]
  have h : cost t ≤ cost c := hm hc
  obtain ⟨lo,hi,lb⟩ := bracket cost_convex hu hc hv ht
    (by norm_num [u,c]) (by norm_num [c,v]) (by norm_num [u,c,v])
    (center.2.trans left.1) (center.2.trans right.1) h
  refine ⟨lo,hi,?_,?_⟩
  · apply lt_of_lt_of_le _ (sub_le_sub_left (h.trans center.2.le) 1)
    norm_num
  · have below := sub_le_sub (mul_le_mul_of_nonneg_left center.1.le
      (show (0 : ℝ) ≤ 2 by norm_num)) (max_le left.2.le right.2.le)
    apply lt_of_le_of_lt (sub_le_sub_left (below.trans lb) 1)
    norm_num

/-- The strict comparison with the two benchmarks in the manuscript,
for the analytic price defined by (8). -/
theorem strict_bounds :
    ∃ t ∈ Set.Icc (0 : ℝ) (1/2), IsMinOn cost (Set.Icc 0 (1/2)) t ∧
      63/64 < 1 - cost t ∧ 1 - cost t < 71/72 := by
  obtain ⟨t,ht,hm⟩ := minimum
  obtain ⟨_,_,hl,hu⟩ := enclose ht hm
  exact ⟨t,ht,hm,lt_trans (by norm_num) hl,lt_trans hu (by norm_num)⟩

/-- If points inside the gap were allowed, a single atom of weight three
would have exactly the right two moments and beat *every* endpoint split.
This tests the necessity of exclusion for the actual cost in (8). -/
theorem gap_needed :
    (5/2 : ℝ) < 8/3 ∧ (8/3 : ℝ) < 3 ∧
    (3 : ℝ)*(1/6) = 1/2 ∧ (3 : ℝ)*(8/3) = 2*(5/2) + 1*3 ∧
    3 * F (1/2) 1 1 (1/6) (8/3) = 1/72 ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 2*a+b = 1/2 →
      3 * F (1/2) 1 1 (1/6) (8/3) <
        2 * F (1/2) 1 1 a (5/2) + F (1/2) 1 1 b 3 := by
  have atom : 3 * F (1/2) 1 1 (1/6) (8/3) = 1/72 := by norm_num [F_formula, B]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, atom, ?_⟩
  intro a b ha hb he
  obtain ⟨t,_,hm,_,hu⟩ := strict_bounds
  have ht : 2*a ∈ Set.Icc (0 : ℝ) (1/2) :=
    ⟨by linarith only [ha], by linarith only [hb,he]⟩
  have h : cost t ≤ cost (2*a) := hm ht
  rw [cost_split he] at h
  rw [atom]
  exact lt_of_lt_of_le (by linarith only [hu]) h

end Eight

/-- With a slack budget, joint convexity alone fails even for a linear cost.
One atom (0,0) has weight one. The prescribed levels 0 and 2 have equal mass. -/
theorem decrease_needed :
    let g := fun (_ z : ℝ) => z
    Joint g ∧ ¬Falls g ∧
      ∀ a b : ℝ, g 0 0 < (1/2)*g a 0 + (1/2)*g b 2 := by
  intro g
  refine ⟨⟨convex_quadrant, ?_⟩, ?_, ?_⟩
  · intro x _ y _ a b _ _ _
    exact le_rfl
  · intro h
    have he : (2 : ℝ) ≤ 0 := h (x := 0) (z := 0) (v := 2) le_rfl le_rfl (by norm_num)
    norm_num at he
  · intro a b
    norm_num [g]

/-! ## Kernel dependency audit of every public theorem -/

#print axioms gap_counts
#print axioms gap_probability
#print axioms reciprocal_jensen
#print axioms reciprocal_pair
#print axioms kernel_joint
#print axioms B_bounds
#print axioms B_falls
#print axioms kernel_decreases
#print axioms perspective_joint
#print axioms F_formula
#print axioms F_zero
#print axioms F_joint
#print axioms F_falls
#print axioms F_bounds
#print axioms F_continuous
#print axioms split_minimum
#print axioms F_gap_minimum
#print axioms counts
#print axioms bracket
#print axioms Eight.scaled_term
#print axioms Eight.cost_formula
#print axioms Eight.cost_convex
#print axioms Eight.minimum
#print axioms Eight.enclose
#print axioms Eight.strict_bounds
#print axioms Eight.gap_needed
#print axioms decrease_needed

end Capacity
