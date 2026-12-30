import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Prior interpolation for the binary query bound in KRSLB §§3–5.
The two coordinates are joint masses, in answer order 0, 1.
-/

namespace PriorKnots

noncomputable section

open Set
open scoped BigOperators

abbrev priors := Icc (0 : ℝ) 1
abbrev Pair := ℝ × ℝ

def total (x : Pair) : ℝ := x.1 + x.2

def ratio (x : Pair) : ℝ := x.2 / total x

def perspective (F : ℝ → ℝ) (x : Pair) : ℝ := total x * F (ratio x)

@[simp] theorem perspective_zero (F : ℝ → ℝ) : perspective F 0 = 0 := by
  change ((0 : ℝ) + 0) * F _ = 0
  simp

private theorem total_nonneg {x : Pair} (hx : 0 ≤ x) : 0 ≤ total x :=
  add_nonneg hx.1 hx.2

private theorem second_le_total {x : Pair} (hx : 0 ≤ x) : x.2 ≤ total x :=
  le_add_of_nonneg_left hx.1

theorem ratio_mem {x : Pair} (hx : 0 ≤ x) : ratio x ∈ priors := by
  refine ⟨div_nonneg hx.2 (total_nonneg hx), ?_⟩
  rcases (total_nonneg hx).eq_or_lt with h | h
  · simp [ratio, ← h]
  · exact (div_le_one h).mpr (second_le_total hx)

theorem total_mul_ratio {x : Pair} (hx : 0 ≤ x) : total x * ratio x = x.2 := by
  rcases (total_nonneg hx).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact le_antisymm hx.2 ((second_le_total hx).trans h.ge)
  · exact mul_div_cancel₀ _ h.ne'

/-- Jensen with unnormalized weights, including two zero weights. -/
theorem weighted_jensen {F : ℝ → ℝ} (hF : ConcaveOn ℝ priors F)
    {x y a b : ℝ} (hx : x ∈ priors) (hy : y ∈ priors) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * F x + b * F y ≤ (a + b) * F ((a * x + b * y) / (a + b)) := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · simp [show a = 0 by linarith, show b = 0 by linarith]
  have hw : a / (a+b) + b / (a+b) = 1 := by rw [← add_div, div_self h.ne']
  have hj := hF.2 hx hy (div_nonneg ha h.le) (div_nonneg hb h.le) hw
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div] at hj
  exact (div_le_iff h).mp hj |>.trans_eq (mul_comm _ _)

/-- No sign restriction on F and no positivity restriction on either total. -/
theorem perspective_concave {F : ℝ → ℝ} (hF : ConcaveOn ℝ priors F) :
    ConcaveOn ℝ (Ici (0 : Pair)) (perspective F) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb _
  have hj := weighted_jensen hF (ratio_mem hx) (ratio_mem hy)
    (mul_nonneg ha (total_nonneg hx)) (mul_nonneg hb (total_nonneg hy))
  rw [mul_assoc a _ (ratio x), mul_assoc b _ (ratio y),
    total_mul_ratio hx, total_mul_ratio hy] at hj
  have hm : total (a • x + b • y) = a * total x + b * total y := by
    simp only [total, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  simp only [perspective, smul_eq_mul, ← mul_assoc]
  unfold ratio
  rw [hm]
  exact hj

theorem perspective_scale (F : ℝ → ℝ) (c : ℝ) (x : Pair) :
    perspective F (c • x) = c * perspective F x := by
  have ht : total (c • x) = c * total x := by
    simp only [total, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add]
  by_cases hc : c = 0
  · simp [hc]
  simp only [perspective, ratio, ht, Prod.smul_snd, smul_eq_mul,
    mul_div_mul_left _ _ hc, mul_assoc]

/-- Fixed joint laws under the two root values. -/
def blend (x y : Pair) (p : ℝ) : Pair := (1-p) • x + p • y

theorem blend_concave {F : ℝ → ℝ} (hF : ConcaveOn ℝ priors F)
    {x y : Pair} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ConcaveOn ℝ priors (fun p => perspective F (blend x y p)) := by
  have hm {p : ℝ} (hp : p ∈ priors) : blend x y p ∈ Ici (0 : Pair) :=
    (convex_Ici (𝕜 := ℝ) (0 : Pair)) hx hy (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel _ _)
  refine ⟨convex_Icc _ _, ?_⟩
  intro p hp q hq a b ha hb hab
  have he : blend x y (a • p + b • q) = a • blend x y p + b • blend x y q := by
    apply Prod.ext <;>
      simp only [blend, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        show 1 - (a*p + b*q) = a*(1-p) + b*(1-q) by linarith] <;> ring
  dsimp only
  rw [he]
  exact (perspective_concave hF).2 (hm hp) (hm hq) ha hb hab

variable {ι : Type*}

/-- Equation (5). The finite set contains precisely the (i,z) with I_i(D,z) = 1.
For (7) take the set of pairs charged at the given node. -/
def cost (F : ℝ → ℝ) (m₀ m₁ : ι → Pair) (s : Finset ι) (p : ℝ) : ℝ :=
  ∑ i ∈ s, perspective F (blend (m₀ i) (m₁ i) p)

theorem cost_concave {F : ℝ → ℝ} (hF : ConcaveOn ℝ priors F)
    {m₀ m₁ : ι → Pair} (h₀ : ∀ i, 0 ≤ m₀ i) (h₁ : ∀ i, 0 ≤ m₁ i) (s : Finset ι) :
    ConcaveOn ℝ priors (cost F m₀ m₁ s) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [cost, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (blend_concave hF (h₀ i) (h₁ i)).2 hx hy ha hb hab

theorem cost_scale (F : ℝ → ℝ) (m₀ m₁ : ι → Pair) (s : Finset ι) (p c : ℝ) :
    cost F (fun i => c • m₀ i) (fun i => c • m₁ i) s p = c * cost F m₀ m₁ s p := by
  unfold cost
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have he : blend (c • m₀ i) (c • m₁ i) p = c • blend (m₀ i) (m₁ i) p := by
    rw [blend, blend, smul_add, smul_comm (1-p) c, smul_comm p c]
  rw [he, perspective_scale]


/-! ## Interpolation at arbitrary knots -/

def Piece (F : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∃ m c : ℝ, ∀ x ∈ Icc l r, F x = m * x + c

def Covers (F : ℝ → ℝ) (domain knots : Set ℝ) : Prop :=
  ∀ p ∈ domain, ∃ l ∈ knots, ∃ r ∈ knots, p ∈ Icc l r ∧ Piece F l r

theorem segment_bound {F G : ℝ → ℝ} {K l r p : ℝ}
    (hG : ConcaveOn ℝ priors G) (hl : l ∈ priors) (hr : r ∈ priors)
    (hp : p ∈ Icc l r) (hpw : Piece F l r)
    (h₁ : K * F l ≤ G l) (h₂ : K * F r ≤ G r) : K * F p ≤ G p := by
  rcases (hp.1.trans hp.2).eq_or_lt with h | h
  · rwa [show p = l from le_antisymm (hp.2.trans h.ge) hp.1]
  let t := (p-l)/(r-l)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr h.le)
  have hu : 0 ≤ 1-t :=
    sub_nonneg.mpr ((div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hp.2 _))
  have he : (1-t)*l + t*r = p := by
    have ht' : t*(r-l) = p-l := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
    linarith
  have hj := hG.2 hl hr hu ht (sub_add_cancel _ _)
  simp only [smul_eq_mul, he] at hj
  obtain ⟨m, c, hc⟩ := hpw
  calc
    K * F p = (1-t)*(K*F l) + t*(K*F r) := by
      rw [hc p hp, hc l (left_mem_Icc.mpr h.le), hc r (right_mem_Icc.mpr h.le)]
      conv_lhs => rw [← he]
      ring
    _ ≤ (1-t)*G l + t*G r := add_le_add (mul_le_mul_of_nonneg_left h₁ hu)
      (mul_le_mul_of_nonneg_left h₂ ht)
    _ ≤ G p := hj

/-- The multiplier can be any fixed real. The optimizing tree need not be fixed
across knots since the premise can be discharged separately for each tree. -/
theorem knots_extend {F G : ℝ → ℝ} {K : ℝ} {domain knots : Set ℝ}
    (hG : ConcaveOn ℝ priors G) (hk : knots ⊆ priors) (hc : Covers F domain knots)
    (h : ∀ p ∈ knots, K * F p ≤ G p) : ∀ p ∈ domain, K * F p ≤ G p := by
  intro p hp
  obtain ⟨l, hl, r, hr, hpr, hw⟩ := hc p hp
  exact segment_bound hG (hk hl) (hk hr) hpr hw (h l hl) (h r hr)

def reflected (knots : Set ℝ) : Set ℝ := knots ∪ {p | 1-p ∈ knots}

theorem reflected_subset {knots : Set ℝ} (hk : knots ⊆ priors) :
    reflected knots ⊆ priors := by
  rintro p (hp | hp)
  · exact hk hp
  · obtain ⟨h₀, h₁⟩ := hk (show 1-p ∈ knots from hp)
    constructor <;> linarith

theorem reflected_cover {F : ℝ → ℝ} {knots : Set ℝ} (hs : ∀ p, F (1-p) = F p)
    (hc : Covers F (Icc 0 (1/2)) knots) : Covers F priors (reflected knots) := by
  rintro p ⟨hp, hp'⟩
  rcases le_total p (1/2) with h | h
  · obtain ⟨l, hl, r, hr, hpr⟩ := hc p ⟨hp, h⟩
    exact ⟨l, Or.inl hl, r, Or.inl hr, hpr⟩
  · obtain ⟨l, hl, r, hr, ⟨h₀, h₁⟩, m, c, hw⟩ :=
      hc (1-p) ⟨by linarith, by linarith⟩
    have hm {x : ℝ} (hx : x ∈ knots) : 1-x ∈ reflected knots :=
      Or.inr (show 1-(1-x) ∈ knots by rwa [sub_sub_cancel])
    refine ⟨1-r, hm hr, 1-l, hm hl, ⟨by linarith, by linarith⟩, -m, m+c, ?_⟩
    rintro x ⟨hx, hx'⟩
    rw [← hs x, hw _ ⟨by linarith, by linarith⟩]
    ring

/-- Equation (4) uses this ordinary mixture of the two conditional costs. -/
def ordinary (a b p : ℝ) := (1-p)*a + p*b

theorem ordinary_concave (x y : ℝ) : ConcaveOn ℝ priors (ordinary x y) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro p _ q _ a b _ _ hab
  simp only [ordinary, smul_eq_mul]
  rw [show 1 - (a*p + b*q) = a*(1-p) + b*(1-q) by linarith]
  exact le_of_eq (by ring)


/-! ## The six rows of §4, in the integer units of §5 -/

/-- A segment extended to all arguments. s is total mass and x is
40 times the smaller mass. The gaps and value differences are natural numbers. -/
def line {R : Type*} [Ring R] (l h u v : ℕ) (s x : R) : R :=
  60 * (u : R) * s + ((60 / (h-l) * (v-u) : ℕ) : R) * (x - l*s)

def envelope {R : Type*} [LinearOrderedRing R] (s x : R) : R :=
  min (line 0 2 95821 97661 s x)
  (min (line 2 5 97661 98648 s x)
  (min (line 5 10 98648 99688 s x)
  (min (line 10 14 99688 99941 s x)
       (line 14 20 99941 100000 s x))))

def folded (p : ℝ) := 40 * min p (1-p)

def profile (p : ℝ) := envelope 1 (folded p) / 6000000

theorem profile_reflect (p : ℝ) : profile (1-p) = profile p := by
  simp only [profile, folded, sub_sub_cancel, min_comm (1-p) p]

private theorem min_concave {f g : ℝ → ℝ} (hf : ConcaveOn ℝ priors f)
    (hg : ConcaveOn ℝ priors g) : ConcaveOn ℝ priors (fun p => min (f p) (g p)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro p hp q hq a b ha hb hab
  exact le_min
    ((add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)).trans (hf.2 hp hq ha hb hab))
    ((add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)).trans (hg.2 hp hq ha hb hab))

private theorem folded_concave : ConcaveOn ℝ priors folded := by
  have h := min_concave (ordinary_concave 0 1) (ordinary_concave 1 0)
  simp only [ordinary, mul_zero, zero_add, add_zero, mul_one] at h
  exact h.smul (show (0 : ℝ) ≤ 40 by norm_num)

private theorem line_concave (l h u v : ℕ) :
    ConcaveOn ℝ priors (fun p => line l h u v 1 (folded p)) := by
  let d : ℝ := ((60 / (h-l) * (v-u) : ℕ) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have he : (fun p => line l h u v 1 (folded p)) =
      (fun p => d • folded p + (60 * u - d * l)) := by
    funext p
    simp only [line, d, smul_eq_mul]
    ring
  rw [he]
  exact (folded_concave.smul hd).add_const _

theorem profile_concave : ConcaveOn ℝ priors profile := by
  have h : ConcaveOn ℝ priors (fun p => envelope 1 (folded p)) :=
    min_concave (line_concave ..) (min_concave (line_concave ..)
      (min_concave (line_concave ..) (min_concave (line_concave ..) (line_concave ..))))
  unfold profile
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    h.smul (show (0 : ℝ) ≤ (6000000 : ℝ)⁻¹ by norm_num)

/-- Statements about entire cones, including both boundaries and the origin. -/
def Active (l h u v : ℕ) : Prop :=
  ∀ {s x : ℝ}, l*s ≤ x → x ≤ h*s → envelope s x = line l h u v s x

private theorem min5_eq {a b c d e z : ℝ}
    (hit : a = z ∨ b = z ∨ c = z ∨ d = z ∨ e = z)
    (ha : z ≤ a) (hb : z ≤ b) (hc : z ≤ c) (hd : z ≤ d) (he : z ≤ e) :
    min a (min b (min c (min d e))) = z := by
  refine le_antisymm ?_ (le_min ha (le_min hb (le_min hc (le_min hd he))))
  simp only [min_le_iff]
  rcases hit with h | h | h | h | h <;> simp [h]

theorem active1 : Active 0 2 95821 97661 := by
  intro s x hl hu
  unfold envelope
  refine min5_eq (by left; rfl) ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [line] at * <;> linarith

theorem active2 : Active 2 5 97661 98648 := by
  intro s x hl hu
  unfold envelope
  refine min5_eq (by right; left; rfl) ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [line] at * <;> linarith

theorem active3 : Active 5 10 98648 99688 := by
  intro s x hl hu
  unfold envelope
  refine min5_eq (by right; right; left; rfl) ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [line] at * <;> linarith

theorem active4 : Active 10 14 99688 99941 := by
  intro s x hl hu
  unfold envelope
  refine min5_eq (by right; right; right; left; rfl) ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [line] at * <;> linarith

theorem active5 : Active 14 20 99941 100000 := by
  intro s x hl hu
  unfold envelope
  refine min5_eq (by right; right; right; right; rfl) ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [line] at * <;> linarith


/-- The only six inputs to the reduced check, indexed by the two table entries. -/
inductive Sample : ℕ → ℕ → Prop
  | k0  : Sample 0 95821
  | k2  : Sample 2 97661
  | k5  : Sample 5 98648
  | k10 : Sample 10 99688
  | k14 : Sample 14 99941
  | k20 : Sample 20 100000

def prior (t : ℕ) : ℝ := (t : ℝ) / 40

def halfKnots : Set ℝ := {p | ∃ t u, Sample t u ∧ p = prior t}

private theorem Active.value {l h u v : ℕ} (ha : Active l h u v) (hh : h ≤ 20)
    {p : ℝ} (hp : p ∈ Icc (prior l) (prior h)) :
    profile p = line l h u v 1 (40*p) / 6000000 := by
  have h20 : (h : ℝ) ≤ 20 := by exact_mod_cast hh
  obtain ⟨hl, hr⟩ := hp
  unfold prior at hl hr
  unfold profile folded
  rw [min_eq_left (show p ≤ 1-p by linarith), ha (by linarith) (by linarith)]

theorem Active.piece {l h u v : ℕ} (ha : Active l h u v) (hh : h ≤ 20) :
    Piece profile (prior l) (prior h) := by
  let d : ℝ := ((60 / (h-l) * (v-u) : ℕ) : ℝ)
  refine ⟨40*d/6000000, (60*u-d*l)/6000000, ?_⟩
  intro p hp
  rw [ha.value hh hp]
  dsimp only [line, d]
  ring

theorem sample_price {t u : ℕ} (h : Sample t u) :
    6000000 * profile (prior t) = 60 * u := by
  cases h
  · rw [active1.value (by decide) (by norm_num [prior])]
    norm_num [line, prior]
  · rw [active2.value (by decide) (by norm_num [prior])]
    norm_num [line, prior]
  · rw [active3.value (by decide) (by norm_num [prior])]
    norm_num [line, prior]
  · rw [active4.value (by decide) (by norm_num [prior])]
    norm_num [line, prior]
  · rw [active5.value (by decide) (by norm_num [prior])]
    norm_num [line, prior]
  · rw [active5.value (by decide) (by norm_num [prior])]
    norm_num [line, prior]

theorem fair_price : profile (1/2) = 1 := by
  have h := sample_price Sample.k20
  norm_num [prior] at h
  linarith

theorem half_subset : halfKnots ⊆ priors := by
  rintro _ ⟨t, u, h, rfl⟩
  cases h <;> norm_num [prior, priors]

theorem half_cover : Covers profile (Icc 0 (1/2)) halfKnots := by
  rintro p ⟨hp, hq⟩
  have knot {t u : ℕ} (h : Sample t u) : prior t ∈ halfKnots := ⟨t, u, h, rfl⟩
  have h0 : prior 0 ≤ p := by simpa [prior] using hp
  have h20 : p ≤ prior 20 := by norm_num [prior]; exact hq
  rcases le_total p (prior 2) with h2 | h2
  · exact ⟨_, knot .k0, _, knot .k2, ⟨h0, h2⟩, active1.piece (by decide)⟩
  rcases le_total p (prior 5) with h5 | h5
  · exact ⟨_, knot .k2, _, knot .k5, ⟨h2, h5⟩, active2.piece (by decide)⟩
  rcases le_total p (prior 10) with h10 | h10
  · exact ⟨_, knot .k5, _, knot .k10, ⟨h5, h10⟩, active3.piece (by decide)⟩
  rcases le_total p (prior 14) with h14 | h14
  · exact ⟨_, knot .k10, _, knot .k14, ⟨h10, h14⟩, active4.piece (by decide)⟩
  exact ⟨_, knot .k14, _, knot .k20, ⟨h14, h20⟩, active5.piece (by decide)⟩

theorem full_cover : Covers profile priors (reflected halfKnots) :=
  reflected_cover profile_reflect half_cover

theorem profile_knots {G : ℝ → ℝ} {K : ℝ} (hG : ConcaveOn ℝ priors G)
    (h : ∀ p ∈ reflected halfKnots, K * profile p ≤ G p) :
    ∀ p ∈ priors, K * profile p ≤ G p :=
  knots_extend hG (reflected_subset half_subset) full_cover h


/-! ## Exact integer charges -/

private theorem scale_envelope {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    s * envelope 1 x = envelope s (s*x) := by
  have he (l h u v : ℕ) : s * line l h u v 1 x = line l h u v s (s*x) := by
    unfold line
    ring
  simp only [envelope, mul_min_of_nonneg _ _ hs, he]

theorem scaled_perspective {x : Pair} (hx : 0 ≤ x) :
    6000000 * perspective profile x = envelope (total x) (40 * min x.1 x.2) := by
  have hs := total_nonneg hx
  have hb := total_mul_ratio hx
  have ha : total x * (1 - ratio x) = x.1 := by
    rw [mul_sub, mul_one, hb, total, add_sub_cancel_right]
  have he : total x * folded (ratio x) = 40 * min x.1 x.2 := by
    rw [folded, mul_left_comm, mul_min_of_nonneg _ _ hs, hb, ha, min_comm]
  calc
    _ = total x * envelope 1 (folded (ratio x)) := by unfold perspective profile; ring
    _ = _ := by rw [scale_envelope hs, he]

/-- Scan in increasing order and take the first eligible row as in check.py.
The last upper bound follows from x = 40 min(a,b) ≤ 20 (a+b). -/
def scan (s x : ℤ) : ℤ :=
  if x ≤ 2*s then line 0 2 95821 97661 s x
  else if x ≤ 5*s then line 2 5 97661 98648 s x
  else if x ≤ 10*s then line 5 10 98648 99688 s x
  else if x ≤ 14*s then line 10 14 99688 99941 s x
  else line 14 20 99941 100000 s x

def price (a b : ℤ) := scan (a+b) (40 * min a b)

private theorem cast_line (l h u v : ℕ) (s x : ℤ) :
    ((line l h u v s x : ℤ) : ℝ) = line l h u v (s : ℝ) (x : ℝ) := by
  unfold line
  push_cast
  rfl

theorem scan_eq {s x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ 20*s) :
    (scan s x : ℝ) = envelope (s : ℝ) (x : ℝ) := by
  unfold scan
  split_ifs with h2 h5 h10 h14
  · rw [cast_line, active1] <;> norm_cast
    omega
  · rw [cast_line, active2] <;> norm_cast
    omega
  · rw [cast_line, active3] <;> norm_cast
    omega
  · rw [cast_line, active4] <;> norm_cast
    omega
  · rw [cast_line, active5] <;> norm_cast
    omega

theorem price_eq {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (price a b : ℝ) = 6000000 * perspective profile (a, b) := by
  have hp : (0 : Pair) ≤ ((a : ℝ), (b : ℝ)) := by
    change (0 : ℝ) ≤ (a : ℝ) ∧ (0 : ℝ) ≤ (b : ℝ)
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
  have hmin := le_min ha hb
  have hmax : 40 * min a b ≤ 20 * (a+b) := by
    linarith only [min_le_left a b, min_le_right a b]
  rw [scaled_perspective hp, price, scan_eq (by omega) hmax]
  simp only [total, Int.cast_add, Int.cast_mul, Int.cast_min, Int.cast_ofNat]


/-! ## From six tests to all priors, with the tree reflected as well -/

theorem perspective_swap {F : ℝ → ℝ} (hs : ∀ p, F (1-p) = F p) (x : Pair) :
    perspective F x.swap = perspective F x := by
  have ht : total x.swap = total x := add_comm _ _
  unfold perspective ratio
  rw [ht]
  by_cases h : total x = 0
  · simp [h]
  have he : x.swap.2 / total x = 1 - x.2 / total x := by
    rw [← div_self h, ← sub_div]
    simp [total]
  rw [he, hs]

theorem cost_mirror {F : ℝ → ℝ} (hs : ∀ p, F (1-p) = F p)
    {m₀ m₁ : ι → Pair} (e : ι ↪ ι)
    (h₀ : ∀ i, m₀ (e i) = (m₁ i).swap) (h₁ : ∀ i, m₁ (e i) = (m₀ i).swap)
    (s : Finset ι) (p : ℝ) :
    cost F m₀ m₁ (s.map e) p = cost F m₀ m₁ s (1-p) := by
  rw [cost, Finset.sum_map, cost]
  refine Finset.sum_congr rfl ?_
  intro i _
  have he : blend (m₀ (e i)) (m₁ (e i)) p = (blend (m₀ i) (m₁ i) (1-p)).swap := by
    rw [h₀, h₁]
    apply Prod.ext <;> simp [blend, add_comm]
  rw [he, perspective_swap hs]

variable {D : Type*}

/-- d' can differ from d. No symmetry of any individual cost curve is used. -/
theorem six_iff {G : D → ℝ → ℝ} {c : D → ℝ}
    (hg : ∀ d, ConcaveOn ℝ priors (G d))
    (hm : ∀ d, ∃ d', c d' = c d ∧ ∀ p, G d' p = G d (1-p)) :
    (∀ d t u, Sample t u → c d * profile (prior t) ≤ G d (prior t)) ↔
    ∀ d p, p ∈ priors → c d * profile p ≤ G d p := by
  constructor
  · intro h d
    apply profile_knots (hg d)
    rintro p (hp | hp)
    · obtain ⟨t, u, ht, rfl⟩ := hp
      exact h d t u ht
    · obtain ⟨t, u, ht, he⟩ := (show 1-p ∈ halfKnots from hp)
      obtain ⟨d', hc, hr⟩ := hm d
      have hv := h d' t u ht
      rwa [← he, hc, profile_reflect, hr, sub_sub_cancel] at hv
  · intro h d t u ht
    exact h d _ (half_subset ⟨t, u, ht, rfl⟩)

theorem ordinary_six {a b τ : D → ℝ} (K : ℝ)
    (hm : ∀ d, ∃ d', τ d' = τ d ∧ a d' = b d ∧ b d' = a d) :
    (∀ d t u, Sample t u →
      (K * τ d) * profile (prior t) ≤ ordinary (a d) (b d) (prior t)) ↔
    ∀ d p, p ∈ priors → (K * τ d) * profile p ≤ ordinary (a d) (b d) p := by
  apply six_iff (G := fun d => ordinary (a d) (b d)) (c := fun d => K * τ d)
    (fun _ => ordinary_concave _ _)
  intro d
  obtain ⟨d', ht, ha, hb⟩ := hm d
  exact ⟨d', by rw [ht], fun p => by simp only [ordinary, ha, hb, sub_sub_cancel, add_comm]⟩

theorem cost_six {s : D → Finset ι} {τ : D → ℝ} {m₀ m₁ : ι → Pair} (K : ℝ)
    (h₀ : ∀ i, 0 ≤ m₀ i) (h₁ : ∀ i, 0 ≤ m₁ i)
    (e : ι ↪ ι) (he₀ : ∀ i, m₀ (e i) = (m₁ i).swap)
    (he₁ : ∀ i, m₁ (e i) = (m₀ i).swap)
    (hm : ∀ d, ∃ d', τ d' = τ d ∧ s d' = (s d).map e) :
    (∀ d t u, Sample t u →
      (K * τ d) * profile (prior t) ≤ cost profile m₀ m₁ (s d) (prior t)) ↔
    ∀ d p, p ∈ priors → (K * τ d) * profile p ≤ cost profile m₀ m₁ (s d) p := by
  apply six_iff (c := fun d => K * τ d) (G := fun d => cost profile m₀ m₁ (s d))
    (fun _ => cost_concave profile_concave h₀ h₁ _)
  intro d
  obtain ⟨d', ht, he⟩ := hm d
  exact ⟨d', by rw [ht], fun p => by rw [he, cost_mirror profile_reflect e he₀ he₁]⟩


theorem profile_range {p : ℝ} (hp : p ∈ priors) :
    95821 / 100000 ≤ profile p ∧ profile p ≤ 1 := by
  have h0 : profile 0 = 95821 / 100000 := by
    have h := sample_price Sample.k0
    norm_num [prior] at h
    linarith
  have h1 : profile 1 = profile 0 := by simpa using profile_reflect 0
  have hr : 1-p ∈ priors := ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  constructor
  · have hj := profile_concave.2 (show (0 : ℝ) ∈ priors by norm_num [priors])
      (show (1 : ℝ) ∈ priors by norm_num [priors]) hr.1 hp.1 (sub_add_cancel _ _)
    simp only [smul_eq_mul, h1, h0, mul_zero, mul_one, zero_add] at hj
    linarith
  · have hh : (0 : ℝ) ≤ 1/2 := by norm_num
    have hj := profile_concave.2 hp hr hh hh (by norm_num)
    simp only [smul_eq_mul, profile_reflect,
      show 1/2*p + 1/2*(1-p) = 1/2 by ring, fair_price] at hj
    linarith

/-- A fixed affine cost passes all six tests yet fails at one. -/
theorem missing_mirror :
    (∀ p ∈ Icc (0 : ℝ) (1/2), profile p ≤ ordinary 2 0 p) ∧
    ordinary 2 0 1 < profile 1 := by
  constructor
  · rintro p ⟨hl, hr⟩
    have h := (profile_range (p := p) ⟨hl, by linarith⟩).2
    unfold ordinary
    linarith
  · have h := (profile_range (p := 1) (by norm_num [priors])).1
    unfold ordinary
    linarith

/-! ## Root units for a fixed deterministic tree

All masses and total costs in this section are unnormalized. Z is the common
mass on each side. O is the sum of the stopped-leaf overlaps. -/

abbrev Counts := ℤ × ℤ

def realPair (x : Counts) : Pair := (x.1, x.2)

def mix40 (t : ℕ) (x y : ℤ) : ℤ := (40 - (t : ℤ))*x + t*y

def queryUnits (m₀ m₁ : ι → Counts) (s : Finset ι) (t : ℕ) : ℤ :=
  10000 * ∑ i ∈ s, price (mix40 t (m₀ i).1 (m₁ i).1) (mix40 t (m₀ i).2 (m₁ i).2)

def ordinaryUnits (a b : ℤ) (t : ℕ) : ℤ := 10000 * 6000000 * mix40 t a b

def stopUnits (k : ℤ) (u : ℕ) (x : ℤ) : ℤ := 40 * k * (60 * (u : ℤ)) * x

def unitScale : ℝ := 40 * 10000 * 6000000

private theorem mix40_real (t : ℕ) (x y : ℤ) :
    (mix40 t x y : ℝ) = 40 * ordinary x y (prior t) := by
  unfold mix40 ordinary prior
  push_cast
  ring

private theorem mix40_nonneg {t : ℕ} (ht : t ≤ 40) {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ mix40 t x y :=
  add_nonneg (mul_nonneg (by omega) hx) (mul_nonneg (by omega) hy)

theorem query_units_eq {m₀ m₁ : ι → Counts} (h₀ : ∀ i, 0 ≤ m₀ i) (h₁ : ∀ i, 0 ≤ m₁ i)
    (s : Finset ι) {t : ℕ} (ht : t ≤ 40) :
    (queryUnits m₀ m₁ s t : ℝ) =
      unitScale * cost profile (realPair ∘ m₀) (realPair ∘ m₁) s (prior t) := by
  unfold queryUnits cost
  rw [Int.cast_mul, Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have ha : 0 ≤ mix40 t (m₀ i).1 (m₁ i).1 :=
    mix40_nonneg ht (h₀ i).1 (h₁ i).1
  have hb : 0 ≤ mix40 t (m₀ i).2 (m₁ i).2 :=
    mix40_nonneg ht (h₀ i).2 (h₁ i).2
  have he : ((mix40 t (m₀ i).1 (m₁ i).1 : ℝ), (mix40 t (m₀ i).2 (m₁ i).2 : ℝ)) =
      (40 : ℝ) • blend (realPair (m₀ i)) (realPair (m₁ i)) (prior t) := by
    apply Prod.ext <;>
      simp only [mix40_real, ordinary, blend, realPair, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [price_eq ha hb, he, perspective_scale]
  simp only [Function.comp_apply, unitScale, Int.cast_ofNat]
  ring

theorem ordinary_units_eq (a b : ℤ) (t : ℕ) :
    (ordinaryUnits a b t : ℝ) = unitScale * ordinary a b (prior t) := by
  simp only [ordinaryUnits, Int.cast_mul, Int.cast_ofNat, mix40_real, unitScale]
  ring

theorem stop_units_eq {t u : ℕ} (h : Sample t u) (k x : ℤ) :
    (stopUnits k u x : ℝ) = unitScale * ((k/10000 : ℝ) * x * profile (prior t)) := by
  unfold stopUnits unitScale
  push_cast
  rw [← sample_price h]
  ring

/-- Compare immediate stopping with querying and paying for the stopped leaves.
No division by variation, root mass, or price occurs. -/
theorem root_units_iff {t u : ℕ} (h : Sample t u) (k Z O : ℤ)
    {Q : ℤ} {G : ℝ} (hq : (Q : ℝ) = unitScale * G) :
    stopUnits k u Z ≤ Q + stopUnits k u O ↔
      (k/10000 : ℝ) * ((Z : ℝ) - O) * profile (prior t) ≤ G := by
  have hs : 0 < unitScale := by norm_num [unitScale]
  rw [← Int.cast_le (R := ℝ), Int.cast_add, hq, stop_units_eq h, stop_units_eq h,
    ← sub_le_iff_le_add, ← mul_sub, mul_le_mul_iff_of_pos_left hs]
  ring_nf


theorem stop_sum (k : ℤ) (u : ℕ) (s : Finset ι) (m₀ m₁ : ι → ℤ) :
    (∑ i ∈ s, stopUnits k u (min (m₀ i) (m₁ i))) =
    stopUnits k u (∑ i ∈ s, min (m₀ i) (m₁ i)) := by
  simp only [stopUnits, Finset.mul_sum]

theorem normalize_iff {Z O C K p : ℝ} (hz : 0 < Z) :
    K * (Z - O) * profile p ≤ C ↔ K * profile p * (1 - O/Z) ≤ C/Z := by
  rw [le_div_iff hz, mul_assoc (K * profile p), sub_mul 1, div_mul_cancel₀ _ hz.ne']
  ring_nf

private theorem Sample.le40 {t u : ℕ} (h : Sample t u) : t ≤ 40 := by
  cases h <;> decide

private theorem real_nonneg {x : Counts} (hx : 0 ≤ x) : 0 ≤ realPair x := by
  change (0 : ℝ) ≤ (x.1 : ℝ) ∧ (0 : ℝ) ≤ (x.2 : ℝ)
  exact ⟨Int.cast_nonneg.mpr hx.1, Int.cast_nonneg.mpr hx.2⟩

/-- Integer tests for the two bottom rows of §4, for any integer rate k. -/
theorem ordinary_root_iff {a b O : D → ℤ} (k Z : ℤ)
    (hm : ∀ d, ∃ d', O d' = O d ∧ a d' = b d ∧ b d' = a d) :
    (∀ d t u, Sample t u →
      stopUnits k u Z ≤ ordinaryUnits (a d) (b d) t + stopUnits k u (O d)) ↔
    ∀ d p, p ∈ priors → (k/10000 : ℝ) * ((Z : ℝ) - O d) * profile p ≤
      ordinary (a d) (b d) p := by
  refine Iff.trans ?_ (ordinary_six (a := fun d => (a d : ℝ)) (b := fun d => (b d : ℝ))
    (τ := fun d => (Z : ℝ) - O d) (k/10000) ?_)
  · exact forall_congr' fun d => forall_congr' fun t => forall_congr' fun _ =>
      forall_congr' fun h => root_units_iff h k Z (O d) (ordinary_units_eq (a d) (b d) t)
  · intro d
    obtain ⟨d', ho, ha, hb⟩ := hm d
    exact ⟨d', by simp only [ho], by simp only [ha], by simp only [hb]⟩

/-- Integer tests for the recursion. No hypothesis on the shape of the
profile, the query costs, or their dependence on p is needed. -/
theorem priced_root_iff {s : D → Finset ι} {O : D → ℤ} {m₀ m₁ : ι → Counts} (k Z : ℤ)
    (h₀ : ∀ i, 0 ≤ m₀ i) (h₁ : ∀ i, 0 ≤ m₁ i)
    (e : ι ↪ ι) (he₀ : ∀ i, m₀ (e i) = (m₁ i).swap)
    (he₁ : ∀ i, m₁ (e i) = (m₀ i).swap)
    (hm : ∀ d, ∃ d', O d' = O d ∧ s d' = (s d).map e) :
    (∀ d t u, Sample t u →
      stopUnits k u Z ≤ queryUnits m₀ m₁ (s d) t + stopUnits k u (O d)) ↔
    ∀ d p, p ∈ priors → (k/10000 : ℝ) * ((Z : ℝ) - O d) * profile p ≤
      cost profile (realPair ∘ m₀) (realPair ∘ m₁) (s d) p := by
  refine Iff.trans ?_ (cost_six (s := s) (τ := fun d => (Z : ℝ) - O d)
    (m₀ := realPair ∘ m₀) (m₁ := realPair ∘ m₁) (k/10000)
    (fun i => real_nonneg (h₀ i)) (fun i => real_nonneg (h₁ i)) e ?_ ?_ ?_)
  · exact forall_congr' fun d => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun h => root_units_iff h k Z (O d) (query_units_eq h₀ h₁ (s d) h.le40)
  · intro i
    rw [Function.comp_apply, he₀]
    rfl
  · intro i
    rw [Function.comp_apply, he₁]
    rfl
  · intro d
    obtain ⟨d', ho, hs⟩ := hm d
    exact ⟨d', by simp only [ho], hs⟩


/-- Rates and masses using the multiplicities (1,3,3,1) from §1.
The fourth weight in each row is zero. -/
theorem certificate_units :
    unitScale = 2400000000000 ∧
    (42 + 3*21 + 3*5 : ℤ) = 120 ∧ (108 + 3*53 + 3*13 : ℤ) = 306 ∧
    (13 + 3*6 + 3*2 : ℤ) = 37 ∧ (306 * 37^4 : ℤ) = 573493266 ∧
    (32160/10000 : ℝ) = 3.216 ∧ (103420/10000 : ℝ) = 10.342 ∧
    (102438/10000 : ℝ) = 10.2438 := by
  norm_num [unitScale]

/-! ## Discharging reflection for partial binary query trees -/

namespace Binary

variable {I : Type} [DecidableEq I] [Fintype I]

abbrev Input (I : Type) := I → Bool
abbrev Law (I : Type) := Input I → ℤ

/-- A leaf stops. An internal node chooses the next bit and branches on it.
Repeated queries are allowed, with distinct probes charged only once. -/
inductive Tree (I : Type) where
  | stop
  | ask (i : I) (zero one : Tree I)

def flip (x : Input I) : Input I := fun i => !(x i)

@[simp] theorem flip_flip (x : Input I) : flip (flip x) = x := by
  funext i
  simp [flip]

def opposite (m : Law I) : Law I := fun x => m (flip x)

@[simp] theorem opposite_twice (m : Law I) : opposite (opposite m) = m := by
  funext x
  simp [opposite]

def mass (m : Law I) : ℤ := ∑ x, m x

@[simp] theorem mass_opposite (m : Law I) : mass (opposite m) = mass m :=
  Equiv.sum_comp (⟨flip, flip, flip_flip, flip_flip⟩ : Input I ≃ Input I) m

def mirror : Tree I → Tree I
  | .stop => .stop
  | .ask i a b => .ask i (mirror b) (mirror a)

def visits : Tree I → Input I → I → Bool
  | .stop, _, _ => false
  | .ask j a b, x, i => if j = i then true else
      if x j then visits b x i else visits a x i

theorem visits_mirror (d : Tree I) (x : Input I) (i : I) :
    visits (mirror d) x i = visits d (flip x) i := by
  induction d with
  | stop => rfl
  | ask j a b ha hb =>
    simp only [mirror, visits, ha, hb]
    cases h : x j <;> simp [flip, h]

/-- The first request for i has not seen its answer yet. -/
theorem visits_agree (d : Tree I) (i : I) {x y : Input I} (h : ∀ j, j ≠ i → x j = y j) :
    visits d x i = visits d y i := by
  induction d with
  | stop => rfl
  | ask j a b ha hb =>
    by_cases e : j = i
    · simp [visits, e]
    · simp only [visits, h j e, ha, hb]

def probes (d : Tree I) (x : Input I) : ℕ :=
  (Finset.univ.filter (fun i => visits d x i)).card

def work (m : Law I) (d : Tree I) : ℤ := ∑ x, m x * probes d x

theorem work_mirror (m : Law I) (d : Tree I) :
    work m (mirror d) = work (opposite m) d := by
  have h := mass_opposite (fun x => m x * probes (mirror d) x)
  simpa only [mass, opposite, probes, visits_mirror, flip_flip, work] using h.symm

def restrictBit (m : Law I) (i : I) (b : Bool) : Law I :=
  fun x => if x i = b then m x else 0

private theorem restrict_flip (m : Law I) (i : I) (b : Bool) :
    restrictBit (opposite m) i b = opposite (restrictBit m i (!b)) := by
  funext x
  cases b <;> cases h : x i <;> simp [restrictBit, opposite, flip, h]

/-- Sum of minima of the two masses reaching each stopped leaf. -/
def overlap : Tree I → Law I → Law I → ℤ
  | .stop, m, n => min (mass m) (mass n)
  | .ask i a b, m, n =>
      overlap a (restrictBit m i false) (restrictBit n i false) +
      overlap b (restrictBit m i true) (restrictBit n i true)

theorem overlap_mirror (d : Tree I) (m n : Law I) :
    overlap (mirror d) (opposite n) (opposite m) = overlap d m n := by
  induction d generalizing m n with
  | stop => simp [mirror, overlap, min_comm]
  | ask i a b ha hb =>
    simp only [mirror, overlap, restrict_flip, ha, hb, Bool.not_false, Bool.not_true, add_comm]

theorem same_overlap (m : Law I) (d : Tree I) :
    overlap (mirror d) m (opposite m) = overlap d m (opposite m) := by
  simpa only [opposite_twice] using overlap_mirror d m (opposite m)


/-- Encode (i,z) by (i,x) where x is its completion with x i = false. -/
abbrev Edge (I : Type) := I × Input I

def edges (d : Tree I) : Finset (Edge I) :=
  Finset.univ.filter fun r => r.2 r.1 = false ∧ visits d r.2 r.1 = true

def otherFlip (r : Edge I) : Edge I :=
  (r.1, fun j => if j = r.1 then r.2 j else !(r.2 j))

@[simp] theorem otherFlip_twice (r : Edge I) : otherFlip (otherFlip r) = r := by
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j = r.1 <;> simp [otherFlip, h]

def relabel : Edge I ↪ Edge I := ⟨otherFlip, Function.LeftInverse.injective otherFlip_twice⟩

private theorem mem_mirror (d : Tree I) (r : Edge I) :
    otherFlip r ∈ edges (mirror d) ↔ r ∈ edges d := by
  have hv : visits (mirror d) (otherFlip r).2 r.1 = visits d r.2 r.1 := by
    rw [visits_mirror]
    apply visits_agree
    intro j hj
    simp [flip, otherFlip, hj]
  simp [edges, show (otherFlip r).1 = r.1 from rfl,
    show (otherFlip r).2 r.1 = r.2 r.1 by simp [otherFlip], hv]

theorem edges_mirror (d : Tree I) : edges (mirror d) = (edges d).map relabel := by
  ext r
  rw [Finset.mem_map]
  constructor
  · intro hr
    have he : otherFlip r ∈ edges d := (mem_mirror d _).mp (by simpa using hr)
    exact ⟨_, he, otherFlip_twice r⟩
  · rintro ⟨r', hr', rfl⟩
    exact (mem_mirror d _).mpr hr'

def pairLaw (m : Law I) (r : Edge I) : ℤ × ℤ :=
  (m (Function.update r.2 r.1 false), m (Function.update r.2 r.1 true))

theorem pair_mirror (m : Law I) (r : Edge I) :
    pairLaw m (relabel r) = (pairLaw (opposite m) r).swap := by
  have he (b : Bool) : Function.update (otherFlip r).2 r.1 b =
      flip (Function.update r.2 r.1 (!b)) := by
    funext j
    by_cases h : j = r.1
    · subst j
      simp [flip]
    · simp [flip, otherFlip, h]
  change (m (Function.update (otherFlip r).2 r.1 false),
    m (Function.update (otherFlip r).2 r.1 true)) = _
  rw [he, he]
  rfl

theorem pair_nonneg {m : Law I} (h : ∀ x, 0 ≤ m x) (r : Edge I) : 0 ≤ pairLaw m r :=
  ⟨h _, h _⟩

/-- Unnormalized L1 distance. Even identically labelled leaves stay distinct. -/
def leafDiff : Tree I → Law I → Law I → ℤ
  | .stop, m, n => |mass m - mass n|
  | .ask i a b, m, n =>
      leafDiff a (restrictBit m i false) (restrictBit n i false) +
      leafDiff b (restrictBit m i true) (restrictBit n i true)

private theorem mass_split (m : Law I) (i : I) :
    mass (restrictBit m i false) + mass (restrictBit m i true) = mass m := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  cases h : x i <;> simp [restrictBit, h]

theorem leaf_identity (d : Tree I) (m n : Law I) :
    leafDiff d m n + 2 * overlap d m n = mass m + mass n := by
  induction d generalizing m n with
  | stop =>
    simp only [leafDiff, overlap]
    rcases le_total (mass m) (mass n) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  | ask i a b ha hb =>
    rw [leafDiff, overlap]
    linarith only [ha (restrictBit m i false) (restrictBit n i false),
      hb (restrictBit m i true) (restrictBit n i true), mass_split m i, mass_split n i]

def variation (m : Law I) (d : Tree I) : ℝ :=
  (leafDiff d m (opposite m) : ℝ) / (2 * (mass m : ℝ))

theorem variation_eq {m : Law I} (hz : 0 < mass m) (d : Tree I) :
    variation m d = 1 - (overlap d m (opposite m) : ℝ) / mass m := by
  have h := leaf_identity d m (opposite m)
  rw [mass_opposite] at h
  have hr := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at hr
  have hz' : (mass m : ℝ) ≠ 0 := (show (0 : ℝ) < mass m by exact_mod_cast hz).ne'
  unfold variation
  field_simp
  linarith only [congrArg (fun v : ℝ => v * (mass m : ℝ)) hr]


/-- Equation (4) for all partial trees of a complementary pair of laws. -/
theorem ordinary_iff (m : Law I) (k : ℤ) :
    (∀ (d : Tree I) t u, Sample t u → stopUnits k u (mass m) ≤
      ordinaryUnits (work m d) (work (opposite m) d) t +
      stopUnits k u (overlap d m (opposite m))) ↔
    ∀ (d : Tree I) p, p ∈ priors →
      (k/10000 : ℝ) * ((mass m : ℝ) - overlap d m (opposite m)) * profile p ≤
      ordinary (work m d) (work (opposite m) d) p := by
  apply ordinary_root_iff (a := work m) (b := work (opposite m))
    (O := fun d => overlap d m (opposite m))
  intro d
  exact ⟨mirror d, same_overlap m d, work_mirror m d,
    by rw [work_mirror, opposite_twice]⟩

/-- Equation (6) reduced to integer tests, with no assumption on any tree. -/
theorem priced_iff (m : Law I) (hm : ∀ x, 0 ≤ m x) (k : ℤ) :
    (∀ (d : Tree I) t u, Sample t u → stopUnits k u (mass m) ≤
      queryUnits (pairLaw m) (pairLaw (opposite m)) (edges d) t +
      stopUnits k u (overlap d m (opposite m))) ↔
    ∀ (d : Tree I) p, p ∈ priors →
      (k/10000 : ℝ) * ((mass m : ℝ) - overlap d m (opposite m)) * profile p ≤
      cost profile (realPair ∘ pairLaw m) (realPair ∘ pairLaw (opposite m)) (edges d) p := by
  refine priced_root_iff (s := edges) (O := fun d => overlap d m (opposite m)) k (mass m)
    (m₀ := pairLaw m) (m₁ := pairLaw (opposite m))
    (pair_nonneg hm) (pair_nonneg (fun x => hm (flip x))) relabel (pair_mirror m) ?_ ?_
  · intro r
    rw [pair_mirror, opposite_twice]
  · exact fun d => ⟨mirror d, same_overlap m d, edges_mirror d⟩

/-- Both sides use probability units here. Only the common mass needs to be positive. -/
theorem normalized_ordinary_iff (m : Law I) (hz : 0 < mass m) (k : ℤ) :
    (∀ (d : Tree I) t u, Sample t u → stopUnits k u (mass m) ≤
      ordinaryUnits (work m d) (work (opposite m) d) t +
      stopUnits k u (overlap d m (opposite m))) ↔
    ∀ (d : Tree I) p, p ∈ priors → (k/10000 : ℝ) * profile p * variation m d ≤
      ordinary ((work m d : ℝ) / mass m) ((work (opposite m) d : ℝ) / mass m) p := by
  rw [ordinary_iff]
  refine forall_congr' fun d => forall_congr' fun p => forall_congr' fun _ => ?_
  have hz' : (0 : ℝ) < mass m := by exact_mod_cast hz
  rw [normalize_iff hz', variation_eq hz]
  simp only [ordinary, add_div, mul_div_assoc]

/-- The cost uses normalized joint masses. Variation is half the L1 distance
of the leaf laws, including at priors zero and one. -/
theorem normalized_priced_iff (m : Law I) (hm : ∀ x, 0 ≤ m x) (hz : 0 < mass m) (k : ℤ) :
    (∀ (d : Tree I) t u, Sample t u → stopUnits k u (mass m) ≤
      queryUnits (pairLaw m) (pairLaw (opposite m)) (edges d) t +
      stopUnits k u (overlap d m (opposite m))) ↔
    ∀ (d : Tree I) p, p ∈ priors → (k/10000 : ℝ) * profile p * variation m d ≤
      cost profile (fun i => (mass m : ℝ)⁻¹ • realPair (pairLaw m i))
        (fun i => (mass m : ℝ)⁻¹ • realPair (pairLaw (opposite m) i)) (edges d) p := by
  rw [priced_iff m hm]
  refine forall_congr' fun d => forall_congr' fun p => forall_congr' fun _ => ?_
  have hz' : (0 : ℝ) < mass m := by exact_mod_cast hz
  rw [normalize_iff hz', variation_eq hz,
    cost_scale profile (fun i => realPair (pairLaw m i))
      (fun i => realPair (pairLaw (opposite m) i))]
  simp only [Function.comp_def, div_eq_inv_mul]

end Binary

#print axioms perspective_concave
#print axioms cost_concave
#print axioms knots_extend
#print axioms profile_concave
#print axioms full_cover
#print axioms sample_price
#print axioms fair_price
#print axioms missing_mirror
#print axioms price_eq
#print axioms six_iff
#print axioms ordinary_six
#print axioms cost_six
#print axioms query_units_eq
#print axioms root_units_iff
#print axioms normalize_iff
#print axioms ordinary_root_iff
#print axioms priced_root_iff
#print axioms certificate_units
#print axioms Binary.visits_agree
#print axioms Binary.overlap_mirror
#print axioms Binary.edges_mirror
#print axioms Binary.ordinary_iff
#print axioms Binary.priced_iff
#print axioms Binary.variation_eq
#print axioms Binary.normalized_ordinary_iff
#print axioms Binary.normalized_priced_iff

end

end PriorKnots
