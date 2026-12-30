import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A uniform Huber drift bound on a geometric grid

The indexing starts at zero, so the first strength is τ q. All probabilities,
scales and powers are real. No infinite grid or choice of a nearest point is needed.
-/

noncomputable section
namespace ShGrid

open Finset Real Filter Topology

/-! ## A finite sum of translates of the two-sided exponential -/

/-- Remaining upper bound for the sum starting at x, in units of 1 / (1 - exp d).
The signed step d is nonpositive. -/
private def credit (d x : ℝ) : ℝ :=
  if x ≤ 0 then exp x else 1 + exp d - exp d * exp (-x)

private lemma credit_nonneg (d x : ℝ) : 0 ≤ credit d x := by
  unfold credit
  split
  · exact (exp_pos _).le
  · rename_i h
    have he := exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_not_ge h))
    nlinarith [exp_pos d]

private lemma credit_le (d x : ℝ) : credit d x ≤ 1 + exp d := by
  unfold credit
  split
  · rename_i h
    exact (exp_le_one_iff.mpr h).trans (le_add_of_nonneg_right (exp_pos d).le)
  · exact sub_le_self _ (by positivity)

/-- Crossing zero is the only case with slack. It equals
(1 - exp (-x)) (1 - exp (x + d)). -/
private lemma credit_step {d : ℝ} (hd : d ≤ 0) (x : ℝ) :
    (1 - exp d) * exp (-|x|) ≤ credit d x - credit d (x + d) := by
  by_cases hx : x ≤ 0
  · rw [credit, if_pos hx, credit, if_pos (show x + d ≤ 0 by linarith),
        abs_of_nonpos hx, neg_neg, exp_add]
    exact le_of_eq (by ring)
  rw [credit, if_neg hx, abs_of_nonneg (le_of_not_ge hx), credit]
  split
  · rename_i h
    have h₁ := exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_not_ge hx))
    have h₂ := exp_le_one_iff.mpr h
    have hprod : exp (-x) * exp (x + d) = exp d := by
      rw [← exp_add, show -x + (x + d) = d by ring]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  · rw [← exp_add d (-(x + d)), show d + -(x + d) = -x by ring]
    exact le_of_eq (by ring)

/-- Uniform in both the offset and the finite length. -/
theorem exp_grid_le (x d : ℝ) (hd : d < 0) (n : ℕ) :
    ∑ i ∈ range n, exp (-|x + (i : ℝ) * d|) ≤ (1 + exp d) / (1 - exp d) := by
  have hpos : 0 < 1 - exp d := sub_pos.mpr (exp_lt_one_iff.mpr hd)
  rw [le_div_iff hpos, mul_comm]
  let f (i : ℕ) := credit d (x + i * d)
  calc
    _ ≤ ∑ i ∈ range n, (f i - f (i + 1)) := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro i _
      simpa only [f, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
        using credit_step hd.le (x + (i : ℝ) * d)
    _ = f 0 - f n := sum_range_sub' f n
    _ ≤ 1 + exp d := (sub_le_self _ (credit_nonneg _ _)).trans (credit_le _ _)

/-! ## The scalar majorant in (5) -/

def priceFactor (α τ x : ℝ) : ℝ :=
  min (x ^ α / (1 - τ)) (4 * x ^ (-((2 - α) - 1)))

def envelope (α τ x : ℝ) : ℝ :=
  4 ^ α / (1 - τ) * exp (-|log (x / 4) * α|)

theorem factor_le_envelope {α τ x : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1 / 2)
    (hu : τ < 1) (hu₀ : 0 ≤ τ) (hx : 0 < x) :
    priceFactor α τ x ≤ envelope α τ x := by
  have hy : 0 < x / 4 := by positivity
  have hscale (s : ℝ) : x ^ s = (4 : ℝ) ^ s * (x / 4) ^ s := by
    rw [← mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hy.le, show 4 * (x / 4) = x by ring]
  unfold priceFactor envelope
  rcases le_total (x / 4) 1 with h | h
  · apply (min_le_left _ _).trans
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (log_nonpos hy.le h) ha),
        neg_neg, ← rpow_def_of_pos hy, hscale α]
    exact le_of_eq (by ring)
  · apply (min_le_right _ _).trans
    rw [abs_of_nonneg (mul_nonneg (log_nonneg h) ha), ← mul_neg, ← rpow_def_of_pos hy,
        show -((2 - α) - 1) = α - 1 by ring, hscale (α - 1),
        rpow_sub (by norm_num : (0 : ℝ) < 4), rpow_one]
    calc
      _ = (4 : ℝ) ^ α * (x / 4) ^ (α - 1) := by ring
      _ ≤ (4 : ℝ) ^ α / (1 - τ) * (x / 4) ^ (-α) := by
        apply mul_le_mul _ (rpow_le_rpow_of_exponent_le h (by linarith))
          (by positivity) (div_nonneg (by positivity) (by linarith))
        rw [le_div_iff (by linarith : 0 < 1 - τ)]
        nlinarith [rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) α]

/-- Grid indices are shifted by one. This shift matters when the price doubles. -/
def strength (τ q : ℝ) (i : ℕ) : ℝ := τ * q ^ (i + 1)

lemma strength_pos {τ q : ℝ} (hu : 0 < τ) (hq : 0 < q) (i : ℕ) :
    0 < strength τ q i := by unfold strength; positivity

lemma strength_le {τ q : ℝ} (hu : 0 ≤ τ) (hq : 0 < q) (hq' : q ≤ 1) (i : ℕ) :
    strength τ q i ≤ τ := by
  exact mul_le_of_le_one_right hu (pow_le_one _ hq.le hq')

/-- Sum of the factors from (5), with the tighter translate bound. -/
theorem grid_factor_le {α τ q t : ℝ} (ha : 0 < α) (ha' : α ≤ 1 / 2)
    (hu : 0 < τ) (hu' : τ < 1) (hq : 0 < q) (hq' : q < 1) (ht : 0 < t) (n : ℕ) :
    ∑ i ∈ range n, priceFactor α τ (strength τ q i / t) ≤
      4 ^ α / (1 - τ) * ((1 + q ^ α) / (1 - q ^ α)) := by
  let d := log q * α
  let x := log (strength τ q 0 / t / 4) * α
  have hd : d < 0 := mul_neg_of_neg_of_pos (log_neg hq hq') ha
  have heq (i : ℕ) : log (strength τ q i / t / 4) * α = x + i * d := by
    have hmul : strength τ q i / t / 4 = strength τ q 0 / t / 4 * q ^ i := by
      unfold strength
      rw [pow_succ, zero_add, pow_one]
      ring
    rw [hmul, log_mul (by have := strength_pos hu hq 0; positivity) (by positivity), log_pow]
    dsimp only [x, d]
    ring
  calc
    _ ≤ ∑ i ∈ range n, envelope α τ (strength τ q i / t) := by
      exact sum_le_sum fun i _ => factor_le_envelope ha.le ha' hu' hu.le
        (div_pos (strength_pos hu hq i) ht)
    _ = 4 ^ α / (1 - τ) * ∑ i ∈ range n, exp (-|x + (i : ℝ) * d|) := by
      simp only [envelope, heq, Finset.mul_sum]
    _ ≤ _ := by
      rw [rpow_def_of_pos hq]
      exact mul_le_mul_of_nonneg_left (exp_grid_le x d hd n)
        (div_nonneg (by positivity) (by linarith))

private lemma ratio_lt {α q : ℝ} (ha : 0 < α) (hq : 0 < q) (hq' : q < 1) :
    q ^ α < 1 := by
  rw [rpow_def_of_pos hq, exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (log_neg hq hq') ha

/-- The stronger one-sided estimate for large scales, also valid at equality. -/
theorem grid_large_le {α τ q t : ℝ} (ha : 0 < α) (hu : 0 < τ) (hu' : τ < 1)
    (hq : 0 < q) (hq' : q < 1) (ht : τ ≤ t) (n : ℕ) :
    ∑ i ∈ range n, priceFactor α τ (strength τ q i / t) ≤
      (q ^ α / (1 - q ^ α)) / (1 - τ) := by
  have ht' := lt_of_lt_of_le hu ht
  have hrat := ratio_lt ha hq hq'
  calc
    _ ≤ ∑ i ∈ range n, (q ^ α * (q ^ α) ^ i) / (1 - τ) := by
      apply sum_le_sum
      intro i _
      apply (min_le_left _ _).trans
      apply div_le_div_of_nonneg_right _ (by linarith)
      have hb : strength τ q i / t ≤ q ^ (i + 1) := by
        rw [div_le_iff ht', mul_comm _ t]
        exact mul_le_mul_of_nonneg_right ht (by positivity)
      have hp := rpow_le_rpow (div_pos (strength_pos hu hq i) ht').le hb ha.le
      rw [← rpow_natCast_mul hq.le, mul_comm ((↑(i + 1) : ℝ)), rpow_mul hq.le,
          rpow_natCast, pow_succ'] at hp
      exact hp
    _ ≤ _ := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      apply div_le_div_of_nonneg_right _ (by linarith)
      rw [le_div_iff (sub_pos.mpr hrat), mul_assoc, geom_sum_mul_neg]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

/-! ## The balancing mass, the scale multiplier and the constant in (6) -/

/-- Parameter range for the grid estimates. No separation hypothesis yet. -/
structure Grid (α τ q : ℝ) : Prop where
  ha : 0 < α
  ha' : α ≤ 1 / 2
  hu : 0 < τ
  hu' : τ < 1
  hq : 0 < q
  hq' : q < 1

def scaleWeight (τ t : ℝ) : ℝ := if t ≤ τ then 1 else 2

/-- Here w is the balancing letter's weighted moment and b its magnitude. -/
def charge (α τ q t β w b : ℝ) (n : ℕ) : ℝ :=
  w * priceFactor α τ (b / t) +
    β * ∑ i ∈ range n, priceFactor α τ (strength τ q i / t)

def K (α τ : ℝ) : ℝ :=
  4 ^ α / (1 - τ) * (1 + 2 * τ / (1 - τ ^ 2) + τ)

def Kgrid (α τ r : ℝ) : ℝ :=
  4 ^ α / (1 - τ) * ((1 + r) / (1 - r) + τ)

variable {α τ q t β w b : ℝ}

theorem charge_large (g : Grid α τ q) (ht : τ ≤ t)
    (hβ : 0 ≤ β) (hw : 0 ≤ w) (hw' : w ≤ τ * β)
    (hb : 0 ≤ b) (hb' : b ≤ τ) (n : ℕ) :
    charge α τ q t β w b n ≤ β * (τ + q ^ α / (1 - q ^ α)) / (1 - τ) := by
  have hp := sub_pos.mpr g.hu'
  have ht' := lt_of_lt_of_le g.hu ht
  have hx : b / t ≤ 1 := (div_le_one ht').mpr (hb'.trans ht)
  have hf : priceFactor α τ (b / t) ≤ 1 / (1 - τ) := by
    apply (min_le_left _ _).trans
    apply div_le_div_of_nonneg_right _ hp.le
    simpa only [one_rpow] using rpow_le_rpow (div_nonneg hb ht'.le) hx g.ha.le
  have hsmall := mul_le_mul_of_nonneg_left
    (grid_large_le g.ha g.hu g.hu' g.hq g.hq' ht n) hβ
  apply (add_le_add (mul_le_mul_of_nonneg_left hf hw) hsmall).trans
  have hw₁ := mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ 1 / (1 - τ))
  exact (add_le_add hw₁ le_rfl).trans (le_of_eq (by ring))

theorem charge_uniform (g : Grid α τ q) (ht : 0 < t)
    (hβ : 0 ≤ β) (hw : 0 ≤ w) (hw' : w ≤ τ * β)
    (hb : 0 < b) (hb' : b ≤ τ) (n : ℕ) :
    scaleWeight τ t * charge α τ q t β w b n ≤ Kgrid α τ (q ^ α) * β := by
  have hp := sub_pos.mpr g.hu'
  have hc : 0 < (4 : ℝ) ^ α / (1 - τ) := by positivity
  have hr := ratio_lt g.ha g.hq g.hq'
  unfold scaleWeight Kgrid
  split
  · rw [one_mul]
    have henv : priceFactor α τ (b / t) ≤ 4 ^ α / (1 - τ) := by
      apply (factor_le_envelope g.ha.le g.ha' g.hu' g.hu.le (div_pos hb ht)).trans
      exact mul_le_of_le_one_right hc.le (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
    have hs := mul_le_mul_of_nonneg_left
      (grid_factor_le g.ha g.ha' g.hu g.hu' g.hq g.hq' ht n) hβ
    have hbal := (mul_le_mul_of_nonneg_left henv hw).trans
      (mul_le_mul_of_nonneg_right hw' hc.le)
    exact (add_le_add hbal hs).trans (le_of_eq (by ring))
  · rename_i h
    have hs := charge_large g (le_of_not_ge h) hβ hw hw' hb.le hb' n
    have hratio : (1 + q ^ α) / (1 - q ^ α) = 1 + 2 * (q ^ α / (1 - q ^ α)) := by
      field_simp [ne_of_gt (sub_pos.mpr hr)]
      ring
    have hr₀ := rpow_pos_of_pos g.hq α
    have hu := g.hu
    have hden := sub_pos.mpr hr
    calc
      _ ≤ 2 * (β * (τ + q ^ α / (1 - q ^ α)) / (1 - τ)) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = 1 / (1 - τ) * (2 * (τ + q ^ α / (1 - q ^ α))) * β := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hβ
        apply mul_le_mul (div_le_div_of_nonneg_right
          (one_le_rpow (by norm_num) g.ha.le) hp.le) _ (by positivity) hc.le
        rw [hratio]
        linarith [g.hu']

private lemma frac_mono {r s : ℝ} (hrs : r ≤ s) (hs : s < 1) :
    r / (1 - r) ≤ s / (1 - s) := by
  rw [div_le_div_iff (sub_pos.mpr (hrs.trans_lt hs)) (sub_pos.mpr hs)]
  linarith

/-- Recover the book's explicit large-scale drift bound, before doubling. -/
theorem charge_large_book (g : Grid α τ q) (hsep : q ^ α ≤ τ ^ 2) (ht : τ < t)
    (hβ : 0 ≤ β) (hw : 0 ≤ w) (hw' : w ≤ τ * β)
    (hb : 0 ≤ b) (hb' : b ≤ τ) (n : ℕ) :
    charge α τ q t β w b n ≤ β * (τ + τ ^ 2 / (1 - τ ^ 2)) / (1 - τ) := by
  apply (charge_large g ht.le hβ hw hw' hb hb' n).trans
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr g.hu').le
  apply mul_le_mul_of_nonneg_left _ hβ
  exact add_le_add le_rfl (frac_mono hsep (by nlinarith [g.hu, g.hu']))

theorem Kgrid_le_K (g : Grid α τ q) (hsep : q ^ α ≤ τ ^ 2) :
    Kgrid α τ (q ^ α) ≤ K α τ := by
  have hsq : τ ^ 2 < 1 := by nlinarith [g.hu, g.hu']
  have hr := sub_pos.mpr (hsep.trans_lt hsq)
  have hp := sub_pos.mpr g.hu'
  unfold Kgrid K
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hrewrite : (1 + q ^ α) / (1 - q ^ α) = 1 + 2 * (q ^ α / (1 - q ^ α)) := by
    field_simp [hr.ne']
    ring
  have hf := (frac_mono hsep hsq).trans
    (div_le_div_of_nonneg_right (show τ ^ 2 ≤ τ by nlinarith [g.hu, g.hu'])
      (sub_pos.mpr hsq).le)
  rw [hrewrite, mul_div_assoc]
  linarith

/-- The convergence uses a joint limit, independent of n, q, t, β and the prior. -/
theorem K_tendsto_one :
    Tendsto (fun u : ℝ × ℝ => K u.1 u.2) (𝓝 (0, 0)) (𝓝 1) := by
  have hf : ContinuousAt (fun u : ℝ × ℝ => K u.1 u.2) (0, 0) := by
    have hs : ContinuousAt (fun u : ℝ × ℝ => u.2) (0, 0) := continuous_snd.continuousAt
    have h4 : ContinuousAt (fun u : ℝ × ℝ => (4 : ℝ) ^ u.1) (0, 0) :=
      continuousAt_const.rpow continuous_fst.continuousAt (Or.inl (by norm_num))
    exact (h4.div (continuousAt_const.sub hs) (by norm_num)).mul
      ((continuousAt_const.add ((continuousAt_const.mul hs).div
        (continuousAt_const.sub (hs.pow 2)) (by norm_num))).add hs)
  simpa [K] using hf.tendsto

/-! ## Direct proof of the one-observation bound (4)

The clipped point maximizes 2 v x - v² on [-t,t]. This gives both tangent
estimates by algebra, including at the two knots.
-/

def core (t x : ℝ) : ℝ :=
  if |x| ≤ t then x ^ 2 else 2 * t * |x| - t ^ 2

def huber (α t x : ℝ) : ℝ := t ^ (-α) * core t x

def clip (t x : ℝ) : ℝ :=
  if |x| ≤ t then x else if x < 0 then -t else t

private lemma clip_le (ht : 0 < t) (x : ℝ) : |clip t x| ≤ t := by
  unfold clip
  split
  · assumption
  · split <;> simp [abs_of_pos ht]

private lemma core_eq (t x : ℝ) : core t x = 2 * clip t x * x - clip t x ^ 2 := by
  unfold core clip
  split
  · ring
  · split
    · rename_i h
      rw [abs_of_neg h]
      ring
    · rename_i h
      rw [abs_of_nonneg (le_of_not_gt h)]

private lemma clip_opt {v : ℝ} (hv : |v| ≤ t) (x : ℝ) :
    (v - clip t x) * (x - clip t x) ≤ 0 := by
  obtain ⟨hl, hr⟩ := abs_le.mp hv
  unfold clip
  split
  · simp
  · rename_i h
    split
    · rename_i hx
      rw [abs_of_neg hx] at h
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    · rename_i hx
      rw [abs_of_nonneg (le_of_not_gt hx)] at h
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem core_bounds (ht : 0 < t) (x y : ℝ) :
    core t y - core t x - 2 * clip t x * (y - x) ≤
      min ((y - x) ^ 2) (4 * t * |y - x|) := by
  have hopt := clip_opt (clip_le ht y) x
  rw [core_eq, core_eq]
  apply le_min
  · nlinarith only [hopt, sq_nonneg ((y - x) - (clip t y - clip t x))]
  · have hdiff := (abs_sub (clip t y) (clip t x)).trans
      (add_le_add (clip_le ht y) (clip_le ht x))
    have hprod : (clip t y - clip t x) * (y - x) ≤ (t + t) * |y - x| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
    nlinarith only [hprod, hopt, sq_nonneg (clip t y - clip t x)]

/-- Posterior after observing a letter with fair mean b, given prior mean z. -/
def posterior (z b : ℝ) : ℝ := (z + b) / (1 + z * b)

/-- Predictive drift per unit fair mass. -/
def step (α t z b : ℝ) : ℝ :=
  (1 + z * b) * (huber α t (posterior z b) - huber α t z)

def slopeTerm (α t z : ℝ) : ℝ := t ^ (-α) * (2 * clip t z) * (1 - z ^ 2)

def majorant (α τ t b : ℝ) : ℝ :=
  min (t ^ (-α) * b ^ 2 / (1 - τ)) (4 * t ^ ((2 - α) - 1) * |b|)

private lemma predictive_lower {z : ℝ} (hz : |z| ≤ 1) (hb : |b| ≤ τ) :
    1 - τ ≤ 1 + z * b := by
  have hz' := mul_le_mul hz hb (abs_nonneg _) (by norm_num)
  rw [one_mul, ← abs_mul] at hz'
  linarith [(abs_le.mp hz').1]

private lemma posterior_move {z : ℝ} (h : 0 < 1 + z * b) :
    (1 + z * b) * (posterior z b - z) = (1 - z ^ 2) * b := by
  unfold posterior
  field_simp [h.ne']
  ring

/-- The two estimates of (4) hold for each letter after subtracting one
common coefficient times its fair mean. -/
theorem step_le {z : ℝ} (ht : 0 < t) (hu : τ < 1) (hz : |z| ≤ 1) (hb : |b| ≤ τ) :
    step α t z b - slopeTerm α t z * b ≤ majorant α τ t b := by
  have hd := predictive_lower hz hb
  have hp := sub_pos.mpr hu
  have hd' := hp.trans_le hd
  have hm := posterior_move hd'
  let y := posterior z b
  let D := 1 + z * b
  have hmove : D * |y - z| ≤ |b| := by
    rw [show D = |D| from (abs_of_pos hd').symm, ← abs_mul, hm, abs_mul]
    have h₁ : 0 ≤ 1 - z ^ 2 := by nlinarith [(abs_le.mp hz).1, (abs_le.mp hz).2]
    rw [abs_of_nonneg h₁]
    exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [sq_nonneg z])
  have hquad : D * (y - z) ^ 2 ≤ b ^ 2 / (1 - τ) := by
    rw [le_div_iff hp]
    have he := pow_le_pow_left (show 0 ≤ D * |y - z| from
      mul_nonneg hd'.le (abs_nonneg _)) hmove 2
    rw [mul_pow, sq_abs, sq_abs] at he
    calc
      _ ≤ D * (y - z) ^ 2 * D :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg hd'.le (sq_nonneg _))
      _ = D ^ 2 * (y - z) ^ 2 := by ring
      _ ≤ _ := he
  have htα := rpow_pos_of_pos ht (-α)
  have hpow : t ^ ((2 - α) - 1) = t ^ (-α) * t := by
    rw [show (2 - α) - 1 = -α + 1 by ring, rpow_add ht, rpow_one]
  have hlin : D * (4 * t * |y - z|) ≤ 4 * t * |b| := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hmove (by positivity)
  have heq : step α t z b - slopeTerm α t z * b =
      t ^ (-α) * (D * (core t y - core t z - 2 * clip t z * (y - z))) := by
    unfold step huber slopeTerm
    rw [mul_assoc (t ^ (-α) * _) (1 - z ^ 2), ← hm]
    dsimp only [D, y]
    ring
  rw [heq, majorant, hpow]
  have hcore := core_bounds ht z y
  apply le_min
  · have h₁ := (mul_le_mul_of_nonneg_left (hcore.trans (min_le_left _ _)) hd'.le).trans hquad
    exact (mul_le_mul_of_nonneg_left h₁ htα.le).trans (le_of_eq (by ring))
  · have h₂ := (mul_le_mul_of_nonneg_left (hcore.trans (min_le_right _ _)) hd'.le).trans hlin
    exact (mul_le_mul_of_nonneg_left h₂ htα.le).trans (le_of_eq (by ring))

/-- Exact conversion of (4) to the left side of (5), for nonzero letters. -/
theorem majorant_eq (ht : 0 < t) (hb : 0 < |b|) :
    majorant α τ t b = |b| ^ (2 - α) * priceFactor α τ (|b| / t) := by
  have hp := rpow_pos_of_pos hb (2 - α)
  have h₁ : |b| ^ (2 - α) * (|b| / t) ^ α = t ^ (-α) * b ^ 2 := by
    rw [div_rpow hb.le ht.le, ← mul_div_assoc, ← rpow_add hb,
        sub_add_cancel, rpow_two, sq_abs, rpow_neg ht.le]
    ring
  have h₂ : |b| ^ (2 - α) * (|b| / t) ^ (-((2 - α) - 1)) =
      t ^ ((2 - α) - 1) * |b| := by
    rw [div_rpow hb.le ht.le, ← mul_div_assoc, ← rpow_add hb,
        show 2 - α + -((2 - α) - 1) = 1 by ring, rpow_one, rpow_neg ht.le,
        div_inv_eq_mul, mul_comm]
  rw [majorant, priceFactor, mul_min_of_nonneg _ _ hp.le, ← mul_div_assoc, h₁,
      mul_left_comm (|b| ^ (2 - α)) 4, h₂, mul_assoc]

/-! ## The actual finite experiment -/

def mass (α τ q β : ℝ) (i : ℕ) : ℝ :=
  β * (strength τ q i) ^ (-(2 - α))

def baseMass (α τ q β : ℝ) (n : ℕ) : ℝ :=
  1 - ∑ i ∈ range n, mass α τ q β i

def baseMean (α τ q β : ℝ) (n : ℕ) : ℝ :=
  -(∑ i ∈ range n, mass α τ q β i * strength τ q i) / baseMass α τ q β n

def moment (α a b : ℝ) : ℝ := a * |b| ^ (2 - α)

/-- The small-β requirements in the target construction. -/
structure Balanced (α τ q β : ℝ) (n : ℕ) : Prop where
  hβ : 0 < β
  hm : 1 / 2 < baseMass α τ q β n
  hb : baseMean α τ q β n < 0
  hb' : |baseMean α τ q β n| ≤ τ
  hw : moment α (baseMass α τ q β n) (baseMean α τ q β n) ≤ τ * β

def drift (α τ q β t z : ℝ) (n : ℕ) : ℝ :=
  baseMass α τ q β n * step α t z (baseMean α τ q β n) +
    ∑ i ∈ range n, mass α τ q β i * step α t z (strength τ q i)

variable {n : ℕ} {z : ℝ}

theorem mass_moment (g : Grid α τ q) (β : ℝ) (i : ℕ) :
    moment α (mass α τ q β i) (strength τ q i) = β := by
  have hs := strength_pos g.hu g.hq i
  unfold moment mass
  rw [abs_of_pos hs, mul_assoc, ← rpow_add hs, show -(2 - α) + (2 - α) = 0 by ring, rpow_zero, mul_one]

theorem mean_zero (h : Balanced α τ q β n) :
    baseMass α τ q β n * baseMean α τ q β n +
      ∑ i ∈ range n, mass α τ q β i * strength τ q i = 0 := by
  have hm : 0 < baseMass α τ q β n := by linarith [h.hm]
  rw [baseMean, mul_div_cancel₀ _ hm.ne']
  simp

/-- The cap on the actual predictive drift. Mean zero removes the tangent
after summing. No upper bound on the drift is assumed. -/
theorem drift_le_charge (g : Grid α τ q) (h : Balanced α τ q β n)
    (ht : 0 < t) (hz : |z| ≤ 1) :
    drift α τ q β t z n ≤ charge α τ q t β
      (moment α (baseMass α τ q β n) (baseMean α τ q β n)) |baseMean α τ q β n| n := by
  have hletter (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < |b|) (hb' : |b| ≤ τ) :
      a * step α t z b - slopeTerm α t z * (a * b) ≤
        moment α a b * priceFactor α τ (|b| / t) := by
    have hl := mul_le_mul_of_nonneg_left (step_le (α := α) ht g.hu' hz hb') ha
    rw [majorant_eq ht hb] at hl
    unfold moment
    linarith only [hl]
  have h₀ := hletter _ _ (show 0 ≤ baseMass α τ q β n by linarith [h.hm])
    (abs_pos.mpr h.hb.ne) h.hb'
  have hs (i : ℕ) :
      mass α τ q β i * step α t z (strength τ q i) -
        slopeTerm α t z * (mass α τ q β i * strength τ q i) ≤
      β * priceFactor α τ (strength τ q i / t) := by
    have hi := strength_pos g.hu g.hq i
    have hi' := strength_le g.hu.le g.hq g.hq'.le i
    have hm : 0 ≤ mass α τ q β i := mul_nonneg h.hβ.le (rpow_pos_of_pos hi _).le
    have hl := hletter _ _ hm (abs_pos.mpr hi.ne') (by rwa [abs_of_pos hi])
    rwa [mass_moment g, abs_of_pos hi] at hl
  have hsum := sum_le_sum (s := range n) (fun i _ => hs i)
  rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hzero := congrArg (fun u => slopeTerm α t z * u) (mean_zero h)
  dsimp only at hzero
  rw [mul_add, mul_zero] at hzero
  unfold drift charge
  linarith only [h₀, hsum, hzero]

private lemma moment_nonneg (h : Balanced α τ q β n) :
    0 ≤ moment α (baseMass α τ q β n) (baseMean α τ q β n) :=
  mul_nonneg (by linarith [h.hm]) (rpow_nonneg (abs_nonneg _) _)

/-- The sharper bound for t > τ given immediately after (5). -/
theorem drift_large (g : Grid α τ q) (hsep : q ^ α ≤ τ ^ 2)
    (h : Balanced α τ q β n) (ht : τ < t) (hz : |z| ≤ 1) :
    drift α τ q β t z n ≤ β * (τ + τ ^ 2 / (1 - τ ^ 2)) / (1 - τ) :=
  (drift_le_charge g h (g.hu.trans ht) hz).trans
    (charge_large_book g hsep ht h.hβ.le (moment_nonneg h) h.hw (abs_nonneg _) h.hb' n)

/-- A version valid even without the separation hypothesis. -/
theorem drift_grid (g : Grid α τ q) (h : Balanced α τ q β n)
    (ht : 0 < t) (hz : |z| ≤ 1) :
    scaleWeight τ t * drift α τ q β t z n ≤ Kgrid α τ (q ^ α) * β := by
  have hd : 0 ≤ scaleWeight τ t := by unfold scaleWeight; split <;> norm_num
  exact (mul_le_mul_of_nonneg_left (drift_le_charge g h ht hz) hd).trans
    (charge_uniform g ht h.hβ.le (moment_nonneg h) h.hw (abs_pos.mpr h.hb.ne) h.hb' n)

/-- Equation (6), for any finite target in the construction and every prior. -/
theorem drift_uniform (g : Grid α τ q) (hsep : q ^ α ≤ τ ^ 2)
    (h : Balanced α τ q β n) (ht : 0 < t) (hz : |z| ≤ 1) :
    scaleWeight τ t * drift α τ q β t z n ≤ K α τ * β :=
  (drift_grid g h ht hz).trans (mul_le_mul_of_nonneg_right (Kgrid_le_K g hsep) h.hβ.le)

/-! ## The target assumptions are attainable at every finite length -/

private lemma small_mass (ha' : α ≤ 1 / 2) (hu : 0 < τ) (hq : 0 < q) (hn : 0 < n) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), Balanced α τ q β n := by
  let A := ∑ i ∈ range n, mass α τ q 1 i
  let M := ∑ i ∈ range n, mass α τ q 1 i * strength τ q i
  let s := (2 - α) - 1
  have hs : 0 < s := by dsimp only [s]; linarith [ha']
  have hM : 0 < M := by
    apply sum_pos _ (nonempty_range_iff.mpr hn.ne')
    intro i _
    have hi := strength_pos hu hq i
    exact mul_pos (mul_pos one_pos (rpow_pos_of_pos hi _)) hi
  have hA (β : ℝ) : baseMass α τ q β n = 1 - β * A := by
    simp only [baseMass, A, Finset.mul_sum, mass, one_mul]
  have hB (β : ℝ) : baseMean α τ q β n = -(β * M) / baseMass α τ q β n := by
    simp only [baseMean, M, Finset.mul_sum, mass, one_mul, mul_assoc]
  have hlinear : ContinuousAt (fun β : ℝ => β * (2 * M)) 0 :=
    continuousAt_id.mul continuousAt_const
  have h₁ : ∀ᶠ β in 𝓝 (0 : ℝ), 1 / 2 < 1 - β * A := by
    have hc : ContinuousAt (fun β : ℝ => 1 - β * A) 0 :=
      continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
    exact hc.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1 - 0 * A))
  have h₂ : ∀ᶠ β in 𝓝 (0 : ℝ), β * (2 * M) < τ :=
    hlinear.eventually (Iio_mem_nhds (by simpa using hu : 0 * (2 * M) < τ))
  have h₃ : ∀ᶠ β in 𝓝 (0 : ℝ), M * (β * (2 * M)) ^ s < τ := by
    have hc : ContinuousAt (fun β : ℝ => M * (β * (2 * M)) ^ s) 0 :=
      continuousAt_const.mul (hlinear.rpow_const (Or.inr hs.le))
    exact hc.eventually (Iio_mem_nhds (by simpa [zero_rpow hs.ne'] using hu :
      M * (0 * (2 * M)) ^ s < τ))
  have hpos : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < β := self_mem_nhdsWithin
  filter_upwards [hpos, h₁.filter_mono nhdsWithin_le_nhds,
    h₂.filter_mono nhdsWithin_le_nhds, h₃.filter_mono nhdsWithin_le_nhds]
    with β hβ ha hb hc
  have hm : 1 / 2 < baseMass α τ q β n := by rwa [hA]
  have hm' : 0 < baseMass α τ q β n := by linarith
  have hneg : baseMean α τ q β n < 0 := by
    rw [hB]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hβ hM)) hm'
  have hmean : baseMass α τ q β n * |baseMean α τ q β n| = β * M := by
    rw [abs_of_neg hneg, hB, ← neg_div, neg_neg, mul_div_cancel₀ _ hm'.ne']
  have hsmall : |baseMean α τ q β n| ≤ β * (2 * M) := by
    nlinarith only [hmean, mul_nonneg (sub_nonneg.mpr hm.le) (abs_nonneg (baseMean α τ q β n))]
  refine ⟨hβ, hm, hneg, hsmall.trans hb.le, ?_⟩
  have hpow := rpow_le_rpow (abs_nonneg _) hsmall hs.le
  have hlast := (mul_le_mul_of_nonneg_left hpow hM.le).trans hc.le
  unfold moment
  rw [show 2 - α = 1 + s by dsimp only [s]; ring,
      rpow_add (abs_pos.mpr hneg.ne), rpow_one, ← mul_assoc, hmean, mul_assoc, mul_comm τ]
  exact mul_le_mul_of_nonneg_left hlast hβ.le

/-- For each fixed nonempty grid, every sufficiently small positive β works.
The neighborhood may shrink with the grid. -/
theorem balanced_eventually (g : Grid α τ q) (hn : 0 < n) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), Balanced α τ q β n :=
  small_mass g.ha' g.hu g.hq hn

theorem balanced_exists (g : Grid α τ q) (hn : 0 < n) :
    ∃ β : ℝ, Balanced α τ q β n :=
  (balanced_eventually g hn).exists

theorem grid_exists (ha : 0 < α) (ha' : α ≤ 1 / 2) (hu : 0 < τ) (hu' : τ < 1) :
    ∃ q : ℝ, Grid α τ q ∧ q ^ α ≤ τ ^ 2 := by
  have hsq : 0 < τ ^ 2 := by positivity
  have hsq' : τ ^ 2 < 1 := by nlinarith
  refine ⟨exp (log (τ ^ 2) / α), ⟨ha, ha', hu, hu', exp_pos _, ?_⟩, ?_⟩
  · exact exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (log_neg hsq hsq') ha)
  · rw [rpow_def_of_pos (exp_pos _), log_exp, div_mul_cancel₀ _ ha.ne', exp_log hsq]

/-! ## Predictive probabilities and expected Huber value -/

/-- Fair mass a and mean b give predictive mass a (1 + z b). -/
def predict (z a b : ℝ) : ℝ := a * (1 + z * b)

/-- Includes both rows z = ±1 and the fair prior z = 0. -/
theorem predict_pos (g : Grid α τ q) (h : Balanced α τ q β n) (hz : |z| ≤ 1) :
    0 < predict z (baseMass α τ q β n) (baseMean α τ q β n) ∧
      ∀ i ∈ range n, 0 < predict z (mass α τ q β i) (strength τ q i) := by
  have hp := sub_pos.mpr g.hu'
  constructor
  · exact mul_pos (by linarith [h.hm]) (hp.trans_le (predictive_lower hz h.hb'))
  · intro i _
    have hi := strength_pos g.hu g.hq i
    have hb : |strength τ q i| ≤ τ := by
      rw [abs_of_pos hi]
      exact strength_le g.hu.le g.hq g.hq'.le i
    exact mul_pos (mul_pos h.hβ (rpow_pos_of_pos hi _)) (hp.trans_le (predictive_lower hz hb))

theorem predict_sum (h : Balanced α τ q β n) (z : ℝ) :
    predict z (baseMass α τ q β n) (baseMean α τ q β n) +
      ∑ i ∈ range n, predict z (mass α τ q β i) (strength τ q i) = 1 := by
  have eq (a b : ℝ) : predict z a b = a + z * (a * b) := by unfold predict; ring
  simp only [eq, sum_add_distrib, ← Finset.mul_sum]
  have hz := congrArg (fun r => z * r) (mean_zero h)
  dsimp only at hz
  rw [mul_add, mul_zero] at hz
  have hm : baseMass α τ q β n + ∑ i ∈ range n, mass α τ q β i = 1 := by
    rw [baseMass, sub_add_cancel]
  linarith only [hm, hz]

/-- Huber value after one fresh observation, averaged with predictive weights. -/
def expectedHuber (α τ q β t z : ℝ) (n : ℕ) : ℝ :=
  predict z (baseMass α τ q β n) (baseMean α τ q β n) *
    huber α t (posterior z (baseMean α τ q β n)) +
    ∑ i ∈ range n, predict z (mass α τ q β i) (strength τ q i) *
      huber α t (posterior z (strength τ q i))

theorem drift_eq (h : Balanced α τ q β n) (t z : ℝ) :
    drift α τ q β t z n = expectedHuber α τ q β t z n - huber α t z := by
  have he (a b : ℝ) : a * step α t z b =
      predict z a b * huber α t (posterior z b) - predict z a b * huber α t z := by
    unfold step predict
    ring
  unfold drift expectedHuber
  simp only [he, sum_sub_distrib, ← Finset.sum_mul]
  have hz := congrArg (fun r => r * huber α t z) (predict_sum h z)
  dsimp only at hz
  rw [add_mul, one_mul] at hz
  linarith only [hz]

/-- One q works for all lengths. For each length, one choice of β works
simultaneously for all scales t and all prior means z. -/
theorem uniform_family (ha : 0 < α) (ha' : α ≤ 1 / 2) (hu : 0 < τ) (hu' : τ < 1) :
    ∃ q : ℝ, Grid α τ q ∧ q ^ α ≤ τ ^ 2 ∧
      ∀ n : ℕ, 0 < n → ∃ β : ℝ, Balanced α τ q β n ∧
        ∀ t z : ℝ, 0 < t → |z| ≤ 1 →
          scaleWeight τ t * (expectedHuber α τ q β t z n - huber α t z) ≤ K α τ * β := by
  obtain ⟨q, g, hsep⟩ := grid_exists ha ha' hu hu'
  refine ⟨q, g, hsep, ?_⟩
  intro n hn
  obtain ⟨β, h⟩ := balanced_exists g hn
  refine ⟨β, h, ?_⟩
  intro t z ht hz
  rw [← drift_eq h]
  exact drift_uniform g hsep h ht hz

/-! ## Why the first exponent must not be changed to zero -/

/-- Near the limit, doubling the first unshifted letter alone costs more than K. -/
theorem unshifted_gap :
    ∀ᶠ u : ℝ × ℝ in 𝓝 (0, 0), K u.1 u.2 < 2 * (2 : ℝ) ^ (-u.1) := by
  have h₁ : ∀ᶠ u : ℝ × ℝ in 𝓝 (0, 0), K u.1 u.2 < 3 / 2 :=
    K_tendsto_one.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))
  have hc : ContinuousAt (fun u : ℝ × ℝ => 2 * (2 : ℝ) ^ (-u.1)) (0, 0) :=
    continuousAt_const.mul (continuousAt_const.rpow continuous_fst.continuousAt.neg
      (Or.inl (by norm_num)))
  have h₂ : ∀ᶠ u : ℝ × ℝ in 𝓝 (0, 0), 3 / 2 < 2 * (2 : ℝ) ^ (-u.1) :=
    hc.eventually (Ioi_mem_nhds (by norm_num : (3 : ℝ) / 2 < 2 * (2 : ℝ) ^ (-(0 : ℝ))))
  filter_upwards [h₁, h₂] with _ h h' using h.trans h'

/-- For one positive letter the unshifted grid has strength τ regardless of q.
Encoding just this list as strength τ 1 0 gives a balanced counterexample at
the fair prior, with t = 2τ. This example is outside the shifted-grid theorem. -/
theorem unshifted_failure (ha' : α ≤ 1 / 2) (hu : 0 < τ)
    (hK : K α τ < 2 * (2 : ℝ) ^ (-α)) :
    ∃ β : ℝ, Balanced α τ 1 β 1 ∧ K α τ * β <
      scaleWeight τ (2 * τ) * (expectedHuber α τ 1 β (2 * τ) 0 1 - huber α (2 * τ) 0) := by
  obtain ⟨β, h⟩ := (small_mass ha' hu (q := 1) one_pos (n := 1) (by decide)).exists
  have hf (b : ℝ) (hb : |b| ≤ τ) : step α (2 * τ) 0 b = (2 * τ) ^ (-α) * b ^ 2 := by
    have h₀ : 0 ≤ 2 * τ := by positivity
    have h₁ : |b| ≤ 2 * τ := by linarith
    simp [step, huber, posterior, core, h₀, h₁]
  have hbal : 0 ≤ baseMass α τ 1 β 1 * step α (2 * τ) 0 (baseMean α τ 1 β 1) := by
    rw [hf _ h.hb']
    exact mul_nonneg (by linarith [h.hm]) (by positivity)
  have hletter : mass α τ 1 β 0 * step α (2 * τ) 0 (strength τ 1 0) =
      β * (2 : ℝ) ^ (-α) := by
    rw [mass, show strength τ 1 0 = τ by simp [strength], hf τ (by rw [abs_of_pos hu]),
        mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu.le]
    have he : τ ^ (-(2 - α)) * τ ^ (-α) * τ ^ 2 = 1 := by
      rw [← rpow_add hu, ← rpow_two, ← rpow_add hu,
          show -(2 - α) + -α + 2 = 0 by ring, rpow_zero]
    calc
      _ = β * (2 : ℝ) ^ (-α) * (τ ^ (-(2 - α)) * τ ^ (-α) * τ ^ 2) := by ring
      _ = _ := by rw [he, mul_one]
  refine ⟨β, h, ?_⟩
  rw [← drift_eq h, scaleWeight, if_neg (by linarith : ¬2 * τ ≤ τ),
      drift, sum_range_one, hletter]
  linarith only [hbal, mul_lt_mul_of_pos_right hK h.hβ]

#print axioms exp_grid_le
#print axioms factor_le_envelope
#print axioms grid_factor_le
#print axioms grid_large_le
#print axioms step_le
#print axioms majorant_eq
#print axioms drift_large
#print axioms drift_grid
#print axioms drift_uniform
#print axioms K_tendsto_one
#print axioms balanced_eventually
#print axioms predict_pos
#print axioms predict_sum
#print axioms uniform_family
#print axioms unshifted_gap
#print axioms unshifted_failure

end ShGrid
