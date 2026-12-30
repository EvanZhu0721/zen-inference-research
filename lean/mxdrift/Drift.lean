import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Resolution of a finite two-row experiment

We work directly with the two product mass functions. A bound on posterior drift
that is affine in the absolute posterior avoids introducing a stopping time.
Each expectation below is a finite sum over the full alphabet, including null atoms.
-/

noncomputable section
open scoped BigOperators
namespace MXDrift

/-- A finite probability mass function. -/
structure Law (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ y, 0 ≤ mass y
  total : ∑ y, mass y = 1

variable {α : Type*} [Fintype α]

instance : CoeFun (Law α) (fun _ => α → ℝ) := ⟨Law.mass⟩

def Law.expect (P : Law α) (f : α → ℝ) : ℝ := ∑ y, P y * f y

theorem Law.mono (P : Law α) {f g : α → ℝ} (h : ∀ y, f y ≤ g y) :
    P.expect f ≤ P.expect g :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (P.nonneg y)

@[simp] theorem Law.const (P : Law α) (c : ℝ) : P.expect (fun _ => c) = c := by
  unfold Law.expect
  rw [← Finset.sum_mul, P.total, one_mul]

theorem Law.sub (P : Law α) (f g : α → ℝ) :
    P.expect (fun y => f y - g y) = P.expect f - P.expect g := by
  simp only [Law.expect, mul_sub, Finset.sum_sub_distrib]

theorem Law.scale (P : Law α) (c : ℝ) (f : α → ℝ) :
    P.expect (fun y => c * f y) = c * P.expect f := by
  unfold Law.expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

variable (P Q : Law α)

/-- Equal prior on the positive row P and the negative row Q. -/
def mid : Law α where
  mass y := (P y + Q y) / 2
  nonneg y := div_nonneg (add_nonneg (P.nonneg y) (Q.nonneg y)) (by norm_num)
  total := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, P.total, Q.total]
    norm_num

/-- Posterior sign mean under the equal prior. Lean assigns zero to 0/0. -/
def bias (y : α) : ℝ := (P y - Q y) / (P y + Q y)

def tv : ℝ := ∑ y, |P y - Q y| / 2

def J (t : ℝ) : ℝ :=
  (mid P Q).expect (fun y => |bias P Q y| * min |bias P Q y| t)

theorem mid_bias (y : α) : mid P Q y * bias P Q y = (P y - Q y) / 2 := by
  change (P y + Q y) / 2 * ((P y - Q y) / (P y + Q y)) = _
  by_cases h : P y + Q y = 0
  · have hp : P y = 0 := by linarith [P.nonneg y, Q.nonneg y]
    have hq : Q y = 0 := by linarith
    simp [hp, hq]
  · field_simp
    ring

theorem reconstruct (y : α) :
    mid P Q y * (1 + bias P Q y) = P y ∧ mid P Q y * (1 - bias P Q y) = Q y := by
  have h : mid P Q y = (P y + Q y) / 2 := rfl
  rw [mul_add, mul_sub, mid_bias, mul_one]
  constructor <;> linarith

theorem bias_bound (y : α) : |bias P Q y| ≤ 1 := by
  have h := add_nonneg (P.nonneg y) (Q.nonneg y)
  unfold bias
  rcases h.eq_or_lt with hz | hp
  · simp [← hz]
  rw [abs_div, abs_of_pos hp, div_le_iff hp, one_mul, abs_le]
  constructor <;> linarith [P.nonneg y, Q.nonneg y]

theorem bias_centered : (mid P Q).expect (bias P Q) = 0 := by
  simp only [Law.expect, mid_bias, ← Finset.sum_div, Finset.sum_sub_distrib, P.total, Q.total,
    sub_self, zero_div]

theorem tv_eq : tv P Q = (mid P Q).expect (fun y => |bias P Q y|) := by
  unfold tv Law.expect
  apply Finset.sum_congr rfl
  intro y _
  have h := congrArg abs (mid_bias P Q y)
  rw [abs_mul, abs_of_nonneg ((mid P Q).nonneg y), abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  exact h.symm

theorem J_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ J P Q t := by
  exact Finset.sum_nonneg fun y _ => mul_nonneg ((mid P Q).nonneg y)
    (mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) ht))

theorem J_le (t : ℝ) : J P Q t ≤ t * tv P Q := by
  rw [tv_eq, ← Law.scale]
  apply Law.mono
  intro y
  rw [mul_comm t]
  exact mul_le_mul_of_nonneg_left (min_le_right ..) (abs_nonneg _)

/-- The Bayes update for sign mean m and single-draw bias b. -/
def update (m b : ℝ) : ℝ := (m + b) / (1 + m * b)

variable {m b t : ℝ}

theorem update_support (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    |m + b| ≤ 1 + m * b := by
  obtain ⟨ml, mu⟩ := abs_le.mp hm
  obtain ⟨bl, bu⟩ := abs_le.mp hb
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ml) (sub_nonneg.mpr bl)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr mu) (sub_nonneg.mpr bu)]

/-- Multiplication by the predictive factor remains valid even on a null branch. -/
theorem update_weighted (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    (1 + m * b) * update m b = m + b := by
  unfold update
  by_cases h : 1 + m * b = 0
  · have hw := update_support hm hb
    rw [h, abs_nonpos_iff] at hw
    rw [h, zero_mul, hw]
  exact mul_div_cancel₀ _ h

theorem update_bound (hm : |m| ≤ 1) (hb : |b| ≤ 1) : |update m b| ≤ 1 := by
  have hs := update_support hm hb
  rcases ((abs_nonneg _).trans hs).eq_or_lt with hz | hp
  · simp [update, ← hz]
  rw [update, abs_div, abs_of_pos hp, div_le_iff hp, one_mul]
  exact hs

/-- The law of the next observation conditional on a prior mean m. -/
def predict (hm : |m| ≤ 1) : Law α where
  mass y := mid P Q y * (1 + m * bias P Q y)
  nonneg y := mul_nonneg ((mid P Q).nonneg y)
    ((abs_nonneg _).trans (update_support hm (bias_bound P Q y)))
  total := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, (mid P Q).total]
    change 1 + (mid P Q).expect (fun y => m * bias P Q y) = 1
    rw [Law.scale, bias_centered, mul_zero, add_zero]

theorem predict_bayes (hm : |m| ≤ 1) (y : α) :
    predict P Q hm y = ((1 + m) * P y + (1 - m) * Q y) / 2 := by
  change mid P Q y * (1 + m * bias P Q y) = _
  rw [mul_add, mul_one, mul_left_comm, mid_bias]
  change (P y + Q y) / 2 + _ = _
  ring

theorem predict_signed (hm : |m| ≤ 1) (y : α) :
    predict P Q hm y * update m (bias P Q y) =
      ((1 + m) * P y - (1 - m) * Q y) / 2 := by
  change mid P Q y * (1 + m * bias P Q y) * _ = _
  rw [mul_assoc, update_weighted hm (bias_bound P Q y), mul_add, mid_bias]
  change (P y + Q y) / 2 * _ + _ = _
  ring

theorem martingale (hm : |m| ≤ 1) :
    (predict P Q hm).expect (fun y => update m (bias P Q y)) = m := by
  simp only [Law.expect, predict_signed, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, P.total, Q.total]
  ring

theorem abs_mono (hm : |m| ≤ 1) :
    |m| ≤ (predict P Q hm).expect (fun y => |update m (bias P Q y)|) := by
  calc
    |m| = |(predict P Q hm).expect (fun y => update m (bias P Q y))| :=
      congrArg abs (martingale P Q hm).symm
    _ ≤ _ := by
      unfold Law.expect
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul, abs_of_nonneg ((predict P Q hm).nonneg y)]

/-! ## The truncated quadratic and its maximizing slope -/

def clip (t x : ℝ) : ℝ := max (-t) (min x t)

def phi (t x : ℝ) : ℝ := clip t x * x - clip t x ^ 2 / 2

theorem clip_bound (ht : 0 ≤ t) (x : ℝ) : |clip t x| ≤ t :=
  abs_le.mpr ⟨le_max_left .., max_le (by linarith) (min_le_right ..)⟩

theorem phi_inside {x : ℝ} (hx : |x| ≤ t) : phi t x = x ^ 2 / 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  rw [phi, clip, min_eq_left hu, max_eq_right hl]
  ring

theorem phi_quadratic (t x : ℝ) : phi t x ≤ x ^ 2 / 2 := by
  unfold phi
  nlinarith only [sq_nonneg (clip t x - x)]

/-- Every eligible slope gives a lower bound, with equality at the clipped slope. -/
theorem phi_candidate {a : ℝ} (ha : |a| ≤ t) (x : ℝ) :
    a * x - a ^ 2 / 2 ≤ phi t x := by
  obtain ⟨al, au⟩ := abs_le.mp ha
  rcases le_total x (-t) with h | h
  · rw [phi, clip, max_eq_left ((min_le_left ..).trans h)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr al) (sub_nonneg.mpr h),
      sq_nonneg (a + t)]
  rcases le_total t x with k | k
  · rw [phi, clip, min_eq_right k, max_eq_right (al.trans au)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr au) (sub_nonneg.mpr k),
      sq_nonneg (a - t)]
  rw [phi_inside (abs_le.mpr ⟨h, k⟩)]
  nlinarith only [sq_nonneg (a - x)]

theorem phi_max (ht : 0 ≤ t) (x : ℝ) :
    IsGreatest {v : ℝ | ∃ a : ℝ, |a| ≤ t ∧ v = a * x - a ^ 2 / 2} (phi t x) := by
  refine ⟨⟨clip t x, clip_bound ht x, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact phi_candidate ha x

theorem phi_le (ht : 0 ≤ t) (x : ℝ) : phi t x ≤ t * |x| := by
  calc
    _ ≤ clip t x * x := sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num))
    _ ≤ |clip t x * x| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (clip_bound ht x) (abs_nonneg _)

theorem phi_support (ht : 0 ≤ t) (x z : ℝ) :
    phi t x + clip t x * (z - x) ≤ phi t z := by
  have h := phi_candidate (clip_bound ht x) z
  unfold phi at *
  linarith only [h]

theorem phi_convex (ht : 0 ≤ t) (x z u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    phi t (u * x + (1 - u) * z) ≤ u * phi t x + (1 - u) * phi t z := by
  let w := u * x + (1 - u) * z
  have h₁ := mul_le_mul_of_nonneg_left (phi_support ht w x) hu
  have h₂ := mul_le_mul_of_nonneg_left (phi_support ht w z) (sub_nonneg.mpr hv)
  change phi t w ≤ _
  have he : u * (x - w) + (1 - u) * (z - w) = 0 := by dsimp [w]; ring
  linarith only [h₁, h₂, congrArg (fun r => clip t w * r) he]

/-- Choose the signed step of magnitude min(|d|, t/2). -/
theorem slope_step (ht : 0 ≤ t) (d : ℝ) :
    ∃ s : ℝ, |s| ≤ t / 2 ∧ |d| * min |d| t / 4 ≤ s * d - s ^ 2 / 2 := by
  let u := min |d| (t / 2)
  have hu : 0 ≤ u := le_min (abs_nonneg _) (div_nonneg ht (by norm_num))
  have hu₁ : u ≤ |d| := min_le_left ..
  have hu₂ : u ≤ t / 2 := min_le_right ..
  have hmin : min |d| t / 2 ≤ u := by
    apply le_min
    · linarith [min_le_left |d| t, abs_nonneg d]
    · linarith [min_le_right |d| t]
  have hgain : |d| * min |d| t / 4 ≤ u * |d| - u ^ 2 / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hmin (abs_nonneg d),
      mul_le_mul_of_nonneg_left hu₁ hu]
  rcases le_total 0 d with hd | hd
  · refine ⟨u, by rwa [abs_of_nonneg hu], ?_⟩
    simpa only [abs_of_nonneg hd] using hgain
  · refine ⟨-u, by rwa [abs_neg, abs_of_nonneg hu], ?_⟩
    rw [abs_of_nonpos hd] at hgain ⊢
    linarith only [hgain]

theorem phi_increment (ht : 0 ≤ t) (hm : |m| ≤ t / 2) (d : ℝ) :
    |d| * min |d| t / 4 ≤ phi t (m + d) - phi t m - m * d := by
  obtain ⟨s, hs, hg⟩ := slope_step ht d
  have hms : |m + s| ≤ t := (abs_add ..).trans (by linarith)
  linarith only [phi_candidate hms (m + d), phi_quadratic t m, hg]

/-! ## Conditional drift -/

theorem central_factor (ht : t ≤ 1) (hm : |m| ≤ t / 2) (hb : |b| ≤ 1) :
    1 / 2 ≤ 1 + m * b ∧ 1 + m * b ≤ 3 / 2 := by
  have h : |m * b| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (by linarith)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith

theorem increment_formula (ht : t ≤ 1) (hm : |m| ≤ t / 2) (hb : |b| ≤ 1) :
    update m b - m = (1 - m ^ 2) * b / (1 + m * b) := by
  have h : 0 < 1 + m * b := by linarith [(central_factor ht hm hb).1]
  unfold update
  field_simp
  ring

theorem increment_bounds (ht : t ≤ 1) (hm : |m| ≤ t / 2) (hb : |b| ≤ 1) :
    |b| / 2 ≤ |update m b - m| ∧
      3 * |b| / 4 ≤ (1 + m * b) * |update m b - m| := by
  obtain ⟨hl, hu⟩ := central_factor ht hm hb
  have hp : 0 < 1 + m * b := by linarith
  have hs : 3 / 4 ≤ 1 - m ^ 2 := by
    have h : |m| ≤ 1 / 2 := by linarith
    nlinarith only [sq_abs m, mul_self_le_mul_self (abs_nonneg _) h]
  have hw : 3 * |b| / 4 ≤ (1 + m * b) * |update m b - m| := by
    rw [increment_formula ht hm hb, abs_div, abs_mul, abs_of_pos hp, mul_div_cancel₀ _ hp.ne',
      abs_of_nonneg (by linarith : 0 ≤ 1 - m ^ 2)]
    linarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg b)]
  exact ⟨by linarith only [hw, mul_le_mul_of_nonneg_right hu (abs_nonneg (update m b - m))],
    hw⟩

/-- A pointwise inequality before averaging over symbols. -/
theorem weighted_gain (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : |m| ≤ t / 2) (hb : |b| ≤ 1) :
    3 / 32 * (|b| * min |b| t) ≤ (1 + m * b) *
      (phi t (update m b) - phi t m - m * (update m b - m)) := by
  let d := update m b - m
  obtain ⟨hd, hw⟩ := increment_bounds ht' hm hb
  have hmin : min |b| t / 2 ≤ min |d| t := by
    apply le_min
    · dsimp [d]
      linarith [min_le_left |b| t]
    · linarith [min_le_right |b| t]
  have hp : 0 ≤ 1 + m * b := by linarith [(central_factor ht' hm hb).1]
  have hgain := phi_increment ht hm d
  have he : m + d = update m b := by dsimp [d]; ring
  rw [he] at hgain
  have h₁ := mul_le_mul hw hmin (div_nonneg (le_min (abs_nonneg _) ht) (by norm_num))
    (mul_nonneg hp (abs_nonneg _))
  change _ ≤ (1 + m * b) * (phi t (update m b) - phi t m - m * d)
  change _ ≤ (1 + m * b) * |d| * min |d| t at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left hgain hp]

def drift (t : ℝ) (hm : |m| ≤ 1) : ℝ :=
  (predict P Q hm).expect (fun y => phi t (update m (bias P Q y))) - phi t m

/-- Any fixed slope has zero expected linear contribution. -/
theorem drift_center (t a : ℝ) (hm : |m| ≤ 1) :
    (predict P Q hm).expect (fun y =>
      phi t (update m (bias P Q y)) - phi t m - a * (update m (bias P Q y) - m)) =
        drift P Q t hm := by
  rw [Law.sub, Law.sub, Law.const, Law.scale, Law.sub, martingale, Law.const,
    sub_self, mul_zero, sub_zero]
  rfl

theorem drift_nonneg (ht : 0 ≤ t) (hm : |m| ≤ 1) : 0 ≤ drift P Q t hm := by
  rw [← drift_center P Q t (clip t m) hm, ← (predict P Q hm).const 0]
  apply Law.mono
  intro y
  linarith only [phi_support ht m (update m (bias P Q y))]

theorem expected_drift (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : |m| ≤ 1) (hc : |m| ≤ t / 2) :
    3 / 32 * J P Q t ≤ drift P Q t hm := by
  rw [← drift_center P Q t m hm, J, ← Law.scale]
  apply Finset.sum_le_sum
  intro y _
  change mid P Q y * _ ≤ mid P Q y * (1 + m * bias P Q y) * _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (weighted_gain ht ht' hc (bias_bound P Q y))
    ((mid P Q).nonneg y)

/-- The right side is nonpositive outside the central interval.
This single inequality can be summed over every prefix. -/
theorem drift_affine (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : |m| ≤ 1) :
    3 / 32 * J P Q t * (t - 2 * |m|) ≤ t * drift P Q t hm := by
  have hj : 0 ≤ 3 / 32 * J P Q t := mul_nonneg (by norm_num) (J_nonneg P Q ht)
  rcases le_total |m| (t / 2) with hc | hc
  · calc
      _ ≤ 3 / 32 * J P Q t * t :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg m]) hj
      _ ≤ _ := by
        rw [mul_comm _ t]
        exact mul_le_mul_of_nonneg_left (expected_drift P Q ht ht' hm hc) ht
  exact (mul_nonpos_of_nonneg_of_nonpos hj (by linarith)).trans
    (mul_nonneg ht (drift_nonneg P Q ht hm))

/-! ## Product experiments and exact conditioning -/

def append {n : ℕ} (x : Fin n → α) (y : α) : Fin (n + 1) → α :=
  Fin.snoc (α := fun _ => α) x y

def splitLast (α : Type*) (n : ℕ) : ((Fin n → α) × α) ≃ (Fin (n + 1) → α) where
  toFun z := append z.1 z.2
  invFun x := (Fin.init (α := fun _ => α) x, x (Fin.last n))
  left_inv := by
    rintro ⟨x, y⟩
    simp only [append, Fin.init_snoc, Fin.snoc_last]
  right_inv x := Fin.snoc_init_self (α := fun _ => α) x

theorem sum_append {n : ℕ} (g : (Fin (n + 1) → α) → ℝ) :
    ∑ x, g x = ∑ x : Fin n → α, ∑ y, g (append x y) := by
  rw [← (splitLast α n).sum_comp g, Fintype.sum_prod_type]
  rfl

def pathMass (n : ℕ) (x : Fin n → α) : ℝ := ∏ i, P (x i)

theorem pathMass_append {n : ℕ} (x : Fin n → α) (y : α) :
    pathMass P (n + 1) (append x y) = pathMass P n x * P y := by
  unfold pathMass append
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem pathMass_total (n : ℕ) : ∑ x, pathMass P n x = 1 := by
  induction n with
  | zero => simp [pathMass]
  | succ n ih =>
    rw [sum_append]
    simp only [pathMass_append, ← Finset.mul_sum, P.total, mul_one, ih]

/-- Repetition on the same hidden sign, independent conditional on that sign. -/
def Law.iid (n : ℕ) : Law (Fin n → α) where
  mass := pathMass P n
  nonneg x := Finset.prod_nonneg (fun i _ => P.nonneg (x i))
  total := pathMass_total P n

theorem iid_append {n : ℕ} (x : Fin n → α) (y : α) :
    P.iid (n + 1) (append x y) = P.iid n x * P y := pathMass_append P x y

/-- Joint mass at a prefix and one more observation. -/
theorem joint_mass {n : ℕ} (x : Fin n → α) (y : α) :
    mid (P.iid (n + 1)) (Q.iid (n + 1)) (append x y) =
      mid (P.iid n) (Q.iid n) x *
        predict P Q (bias_bound (P.iid n) (Q.iid n) x) y := by
  change (P.iid _ _ + Q.iid _ _) / 2 = _
  rw [iid_append, iid_append, predict_bayes, ← mul_div_assoc, mul_add,
    ← mul_assoc, ← mul_assoc, (reconstruct (P.iid n) (Q.iid n) x).1,
    (reconstruct (P.iid n) (Q.iid n) x).2]

/-- The signed mass identity also holds for impossible prefixes. -/
theorem joint_signed {n : ℕ} (x : Fin n → α) (y : α) :
    mid (P.iid (n + 1)) (Q.iid (n + 1)) (append x y) *
      bias (P.iid (n + 1)) (Q.iid (n + 1)) (append x y) =
    mid (P.iid (n + 1)) (Q.iid (n + 1)) (append x y) *
      update (bias (P.iid n) (Q.iid n) x) (bias P Q y) := by
  rw [mid_bias, iid_append, iid_append, joint_mass, mul_assoc, predict_signed,
    ← mul_div_assoc, mul_sub, ← mul_assoc, ← mul_assoc, (reconstruct (P.iid n) (Q.iid n) x).1,
    (reconstruct (P.iid n) (Q.iid n) x).2]

theorem posterior_append {n : ℕ} (x : Fin n → α) (y : α)
    (h : 0 < mid (P.iid (n + 1)) (Q.iid (n + 1)) (append x y)) :
    bias (P.iid (n + 1)) (Q.iid (n + 1)) (append x y) =
      update (bias (P.iid n) (Q.iid n) x) (bias P Q y) :=
  mul_left_cancel₀ h.ne' (joint_signed P Q x y)

/-- Finite tower identity for every real function of the posterior. -/
theorem tower (n : ℕ) (f : ℝ → ℝ) :
    (mid (P.iid (n + 1)) (Q.iid (n + 1))).expect
      (fun z => f (bias (P.iid (n + 1)) (Q.iid (n + 1)) z)) =
    (mid (P.iid n) (Q.iid n)).expect (fun x =>
      (predict P Q (bias_bound (P.iid n) (Q.iid n) x)).expect (fun y =>
        f (update (bias (P.iid n) (Q.iid n) x) (bias P Q y)))) := by
  unfold Law.expect
  rw [sum_append]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_assoc, ← joint_mass]
  rcases (mid (P.iid (n + 1)) (Q.iid (n + 1))).nonneg (append x y) |>.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  dsimp only
  rw [posterior_append P Q x y h]

/-! ## Accumulation without a stopping time -/

def energy (t : ℝ) (n : ℕ) : ℝ :=
  (mid (P.iid n) (Q.iid n)).expect (fun x => phi t (bias (P.iid n) (Q.iid n) x))

theorem prior_zero (x : Fin 0 → α) : bias (P.iid 0) (Q.iid 0) x = 0 := by
  change (pathMass P 0 x - pathMass Q 0 x) / _ = _
  simp [pathMass]

theorem energy_zero (ht : 0 ≤ t) : energy P Q t 0 = 0 := by
  have hz := phi_inside (t := t) (x := 0) (by simpa using ht)
  simp only [energy, prior_zero, hz, Law.const]
  norm_num

theorem energy_le (ht : 0 ≤ t) (n : ℕ) :
    energy P Q t n ≤ t * tv (P.iid n) (Q.iid n) := by
  rw [tv_eq, ← Law.scale]
  exact Law.mono _ fun _ => phi_le ht _

theorem tv_step (n : ℕ) :
    tv (P.iid n) (Q.iid n) ≤ tv (P.iid (n + 1)) (Q.iid (n + 1)) := by
  rw [tv_eq, tv_eq, tower P Q n abs]
  exact Law.mono _ fun x => abs_mono P Q (bias_bound (P.iid n) (Q.iid n) x)

theorem energy_step (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    3 / 32 * J P Q t * (t - 2 * tv (P.iid n) (Q.iid n)) ≤
      t * (energy P Q t (n + 1) - energy P Q t n) := by
  let R := mid (P.iid n) (Q.iid n)
  have h := R.mono (fun x =>
    drift_affine P Q ht ht' (bias_bound (P.iid n) (Q.iid n) x))
  rw [Law.scale, Law.sub, Law.const, Law.scale, Law.scale] at h
  unfold drift at h
  rw [Law.sub] at h
  unfold energy
  rw [tv_eq, tower P Q n (phi t)]
  exact h

/-- The final TV dominates each earlier TV, so every step pays at least
the final affine lower bound. No assumption of positive prefix mass is needed. -/
theorem energy_accumulated (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    (n : ℝ) * (3 / 32 * J P Q t * (t - 2 * tv (P.iid n) (Q.iid n))) ≤
      t * energy P Q t n := by
  induction n with
  | zero => simp [energy_zero P Q ht]
  | succ n ih =>
    have hj := mul_nonneg (show (0 : ℝ) ≤ 3 / 32 by norm_num) (J_nonneg P Q ht)
    have h := mul_le_mul_of_nonneg_left
      (show t - 2 * tv (P.iid (n + 1)) (Q.iid (n + 1)) ≤
        t - 2 * tv (P.iid n) (Q.iid n) by linarith only [tv_step P Q n]) hj
    rw [Nat.cast_succ]
    linarith only [ih, energy_step P Q ht ht' n, h,
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- A quantitative bound for every sample size, including zero. -/
theorem product_tv (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    3 / 32 * ((n : ℝ) * J P Q t) * (t - 2 * tv (P.iid n) (Q.iid n)) ≤
      t ^ 2 * tv (P.iid n) (Q.iid n) := by
  linarith only [energy_accumulated P Q ht ht' n,
    mul_le_mul_of_nonneg_left (energy_le P Q ht n) ht]

/-- The two numerical alternatives used in the manuscript. -/
theorem product_dichotomy (ht : 0 < t) (ht' : t ≤ 1) (n : ℕ) :
    t / 4 ≤ tv (P.iid n) (Q.iid n) ∨
      3 * (n : ℝ) * J P Q t / 64 ≤ t * tv (P.iid n) (Q.iid n) := by
  rcases le_total (t / 4) (tv (P.iid n) (Q.iid n)) with h | h
  · exact Or.inl h
  right
  have hgap : t / 2 ≤ t - 2 * tv (P.iid n) (Q.iid n) := by linarith
  have hj := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (J_nonneg P Q ht.le)
  apply le_of_mul_le_mul_left _ ht
  linarith only [product_tv P Q ht.le ht' n, mul_le_mul_of_nonneg_left hgap hj]

/-- Solving the affine bound at n J ≥ t² improves the constant to 3/38. -/
theorem product_resolution (ht : 0 < t) (ht' : t ≤ 1) (n : ℕ)
    (hn : t ^ 2 ≤ (n : ℝ) * J P Q t) :
    3 * t / 38 ≤ tv (P.iid n) (Q.iid n) := by
  rcases le_total 0 (t - 2 * tv (P.iid n) (Q.iid n)) with h | h
  · apply le_of_mul_le_mul_left _ (pow_pos ht 2)
    linarith only [product_tv P Q ht.le ht' n, mul_le_mul_of_nonneg_right hn h]
  linarith

/-! ## Zero information and the two choices of experiment -/

theorem J_zero_iff (ht : 0 < t) :
    J P Q t = 0 ↔ ∀ y, P y = Q y := by
  constructor
  · intro h y
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun z =>
        mid P Q z * (|bias P Q z| * min |bias P Q z| t))
      (fun z _ => mul_nonneg ((mid P Q).nonneg z)
        (mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) ht.le)))).mp h y (Finset.mem_univ y)
    by_contra hne
    have hs : 0 < P y + Q y := by
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith [P.nonneg y, Q.nonneg y]
    have hm : 0 < mid P Q y := div_pos hs (by norm_num)
    have hb : 0 < |bias P Q y| :=
      abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hne) hs.ne')
    exact (mul_pos hm (mul_pos hb (lt_min hb ht))).ne' hzero
  · intro h
    simp [J, Law.expect, bias, h]

theorem tv_one : tv (P.iid 1) (Q.iid 1) = tv P Q := by
  rw [tv_eq, tv_eq, tower P Q 0 abs]
  simp only [Law.expect, predict, prior_zero, update, zero_add, zero_mul, add_zero, div_one,
    mul_one]
  rw [← Finset.sum_mul, (mid (P.iid 0) (Q.iid 0)).total, one_mul]

/-- With probability r make the draw. Otherwise output a fresh common symbol. -/
def Law.thin (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : Law (Option α) where
  mass
    | none => 1 - r
    | some y => r * P y
  nonneg
    | none => sub_nonneg.mpr hr'
    | some y => mul_nonneg hr (P.nonneg y)
  total := by
    rw [Fintype.sum_option]
    change 1 - r + ∑ y, r * P y = 1
    rw [← Finset.mul_sum, P.total]
    ring

theorem thin_tv {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    tv (P.thin r hr hr') (Q.thin r hr hr') = r * tv P Q := by
  unfold tv
  rw [Fintype.sum_option, Finset.mul_sum]
  change |1 - r - (1 - r)| / 2 + ∑ y, |r * P y - r * Q y| / 2 = _
  rw [sub_self, abs_zero, zero_div, zero_add]
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_sub, abs_mul, abs_of_nonneg hr, mul_div_assoc]

theorem thin_resolution (ht : 0 < t) (h : t ^ 2 ≤ J P Q t) :
    ∃ (hr : 0 ≤ t ^ 2 / J P Q t) (hr' : t ^ 2 / J P Q t ≤ 1),
      t ≤ tv (P.thin _ hr hr') (Q.thin _ hr hr') := by
  have hj := (pow_pos ht 2).trans_le h
  refine ⟨div_nonneg (sq_nonneg _) hj.le, (div_le_one hj).mpr h, ?_⟩
  rw [thin_tv, div_mul_eq_mul_div, le_div_iff hj]
  linarith only [mul_le_mul_of_nonneg_left (J_le P Q t) ht.le]

theorem ceil_resolution (ht : 0 < t) (ht' : t ≤ 1)
    (hj : 0 < J P Q t) (h : J P Q t ≤ t ^ 2) :
    let n := ⌈t ^ 2 / J P Q t⌉₊
    (n : ℝ) ≤ 2 * t ^ 2 / J P Q t ∧
      3 * t / 38 ≤ tv (P.iid n) (Q.iid n) := by
  intro n
  constructor
  · have h₁ : 1 ≤ t ^ 2 / J P Q t := (one_le_div hj).mpr h
    have h₂ : (n : ℝ) < t ^ 2 / J P Q t + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [mul_div_assoc]
    linarith
  · exact product_resolution P Q ht ht' n ((div_le_iff hj).mp (Nat.le_ceil _))

/-! ## Cost accounting

The function g can be the conditional mean cost given the output, on one
fixed input. The proof requires no independence of the output and its cost.
-/

def batchCost (g : α → ℝ) {n : ℕ} (x : Fin n → α) : ℝ := ∑ i, g (x i)

theorem iid_cost (g : α → ℝ) (n : ℕ) :
    (P.iid n).expect (batchCost g) = (n : ℝ) * P.expect g := by
  induction n with
  | zero => simp [Law.expect, batchCost]
  | succ n ih =>
    have h : (P.iid (n + 1)).expect (batchCost g) =
        (P.iid n).expect (batchCost g) + P.expect g := by
      conv_rhs => rhs; rw [← (P.iid n).const (P.expect g)]
      unfold Law.expect
      rw [sum_append, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      have hc (y : α) : batchCost g (append x y) = batchCost g x + g y := by
        unfold batchCost append
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
      dsimp only
      simp only [iid_append, hc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, P.total, mul_one, one_mul, mul_assoc]
    rw [h, ih, Nat.cast_succ, add_mul, one_mul]

def optionalCost (g : α → ℝ) : Option α → ℝ
  | none => 0
  | some y => g y

theorem thin_cost (g : α → ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (P.thin r hr hr').expect (optionalCost g) = r * P.expect g := by
  unfold Law.expect
  rw [Fintype.sum_option]
  change (1 - r) * 0 + ∑ y, r * P y * g y = _
  simp only [mul_zero, zero_add, mul_assoc, Finset.mul_sum]

/-- One plan, selected from the two rows before the hidden sign is known.
The common symbol has probability zero in the repetition case. -/
theorem choose_plan (ht : 0 < t) (ht' : t ≤ 1) (hj : 0 < J P Q t) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1),
      r * (n : ℝ) ≤ 2 * t ^ 2 / J P Q t ∧
      3 * t / 38 ≤ tv ((P.iid n).thin r hr hr') ((Q.iid n).thin r hr hr') := by
  rcases le_total (t ^ 2) (J P Q t) with h | h
  · obtain ⟨h₀, h₁, hv⟩ := thin_resolution P Q ht h
    refine ⟨1, t ^ 2 / J P Q t, h₀, h₁, ?_, ?_⟩
    · rw [Nat.cast_one, mul_one, mul_div_assoc]
      linarith
    · rw [thin_tv, tv_one]
      rw [thin_tv] at hv
      linarith
  · obtain ⟨hn, hv⟩ := ceil_resolution P Q ht ht' hj h
    refine ⟨⌈t ^ 2 / J P Q t⌉₊, 1, zero_le_one, le_rfl, ?_, ?_⟩
    · rwa [one_mul]
    · rwa [thin_tv, one_mul]

/-- The manuscript's resolution and expected cost bounds. The cost guarantee
holds simultaneously for all per-input rows R with mean draw cost at most C. -/
theorem resolution (ht : 0 < t) (ht' : t ≤ 1) (hj : 0 < J P Q t)
    {C : ℝ} (hc : 0 ≤ C) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1),
      t / 32 ≤ tv ((P.iid n).thin r hr hr') ((Q.iid n).thin r hr hr') ∧
      ∀ (R : Law α) (g : α → ℝ), R.expect g ≤ C →
        ((R.iid n).thin r hr hr').expect (optionalCost (batchCost g)) ≤
          2 * C * t ^ 2 / J P Q t := by
  obtain ⟨n, r, hr, hr', hn, hv⟩ := choose_plan P Q ht ht' hj
  refine ⟨n, r, hr, hr', by linarith only [ht, hv], ?_⟩
  intro R g hg
  rw [thin_cost, iid_cost, ← mul_assoc]
  calc
    _ ≤ r * (n : ℝ) * C := mul_le_mul_of_nonneg_left hg (mul_nonneg hr (Nat.cast_nonneg _))
    _ ≤ 2 * t ^ 2 / J P Q t * C := mul_le_mul_of_nonneg_right hn hc
    _ = _ := by ring

/-! ## Stress test of the independence hypothesis

A deterministic function of a single observation cannot increase TV. Applying
this to a constant vector gives correct one-coordinate laws at every index,
even though the claimed resolution can fail at arbitrarily large lengths.
-/

section Replay
open scoped Classical
variable {β : Type*} [Fintype β]

def Law.map (f : α → β) : Law β where
  mass z := ∑ y, if f y = z then P y else 0
  nonneg z := Finset.sum_nonneg fun y _ => by
    split
    · exact P.nonneg y
    · exact le_rfl
  total := by
    rw [Finset.sum_comm]
    simpa using P.total

theorem map_expect (f : α → β) (g : β → ℝ) :
    (P.map f).expect g = P.expect (fun y => g (f y)) := by
  simp only [Law.expect, Law.map, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem map_tv_le (f : α → β) : tv (P.map f) (Q.map f) ≤ tv P Q := by
  unfold tv Law.map
  calc
    _ ≤ ∑ z : β, ∑ y, if f y = z then |P y - Q y| / 2 else 0 := by
      apply Finset.sum_le_sum
      intro z _
      rw [← Finset.sum_sub_distrib]
      apply le_trans (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
        (by norm_num : (0 : ℝ) ≤ 2))
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro y _
      by_cases h : f y = z <;> simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp

def Law.replay (n : ℕ) : Law (Fin n → α) := P.map (fun y _ => y)

theorem replay_marginal {n : ℕ} (i : Fin n) (g : α → ℝ) :
    (P.replay n).expect (fun x => g (x i)) = P.expect g :=
  map_expect P (fun y _ => y) (fun x => g (x i))

def coin (s : Bool) : Law Bool where
  mass y := if y = s then 65 / 128 else 63 / 128
  nonneg y := by by_cases h : y = s <;> norm_num [h]
  total := by cases s <;> norm_num [Fintype.sum_bool]

theorem coin_values :
    tv (coin true) (coin false) = 1 / 64 ∧ J (coin true) (coin false) 1 = 1 / 4096 := by
  norm_num [tv, J, Law.expect, coin, mid, bias, Fintype.sum_bool, min_def, abs_eq_max_neg]

/-- Even when n J ≥ 1 at t = 1, replaying one draw fails to reach TV 1/32. -/
theorem replay_failure (n : ℕ) (hn : 4096 ≤ n) :
    1 ≤ (n : ℝ) * J (coin true) (coin false) 1 ∧
    (∀ (s : Bool) (i : Fin n) (g : Bool → ℝ),
      ((coin s).replay n).expect (fun x => g (x i)) = (coin s).expect g) ∧
    tv ((coin true).replay n) ((coin false).replay n) < 1 / 32 := by
  refine ⟨?_, fun s i g => replay_marginal (coin s) i g, ?_⟩
  · rw [coin_values.2]
    have : (4096 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · apply lt_of_le_of_lt (map_tv_le (coin true) (coin false) (fun y (_ : Fin n) => y))
    rw [coin_values.1]
    norm_num

end Replay

#print axioms replay_failure
#print axioms martingale
#print axioms phi_max
#print axioms phi_convex
#print axioms phi_increment
#print axioms increment_formula
#print axioms increment_bounds
#print axioms weighted_gain
#print axioms expected_drift
#print axioms posterior_append
#print axioms tower
#print axioms product_tv
#print axioms product_dichotomy
#print axioms product_resolution
#print axioms J_zero_iff
#print axioms thin_resolution
#print axioms ceil_resolution
#print axioms choose_plan
#print axioms resolution

end MXDrift
