import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The kink fee for finite binary-state experiments

The inputs are signed posterior means in [-1,1]. The factor 1 + x*y converts
fair mass into predictive mass. All sums and inequalities are over the reals.
-/

open scoped BigOperators
noncomputable section
namespace KinkFee

/-- The potential in §1. -/
def phi (b x : ℝ) : ℝ := |x| + 2 / (1 - b ^ 2) * max (|x| - b) 0

/-- Bayes update for a fresh letter with fair-prior posterior mean y.
The value on a null event is immaterial. -/
def update (x y : ℝ) : ℝ := (x + y) / (1 + x * y)

variable {b x y : ℝ}

private lemma gap_pos (hb : 0 < b) (ht : b < 1) : 0 < 1 - b ^ 2 := by
  nlinarith only [mul_pos (sub_pos.mpr ht) (show 0 < 1 + b by linarith)]

/-- Both row likelihoods (1 ± x)(1 ± y) are nonnegative. -/
theorem numerator_le (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x + y| ≤ 1 + x * y := by
  obtain ⟨lx, ux⟩ := abs_le.mp hx
  obtain ⟨ly, uy⟩ := abs_le.mp hy
  apply abs_le.mpr
  constructor
  · linarith only [mul_nonneg (show 0 ≤ 1 + x by linarith) (show 0 ≤ 1 + y by linarith)]
  · linarith only [mul_nonneg (sub_nonneg.mpr ux) (sub_nonneg.mpr uy)]

theorem factor_nonneg (hx : |x| ≤ 1) (hy : |y| ≤ 1) : 0 ≤ 1 + x * y :=
  (abs_nonneg _).trans (numerator_le hx hy)

theorem update_bound (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |update x y| ≤ 1 := by
  rcases (factor_nonneg hx hy).eq_or_lt with h | h
  · simp [update, ← h]
  rw [update, abs_div, abs_of_pos h, div_le_iff h, one_mul]
  exact numerator_le hx hy

theorem null_letter (b : ℝ) (h : x * y = -1) : (1 + x * y) * phi b (update x y) = 0 := by
  rw [h, show (1 : ℝ) + -1 = 0 by norm_num, zero_mul]

/-- Eliminate the quotient without dropping the two null corners. -/
theorem weighted_phi (b : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (1 + x * y) * phi b (update x y) =
      |x + y| + 2 / (1 - b ^ 2) * max (|x + y| - b * (1 + x * y)) 0 := by
  have hd := factor_nonneg hx hy
  have he : (1 + x * y) * |update x y| = |x + y| := by
    rcases hd.eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact le_antisymm (abs_nonneg _) ((numerator_le hx hy).trans h.ge)
    rw [update, abs_div, abs_of_pos h, mul_div_cancel₀ _ h.ne']
  rw [phi, mul_add, he, mul_left_comm (1 + x * y), mul_max_of_nonneg _ _ hd,
      mul_sub, he, mul_zero, mul_comm (1 + x * y) b]

/-- Multiply through by b(1-b²). This is the only conversion of the
pointwise inequality to polynomial form. -/
private lemma of_scaled (hb : 0 < b) (ht : b < 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : b * (1 - b ^ 2) * |x + y| + 2 * b * max (|x + y| - b * (1 + x * y)) 0 ≤
      b * (1 - b ^ 2) * (|x| + |y|) + 2 * b * (max (|x| - b) 0 + max (|y| - b) 0) +
        2 * (1 - b ^ 2) * (x * y)) :
    (1 + x * y) * phi b (update x y) ≤ phi b x + phi b y + 2 / b * (x * y) := by
  have hd := gap_pos hb ht
  rw [weighted_phi b hx hy, phi, phi]
  apply le_of_mul_le_mul_left _ (mul_pos hb hd)
  have hA : b * (1 - b ^ 2) * (2 / (1 - b ^ 2)) = 2 * b := by
    rw [mul_assoc, mul_div_cancel₀ _ hd.ne', mul_comm]
  have hB : b * (1 - b ^ 2) * (2 / b) = 2 * (1 - b ^ 2) := by
    rw [mul_comm b, mul_assoc, mul_div_cancel₀ _ hb.ne', mul_comm]
  simp only [mul_add, ← mul_assoc, hA, hB] at h ⊢
  linarith only [h]

/-- Same signs. The excess after subtracting (1-b²)uw is controlled by
(u-b)(b-w). Only the larger old hinge is needed. -/
private lemma aligned {u w : ℝ} (hb : 0 < b) (ht : b < 1)
    (hw : 0 ≤ w) (ho : w ≤ u) :
    b * max (u + w - b * (1 + u * w)) 0 ≤ b * max (u - b) 0 + (1 - b ^ 2) * (u * w) := by
  have hp := le_max_right (u - b) (0 : ℝ)
  rw [mul_max_of_nonneg _ _ hb.le, mul_zero]
  apply max_le
  · have h : (u - b) * (b - w) ≤ max (u - b) 0 * b := by
      rcases le_total w b with h | h
      · exact mul_le_mul (le_max_left _ _) (sub_le_self b hw) (sub_nonneg.mpr h) hp
      · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h.trans ho))
          (sub_nonpos.mpr h)).trans (mul_nonneg hp hb.le)
    linarith only [h]
  · exact add_nonneg (mul_nonneg hb.le hp)
      (mul_nonneg (gap_pos hb ht).le (mul_nonneg (hw.trans ho) hw))

/-- Opposite signs. The two branches of the new hinge use respectively
u ≤ 2b-b³ and (1-b²)w ≤ b. Neither divides by w or by the new mass. -/
private lemma opposed {u w : ℝ} (hb : 0 < b) (ht : b < 1) (hk : 1 ≤ b ^ 2 + b)
    (hw : 0 ≤ w) (ho : w ≤ u) (hu : u ≤ 1) :
    b * max (u - w - b * (1 - u * w)) 0 ≤ b * max (u - b) 0 - (1 - b ^ 2) * w * (u - b) := by
  rw [mul_max_of_nonneg _ _ hb.le, mul_zero]
  apply max_le
  · have h : (1 - b ^ 2) * (u - b) ≤ b * (1 - b * u) := by
      linarith only [hu, mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hk)]
    linarith only [mul_le_mul_of_nonneg_left h hw,
      mul_le_mul_of_nonneg_left (le_max_left (u - b) 0) hb.le]
  · have hd := (gap_pos hb ht).le
    have hl : (1 - b ^ 2) * w ≤ b :=
      (mul_le_of_le_one_right hd (ho.trans hu)).trans (by linarith only [hk])
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (le_max_left (u - b) 0)
      (mul_nonneg hd hw)).trans (mul_le_mul_of_nonneg_right hl (le_max_right _ _)))

private lemma ordered_bound (hb : 0 < b) (ht : b < 1) (hk : 1 ≤ b ^ 2 + b)
    (hx : |x| ≤ 1) (ho : |y| ≤ |x|) :
    (1 + x * y) * phi b (update x y) ≤ phi b x + phi b y + 2 / b * (x * y) := by
  apply of_scaled hb ht hx (ho.trans hx)
  have spare := mul_nonneg hb.le (le_max_right (|y| - b) 0)
  rcases le_total 0 (x * y) with h | h
  · have hp : x * y = |x| * |y| := (abs_of_nonneg h).symm.trans (abs_mul x y)
    have hs : |x + y| = |x| + |y| := by
      apply (sq_eq_sq (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
      linarith only [hp, sq_abs (x + y), sq_abs x, sq_abs y]
    rw [hs, hp]
    linarith only [aligned hb ht (abs_nonneg y) ho, spare]
  · have hp : x * y = -(|x| * |y|) := by rw [← abs_mul, abs_of_nonpos h, neg_neg]
    have hs : |x + y| = |x| - |y| := by
      apply (sq_eq_sq (abs_nonneg _) (sub_nonneg.mpr ho)).mp
      linarith only [hp, sq_abs (x + y), sq_abs x, sq_abs y]
    rw [hs, hp, ← sub_eq_add_neg 1 (|x| * |y|)]
    linarith only [opposed hb ht hk (abs_nonneg y) ho hx, spare]

/-- Equation (1) on the entire closed square. -/
theorem pointwise (hb : 0 < b) (ht : b < 1) (hk : 1 ≤ b ^ 2 + b)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (1 + x * y) * phi b (update x y) ≤ phi b x + phi b y + 2 / b * (x * y) := by
  rcases le_total |y| |x| with h | h
  · exact ordered_bound hb ht hk hx h
  · rw [show update x y = update y x by rw [update, update, add_comm x, mul_comm x],
        mul_comm x, add_comm (phi b x)]
    exact ordered_bound hb ht hk hy h

@[simp] theorem phi_neg (b x : ℝ) : phi b (-x) = phi b x := by simp [phi]

theorem phi_at_kink (hb : 0 < b) : phi b b = b := by
  simp [phi, abs_of_pos hb]

theorem phi_zero (hb : 0 < b) : phi b 0 = 0 := by
  simp [phi, max_eq_right (neg_nonpos.mpr hb.le)]

theorem phi_one (hb : 0 < b) (ht : b < 1) : phi b 1 = 1 + 2 / (1 + b) := by
  rw [phi, abs_one, max_eq_left (sub_nonneg.mpr ht.le)]
  have h := gap_pos hb ht
  field_simp
  ring

/-- At the null corner the test in the prose gives a weaker condition.
In particular b = 1/2 passes this test but fails equation (1) globally. -/
theorem corner_iff (hb : 0 < b) (ht : b < 1) :
    ((1 + 1 * (-1 : ℝ)) * phi b (update 1 (-1)) ≤
      phi b 1 + phi b (-1) + 2 / b * (1 * (-1))) ↔ 1 ≤ b ^ 2 + 2 * b := by
  rw [null_letter b (by norm_num : (1 : ℝ) * (-1) = -1), phi_neg, phi_one hb ht]
  have hp : 0 < 1 + b := by linarith
  have h₁ : b * (1 + b) * (2 / (1 + b)) = 2 * b := by
    rw [mul_assoc, mul_div_cancel₀ _ hp.ne', mul_comm]
  have h₂ : b * (1 + b) * (2 / b) = 2 * (1 + b) := by
    rw [mul_comm b, mul_assoc, mul_div_cancel₀ _ hb.ne', mul_comm]
  rw [← mul_le_mul_left (mul_pos hb hp)]
  simp only [mul_add (b * (1 + b)), ← mul_assoc (b * (1 + b)), h₁, h₂]
  constructor <;> intro h <;> linarith only [h]

/-- Test (1) at (1,-b). This letter has positive predictive mass. -/
theorem pointwise_iff (hb : 0 < b) (ht : b < 1) :
    (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      (1 + x * y) * phi b (update x y) ≤ phi b x + phi b y + 2 / b * (x * y)) ↔
      1 ≤ b ^ 2 + b := by
  refine ⟨fun h => ?_, fun hk _ _ hx hy => pointwise hb ht hk hx hy⟩
  have hu : update 1 (-b) = 1 := by
    rw [update, one_mul, div_self (show 1 + -b ≠ 0 by linarith)]
  have h' := h 1 (-b) (by simp) (by rw [abs_neg, abs_of_pos hb]; exact ht.le)
  rw [hu, phi_neg, phi_at_kink hb, phi_one hb ht, one_mul, mul_neg, div_mul_cancel₀ _ hb.ne'] at h'
  have hp : 0 < 1 + b := by linarith
  have hm := mul_le_mul_of_nonneg_left h' hp.le
  have hA : (1 + b) * (1 + 2 / (1 + b)) = (1 + b) + 2 := by
    rw [mul_add (1 + b), mul_one, mul_div_cancel₀ _ hp.ne']
  rw [mul_left_comm (1 + b), hA, mul_add (1 + b), mul_add (1 + b), hA] at hm
  linarith only [hm]

theorem corner_insufficient :
    let b : ℝ := 1 / 2
    (1 + 1 * (-1 : ℝ)) * phi b (update 1 (-1)) ≤ phi b 1 + phi b (-1) + 2 / b * (1 * (-1)) ∧
    ¬ (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
        (1 + x * y) * phi b (update x y) ≤ phi b x + phi b y + 2 / b * (x * y)) := by
  let b : ℝ := 1 / 2
  have hb : 0 < b := by norm_num [b]
  have ht : b < 1 := by norm_num [b]
  exact ⟨(corner_iff hb ht).mpr (by norm_num [b]),
    fun h => (by norm_num [b] : ¬ 1 ≤ b ^ 2 + b) ((pointwise_iff hb ht).mp h)⟩

/-! ## Finite experiments and predictive mass -/

/-- Finite-sum form of (1). The input weights may have arbitrary total mass
and first moment. The last term records precisely what centering cancels. -/
theorem finite_bound {α : Type*} (s : Finset α) (a y : α → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hy : ∀ i ∈ s, |y i| ≤ 1)
    (hb : 0 < b) (ht : b < 1) (hk : 1 ≤ b ^ 2 + b) (hx : |x| ≤ 1) :
    (∑ i ∈ s, a i * (1 + x * y i) * phi b (update x (y i))) ≤
      (∑ i ∈ s, a i) * phi b x + (∑ i ∈ s, a i * phi b (y i)) +
      (2 / b * x) * (∑ i ∈ s, a i * y i) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (pointwise hb ht hk hx (hy i hi)) (ha i hi)).trans ?_
  exact le_of_eq (by ring)

/-- A finite fair-prior experiment. Zero-mass and repeated letters are allowed. -/
structure Experiment (ι : Type*) [Fintype ι] where
  mass : ι → ℝ
  post : ι → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  bound : ∀ i, |post i| ≤ 1
  total : ∑ i, mass i = 1
  center : ∑ i, mass i * post i = 0

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Experiment

variable (E : Experiment ι)

/-- Conditional probabilities in the two hidden states (s = ±1).
For a general s in [-1,1], these are the predictive masses at mean s. -/
def predict (s : ℝ) (i : ι) : ℝ := E.mass i * (1 + s * E.post i)

theorem predict_nonneg (hx : |x| ≤ 1) (i : ι) : 0 ≤ E.predict x i :=
  mul_nonneg (E.nonneg i) (factor_nonneg hx (E.bound i))

theorem predict_total (x : ℝ) : ∑ i, E.predict x i = 1 := by
  simp only [predict, mul_add, mul_one, mul_left_comm (E.mass _) x,
    Finset.sum_add_distrib, ← Finset.mul_sum, E.total, E.center, mul_zero, add_zero]

/-- Mixture of the two actual rows with prior probabilities (1±x)/2. -/
theorem predict_mixture (x : ℝ) (i : ι) :
    E.predict x i = (1 + x) / 2 * E.predict 1 i + (1 - x) / 2 * E.predict (-1) i := by
  unfold predict
  ring

/-- The Bayes numerator identity, including letters with probability zero. -/
theorem predict_update (hx : |x| ≤ 1) (i : ι) :
    E.predict x i * update x (E.post i) = E.mass i * (x + E.post i) := by
  unfold predict update
  rw [mul_assoc]
  rcases (factor_nonneg hx (E.bound i)).eq_or_lt with h | h
  · have hz := abs_eq_zero.mp (le_antisymm ((numerator_le hx (E.bound i)).trans h.ge)
      (abs_nonneg _))
    rw [hz, zero_div, mul_zero]
  rw [mul_div_cancel₀ _ h.ne']

theorem posterior_mean (hx : |x| ≤ 1) :
    ∑ i, E.predict x i * update x (E.post i) = x := by
  simp only [E.predict_update hx, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, E.total, E.center, one_mul, add_zero]

/-- P, billed under the fair prior. -/
def charge (b : ℝ) : ℝ := ∑ i, E.mass i * phi b (E.post i)

/-- Fair mean absolute posterior, the total variation of the two rows. -/
def variation : ℝ := ∑ i, E.mass i * |E.post i|

theorem variation_rows :
    (∑ i, |E.predict 1 i - E.predict (-1) i|) / 2 = E.variation := by
  rw [variation, div_eq_iff (by norm_num : (2:ℝ) ≠ 0), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show E.predict 1 i - E.predict (-1) i = E.mass i * E.post i * 2 by
        unfold predict; ring, abs_mul, abs_mul, abs_of_nonneg (E.nonneg i)]
  norm_num

/-- Expected increase in potential from one fresh experiment, with the
bilinear correction cancelled solely by centering of the fair law. -/
theorem one_step (hb : 0 < b) (ht : b < 1) (hk : 1 ≤ b ^ 2 + b) (hx : |x| ≤ 1) :
    (∑ i, E.predict x i * phi b (update x (E.post i))) ≤ phi b x + E.charge b := by
  have h := finite_bound Finset.univ E.mass E.post (fun i _ => E.nonneg i)
    (fun i _ => E.bound i) hb ht hk hx
  rw [E.total, E.center, one_mul, mul_zero, add_zero] at h
  exact h

/-- Two independent experiments given the same state. The first mass is
fair and the second is predictive, so their fair letters need not be independent. -/
def product (F : Experiment κ) : Experiment (ι × κ) where
  mass p := E.mass p.1 * F.predict (E.post p.1) p.2
  post p := update (E.post p.1) (F.post p.2)
  nonneg p := mul_nonneg (E.nonneg _) (F.predict_nonneg (E.bound _) _)
  bound p := update_bound (E.bound _) (F.bound _)
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, predict_total, mul_one, E.total]
  center := by
    rw [Fintype.sum_prod_type, ← E.center]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_assoc, ← Finset.mul_sum, F.posterior_mean (E.bound i)]

/-- Check conditional independence from the rows themselves. -/
theorem product_rows (F : Experiment κ) (s : ℝ) (hs : |s| = 1) (i : ι) (j : κ) :
    (E.product F).predict s (i,j) = E.predict s i * F.predict s j := by
  have hs₂ : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  change E.mass i * F.predict (E.post i) j * (1 + s * update (E.post i) (F.post j)) = _
  rw [mul_assoc, mul_add, mul_one, mul_left_comm (F.predict _ _) s,
    F.predict_update (E.bound i)]
  unfold predict
  linarith only [congrArg (fun t => E.mass i * F.mass j * E.post i * F.post j * t) hs₂]

theorem product_bound (F : Experiment κ)
    (hb : 0 < b) (ht : b < 1) (hk : 1 ≤ b ^ 2 + b) :
    (E.product F).charge b ≤ E.charge b + F.charge b := by
  unfold charge
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, E.mass i * (phi b (E.post i) + F.charge b) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [product, mul_assoc, Finset.mul_sum] using
        mul_le_mul_of_nonneg_left (F.one_step hb ht hk (E.bound i)) (E.nonneg i)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, E.total, one_mul, charge]

end Experiment

/-- The two equally likely letters with posterior means ±b. -/
def binary (b : ℝ) (hb : 0 < b) (ht : b < 1) : Experiment Bool where
  mass _ := 1 / 2
  post i := if i then b else -b
  nonneg _ := by norm_num
  bound i := by cases i <;> simpa [abs_of_pos hb] using ht.le
  total := by norm_num [Fintype.sum_bool]
  center := by simp [Fintype.sum_bool]

theorem binary_charge (hb : 0 < b) (ht : b < 1) : (binary b hb ht).charge b = b := by
  simp only [Experiment.charge, Fintype.sum_bool, binary, if_true, Bool.false_eq_true,
    if_false, phi_neg, phi_at_kink hb]
  ring

theorem binary_variation (hb : 0 < b) (ht : b < 1) : (binary b hb ht).variation = b := by
  simp [Experiment.variation, Fintype.sum_bool, binary, abs_of_pos hb]
  ring

/-- The law of the two-copy posterior, tested against any real function.
The two agreement signs each have mass (1+b²)/4. -/
theorem binary_pair_law (hb : 0 < b) (ht : b < 1) (f : ℝ → ℝ) :
    let E := binary b hb ht
    let P := E.product E
    let c := 2 * b / (1 + b ^ 2)
    ∑ p, P.mass p * f (P.post p) =
      (1 + b ^ 2) / 4 * (f c + f (-c)) + (1 - b ^ 2) / 2 * f 0 := by
  have h₁ : update b b = 2 * b / (1 + b ^ 2) := by rw [update, two_mul, sq]
  have h₂ : update (-b) (-b) = -(2 * b / (1 + b ^ 2)) := by
    rw [update, ← neg_add, neg_mul_neg, neg_div, ← two_mul, ← sq]
  have h₃ : update b (-b) = 0 := by simp [update]
  have h₄ : update (-b) b = 0 := by simp [update]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Experiment.product, Experiment.predict,
    binary, if_true, Bool.false_eq_true, if_false, h₁, h₂, h₃, h₄]
  ring

/-- The agreement posterior is above the kink. Its weighted hinge is b(1-b²). -/
theorem agreement_charge (hb : 0 < b) (ht : b < 1) :
    (1 + b ^ 2) * phi b (2 * b / (1 + b ^ 2)) / 2 = 2 * b := by
  have hx : |b| ≤ 1 := by rw [abs_of_pos hb]; exact ht.le
  have hd := gap_pos hb ht
  have h := weighted_phi b hx hx
  rw [update, ← two_mul, ← sq, abs_of_pos (mul_pos (by norm_num) hb),
    show 2 * b - b * (1 + b ^ 2) = b * (1 - b ^ 2) by ring, max_eq_left (mul_pos hb hd).le,
    mul_left_comm (2 / (1 - b ^ 2)), div_mul_cancel₀ _ hd.ne'] at h
  rw [h]
  ring

/-- Equation (2), obtained by evaluating the conditional product law.
The equalities hold even below the threshold for the global inequality. -/
theorem binary_twice (hb : 0 < b) (ht : b < 1) :
    let E := binary b hb ht
    E.charge b = b ∧ (E.product E).charge b = (1 + b ^ 2) * phi b (2 * b / (1 + b ^ 2)) / 2 ∧
    (E.product E).charge b = 2 * b ∧ (E.product E).charge b = 2 * E.charge b := by
  have h := binary_pair_law hb ht (phi b)
  dsimp only at h ⊢
  rw [phi_neg, phi_zero hb] at h
  have h' : ((binary b hb ht).product (binary b hb ht)).charge b =
      (1 + b ^ 2) * phi b (2 * b / (1 + b ^ 2)) / 2 := by
    rw [Experiment.charge, h]
    ring
  exact ⟨binary_charge hb ht, h', h'.trans (agreement_charge hb ht),
    by rw [h', agreement_charge hb ht, binary_charge hb ht]⟩

theorem binary_twice_variation (hb : 0 < b) (ht : b < 1) :
    let E := binary b hb ht
    E.variation = b ∧ (E.product E).variation = b := by
  have hd : 0 < 1 + b ^ 2 := by linarith [sq_nonneg b]
  have h := binary_pair_law hb ht (fun z => |z|)
  dsimp only at h ⊢
  refine ⟨binary_variation hb ht, ?_⟩
  rw [Experiment.variation, h, abs_neg, abs_of_pos (div_pos (mul_pos (by norm_num) hb) hd),
    abs_zero]
  field_simp
  ring

/-! ## A sharp test inside the four-offer menu of §2 -/

/-- The (-1,b) offer. Its mass at -1 is b/(1+b), as forced by centering. -/
def skew (b : ℝ) (hb : 0 < b) (ht : b < 1) : Experiment Bool where
  mass i := if i then 1 / (1 + b) else b / (1 + b)
  post i := if i then b else -1
  nonneg i := by
    have hp : 0 < 1 + b := by linarith
    cases i
    · exact (div_pos hb hp).le
    · exact (div_pos one_pos hp).le
  bound i := by
    cases i
    · simp
    · simpa [abs_of_pos hb] using ht.le
  total := by
    have hp : 0 < 1 + b := by linarith
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, ← add_div,
      div_self hp.ne']
  center := by
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    ring

/-- At the reachable prior x=b, the +b letter is tight in (1) and the -1
letter detects exactly the threshold. Averaging does not remove the obstruction. -/
theorem skew_excess (hb : 0 < b) (ht : b < 1) :
    let E := skew b hb ht
    (∑ i, E.predict b i * phi b (update b (E.post i))) - (phi b b + E.charge b) =
      2 * b * (1 - b ^ 2 - b) / (1 + b) ^ 2 := by
  have h₁ : update b b = 2 * b / (1 + b ^ 2) := by rw [update, two_mul, sq]
  have h₂ : update b (-1) = -1 := by
    rw [update, mul_neg_one, div_eq_iff (show 1 + -b ≠ 0 by linarith)]
    ring
  have hc : (1 + b ^ 2) * phi b (2 * b / (1 + b ^ 2)) = 4 * b := by
    linarith only [agreement_charge hb ht]
  simp only [Experiment.predict, Experiment.charge, Fintype.sum_bool, skew, if_true,
    Bool.false_eq_true, if_false, h₁, h₂, phi_at_kink hb, phi_neg, phi_one hb ht]
  rw [← sq, mul_assoc (1 / (1 + b)) (1 + b ^ 2), hc]
  field_simp
  ring

/-- The exact same threshold is necessary for the finite one-step inequality.
A single two-letter offer in §2 suffices to refute any smaller threshold. -/
theorem one_step_iff (hb : 0 < b) (ht : b < 1) :
    (∀ (ι : Type) [Fintype ι] (E : Experiment ι) (x : ℝ), |x| ≤ 1 →
      (∑ i, E.predict x i * phi b (update x (E.post i))) ≤ phi b x + E.charge b) ↔
      1 ≤ b ^ 2 + b := by
  constructor
  · intro h
    have hle := sub_nonpos.mpr (h Bool (skew b hb ht) b (by rw [abs_of_pos hb]; exact ht.le))
    have hp : 0 < 1 + b := by linarith
    rw [skew_excess hb ht, div_le_iff (pow_pos hp 2), zero_mul] at hle
    have hm : 1 - b ^ 2 - b ≤ 0 :=
      le_of_mul_le_mul_left (by rw [mul_zero]; exact hle) (mul_pos (by norm_num : (0:ℝ) < 2) hb)
    linarith only [hm]
  · intro hk ι inst E x hx
    exact E.one_step hb ht hk hx

/-! ## Kernel dependency audit -/

#print axioms numerator_le
#print axioms factor_nonneg
#print axioms update_bound
#print axioms null_letter
#print axioms weighted_phi
#print axioms pointwise
#print axioms phi_neg
#print axioms phi_at_kink
#print axioms phi_zero
#print axioms phi_one
#print axioms pointwise_iff
#print axioms corner_iff
#print axioms corner_insufficient
#print axioms finite_bound
#print axioms Experiment.predict_nonneg
#print axioms Experiment.predict_total
#print axioms Experiment.predict_mixture
#print axioms Experiment.predict_update
#print axioms Experiment.posterior_mean
#print axioms Experiment.one_step
#print axioms Experiment.product_rows
#print axioms Experiment.product_bound
#print axioms Experiment.variation_rows
#print axioms binary_charge
#print axioms binary_variation
#print axioms binary_pair_law
#print axioms agreement_charge
#print axioms binary_twice
#print axioms binary_twice_variation
#print axioms skew_excess
#print axioms one_step_iff

end KinkFee
