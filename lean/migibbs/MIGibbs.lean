import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-!
# A finite Gibbs bound for hints

The indices are arbitrary finite types. A joint probability table determines
both marginals. All logarithms are natural. The only reader estimate used by
`hint_information` is the negative moment in (16) of
`monograph/derivations/hint-information.md`.
-/

noncomputable section

open Finset
open Real (log exp)

namespace MIGibbs

section FiniteSums

variable {ι : Type*} [Fintype ι]

/-- Expectation when `p` is a probability mass function. -/
def mean (p f : ι → ℝ) : ℝ := ∑ i, p i * f i

/-- Relative entropy for laws with `p ≪ q`. Theorems below prove or require
this support condition before using the finite real expression. -/
def klSum (p q : ι → ℝ) : ℝ := mean p fun i => log (p i / q i)

/-- A tangent-line proof of log Jensen. Only atoms of positive mass
need a positive argument. The comparison point can exceed the mean. -/
theorem log_mean_le {p z : ι → ℝ} {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hone : ∑ i, p i = 1)
    (hz : ∀ i, 0 < p i → 0 < z i) (ht : 0 < t) (hm : mean p z ≤ t) :
    mean p (fun i => log (z i)) ≤ log t := by
  have h : (∑ i, (p i * log (z i) - p i * log t)) ≤
      ∑ i, (p i * z i / t - p i) := by
    apply sum_le_sum
    intro i _
    rcases (hp i).eq_or_lt with hi | hi
    · simp [← hi]
    have hl := Real.log_le_sub_one_of_pos (div_pos (hz i hi) ht)
    rw [Real.log_div (hz i hi).ne' ht.ne'] at hl
    simpa only [mul_sub, mul_one, ← mul_div_assoc] using
      mul_le_mul_of_nonneg_left hl (hp i)
  rw [sum_sub_distrib, ← sum_mul, sum_sub_distrib, ← sum_div, hone, one_mul] at h
  have hd : mean p z / t ≤ 1 := (div_le_iff ht).2 (by rwa [one_mul])
  exact sub_nonpos.mp (h.trans (sub_nonpos.mpr hd))

/-- Finite variational bound. The reference weights `q` need not sum to one.
For a zero atom of `p` the tilted mass is discarded by an inequality. -/
theorem gibbs {p q w : ι → ℝ} {B : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hone : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 < p i → 0 < q i)
    (hw : ∀ i, 0 ≤ w i) (hwpos : ∀ i, 0 < p i → 0 < w i)
    (hB : 0 < B) (hm : mean q w ≤ B) :
    mean p (fun i => log (w i)) - log B ≤ klSum p q := by
  let z := fun i => w i / (p i / q i)
  have hz : ∀ i, 0 < p i → 0 < z i :=
    fun i hi => div_pos (hwpos i hi) (div_pos hi (hs i hi))
  have hmz : mean p z ≤ B := by
    refine le_trans ?_ hm
    unfold mean
    apply sum_le_sum
    intro i _
    rcases (hp i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
      exact mul_nonneg (hq i) (hw i)
    · dsimp only [z]
      rw [div_div_eq_mul_div, mul_div_cancel₀ _ hi.ne', mul_comm]
  apply sub_le_comm.mpr
  calc
    _ = mean p (fun i => log (z i)) := by
      unfold klSum mean
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rcases (hp i).eq_or_lt with hi | hi
      · simp [← hi]
      · dsimp only [z]
        rw [Real.log_div (hwpos i hi).ne' (div_pos hi (hs i hi)).ne', mul_sub]
    _ ≤ log B := log_mean_le hp hone hz hB hmz

theorem mean_nonneg_on_support {p f : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 < p i → 0 ≤ f i) :
    0 ≤ mean p f := by
  apply sum_nonneg
  intro i _
  rcases (hp i).eq_or_lt with hi | hi
  · rw [← hi, zero_mul]
  · exact mul_nonneg hi.le (hf i hi)

/-- Jensen for the distortion transform, with the mean calculated
under the same law as the expectation on the left. -/
theorem log_cost_le {p D : ι → ℝ} {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hone : ∑ i, p i = 1)
    (hD : ∀ i, 0 < p i → 0 ≤ D i) (ht : 0 < t) :
    mean p (fun i => log (1 + D i / t)) ≤ log (1 + mean p D / t) := by
  have hpos : ∀ i, 0 < p i → 0 < 1 + D i / t :=
    fun i hi => add_pos_of_pos_of_nonneg one_pos (div_nonneg (hD i hi) ht.le)
  have ht' := add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (mean_nonneg_on_support hp hD) ht.le)
  apply log_mean_le hp hone hpos ht'
  simp only [mean, mul_add, mul_one, ← mul_div_assoc, sum_add_distrib, ← sum_div, hone,
    le_refl]

end FiniteSums

section JointLaw

variable {X : Type*} {Y : Type*} [Fintype X] [Fintype Y]

/-- The prior on inputs, fixed by the joint table. -/
def prior (p : X × Y → ℝ) (x : X) : ℝ := ∑ y, p (x, y)

/-- The marginal law of the signal. -/
def signal (p : X × Y → ℝ) (y : Y) : ℝ := ∑ x, p (x, y)

/-- The independent coupling of the two marginals. -/
def productLaw (p : X × Y → ℝ) (z : X × Y) : ℝ := prior p z.1 * signal p z.2

/-- Mutual information in nats. In particular, the expectation is under
the joint law, while the denominator uses the independent coupling. -/
def mutualInformation (p : X × Y → ℝ) : ℝ := klSum p (productLaw p)

variable {p : X × Y → ℝ}

theorem sum_prior (hone : ∑ z, p z = 1) : ∑ x, prior p x = 1 := by
  rw [Fintype.sum_prod_type] at hone
  exact hone

theorem sum_signal (hone : ∑ z, p z = 1) : ∑ y, signal p y = 1 := by
  rw [Fintype.sum_prod_type_right] at hone
  exact hone

theorem sum_productLaw (hone : ∑ z, p z = 1) : ∑ z, productLaw p z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [productLaw, ← mul_sum, sum_signal hone, mul_one, sum_prior hone]

theorem productLaw_nonneg (hp : ∀ z, 0 ≤ p z) (z : X × Y) :
    0 ≤ productLaw p z :=
  mul_nonneg (sum_nonneg fun y _ => hp (z.1, y)) (sum_nonneg fun x _ => hp (x, z.2))

/-- A positive joint atom has two positive marginals. -/
theorem productLaw_pos (hp : ∀ z, 0 ≤ p z) (z : X × Y) (hz : 0 < p z) :
    0 < productLaw p z := by
  obtain ⟨x, y⟩ := z
  have hx : p (x, y) ≤ prior p x :=
    single_le_sum (f := fun v => p (x, v)) (fun v _ => hp (x, v)) (mem_univ y)
  have hy : p (x, y) ≤ signal p y :=
    single_le_sum (f := fun u => p (u, y)) (fun u _ => hp (u, y)) (mem_univ x)
  exact mul_pos (hz.trans_le hx) (hz.trans_le hy)

/-- Integrate the separate bounds against the signal marginal. Unused
signals impose no constraint on the individual column means. -/
theorem integrate_readers {w : X × Y → ℝ} {B : ℝ}
    (hp : ∀ z, 0 ≤ p z) (hone : ∑ z, p z = 1)
    (hcol : ∀ y, 0 < signal p y → mean (prior p) (fun x => w (x, y)) ≤ B) :
    mean (productLaw p) w ≤ B := by
  calc
    mean (productLaw p) w =
        ∑ y, signal p y * mean (prior p) (fun x => w (x, y)) := by
      unfold mean
      rw [Fintype.sum_prod_type_right]
      apply sum_congr rfl
      intro y _
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      change prior p x * signal p y * w (x, y) = _
      rw [mul_comm (prior p x), mul_assoc]
    _ ≤ ∑ y, signal p y * B := by
      apply sum_le_sum
      intro y _
      have hy : 0 ≤ signal p y := sum_nonneg fun x _ => hp (x, y)
      rcases hy.eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hcol y h) hy
    _ = B := by rw [← sum_mul, sum_signal hone, one_mul]

/-- A reader bound for arbitrary nonnegative scores, positive on the
joint support. No independence of the input and signal is assumed. -/
theorem reader_gibbs {w : X × Y → ℝ} {B : ℝ}
    (hp : ∀ z, 0 ≤ p z) (hone : ∑ z, p z = 1)
    (hw : ∀ z, 0 ≤ w z) (hwpos : ∀ z, 0 < p z → 0 < w z)
    (hB : 0 < B)
    (hcol : ∀ y, 0 < signal p y → mean (prior p) (fun x => w (x, y)) ≤ B) :
    mean p (fun z => log (w z)) - log B ≤ mutualInformation p :=
  gibbs hp hone (productLaw_nonneg hp) (productLaw_pos hp) hw hwpos hB
    (integrate_readers hp hone hcol)

/-- Generic distortion tradeoff. The score may vanish away from the
joint support, including cells of positive product mass. Its entire
prior average must still obey the bound in each used column. -/
theorem distortion_tradeoff {w D : X × Y → ℝ} {a t B : ℝ}
    (hp : ∀ z, 0 ≤ p z) (hone : ∑ z, p z = 1)
    (hD : ∀ z, 0 < p z → 0 ≤ D z) (ht : 0 < t) (ha : 0 ≤ a) (hB : 0 < B)
    (hw : ∀ z, 0 ≤ w z)
    (hscore : ∀ z, 0 < p z → w z = (1 + D z / t) ^ (-a))
    (hcol : ∀ y, 0 < signal p y → mean (prior p) (fun x => w (x, y)) ≤ B) :
    mutualInformation p ≥ log (B⁻¹) - a * mean p (fun z => log (1 + D z / t)) ∧
    log (B⁻¹) - a * mean p (fun z => log (1 + D z / t)) ≥
      log (B⁻¹) - a * log (1 + mean p D / t) := by
  have hbase : ∀ z, 0 < p z → 0 < 1 + D z / t :=
    fun z hz => add_pos_of_pos_of_nonneg one_pos (div_nonneg (hD z hz) ht.le)
  have hwpos : ∀ z, 0 < p z → 0 < w z := by
    intro z hz
    rw [hscore z hz]
    exact Real.rpow_pos_of_pos (hbase z hz) _
  have hlog : mean p (fun z => log (w z)) =
      -a * mean p (fun z => log (1 + D z / t)) := by
    unfold mean
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    rcases (hp z).eq_or_lt with hz | hz
    · simp [← hz]
    · dsimp only
      rw [hscore z hz, Real.log_rpow (hbase z hz), mul_left_comm]
  constructor
  · have hg := reader_gibbs hp hone hw hwpos hB hcol
    rw [hlog, neg_mul, sub_eq_add_neg, add_comm] at hg
    rw [Real.log_inv, sub_eq_add_neg]
    exact hg
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (log_cost_le hp hone hD ht) ha) _

/-- Equations (16) to (17) for finite input and signal alphabets.
Here `C` is the reader-independent constant and `n` may be any positive
real, in particular the real cast of the positive level count. -/
theorem hint_information {D : X × Y → ℝ} {C h s n : ℝ}
    (hp : ∀ z, 0 ≤ p z) (hone : ∑ z, p z = 1) (hD : ∀ z, 0 ≤ D z)
    (hC : 0 < C) (hh : 0 < h) (hs : 0 < s) (hn : 0 < n)
    (h16 : ∀ y, mean (prior p) (fun x => (1 + D (x, y) / h ^ s) ^ (-(2 / s))) ≤
      C * h / n) :
    mutualInformation p ≥ log (n / (C * h)) -
      2 / s * mean p (fun z => log (1 + D z / h ^ s)) ∧
    log (n / (C * h)) - 2 / s * mean p (fun z => log (1 + D z / h ^ s)) ≥
      log (n / (C * h)) - 2 / s * log (1 + mean p D / h ^ s) := by
  have ht := Real.rpow_pos_of_pos hh s
  have ha := div_pos zero_lt_two hs
  have hB := div_pos (mul_pos hC hh) hn
  let w := fun z => (1 + D z / h ^ s) ^ (-(2 / s))
  have hw : ∀ z, 0 ≤ w z :=
    fun z => Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg (hD z) ht.le)) _
  have bound := distortion_tradeoff hp hone (fun z _ => hD z) ht ha.le hB hw
    (fun _ _ => rfl) (fun y _ => h16 y)
  rw [inv_div] at bound
  exact bound

/-- An explicit lower bound on average distortion at a given information
budget in nats, obtained by inverting the two inequalities in (17). -/
theorem information_budget {D : X × Y → ℝ} {C h s n b : ℝ}
    (hp : ∀ z, 0 ≤ p z) (hone : ∑ z, p z = 1) (hD : ∀ z, 0 ≤ D z)
    (hC : 0 < C) (hh : 0 < h) (hs : 0 < s) (hn : 0 < n)
    (h16 : ∀ y, mean (prior p) (fun x => (1 + D (x, y) / h ^ s) ^ (-(2 / s))) ≤
      C * h / n)
    (hb : mutualInformation p ≤ b) :
    h ^ s * (exp ((log (n / (C * h)) - b) / (2 / s)) - 1) ≤ mean p D := by
  obtain ⟨hI, hJ⟩ := hint_information hp hone hD hC hh hs hn h16
  have hR := (hJ.trans hI).trans hb
  have ht := Real.rpow_pos_of_pos hh s
  have ha := div_pos zero_lt_two hs
  have hpos := add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (mean_nonneg_on_support hp (fun z _ => hD z)) ht.le)
  have hExp : exp ((log (n / (C * h)) - b) / (2 / s)) ≤ 1 + mean p D / h ^ s := by
    apply (Real.le_log_iff_exp_le hpos).mp
    rw [div_le_iff ha, mul_comm (log _)]
    exact sub_le_comm.mp hR
  rw [mul_comm, ← le_div_iff ht, sub_le_iff_le_add, add_comm]
  exact hExp

end JointLaw

/-- Regression check for cancellation off the support. With a diagonal
joint law and a strictly positive constant score, replacing the upper
bound on the tilted mean in `gibbs` by an equality would be false. -/
theorem sparse_tilt_gap :
    ∃ p : Bool × Bool → ℝ, (∀ z, 0 ≤ p z) ∧ (∑ z, p z) = 1 ∧
      mean p (fun z => (1 / 2) / (p z / productLaw p z)) = 1 / 4 ∧
      mean (productLaw p) (fun _ => 1 / 2) = 1 / 2 := by
  let p : Bool × Bool → ℝ := fun z => if z.1 = z.2 then 1 / 2 else 0
  refine ⟨p, ?_, ?_⟩
  · intro z
    dsimp only [p]
    split <;> norm_num
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, mean, productLaw, prior, signal, p]

#print axioms log_mean_le
#print axioms gibbs
#print axioms sum_productLaw
#print axioms reader_gibbs
#print axioms distortion_tradeoff
#print axioms hint_information
#print axioms information_budget
#print axioms sparse_tilt_gap

end MIGibbs
