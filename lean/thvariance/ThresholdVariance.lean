import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open Finset

namespace ThresholdVariance
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
# The variance argument for (7)

Real-valued sums on finite spaces. The product calculation allows arbitrary
finite alphabets. Later we specialize to corrected signs on a return record.
-/

section Product

variable {A : Type*} [Fintype A]

/-- The mass of a point, given one row of weights per coordinate. -/
def productMass (p : ι → A → ℝ) (x : ι → A) : ℝ := ∏ i, p i (x i)

theorem sum_productMass (p : ι → A → ℝ) :
    ∑ x, productMass p x = ∏ i, ∑ a, p i a := by
  simpa only [productMass, Fintype.piFinset_univ] using
    (sum_prod_piFinset (univ : Finset A) p)

theorem productMass_total (p : ι → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1) :
    ∑ x, productMass p x = 1 := by
  simp [sum_productMass, hp]

/-- Factorization of every product test, directly by finite distributivity. -/
theorem product_test (p f : ι → A → ℝ) :
    ∑ x, productMass p x * (∏ i, f i (x i)) = ∏ i, ∑ a, p i a * f i a := by
  simpa only [productMass, prod_mul_distrib] using
    (sum_productMass fun i a => p i a * f i a)

def rowMean (p f : ι → A → ℝ) (i : ι) : ℝ := ∑ a, p i a * f i a

/-- Select two distinct coordinates in a product test. -/
theorem off_diagonal (p f : ι → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    {i j : ι} (h : i ≠ j) :
    ∑ x, productMass p x * (f i (x i) * f j (x j)) =
      rowMean p f i * rowMean p f j := by
  let g (k : ι) (a : A) :=
    (if k = i then f k a else 1) * (if k = j then f k a else 1)
  have test (x : ι → A) : ∏ k, g k (x k) = f i (x i) * f j (x j) := by
    simp only [g, prod_mul_distrib, Fintype.prod_ite_eq']
  have row (k : ι) : ∑ a, p k a * g k a =
      (if k = i then rowMean p f k else 1) * (if k = j then rowMean p f k else 1) := by
    by_cases hi : k = i
    · subst k
      simp [g, h, rowMean]
    by_cases hj : k = j
    · subst k
      simp [g, h.symm, rowMean]
    simp [g, hi, hj, hp]
  simp_rw [← test]
  rw [product_test]
  simp_rw [row]
  simp only [prod_mul_distrib, Fintype.prod_ite_eq']

/-- The diagonal survives as the sum of the one-coordinate variances. -/
theorem product_second_moment (p f : ι → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1) :
    ∑ x, productMass p x * (∑ i, f i (x i)) ^ 2 =
      (∑ i, rowMean p f i) ^ 2 +
        ∑ i, (rowMean p (fun k a => f k a ^ 2) i - rowMean p f i ^ 2) := by
  let v (i : ι) := rowMean p (fun k a => f k a ^ 2) i - rowMean p f i ^ 2
  have diagonal (i : ι) : ∑ x, productMass p x * (f i (x i) * f i (x i)) =
      rowMean p (fun k a => f k a ^ 2) i := by
    let g (k : ι) (a : A) := if k = i then f k a ^ 2 else 1
    have test (x : ι → A) : ∏ k, g k (x k) = f i (x i) * f i (x i) := by
      simp [g, sq]
    simp_rw [← test]
    rw [product_test, prod_eq_single i]
    · simp [g, rowMean]
    · intro k _ hk
      simp [g, hk, hp]
    · simp
  have pair (i j : ι) : ∑ x, productMass p x * (f i (x i) * f j (x j)) =
      rowMean p f i * rowMean p f j + (if j = i then v i else 0) := by
    by_cases h : j = i
    · subst j
      rw [diagonal, if_pos rfl]
      dsimp only [v]
      ring
    rw [off_diagonal p f hp (Ne.symm h), if_neg h, add_zero]
  calc
    _ = ∑ i, ∑ j, ∑ x, productMass p x * (f i (x i) * f j (x j)) := by
      simp only [sq, sum_mul_sum]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp_rw [pair]
      simp [sum_add_distrib, ← mul_sum, ← sum_mul, sq, v]

end Product

section Sign

/-- True denotes +1 and false denotes -1. -/
def sign (a : Bool) : ℝ := if a then 1 else -1

@[simp] theorem sign_sq (a : Bool) : sign a ^ 2 = 1 := by
  cases a <;> simp [sign]

def total (x : ι → Bool) : ℝ := ∑ i, sign (x i)

/-- The product rows for a return fixing the corrected signs on D. -/
def entry (D : Finset ι) (z : ι → Bool) (i : ι) (b : Bool) : ℝ :=
  if i ∈ D then (if b = z i then 1 else 0) else 1 / 2

def cube (D : Finset ι) (z : ι → Bool) : (ι → Bool) → ℝ :=
  productMass (entry D z)

def fixedSum (D : Finset ι) (z : ι → Bool) : ℝ := ∑ i ∈ D, sign (z i)

variable (D : Finset ι) (z : ι → Bool)

theorem cube_nonneg (x : ι → Bool) : 0 ≤ cube D z x := by
  apply prod_nonneg
  intro i _
  unfold entry
  split_ifs <;> norm_num

theorem entry_total (i : ι) : ∑ b, entry D z i b = 1 := by
  rw [Fintype.sum_bool]
  by_cases h : i ∈ D <;> cases e : z i <;> norm_num [entry, h, e]

theorem cube_total : ∑ x, cube D z x = 1 :=
  productMass_total _ (entry_total D z)

theorem entry_mean (i : ι) :
    rowMean (entry D z) (fun _ => sign) i = if i ∈ D then sign (z i) else 0 := by
  unfold rowMean
  rw [Fintype.sum_bool]
  by_cases h : i ∈ D <;> cases e : z i <;> norm_num [entry, h, e, sign]

/-- Second moment in the proof of (7), derived from the product masses. -/
theorem cube_second_moment :
    ∑ x, cube D z x * total x ^ 2 =
      (Fintype.card ι : ℝ) - D.card + fixedSum D z ^ 2 := by
  have hsq (i : ι) : rowMean (entry D z) (fun _ a => sign a ^ 2) i = 1 := by
    simpa only [rowMean, sign_sq, mul_one] using entry_total D z i
  have hmean (i : ι) : rowMean (entry D z) (fun _ => sign) i ^ 2 =
      if i ∈ D then (1 : ℝ) else 0 := by
    rw [entry_mean]
    split_ifs <;> simp
  unfold cube total
  rw [product_second_moment _ (fun _ => sign) (entry_total D z)]
  simp_rw [hsq, hmean, entry_mean]
  rw [sum_ite_mem, sum_sub_distrib, sum_ite_mem]
  simp [fixedSum, add_comm]

end Sign

section Conditioning

/-- Multiplying the hidden table by the output, coordinate by coordinate. -/
def correct (y a : ι → Bool) : ι → Bool := fun i => if y i then a i else !(a i)

theorem sign_correct (y a : ι → Bool) (i : ι) :
    sign (correct y a i) = sign (a i) * sign (y i) := by
  cases h : y i <;> simp [correct, sign, h]
  cases a i <;> simp

theorem correct_involutive (y : ι → Bool) : Function.Involutive (correct y) := by
  intro a
  funext i
  cases h : y i <;> simp [correct, h]

/-- A table has this mass under the uniform prior. -/
def uniform (ι : Type*) [Fintype ι] : ℝ := (1 / 2 : ℝ) ^ Fintype.card ι

/-- The specialization in (1). The argument below works for any two
corrected target laws, including directionLaw b at both card faces. -/
def directionLaw (b : ℝ) (h : Bool) (x : ι → Bool) : ℝ :=
  uniform ι * ∏ i, (1 + b * sign h * sign (x i))

theorem uniform_pos : 0 < uniform ι :=
  pow_pos (by norm_num) _

theorem uniform_total : ∑ _a : ι → Bool, uniform ι = 1 := by
  have h : ∀ _i : ι, ∑ _b : Bool, (1 / 2 : ℝ) = 1 := by
    intro _i
    rw [Fintype.sum_bool]
    norm_num
  simpa only [productMass, prod_const, card_univ, uniform] using
    (productMass_total (fun (_ : ι) (_ : Bool) => 1 / 2) h)

/-- The transcript specifies the table values t on the set D. -/
def cylinder (D : Finset ι) (t a : ι → Bool) : Prop := ∀ i ∈ D, a i = t i

instance (D : Finset ι) (t a : ι → Bool) : Decidable (cylinder D t a) := by
  unfold cylinder
  infer_instance

variable (D : Finset ι) (t y : ι → Bool)

/-- Pointwise disintegration. Multiplication by a fixed output preserves the
unqueried fair coordinates and transports the queried values. -/
theorem cylinder_point (a : ι → Bool) :
    (if cylinder D t a then uniform ι else 0) =
      (1 / 2 : ℝ) ^ D.card * cube D (correct y t) (correct y a) := by
  by_cases h : cylinder D t a
  · rw [if_pos h]
    have scale : (1 / 2 : ℝ) ^ D.card =
        ∏ i : ι, if i ∈ D then (1 / 2 : ℝ) else 1 := by
      rw [prod_ite_mem, univ_inter, prod_const]
    rw [scale, cube, productMass, ← prod_mul_distrib]
    unfold uniform
    rw [← card_univ, ← prod_const]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ D
    · simp [entry, hi, correct, h i hi]
    · simp [entry, hi]
  · rw [if_neg h]
    unfold cylinder at h
    push_neg at h
    obtain ⟨i, hi, ha⟩ := h
    have ne : correct y a i ≠ correct y t i := by
      cases e : y i <;> cases f : a i <;> cases g : t i <;>
        simp [correct, e, f, g] at ha ⊢
    have hz : entry D (correct y t) i (correct y a i) = 0 := by
      simp [entry, hi, ne]
    rw [cube, productMass, prod_eq_zero (mem_univ i) hz, mul_zero]

/-- Joint mass against any test function. Taking f = 1 gives the probability
of the conditioning event, including when D is empty or the full set. -/
theorem cylinder_test (f : (ι → Bool) → ℝ) :
    ∑ a, (if cylinder D t a then uniform ι else 0) * f (correct y a) =
      (1 / 2 : ℝ) ^ D.card * ∑ x, cube D (correct y t) x * f x := by
  let e : (ι → Bool) ≃ (ι → Bool) := (correct_involutive y).toPerm
  simp_rw [cylinder_point D t y, mul_assoc, ← mul_sum]
  exact congrArg (fun u => (1 / 2 : ℝ) ^ D.card * u)
    (e.sum_comp fun x => cube D (correct y t) x * f x)

theorem cylinder_mass :
    ∑ a, (if cylinder D t a then uniform ι else 0) = (1 / 2 : ℝ) ^ D.card := by
  simpa only [mul_one, cube_total] using cylinder_test D t t (fun _ => 1)

/-- Conditional second moment for a fixed tape, transcript and output. -/
theorem conditional_second_moment :
    (∑ a, (if cylinder D t a then uniform ι else 0) * total (correct y a) ^ 2) /
      (∑ a, if cylinder D t a then uniform ι else 0) =
      (Fintype.card ι : ℝ) - D.card + fixedSum D (correct y t) ^ 2 := by
  have hpos : 0 < (1 / 2 : ℝ) ^ D.card := pow_pos (by norm_num) _
  rw [cylinder_test D t y (fun x => total x ^ 2), cylinder_mass, cube_second_moment,
    mul_div_cancel_left₀ _ hpos.ne']

end Conditioning

section Functional

/-- (7) is linear in the no-read sublaw, without normalizing its mass. -/
def bound (F : (ι → Bool) → ℝ) : ℝ :=
  ∑ x, ((Fintype.card ι : ℝ) - total x ^ 2) * F x

theorem bound_cube (D : Finset ι) (z : ι → Bool) :
    bound (cube D z) = (D.card : ℝ) - fixedSum D z ^ 2 := by
  unfold bound
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, cube_total, mul_one]
  have h : (∑ x, total x ^ 2 * cube D z x) =
      (Fintype.card ι : ℝ) - D.card + fixedSum D z ^ 2 := by
    rw [← cube_second_moment]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  ring

variable {R : Type*} [Fintype R]

theorem bound_mixture (w : R → ℝ) (D : R → Finset ι) (z : R → ι → Bool) :
    bound (fun x => ∑ r, w r * cube (D r) (z r) x) =
      ∑ r, w r * ((↑(D r).card : ℝ) - fixedSum (D r) (z r) ^ 2) := by
  unfold bound
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [← bound_cube, bound, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Pointwise domination and a tight mass budget force the whole sublaw. -/
theorem forced_law {f F : R → ℝ} (hle : ∀ r, f r ≤ F r)
    (hmass : ∑ r, F r ≤ ∑ r, f r) : f = F := by
  have heq := le_antisymm (sum_le_sum (s := univ) (fun r _ => hle r)) hmass
  funext r
  exact (sum_eq_sum_iff_of_le (fun i _ => hle i)).mp heq r (mem_univ r)

end Functional

section Accounting

/-- A record counts requests up to opening the card or returning.
Weights are unconditional and may vanish. Normalization is needed only
when relating the private-read cap to a target sublaw. -/
structure Mixture (ι R O : Type*) where
  readWeight : O → ℝ
  returnWeight : R → ℝ
  beforeOpen : O → List ι
  beforeReturn : R → List ι
  fixed : R → ι → Bool
  read_nonneg : ∀ o, 0 ≤ readWeight o
  return_nonneg : ∀ r, 0 ≤ returnWeight r

/-- One repeat for each request after the first at the same label. -/
def repeats (l : List ι) : ℝ := (l.length : ℝ) - l.toFinset.card

theorem repeats_nonneg (l : List ι) : 0 ≤ repeats l :=
  sub_nonneg.mpr (Nat.cast_le.mpr l.toFinset_card_le)

theorem repeats_zero_iff (l : List ι) : repeats l = 0 ↔ l.Nodup := by
  rw [repeats, sub_eq_zero, Nat.cast_inj, eq_comm]
  exact Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset ι))

/-- Vanishing of a nonnegative weighted sum constrains only its support. -/
theorem sum_weight_zero_iff {I : Type*} [Fintype I] {w c : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) :
    (∑ i, w i * c i) = 0 ↔ ∀ i, 0 < w i → c i = 0 := by
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i) (hc i))]
  constructor
  · intro h i hi
    exact (mul_eq_zero.mp (h i (mem_univ i))).resolve_left hi.ne'
  · intro h i _
    rcases (hw i).eq_or_lt with hz | hp
    · exact mul_eq_zero_of_left hz.symm _
    · exact mul_eq_zero_of_right _ (h i hp)

namespace Mixture

variable {R O : Type*} [Fintype R] [Fintype O] (M : Mixture ι R O)

def seen (r : R) : Finset ι := (M.beforeReturn r).toFinset
def votes (r : R) : ℝ := fixedSum (M.seen r) (M.fixed r)

def law (x : ι → Bool) : ℝ :=
  ∑ r, M.returnWeight r * cube (M.seen r) (M.fixed r) x

def readWork : ℝ := ∑ o, M.readWeight o * (M.beforeOpen o).length
def repeatWork : ℝ := ∑ r, M.returnWeight r * repeats (M.beforeReturn r)
def imbalance : ℝ := ∑ r, M.returnWeight r * M.votes r ^ 2

/-- All requests, with multiplicity. No charge for opening the card itself. -/
def work : ℝ := M.readWork + ∑ r, M.returnWeight r * (M.beforeReturn r).length

theorem law_nonneg (x : ι → Bool) : 0 ≤ M.law x :=
  sum_nonneg fun r _ => mul_nonneg (M.return_nonneg r) (cube_nonneg _ _ _)

theorem law_total : ∑ x, M.law x = ∑ r, M.returnWeight r := by
  unfold law
  rw [sum_comm]
  simp_rw [← mul_sum, cube_total, mul_one]

/-- Work minus (7), before specifying the target. -/
theorem cost_gap :
    M.work - bound M.law = M.readWork + M.repeatWork + M.imbalance := by
  unfold work law repeatWork repeats imbalance votes
  rw [bound_mixture]
  simp only [mul_sub, sum_sub_distrib, seen]
  ring

theorem slacks_nonneg :
    0 ≤ M.readWork ∧ 0 ≤ M.repeatWork ∧ 0 ≤ M.imbalance :=
  ⟨sum_nonneg fun o _ => mul_nonneg (M.read_nonneg o) (Nat.cast_nonneg _),
   sum_nonneg fun r _ => mul_nonneg (M.return_nonneg r) (repeats_nonneg _),
   sum_nonneg fun r _ => mul_nonneg (M.return_nonneg r) (sq_nonneg _)⟩

theorem lower_bound : bound M.law ≤ M.work := by
  obtain ⟨ha, hb, hc⟩ := M.slacks_nonneg
  rw [← sub_nonneg, M.cost_gap]
  exact add_nonneg (add_nonneg ha hb) hc

/-- Structural equality conditions on records of positive weight. -/
def Balanced : Prop :=
  (∀ o, 0 < M.readWeight o → M.beforeOpen o = []) ∧
  (∀ r, 0 < M.returnWeight r → (M.beforeReturn r).Nodup ∧ M.votes r = 0)

theorem work_eq_iff : M.work = bound M.law ↔ M.Balanced := by
  have hzero : M.work = bound M.law ↔
      M.readWork = 0 ∧ M.repeatWork = 0 ∧ M.imbalance = 0 := by
    obtain ⟨ha, hb, hc⟩ := M.slacks_nonneg
    rw [← sub_eq_zero, M.cost_gap]
    constructor
    · intro h
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨a, b, c⟩
      rw [a, b, c, add_zero, add_zero]
  rw [hzero]
  unfold readWork repeatWork imbalance
  rw [sum_weight_zero_iff M.read_nonneg (fun _ => Nat.cast_nonneg _),
      sum_weight_zero_iff M.return_nonneg (fun _ => repeats_nonneg _),
      sum_weight_zero_iff M.return_nonneg (fun _ => sq_nonneg _)]
  simp only [Nat.cast_eq_zero, List.length_eq_zero, repeats_zero_iff, sq_eq_zero_iff]
  exact and_congr_right fun _ =>
    ⟨fun h r hr => ⟨h.1 r hr, h.2 r hr⟩,
     fun h => ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩⟩

/-- Sufficient hypotheses at the minimum private-read cap. P and Q are
the two target laws in corrected coordinates. -/
theorem law_at_cap {P Q : (ι → Bool) → ℝ}
    (norm : (∑ o, M.readWeight o) + (∑ r, M.returnWeight r) = 1)
    (plus : ∀ x, M.law x ≤ P x) (minus : ∀ x, M.law x ≤ Q x)
    (cap : (∑ o, M.readWeight o) ≤ 1 - ∑ x, min (P x) (Q x)) :
    M.law = fun x => min (P x) (Q x) := by
  apply forced_law (fun x => le_min (plus x) (minus x))
  rw [M.law_total]
  linarith

/-- A single statement for any prescribed no-read sublaw, e.g. from law_at_cap. -/
theorem accounting {F : (ι → Bool) → ℝ} (hf : M.law = F) :
    M.work - bound F = M.readWork + M.repeatWork + M.imbalance ∧
    (0 ≤ M.readWork ∧ 0 ≤ M.repeatWork ∧ 0 ≤ M.imbalance) ∧
    bound F ≤ M.work ∧ (M.work = bound F ↔ M.Balanced) := by
  subst F
  exact ⟨M.cost_gap, M.slacks_nonneg, M.lower_bound, M.work_eq_iff⟩

end Mixture
end Accounting

section Average

/-- Uniform average over all tables, with the other randomness inside f. -/
def average (f : (ι → Bool) → ℝ) : ℝ := ∑ a, uniform ι * f a

theorem average_const (c : ℝ) : average (fun _ : ι → Bool => c) = c := by
  rw [average, ← sum_mul, uniform_total, one_mul]

theorem average_sum {I : Type*} [Fintype I] (f : (ι → Bool) → I → ℝ) :
    average (fun a => ∑ i, f a i) = ∑ i, average (fun a => f a i) := by
  simp only [average, mul_sum]
  rw [sum_comm]

theorem average_mul (f : (ι → Bool) → ℝ) (c : ℝ) :
    average (fun a => f a * c) = average f * c := by
  simp only [average, sum_mul, mul_assoc]

theorem average_nonneg {f : (ι → Bool) → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ average f :=
  sum_nonneg fun a _ => mul_nonneg uniform_pos.le (h a)

def worst (f : (ι → Bool) → ℝ) : ℝ := univ.sup' univ_nonempty f

theorem average_le_worst (f : (ι → Bool) → ℝ) : average f ≤ worst f := by
  calc
    _ ≤ average (fun _ : ι → Bool => worst f) :=
      sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (le_sup' f ha) uniform_pos.le
    _ = _ := average_const _

theorem average_eq_worst_iff (f : (ι → Bool) → ℝ) :
    average f = worst f ↔ ∀ a b, f a = f b := by
  have hle (a : ι → Bool) (_ : a ∈ univ) :
      uniform ι * f a ≤ uniform ι * worst f :=
    mul_le_mul_of_nonneg_left (le_sup' f (mem_univ a)) uniform_pos.le
  constructor
  · intro h
    have eq : ∀ a, f a = worst f := by
      intro a
      apply mul_left_cancel₀ (uniform_pos (ι := ι)).ne'
      exact (sum_eq_sum_iff_of_le hle).mp (h.trans (average_const _).symm) a (mem_univ a)
    exact fun a b => (eq a).trans (eq b).symm
  · intro h
    obtain ⟨b, _, hb⟩ := exists_mem_eq_sup' univ_nonempty f
    rw [worst, hb, ← average_const (ι := ι) (f b)]
    exact congrArg average (funext fun a => h a b)

end Average

/-!
## From a finite tape and exact transcripts to the mixture

The stopping record is deterministic once the tape and the table are fixed.
The return transcript contains the exact answers and the output. Its only
locality condition is replay on another table agreeing at the queried labels.
No locality assumption is needed on records that open the card.
-/

/-- O indexes openings and R indexes returns. Unused records are allowed.
The table observed r is extended arbitrarily outside the queried set.
The vector output r specifies all output signs on a return. -/
structure Experiment (ι Ω R O : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ w, 0 ≤ weight w
  normalized : ∑ w, weight w = 1
  stop : Ω → (ι → Bool) → O ⊕ R
  beforeOpen : O → List ι
  beforeReturn : R → List ι
  observed : R → ι → Bool
  output : R → ι → Bool
  exact_reply : ∀ w a r, stop w a = .inr r →
    ∀ i ∈ beforeReturn r, a i = observed r i
  replay : ∀ w a r, stop w a = .inr r → ∀ b : ι → Bool,
    (∀ i ∈ beforeReturn r, b i = a i) → stop w b = .inr r

namespace Experiment

variable {Ω R O : Type*} [Fintype Ω] [Fintype R] [Fintype O]
  [DecidableEq R] [DecidableEq O] (E : Experiment ι Ω R O)

def recordMass (a : ι → Bool) (u : O ⊕ R) : ℝ :=
  ∑ w, if E.stop w a = u then E.weight w else 0

theorem record_nonneg (a : ι → Bool) (u : O ⊕ R) : 0 ≤ E.recordMass a u := by
  apply sum_nonneg
  intro w _
  split_ifs
  · exact E.nonneg w
  · exact le_rfl

theorem record_test (a : ι → Bool) (f : O ⊕ R → ℝ) :
    ∑ u, E.recordMass a u * f u = ∑ w, E.weight w * f (E.stop w a) := by
  simp only [recordMass, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem record_total (a : ι → Bool) : ∑ u, E.recordMass a u = 1 := by
  simpa only [mul_one, E.normalized] using E.record_test a (fun _ => 1)

def mixture : Mixture ι R O where
  readWeight o := average fun a => E.recordMass a (.inl o)
  returnWeight r := average fun a => E.recordMass a (.inr r)
  beforeOpen := E.beforeOpen
  beforeReturn := E.beforeReturn
  fixed r := correct (E.output r) (E.observed r)
  read_nonneg o := average_nonneg fun a => E.record_nonneg a (.inl o)
  return_nonneg r := average_nonneg fun a => E.record_nonneg a (.inr r)

/-- Expected number of local requests on a particular table. -/
def workAt (a : ι → Bool) : ℝ :=
  ∑ w, E.weight w * ((Sum.elim E.beforeOpen E.beforeReturn (E.stop w a)).length : ℝ)

theorem work_average : average E.workAt = E.mixture.work := by
  have h (a : ι → Bool) : E.workAt a =
      ∑ u, E.recordMass a u * ((Sum.elim E.beforeOpen E.beforeReturn u).length : ℝ) :=
    (E.record_test a (fun u => ((Sum.elim E.beforeOpen E.beforeReturn u).length : ℝ))).symm
  rw [funext h, average_sum, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, average_mul]
  rfl

/-- For a fixed return record the tape mass is constant on its cylinder
and zero outside. The queried set can depend on both the tape and replies. -/
theorem record_factor (a : ι → Bool) (r : R) :
    E.recordMass a (.inr r) =
      if cylinder (E.mixture.seen r) (E.observed r) a then
        E.recordMass (E.observed r) (.inr r) else 0 := by
  have mem (i : ι) : i ∈ E.mixture.seen r ↔ i ∈ E.beforeReturn r := List.mem_toFinset
  by_cases h : cylinder (E.mixture.seen r) (E.observed r) a
  · rw [if_pos h]
    apply sum_congr rfl
    intro w _
    have heq : E.stop w a = .inr r ↔ E.stop w (E.observed r) = .inr r :=
      ⟨fun ha => E.replay w a r ha _ (fun i hi => (h i ((mem i).mpr hi)).symm),
       fun ht => E.replay w _ r ht a (fun i hi => h i ((mem i).mpr hi))⟩
    simp only [heq]
  · rw [if_neg h]
    apply sum_eq_zero
    intro w _
    apply if_neg
    exact fun ha => h (fun i hi => E.exact_reply w a r ha i ((mem i).mp hi))

/-- Test the corrected output on a single return record. No division by
its weight, so an unreachable record requires no conditional probabilities. -/
theorem return_test (r : R) (f : (ι → Bool) → ℝ) :
    average (fun a => E.recordMass a (.inr r) * f (correct (E.output r) a)) =
      E.mixture.returnWeight r * ∑ x, cube (E.mixture.seen r) (E.mixture.fixed r) x * f x := by
  let D := E.mixture.seen r
  let t := E.observed r
  let c := E.recordMass t (.inr r)
  have point (a : ι → Bool) :
      uniform ι * E.recordMass a (.inr r) = c * (if cylinder D t a then uniform ι else 0) := by
    rw [E.record_factor a r]
    change uniform ι * (if cylinder D t a then c else 0) = _
    split_ifs <;> simp [mul_comm]
  have weight : E.mixture.returnWeight r = c * (1 / 2 : ℝ) ^ D.card := by
    change (∑ a, uniform ι * E.recordMass a (.inr r)) = _
    simp_rw [point, ← mul_sum, cylinder_mass]
  rw [weight, average]
  simp_rw [← mul_assoc, point]
  simp_rw [mul_assoc, ← mul_sum]
  rw [cylinder_test]
  rfl

/-- Conditional moment for an actual record of positive prior probability. -/
theorem return_second_moment (r : R) (hr : 0 < E.mixture.returnWeight r) :
    average (fun a => E.recordMass a (.inr r) * total (correct (E.output r) a) ^ 2) /
      E.mixture.returnWeight r =
      (Fintype.card ι : ℝ) - (E.mixture.seen r).card + E.mixture.votes r ^ 2 := by
  rw [E.return_test r (fun x => total x ^ 2), cube_second_moment, mul_div_cancel_left₀ _ hr.ne']
  rfl

/-- The return contribution at a fixed table, in corrected coordinates. -/
def lawAt (a x : ι → Bool) : ℝ :=
  ∑ r, E.recordMass a (.inr r) * (if correct (E.output r) a = x then 1 else 0)

theorem lawAt_total (a : ι → Bool) :
    ∑ x, E.lawAt a x = ∑ r, E.recordMass a (.inr r) := by
  unfold lawAt
  rw [sum_comm]
  simp [← mul_sum]

theorem law_average (x : ι → Bool) :
    average (fun a => E.lawAt a x) = E.mixture.law x := by
  unfold lawAt Mixture.law
  rw [average_sum]
  apply sum_congr rfl
  intro r _
  simpa only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq'] using
    E.return_test r (fun z => if z = x then 1 else 0)

/-- Probability of opening, computed on tapes. -/
def readAt (a : ι → Bool) : ℝ :=
  ∑ w, E.weight w * Sum.elim (fun _ => 1) (fun _ => 0) (E.stop w a)

theorem readAt_eq (a : ι → Bool) : E.readAt a = ∑ o, E.recordMass a (.inl o) := by
  unfold readAt
  rw [← E.record_test a (Sum.elim (fun _ => 1) (fun _ => 0)), Fintype.sum_sum_type]
  simp

/-- Full corrected output law. For fixed table and card, y supplies the
output on each opening. All private randomness is part of the tape. -/
def fullLaw (a : ι → Bool) (y : Ω → O → ι → Bool) (x : ι → Bool) : ℝ :=
  ∑ w, E.weight w *
    (if correct (Sum.elim (y w) E.output (E.stop w a)) a = x then 1 else 0)

theorem lawAt_le_fullLaw (a : ι → Bool) (y : Ω → O → ι → Bool) (x : ι → Bool) :
    E.lawAt a x ≤ E.fullLaw a y x := by
  let hit (z : ι → Bool) : ℝ := if correct z a = x then 1 else 0
  let f : O ⊕ R → ℝ := Sum.elim (fun _ => 0) (fun r => hit (E.output r))
  have h : E.lawAt a x = ∑ u, E.recordMass a u * f u := by
    rw [Fintype.sum_sum_type]
    simp [f, lawAt, hit]
  rw [h, E.record_test, fullLaw]
  apply sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (E.nonneg w)
  cases E.stop w a with
  | inl o =>
    change (0 : ℝ) ≤ if correct (y w o) a = x then 1 else 0
    split_ifs <;> norm_num
  | inr r => exact le_rfl

/-- Before a private read both card faces give the same return sublaw.
The two dominations are the only consequences of exact sampling needed
here. P and Q need not have the particular product form in (1). -/
theorem law_at_cap {P Q : (ι → Bool) → ℝ}
    (plus : ∀ a x, E.lawAt a x ≤ P x)
    (minus : ∀ a x, E.lawAt a x ≤ Q x)
    (cap : ∀ a, (∑ o, E.recordMass a (.inl o)) ≤ 1 - ∑ x, min (P x) (Q x)) :
    E.mixture.law = fun x => min (P x) (Q x) := by
  have point (a : ι → Bool) : E.lawAt a = fun x => min (P x) (Q x) := by
    apply forced_law (fun x => le_min (plus a x) (minus a x))
    rw [E.lawAt_total]
    have h := E.record_total a
    rw [Fintype.sum_sum_type] at h
    linarith [cap a]
  funext x
  rw [← E.law_average]
  simp_rw [point, average_const]

/-- Equality in the worst-table lower bound additionally forces the work
to be constant across tables, since each table has positive prior mass. -/
theorem worst_accounting :
    bound E.mixture.law ≤ worst E.workAt ∧
    (worst E.workAt = bound E.mixture.law ↔
      E.mixture.Balanced ∧ ∀ a b, E.workAt a = E.workAt b) := by
  have lo := E.mixture.lower_bound
  have hi := average_le_worst E.workAt
  rw [E.work_average] at hi
  refine ⟨lo.trans hi, ?_⟩
  rw [← E.mixture.work_eq_iff, ← average_eq_worst_iff, E.work_average]
  constructor
  · intro h
    exact ⟨le_antisymm (hi.trans h.le) lo, le_antisymm hi (h.le.trans lo)⟩
  · rintro ⟨h, k⟩
    exact k.symm.trans h

/-- The variance part of Theorem 3, including both equality criteria.
The identity with three slacks concerns the average, not the maximum. -/
theorem variance_at_cap (P : Bool → (ι → Bool) → ℝ)
    (afterOpen : Bool → (ι → Bool) → Ω → O → ι → Bool)
    (exactLaw : ∀ h a, E.fullLaw a (afterOpen h a) = P h)
    (cap : ∀ a, E.readAt a ≤ 1 - ∑ x, min (P true x) (P false x)) :
    let F := fun x => min (P true x) (P false x)
    let M := E.mixture
    average E.workAt - bound F = M.readWork + M.repeatWork + M.imbalance ∧
    (0 ≤ M.readWork ∧ 0 ≤ M.repeatWork ∧ 0 ≤ M.imbalance) ∧
    bound F ≤ average E.workAt ∧
    (average E.workAt = bound F ↔ M.Balanced) ∧
    bound F ≤ worst E.workAt ∧
    (worst E.workAt = bound F ↔ M.Balanced ∧ ∀ a b, E.workAt a = E.workAt b) := by
  have dom (h : Bool) (a x : ι → Bool) : E.lawAt a x ≤ P h x := by
    rw [← exactLaw h a]
    exact E.lawAt_le_fullLaw _ _ _
  simp_rw [E.readAt_eq] at cap
  dsimp only
  rw [E.work_average, ← E.law_at_cap (dom true) (dom false) cap]
  exact ⟨E.mixture.cost_gap, E.mixture.slacks_nonneg, E.mixture.lower_bound,
    E.mixture.work_eq_iff, E.worst_accounting⟩

end Experiment

/-- A fair bit and its opposite have fair marginals and a deterministic sum.
Using this law in place of the unqueried independent signs at n = 2 would
assign two units of (7) to a record with no queries. -/
def opposite (b : Bool) : Bool → Bool := fun i => if i then b else !b

theorem fair_marginals_insufficient :
    (∀ i c, (∑ b, if opposite b i = c then (1 / 2 : ℝ) else 0) = 1 / 2) ∧
    (∑ b, (1 / 2 : ℝ) * total (opposite b) ^ 2) = 0 ∧
    (∑ b, (1 / 2 : ℝ) * ((Fintype.card Bool : ℝ) - total (opposite b) ^ 2)) = 2 := by
  constructor
  · intro i c
    cases i <;> cases c <;> norm_num [Fintype.sum_bool, opposite]
  · norm_num [total, Fintype.sum_bool, opposite, sign, Fintype.card_bool]

end
end ThresholdVariance

#print axioms ThresholdVariance.product_second_moment
#print axioms ThresholdVariance.cube_nonneg
#print axioms ThresholdVariance.cube_total
#print axioms ThresholdVariance.cube_second_moment
#print axioms ThresholdVariance.conditional_second_moment
#print axioms ThresholdVariance.bound_mixture
#print axioms ThresholdVariance.Mixture.cost_gap
#print axioms ThresholdVariance.Mixture.slacks_nonneg
#print axioms ThresholdVariance.Mixture.work_eq_iff
#print axioms ThresholdVariance.Mixture.law_at_cap
#print axioms ThresholdVariance.Mixture.accounting
#print axioms ThresholdVariance.Experiment.return_test
#print axioms ThresholdVariance.Experiment.return_second_moment
#print axioms ThresholdVariance.Experiment.law_at_cap
#print axioms ThresholdVariance.Experiment.worst_accounting
#print axioms ThresholdVariance.Experiment.variance_at_cap
#print axioms ThresholdVariance.fair_marginals_insufficient
