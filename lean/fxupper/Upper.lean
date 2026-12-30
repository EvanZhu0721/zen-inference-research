import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From two finite output laws to symmetric binary experiments

All mixing probabilities are independent of the input bit.  An ordered pair
records the labels of the positive and negative results, in that order.
The same construction works for every nonnegative price curve.
-/

noncomputable section

open Finset

namespace FXUpper

variable {Y : Type*} [Fintype Y]

/-- The two rows are normalized separately. No support assumption is needed. -/
structure Rows (Y : Type*) [Fintype Y] where
  prob : Bool → Y → ℝ
  nonneg : ∀ x y, 0 ≤ prob x y
  total : ∀ x, ∑ y, prob x y = 1

namespace Rows

variable (P : Rows Y)

/-- Output law for a uniform input bit. -/
def prior (y : Y) : ℝ := (P.prob true y + P.prob false y) / 2

/-- Half of the signed difference of the two rows. -/
def delta (y : Y) : ℝ := (P.prob true y - P.prob false y) / 2

/-- Signed posterior bias, taken as zero on null symbols. -/
def bias (y : Y) : ℝ := P.delta y / P.prior y

def mag (y : Y) : ℝ := |P.bias y|

def supply (y : Y) : ℝ := max (P.delta y) 0

def demand (y : Y) : ℝ := max (-P.delta y) 0

theorem prior_nonneg (y : Y) : 0 ≤ P.prior y := by
  unfold prior
  linarith only [P.nonneg true y, P.nonneg false y]

theorem sum_prior : ∑ y, P.prior y = 1 := by
  unfold prior
  rw [← sum_div, sum_add_distrib, P.total, P.total]
  norm_num

theorem sum_delta : ∑ y, P.delta y = 0 := by
  unfold delta
  rw [← sum_div, sum_sub_distrib, P.total, P.total, sub_self, zero_div]

theorem abs_delta_le (y : Y) : |P.delta y| ≤ P.prior y := by
  unfold delta prior
  rw [abs_le]
  constructor <;> linarith only [P.nonneg true y, P.nonneg false y]

theorem prior_mul_bias (y : Y) : P.prior y * P.bias y = P.delta y := by
  unfold bias
  by_cases h : P.prior y = 0
  · have hz := P.abs_delta_le y
    rw [h, abs_nonpos_iff] at hz
    rw [hz, zero_div, mul_zero]
  exact mul_div_cancel₀ _ h

theorem prior_mul_mag (y : Y) : P.prior y * P.mag y = |P.delta y| := by
  rw [← P.prior_mul_bias y, abs_mul, abs_of_nonneg (P.prior_nonneg y)]
  rfl

theorem mag_nonneg (y : Y) : 0 ≤ P.mag y := abs_nonneg _

theorem mag_le_one (y : Y) : P.mag y ≤ 1 := by
  rcases (P.prior_nonneg y).eq_or_lt with h | h
  · simp [mag, bias, ← h]
  apply le_of_mul_le_mul_left _ h
  rw [P.prior_mul_mag, mul_one]
  exact P.abs_delta_le y

theorem split_delta (y : Y) :
    P.supply y - P.demand y = P.delta y ∧
    P.supply y + P.demand y = P.prior y * P.mag y := by
  rw [P.prior_mul_mag]
  unfold supply demand
  rcases le_total (P.delta y) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
    simp
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
    simp

theorem balanced : ∑ y, P.supply y = ∑ y, P.demand y := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  exact (sum_congr rfl fun y _ => (P.split_delta y).1).trans P.sum_delta

end Rows

/-! ## An explicit transport plan, including zero total mass -/

section Transport

variable {Z : Type*} [Fintype Z]

/-- Division by zero gives zero. With nonnegative equal totals this is
exactly the zero plan, as the two marginal proofs below verify. -/
def productFlow (a : Y → ℝ) (b : Z → ℝ) (y : Y) (z : Z) : ℝ :=
  a y * b z / (∑ i, a i)

theorem productFlow_marginals (a : Y → ℝ) (b : Z → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (heq : ∑ i, a i = ∑ j, b j) :
    (∀ i j, 0 ≤ productFlow a b i j) ∧
    (∀ i, ∑ j, productFlow a b i j = a i) ∧
    (∀ j, ∑ i, productFlow a b i j = b j) := by
  refine ⟨fun i j => div_nonneg (mul_nonneg (ha i) (hb j))
    (sum_nonneg fun k _ => ha k), ?_⟩
  by_cases h : ∑ i, a i = 0
  · have ha0 := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => ha i)).mp h
    have hb0 := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => hb j)).mp
      (heq.symm.trans h)
    constructor
    · intro i
      simp [productFlow, h, ha0 i (mem_univ i)]
    · intro j
      simp [productFlow, h, hb0 j (mem_univ j)]
  constructor
  · intro i
    unfold productFlow
    rw [← sum_div, ← mul_sum, ← heq, mul_div_cancel_right₀ _ h]
  · intro j
    unfold productFlow
    rw [← sum_div, ← sum_mul, mul_div_cancel_left₀ _ h]

end Transport

/-! ## Operational meaning of a mixture -/

/-- Input true has sign +1, input false has sign -1. -/
def sign (x : Bool) : ℝ := if x then 1 else -1

def positive (x : Bool) (r : ℝ) : ℝ := (1 + sign x * r) / 2

def negative (x : Bool) (r : ℝ) : ℝ := (1 - sign x * r) / 2

/-- The sign draw is a probability distribution with the required conditional mean. -/
theorem binary_law (x : Bool) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ positive x r ∧ 0 ≤ negative x r ∧
    positive x r + negative x r = 1 ∧
    positive x r - negative x r = sign x * r := by
  unfold positive negative
  cases x <;> simp only [sign, if_true, Bool.false_eq_true, if_false] <;>
    exact ⟨by linarith, by linarith, by ring, by ring⟩

/-- Weights for unconditional outputs and ordered pairs. Neither depends on
the input. Only the sign draw within a pair depends on it. -/
structure Mixture (Y : Type*) where
  free : Y → ℝ
  weight : Y → Y → ℝ
  rel : Y → Y → ℝ

namespace Mixture

variable (M : Mixture Y)

structure Valid : Prop where
  free_nonneg : ∀ y, 0 ≤ M.free y
  weight_nonneg : ∀ i j, 0 ≤ M.weight i j
  rel_range : ∀ i j, 0 ≤ M.rel i j ∧ M.rel i j ≤ 1
  normalized : (∑ y, M.free y) + (∑ i, ∑ j, M.weight i j) = 1

open scoped Classical in
/-- Return i on the positive sign and j on the negative sign. If the labels
coincide both contributions go to that same symbol. -/
def output (x : Bool) (y : Y) : ℝ :=
  M.free y + ∑ i, ∑ j, M.weight i j *
    ((if i = y then positive x (M.rel i j) else 0) +
     (if j = y then negative x (M.rel i j) else 0))

/-- One conditional binary draw per paid branch. -/
def paidCost (c : ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, M.weight i j * c (M.rel i j)

/-- A convention pricing an unconditional label as reliability zero. -/
def cost (c : ℝ → ℝ) : ℝ := (∑ y, M.free y) * c 0 + M.paidCost c

/-- Collect all positive and negative ways of returning the same symbol. -/
theorem output_at (x : Bool) (y : Y) :
    M.output x y = M.free y +
      ((∑ j, M.weight y j * positive x (M.rel y j)) +
       (∑ i, M.weight i y * negative x (M.rel i y))) := by
  classical
  unfold output
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero]
  congr 2
  · rw [sum_comm]
    simp
  · simp

end Mixture

/-! ## Accounting at the endpoints -/

/-- Total incident mass. A loop counts twice. -/
def incident (m : Y → Y → ℝ) (y : Y) : ℝ :=
  (∑ j, m y j) + (∑ i, m i y)

theorem sum_incident (m : Y → Y → ℝ) :
    ∑ y, incident m y = 2 * ∑ i, ∑ j, m i j := by
  unfold incident
  rw [sum_add_distrib, sum_comm (f := fun y i => m i y), two_mul]

theorem sum_incident_mul (m : Y → Y → ℝ) (g : Y → ℝ) :
    ∑ y, incident m y * g y = ∑ i, ∑ j, m i j * (g i + g j) := by
  simp only [incident, add_mul, sum_mul, mul_add, sum_add_distrib]
  rw [sum_comm (f := fun y i => m i y * g y)]

namespace Rows

variable (P : Rows Y)

/-- Row indices supply positive differences, column indices absorb them. -/
def flow : Y → Y → ℝ := productFlow P.supply P.demand

theorem flow_spec :
    (∀ i j, 0 ≤ P.flow i j) ∧
    (∀ i, ∑ j, P.flow i j = P.supply i) ∧
    (∀ j, ∑ i, P.flow i j = P.demand j) :=
  productFlow_marginals P.supply P.demand (fun _ => le_max_right _ _)
    (fun _ => le_max_right _ _) P.balanced

theorem flow_signs {i j : Y} (h : P.flow i j ≠ 0) :
    0 < P.bias i ∧ P.bias j < 0 := by
  constructor
  · apply lt_of_not_ge
    intro hi
    have hi' := mul_nonpos_of_nonneg_of_nonpos (P.prior_nonneg i) hi
    rw [P.prior_mul_bias] at hi'
    have e : P.supply i = 0 := max_eq_right hi'
    exact h (by simp [flow, productFlow, e])
  · apply lt_of_not_ge
    intro hj
    have hj' := mul_nonneg (P.prior_nonneg j) hj
    rw [P.prior_mul_bias] at hj'
    have e : P.demand j = 0 := max_eq_right (neg_nonpos.mpr hj')
    exact h (by simp [flow, productFlow, e])

/-- The larger magnitude sets the reliability, regardless of its sign. -/
def strength (i j : Y) : ℝ := max (P.mag i) (P.mag j)

/-- Half the probability of selecting this ordered pair. -/
def share (i j : Y) : ℝ := P.flow i j / P.strength i j

theorem strength_range (i j : Y) :
    0 ≤ P.strength i j ∧ P.strength i j ≤ 1 :=
  ⟨(P.mag_nonneg i).trans (le_max_left _ _), max_le (P.mag_le_one i) (P.mag_le_one j)⟩

theorem share_nonneg (i j : Y) : 0 ≤ P.share i j :=
  div_nonneg (P.flow_spec.1 i j) (P.strength_range i j).1

theorem flow_magnitudes {i j : Y} (h : P.flow i j ≠ 0) :
    0 < P.mag i ∧ 0 < P.mag j :=
  ⟨abs_pos.mpr (P.flow_signs h).1.ne', abs_pos.mpr (P.flow_signs h).2.ne⟩

theorem share_mul_strength (i j : Y) :
    P.share i j * P.strength i j = P.flow i j := by
  by_cases h : P.flow i j = 0
  · simp [share, h]
  have hp : 0 < P.strength i j :=
    lt_of_lt_of_le (P.flow_magnitudes h).1 (le_max_left _ _)
  exact div_mul_cancel₀ _ hp.ne'

theorem zero_incident (y : Y) (h : P.mag y = 0) : incident P.share y = 0 := by
  have hrow : ∀ j, P.flow y j = 0 := fun j => by
    by_contra hn
    exact (P.flow_magnitudes hn).1.ne' h
  have hcol : ∀ i, P.flow i y = 0 := fun i => by
    by_contra hn
    exact (P.flow_magnitudes hn).2.ne' h
  simp [incident, share, hrow, hcol]

/-- No symbol spends more prior mass than it has. The estimate compares
each half-weight times the local magnitude with its own flow. -/
theorem incident_le_prior (y : Y) : incident P.share y ≤ P.prior y := by
  rcases (P.mag_nonneg y).eq_or_lt with h | h
  · rw [P.zero_incident y h.symm]
    exact P.prior_nonneg y
  apply le_of_mul_le_mul_right _ h
  unfold incident
  rw [add_mul, sum_mul, sum_mul, ← (P.split_delta y).2,
    ← P.flow_spec.2.1 y, ← P.flow_spec.2.2 y]
  apply add_le_add
  · apply sum_le_sum
    intro j _
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (P.share_nonneg y j)).trans_eq
      (P.share_mul_strength y j)
  · apply sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (P.share_nonneg i y)).trans_eq
      (P.share_mul_strength i y)

/-- A single mixture, fixed before any input or price curve is selected. -/
def mix : Mixture Y where
  free y := P.prior y - incident P.share y
  weight i j := 2 * P.share i j
  rel := P.strength

theorem mix_valid : P.mix.Valid := by
  refine ⟨fun y => sub_nonneg.mpr (P.incident_le_prior y),
    fun i j => mul_nonneg (by norm_num) (P.share_nonneg i j), P.strength_range, ?_⟩
  change (∑ y, (P.prior y - incident P.share y)) + (∑ i, ∑ j, 2 * P.share i j) = 1
  simp only [sum_sub_distrib, P.sum_prior, sum_incident, ← mul_sum, sub_add_cancel]

theorem mix_support {i j : Y} (h : 0 < P.mix.weight i j) :
    0 < P.bias i ∧ P.bias j < 0 := by
  apply P.flow_signs
  intro hz
  simp [mix, share, hz] at h

theorem mix_free_of_zero (y : Y) (h : P.mag y = 0) :
    P.mix.free y = P.prior y := by
  change P.prior y - incident P.share y = _
  rw [P.zero_incident y h, sub_zero]

/-- For a positive magnitude, the residual is the sum of the unused
portions at that endpoint. For each matched pair it is zero on the
larger side and h/l - h/u on the smaller side, including ties. -/
theorem mix_free_of_ne_zero (y : Y) (h : P.mag y ≠ 0) :
    P.mix.free y =
      (∑ j, (P.flow y j / P.mag y - P.share y j)) +
      (∑ i, (P.flow i y / P.mag y - P.share i y)) := by
  have hmass : P.supply y / P.mag y + P.demand y / P.mag y = P.prior y := by
    rw [← add_div, (P.split_delta y).2, mul_div_cancel_right₀ _ h]
  change P.prior y - incident P.share y = _
  unfold incident
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_div,
    P.flow_spec.2.1, P.flow_spec.2.2]
  linarith only [hmass]

/-! ## Exactness, separately at each input and each output -/

theorem positive_contribution (x : Bool) (i j : Y) :
    P.mix.weight i j * positive x (P.mix.rel i j) =
      P.share i j + sign x * P.flow i j := by
  change 2 * P.share i j * ((1 + sign x * P.strength i j) / 2) = _
  rw [← P.share_mul_strength i j]
  ring

theorem negative_contribution (x : Bool) (i j : Y) :
    P.mix.weight i j * negative x (P.mix.rel i j) =
      P.share i j - sign x * P.flow i j := by
  change 2 * P.share i j * ((1 - sign x * P.strength i j) / 2) = _
  rw [← P.share_mul_strength i j]
  ring

theorem mix_exact (x : Bool) (y : Y) : P.mix.output x y = P.prob x y := by
  rw [Mixture.output_at]
  simp only [P.positive_contribution, P.negative_contribution,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, P.flow_spec.2.1, P.flow_spec.2.2]
  have hf : P.mix.free y = P.prior y - incident P.share y := rfl
  rw [hf]
  unfold incident
  calc
    _ = P.prior y + sign x * (P.supply y - P.demand y) := by ring
    _ = P.prob x y := by
      rw [(P.split_delta y).1]
      cases x <;> simp [sign, prior, delta] <;> ring

/-! ## A bound uniform over price curves -/

/-- Fair-prior expectation of a price evaluated at the absolute bias. -/
def benchmark (c : ℝ → ℝ) : ℝ := ∑ y, P.prior y * c (P.mag y)

/-- The price of the selected endpoint is bounded by the sum of both prices.
This uses no relation between prices at different reliabilities. -/
theorem strength_price (c : ℝ → ℝ) (hc : ∀ y, 0 ≤ c (P.mag y)) (i j : Y) :
    c (P.strength i j) ≤ c (P.mag i) + c (P.mag j) := by
  unfold strength
  rcases max_choice (P.mag i) (P.mag j) with h | h
  · rw [h]
    exact le_add_of_nonneg_right (hc j)
  · rw [h]
    exact le_add_of_nonneg_left (hc i)

/-- Unconditional symbols incur no binary query. Only the prices attained
by this pair of rows need to be nonnegative. -/
theorem paidCost_le (c : ℝ → ℝ) (hc : ∀ y, 0 ≤ c (P.mag y)) :
    P.mix.paidCost c ≤ 2 * P.benchmark c := by
  calc
    P.mix.paidCost c = 2 * ∑ i, ∑ j, P.share i j * c (P.strength i j) := by
      simp only [Mixture.paidCost, mix, mul_assoc, ← mul_sum]
    _ ≤ 2 * ∑ i, ∑ j, P.share i j * (c (P.mag i) + c (P.mag j)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (P.strength_price c hc i j) (P.share_nonneg i j)
    _ = 2 * ∑ y, incident P.share y * c (P.mag y) := by
      rw [sum_incident_mul P.share (fun y => c (P.mag y))]
    _ ≤ 2 * P.benchmark c := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right (P.incident_le_prior y) (hc y)

/-- The construction in the last paragraph of §4. Pricing unconditional
labels at c(0) gives the same bound when c(0) vanishes. -/
theorem decompose :
    P.mix.Valid ∧ (∀ x y, P.mix.output x y = P.prob x y) ∧
    ∀ c : ℝ → ℝ, (∀ b, 0 ≤ b → b ≤ 1 → 0 ≤ c b) → c 0 = 0 →
      P.mix.cost c ≤ 2 * P.benchmark c := by
  refine ⟨P.mix_valid, P.mix_exact, ?_⟩
  intro c hc h0
  rw [Mixture.cost, h0, mul_zero, zero_add]
  exact P.paidCost_le c fun y => hc _ (P.mag_nonneg y) (P.mag_le_one y)

end Rows

/-! ## Can the factor two be reduced?

For k ≥ 1 an output contrast lower-bounds cost at a particular price curve.
The contrast is linear in the branch probabilities, so it applies to any
valid mixture, independently of the chosen flow.
-/

/-- A nonnegative price. At k = 2 this is max(0, (3r - 1)/2). -/
def hinge (k r : ℝ) : ℝ := max 0 (((1 + r) - k * (1 - r)) / 2)

theorem hinge_zero {k : ℝ} (hk : 1 ≤ k) : hinge k 0 = 0 := by
  unfold hinge
  exact max_eq_left (by linarith)

theorem Mixture.contrast_le (M : Mixture Y) (hv : M.Valid)
    {k : ℝ} (hk : 1 ≤ k) (y : Y) :
    M.output true y - k * M.output false y ≤ M.cost (hinge k) := by
  classical
  rw [Mixture.cost, hinge_zero hk, mul_zero, zero_add]
  unfold Mixture.output Mixture.paidCost
  rw [mul_add k, add_sub_add_comm, mul_sum, ← sum_sub_distrib]
  have hf : M.free y - k * M.free y ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right hk (hv.free_nonneg y)]
  refine (add_le_add hf ?_).trans_eq (zero_add _)
  apply sum_le_sum
  intro i _
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm k (M.weight i j), ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hv.weight_nonneg i j)
  have hp : positive true (M.rel i j) - k * positive false (M.rel i j) ≤
      hinge k (M.rel i j) := by
    unfold hinge
    apply le_trans _ (le_max_right _ _)
    simp [positive, sign]
    linarith
  have hn : negative true (M.rel i j) - k * negative false (M.rel i j) ≤ 0 := by
    have hr := (hv.rel_range i j).1
    have h := mul_le_mul_of_nonneg_right hk
      (binary_law false hr (hv.rel_range i j).2).2.1
    simp [negative, sign] at h ⊢
    linarith only [hr, h]
  rw [mul_add k, add_sub_add_comm]
  refine (add_le_add ?_ ?_).trans_eq (add_zero _)
  · by_cases e : i = y
    · simpa only [if_pos e] using hp
    · simp only [if_neg e, mul_zero, sub_zero]
      exact le_max_left _ _
  · by_cases e : j = y
    · simpa only [if_pos e] using hn
    · simp [e]

/-- The rare output occurs with probability 1/2 at true and 0 at false. -/
def witness : Rows Bool where
  prob x y := if x then 1 / 2 else if y then 0 else 1
  nonneg x y := by cases x <;> cases y <;> norm_num
  total x := by cases x <;> norm_num [Fintype.sum_bool]

theorem witness_benchmark : witness.benchmark (hinge 2) = 1 / 4 := by
  norm_num [Rows.benchmark, Fintype.sum_bool, Rows.mag, Rows.bias, Rows.delta,
    Rows.prior, witness, hinge, max_def, abs_of_nonneg]

/-- Even changing the mixture cannot improve the constant uniformly.
This statement concerns the mixture model defined above. -/
theorem factor_two_necessary (M : Mixture Bool) (hv : M.Valid)
    (he : ∀ x y, M.output x y = witness.prob x y) :
    2 * witness.benchmark (hinge 2) ≤ M.cost (hinge 2) := by
  have h := M.contrast_le hv (k := 2) (by norm_num) true
  rw [he, he] at h
  rw [witness_benchmark]
  norm_num [witness] at h ⊢
  exact h

theorem factor_two_attained :
    witness.mix.cost (hinge 2) = 2 * witness.benchmark (hinge 2) := by
  exact le_antisymm
    (witness.decompose.2.2 _ (fun _ _ _ => le_max_left _ _) (hinge_zero (by norm_num)))
    (factor_two_necessary _ witness.mix_valid witness.mix_exact)

/-- A price and rows defeating any proposed smaller uniform factor,
even if the mixture can be chosen after the price is known. -/
theorem no_smaller_factor {K : ℝ} (hK : K < 2) :
    ∃ (P : Rows Bool) (c : ℝ → ℝ),
      (∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ c r) ∧ c 0 = 0 ∧
      ∀ M : Mixture Bool, M.Valid → (∀ x y, M.output x y = P.prob x y) →
        K * P.benchmark c < M.cost c := by
  refine ⟨witness, hinge 2, fun _ _ _ => le_max_left _ _,
    hinge_zero (by norm_num), ?_⟩
  intro M hv he
  apply lt_of_lt_of_le _ (factor_two_necessary M hv he)
  exact mul_lt_mul_of_pos_right hK (by rw [witness_benchmark]; norm_num)

end FXUpper

#print axioms FXUpper.productFlow_marginals
#print axioms FXUpper.binary_law
#print axioms FXUpper.Rows.mix_support
#print axioms FXUpper.Rows.mix_free_of_zero
#print axioms FXUpper.Rows.mix_free_of_ne_zero
#print axioms FXUpper.Rows.mix_valid
#print axioms FXUpper.Rows.mix_exact
#print axioms FXUpper.Rows.paidCost_le
#print axioms FXUpper.Rows.decompose
#print axioms FXUpper.Mixture.contrast_le
#print axioms FXUpper.witness_benchmark
#print axioms FXUpper.factor_two_necessary
#print axioms FXUpper.factor_two_attained
#print axioms FXUpper.no_smaller_factor
