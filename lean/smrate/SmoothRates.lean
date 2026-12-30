import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar estimates for smoothed recursive majority

Depth increases from the root (0) to the leaves (H). Both recurrences
below constrain only the finite tree. In particular, they have no step
at height zero. The last section takes the weighted cylinder estimate
as input and works over the reals, even for the degree.
-/

namespace SmoothRates
noncomputable section

def r : ℝ := 1 + 2 * Real.sqrt 6 / 3
def β : ℝ := 5 - 2 * Real.sqrt 6
def e (j : ℕ) : ℝ := (7 / 8 : ℝ) ^ j / 16
def C (j : ℕ) : ℝ := r - 3 * e j

def PriceRec (H : ℕ) (A : ℕ → ℝ) : Prop :=
  A H = 1 ∧ ∀ j < H, A j = C j * A (j + 1)

def VarianceRec (H : ℕ) (V : ℕ → ℝ) : Prop :=
  V H = 0 ∧ ∀ j < H,
    V j = (3 * V (j + 1) + (3 - C j) ^ 2 * (1 - e j) / e j) / C j ^ 2

private theorem backward_sequence (H : ℕ) (leaf : ℝ) (step : ℕ → ℝ → ℝ) :
    ∃ u : ℕ → ℝ, u H = leaf ∧ ∀ j < H, u j = step j (u (j + 1)) := by
  let w : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) leaf (fun k v => step (H - (k + 1)) v)
  refine ⟨fun j => w (H - j), ?_, ?_⟩
  · change w (H - H) = leaf
    rw [Nat.sub_self]
    rfl
  · intro j hj
    change w (H - j) = step j (w (H - (j + 1)))
    have hs : H - j = H - (j + 1) + 1 := by omega
    rw [hs]
    change step (H - (H - (j + 1) + 1)) (w (H - (j + 1))) = _
    rw [show H - (H - (j + 1) + 1) = j by omega]

/-- The scalar hypotheses have simultaneous witnesses at every height. -/
theorem recurrences_exist (H : ℕ) : ∃ A V, PriceRec H A ∧ VarianceRec H V := by
  obtain ⟨A, hA⟩ := backward_sequence H 1 (fun j a => C j * a)
  obtain ⟨V, hV⟩ := backward_sequence H 0
    (fun j v => (3 * v + (3 - C j) ^ 2 * (1 - e j) / e j) / C j ^ 2)
  exact ⟨A, V, hA, hV⟩

/-! ## The two prices and the depth schedule -/

theorem sqrt_six_bounds : 235 / 96 < Real.sqrt 6 ∧ Real.sqrt 6 < 49 / 20 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

theorem r_bounds : 379 / 144 < r ∧ r < 3 := by
  unfold r
  constructor <;> linarith only [sqrt_six_bounds.1, sqrt_six_bounds.2]

theorem r_pos : 0 < r := by linarith only [r_bounds.1]

theorem beta_bounds : 1 / 10 < β ∧ β < 1 / 9 := by
  unfold β
  constructor <;> linarith only [sqrt_six_bounds.1, sqrt_six_bounds.2]

theorem beta_eq : β = 8 - 3 * r := by
  unfold β r
  ring

theorem beta_identity : 1 - 2 * β = β * (8 - β) := by
  unfold β
  linarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

/-- At the actual value of the formal parameter, the two gate prices
in the finite test are proportional for every smoothing probability. -/
theorem gate_proportion (x : ℝ) :
    (1 - 2 * β) / 3 - 3 * β * x = β * (r - 3 * x) := by
  rw [beta_identity, beta_eq]
  ring

theorem e_zero : e 0 = 1 / 16 := by simp [e]

theorem e_succ (j : ℕ) : e (j + 1) = (7 / 8) * e j := by
  unfold e
  rw [pow_succ]
  ring

theorem e_pos (j : ℕ) : 0 < e j :=
  div_pos (pow_pos (by norm_num) j) (by norm_num)

theorem e_le (j : ℕ) : e j ≤ 1 / 16 := by
  induction j with
  | zero => exact e_zero.le
  | succ j ih => rw [e_succ]; linarith only [ih]

theorem e_reciprocal (j : ℕ) : e j * (8 / 7 : ℝ) ^ j = 1 / 16 := by
  unfold e
  rw [div_mul_eq_mul_div, ← mul_pow]
  norm_num

theorem C_bounds (j : ℕ) : 22 / 9 ≤ C j ∧ C j < r := by
  unfold C
  constructor <;> linarith only [r_bounds.1, e_le j, e_pos j]

theorem C_pos (j : ℕ) : 0 < C j := by linarith only [(C_bounds j).1]

/-- The gate test's interval alone does not imply the specific floor
22/9 used below, even at a strictly interior parameter. -/
theorem interval_insufficient :
    ∃ z : ℝ, 1 / 10 < z ∧ z < 1 / 9 ∧ (8 - z) / 3 - 3 * e 0 < 22 / 9 := by
  refine ⟨7 / 64, ?_⟩
  rw [e_zero]
  norm_num

/-! ## Price relative to the unsmoothed price -/

def ratio (H : ℕ) (A : ℕ → ℝ) (j : ℕ) : ℝ := A j / r ^ (H - j)

variable {H j : ℕ} {A V : ℕ → ℝ}

theorem ratio_step (hA : PriceRec H A) (hj : j < H) :
    r * ratio H A j = C j * ratio H A (j + 1) := by
  have hs : H - j = H - (j + 1) + 1 := by omega
  unfold ratio
  rw [hA.2 j hj, hs, pow_succ', ← mul_div_assoc,
    mul_div_mul_left _ _ r_pos.ne', mul_div_assoc]

/-- The loss at a step is at most 3 eⱼ in units of r times the ratio.
The tail 24 eⱼ pays exactly this amount as j increases by one. -/
theorem ratio_bounds (hA : PriceRec H A) (hj : j ≤ H) :
    r - 24 * (e j - e H) ≤ r * ratio H A j ∧ ratio H A j ≤ 1 := by
  induction hj using Nat.decreasingInduction with
  | self => simp [ratio, hA.1]
  | of_succ j hj ih =>
    have step := ratio_step hA hj
    constructor
    · have loss := mul_le_mul_of_nonneg_left ih.2 (e_pos j).le
      have prev := ih.1
      rw [e_succ] at prev
      unfold C at step
      linarith only [step, loss, prev]
    · apply (mul_le_mul_left r_pos).mp
      rw [step, mul_one]
      exact (mul_le_of_le_one_right (C_pos j).le ih.2).trans (C_bounds j).2.le

theorem ratio_lower (hA : PriceRec H A) (hj : j ≤ H) :
    3 / 7 ≤ ratio H A j := by
  apply (mul_le_mul_left r_pos).mp
  linarith only [(ratio_bounds hA hj).1, e_le j, e_pos H, r_bounds.1]

theorem price_lower (hA : PriceRec H A) (hj : j ≤ H) :
    3 / 7 * r ^ (H - j) ≤ A j :=
  (le_div_iff (pow_pos r_pos (H - j))).mp (ratio_lower hA hj)

theorem root_price (hA : PriceRec H A) : 3 / 7 * r ^ H ≤ A 0 := by
  simpa using price_lower hA (Nat.zero_le H)

/-- Identify the normalized root price with the finite product in the text. -/
theorem ratio_product (hA : PriceRec H A) :
    ratio H A 0 = ∏ i in Finset.range H, (1 - 3 * e i / r) := by
  have prefix_eq (j : ℕ) (hj : j ≤ H) :
      ratio H A 0 = (∏ i in Finset.range j, (1 - 3 * e i / r)) * ratio H A j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs : ratio H A j = (1 - 3 * e j / r) * ratio H A (j + 1) := by
        apply mul_left_cancel₀ r_pos.ne'
        rw [ratio_step hA hj, ← mul_assoc, mul_sub, mul_one,
          ← mul_div_assoc, mul_div_cancel_left₀ _ r_pos.ne']
        rfl
      rw [ih (Nat.le_of_lt hj), hs, Finset.prod_range_succ, mul_assoc]
  simpa [ratio, hA.1] using prefix_eq H le_rfl

theorem product_lower (H : ℕ) :
    3 / 7 ≤ ∏ i in Finset.range H, (1 - 3 * e i / r) := by
  obtain ⟨A, _, hA, _⟩ := recurrences_exist H
  rw [← ratio_product hA]
  exact ratio_lower hA (Nat.zero_le H)

/-- Admissibility of the second price B = β A on every subtree. -/
theorem price_proportion (hA : PriceRec H A) (hj : j ≤ H) :
    0 < β * A j ∧ β * A j ≤ A j / 8 := by
  have ha : 0 < A j :=
    lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos r_pos _)) (price_lower hA hj)
  constructor
  · exact mul_pos (by linarith only [beta_bounds.1]) ha
  · have hb : β ≤ 1 / 8 := by linarith only [beta_bounds.2]
    linarith only [mul_le_mul_of_nonneg_right hb ha.le]

/-- The two formal outputs of the gate test, rescaled by the child price. -/
theorem gate_prices (hA : PriceRec H A) (hj : j < H) :
    A j = ((8 - β) / 3 - 3 * e j) * A (j + 1) ∧
    β * A j = ((1 - 2 * β) / 3 - 3 * β * e j) * A (j + 1) := by
  rw [hA.2 j hj, gate_proportion, beta_eq]
  unfold C
  constructor <;> ring

/-! ## Second moments -/

/-- A single variance update. Scaling by x makes the induction bound
independent of depth. Only the ratio 7/8 and bounds on the gate enter. -/
theorem variance_step {x c v : ℝ} (hx : 0 < x) (hlo : 22 / 9 ≤ c) (hhi : c ≤ 3)
    (hnext : (7 / 8 * x) * v ≤ 1 / 8) :
    x * ((3 * v + (3 - c) ^ 2 * (1 - x) / x) / c ^ 2) ≤ 1 / 8 := by
  have hc : 0 < c := by linarith only [hlo]
  have hc2 : (22 / 9 : ℝ) ^ 2 ≤ c ^ 2 :=
    sq_le_sq' (by linarith only [hc]) hlo
  have noise : (3 - c) ^ 2 * (1 - x) ≤ (3 - 22 / 9 : ℝ) ^ 2 := by
    apply (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ hx.le)).trans
    exact sq_le_sq' (by linarith only [hhi]) (by linarith only [hlo])
  rw [← mul_div_assoc, div_le_iff (pow_pos hc 2), mul_add,
    ← mul_div_assoc, mul_div_cancel_left₀ _ hx.ne']
  linarith only [hnext, noise, hc2]

/-- The leaf initializes the invariant even if it is the root. -/
theorem scaled_variance (hV : VarianceRec H V) (hj : j ≤ H) :
    0 ≤ V j ∧ e j * V j ≤ 1 / 8 := by
  induction hj using Nat.decreasingInduction with
  | self => rw [hV.1]; norm_num
  | of_succ j hj ih =>
    rw [hV.2 j hj]
    constructor
    · have h : 0 ≤ 1 - e j := by linarith only [e_le j]
      exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) ih.1)
        (div_nonneg (mul_nonneg (sq_nonneg _) h) (e_pos j).le)) (sq_nonneg _)
    · apply variance_step (e_pos j) (C_bounds j).1 ((C_bounds j).2.trans r_bounds.2).le
      rw [← e_succ]
      exact ih.2

theorem variance_bounds (hV : VarianceRec H V) (hj : j ≤ H) :
    0 ≤ V j ∧ V j ≤ 2 * (8 / 7 : ℝ) ^ j := by
  obtain ⟨lo, hi⟩ := scaled_variance hV hj
  refine ⟨lo, (mul_le_mul_left (e_pos j)).mp ?_⟩
  linarith only [hi, e_reciprocal j]

theorem root_variance (hV : VarianceRec H V) : V 0 ≤ 2 := by
  simpa using (variance_bounds hV (Nat.zero_le H)).2

theorem root_rms (hV : VarianceRec H V) : Real.sqrt (1 + V 0) ≤ Real.sqrt 3 :=
  Real.sqrt_le_sqrt (by linarith only [root_variance hV])

/-! ## The one-third error bound -/

theorem sqrt_three_lt : Real.sqrt 3 < 26 / 15 :=
  (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

/-- m may be the root RMS or any smaller bound on the absolute moment.
The stated rational estimates actually suffice for a strict 1/60. -/
theorem degree_margin {d m : ℝ} (hA : PriceRec H A) (hm : m ≤ Real.sqrt 3)
    (hw : A 0 * (1 - m / 3 - (1 + β) / 3) ≤ 4 / 3 * d) :
    r ^ H / 60 < d := by
  have hp := root_price hA
  have ha : 0 < A 0 := lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos r_pos H)) hp
  have gap : 7 / 135 < 1 - m / 3 - (1 + β) / 3 := by
    linarith only [hm, sqrt_three_lt, beta_bounds.2]
  linarith only [hp, mul_lt_mul_of_pos_left gap ha, hw]

/-- Directly from the displayed weighted inequality of the text. -/
theorem degree_direct {d : ℝ} (hA : PriceRec H A)
    (hw : A 0 * (1 - Real.sqrt 3 / 3 - (1 + β) / 3) ≤ 4 / 3 * d) :
    r ^ H / 64 ≤ d := by
  linarith only [degree_margin hA le_rfl hw, pow_pos r_pos H]

/-- With the RMS still unevaluated, both finite recurrences are used. -/
theorem degree_from_recurrences {d : ℝ} (hA : PriceRec H A) (hV : VarianceRec H V)
    (hw : A 0 * (1 - Real.sqrt (1 + V 0) / 3 - (1 + β) / 3) ≤ 4 / 3 * d) :
    r ^ H / 64 ≤ d := by
  linarith only [degree_margin hA (root_rms hV) hw, pow_pos r_pos H]

end

#print axioms recurrences_exist
#print axioms beta_bounds
#print axioms gate_proportion
#print axioms C_bounds
#print axioms interval_insufficient
#print axioms ratio_bounds
#print axioms root_price
#print axioms product_lower
#print axioms price_proportion
#print axioms gate_prices
#print axioms variance_step
#print axioms scaled_variance
#print axioms variance_bounds
#print axioms root_rms
#print axioms degree_margin
#print axioms degree_direct
#print axioms degree_from_recurrences

end SmoothRates
