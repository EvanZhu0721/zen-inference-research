import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact sampling from a flagged sign

The last step of `review/hhpres/frontier.md`, for a finite alphabet of any size.
The bit `true` denotes the positive sign. All distributions are real mass functions.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace WeakFlow

variable {Ω : Type*} [Fintype Ω]

/-- The only data required from the target experiment. -/
structure Laws (Ω : Type*) [Fintype Ω] where
  π : Bool → Ω → ℝ
  nonneg : ∀ g x, 0 ≤ π g x
  total : ∀ g, ∑ x, π g x = 1

def sign (g : Bool) : ℝ := if g then 1 else -1

namespace Laws

variable (P : Laws Ω)

def p (x : Ω) : ℝ := (P.π true x + P.π false x) / 2
def b (x : Ω) : ℝ := (P.π true x - P.π false x) / (2 * P.p x)
def I : ℝ := ∑ x, P.p x * P.b x ^ 2
def τ : ℝ := ∑ x, P.p x * |P.b x|
def L : ℝ := 64 * P.I

theorem p_nonneg (x : Ω) : 0 ≤ P.p x := by
  unfold p
  linarith [P.nonneg true x, P.nonneg false x]

theorem p_total : ∑ x, P.p x = 1 := by
  unfold p
  rw [← sum_div, sum_add_distrib, P.total, P.total]
  norm_num

theorem b_null {x : Ω} (h : P.p x = 0) : P.b x = 0 := by simp [b, h]

theorem pb (x : Ω) : P.p x * P.b x = (P.π true x - P.π false x) / 2 := by
  rcases (P.p_nonneg x).eq_or_lt with h | h
  · rw [← h, zero_mul]
    unfold p at h
    linarith [P.nonneg true x, P.nonneg false x]
  · unfold b
    field_simp [h.ne']
    ring

theorem b_bound (x : Ω) : |P.b x| ≤ 1 := by
  rcases (P.p_nonneg x).eq_or_lt with h | h
  · simp [P.b_null h.symm]
  rw [← mul_le_mul_left h, ← abs_of_pos h, ← abs_mul, abs_of_pos h, P.pb, mul_one]
  unfold p
  exact abs_le.mpr ⟨by linarith [P.nonneg true x], by linarith [P.nonneg false x]⟩

theorem reconstruct (g : Bool) (x : Ω) :
    P.p x + sign g * (P.p x * P.b x) = P.π g x := by
  rw [P.pb]
  cases g <;> simp [sign, p] <;> ring

theorem centered : ∑ x, P.p x * P.b x = 0 := by
  simp_rw [P.pb]
  rw [← sum_div, sum_sub_distrib, P.total, P.total]
  norm_num

theorem τ_overlap : P.τ = 1 - ∑ x, min (P.π true x) (P.π false x) := by
  calc
    P.τ = ∑ x, (P.p x - min (P.π true x) (P.π false x)) := by
      apply sum_congr rfl
      intro x _
      rw [← abs_of_nonneg (P.p_nonneg x), ← abs_mul, abs_of_nonneg (P.p_nonneg x), P.pb]
      unfold p
      rcases le_total (P.π true x) (P.π false x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        ring
    _ = _ := by rw [sum_sub_distrib, P.p_total]

theorem τ_nonneg : 0 ≤ P.τ :=
  sum_nonneg fun x _ => mul_nonneg (P.p_nonneg x) (abs_nonneg _)

theorem I_nonneg : 0 ≤ P.I :=
  sum_nonneg fun x _ => mul_nonneg (P.p_nonneg x) (sq_nonneg _)

/-- Nonnegative variance of the absolute bias. -/
theorem τ_sq_le_I : P.τ ^ 2 ≤ P.I := by
  have h : 0 ≤ ∑ x, P.p x * (|P.b x| - P.τ) ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (P.p_nonneg x) (sq_nonneg _)
  have point (x : Ω) : P.p x * (|P.b x| - P.τ) ^ 2 =
      P.p x * P.b x ^ 2 - P.p x * |P.b x| * (2 * P.τ) + P.p x * P.τ ^ 2 := by
    rw [sub_sq, sq_abs]
    ring
  simp_rw [point] at h
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, P.p_total] at h
  change 0 ≤ P.I - P.τ * (2 * P.τ) + 1 * P.τ ^ 2 at h
  linarith

theorem I_le_τ : P.I ≤ P.τ := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (P.p_nonneg x)
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (P.b_bound x)

/-- When information vanishes there is no need to call a sign oracle. -/
theorem zero_info (h : P.I = 0) (g : Bool) (x : Ω) : P.p x = P.π g x := by
  have ht : P.τ = 0 := by nlinarith [P.τ_sq_le_I]
  have hx : P.p x * |P.b x| = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (P.p_nonneg i) (abs_nonneg (P.b i)))).mp ht x (mem_univ _)
  have habs : |P.p x * P.b x| = 0 := by
    rw [abs_mul, abs_of_nonneg (P.p_nonneg x), hx]
  simpa [abs_eq_zero.mp habs] using P.reconstruct g x

/-- Positive and negative parts of the signed half-difference. -/
def supply (x : Ω) : ℝ := P.p x * max (P.b x) 0
def demand (x : Ω) : ℝ := P.p x * max (-P.b x) 0

theorem supply_nn (x : Ω) : 0 ≤ P.supply x :=
  mul_nonneg (P.p_nonneg x) (le_max_right _ _)

theorem demand_nn (x : Ω) : 0 ≤ P.demand x :=
  mul_nonneg (P.p_nonneg x) (le_max_right _ _)

theorem parts (x : Ω) :
    P.supply x + P.demand x = P.p x * |P.b x| ∧
    P.supply x - P.demand x = P.p x * P.b x := by
  unfold supply demand
  rcases le_total 0 (P.b x) with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]

theorem balance : (∑ x, P.supply x) = P.τ / 2 ∧ (∑ x, P.demand x) = P.τ / 2 := by
  have hs : ∑ x, (P.supply x + P.demand x) = P.τ :=
    sum_congr rfl fun x _ => (P.parts x).1
  have hd : ∑ x, (P.supply x - P.demand x) = 0 :=
    (sum_congr rfl fun x _ => (P.parts x).2).trans P.centered
  rw [sum_add_distrib] at hs
  rw [sum_sub_distrib] at hd
  constructor <;> linarith

end Laws

/-- An arbitrary matching, with the marginals imposed only at this interface. -/
structure Flow (P : Laws Ω) where
  t : Ω → Ω → ℝ
  nonneg : ∀ y z, 0 ≤ t y z
  row : ∀ y, ∑ z, t y z = P.supply y
  col : ∀ z, ∑ y, t y z = P.demand z

namespace Laws

variable (P : Laws Ω)

/-- The zero-total case works too, because every atom of either marginal is zero. -/
private theorem scale_total {a d : ℝ} (ha : 0 ≤ a) (had : a ≤ d) : a * d / d = a := by
  by_cases h : d = 0
  · rw [h, mul_zero, zero_div]
    exact le_antisymm ha (had.trans_eq h)
  exact mul_div_cancel_right₀ _ h

def productFlow : Flow P where
  t y z := P.supply y * P.demand z / (P.τ / 2)
  nonneg y z := div_nonneg (mul_nonneg (P.supply_nn y) (P.demand_nn z))
    (div_nonneg P.τ_nonneg (by norm_num))
  row y := by
    rw [← sum_div, ← mul_sum, P.balance.2]
    apply scale_total (P.supply_nn y)
    exact (single_le_sum (fun i _ => P.supply_nn i) (mem_univ y)).trans_eq P.balance.1
  col z := by
    rw [← sum_div, ← sum_mul, P.balance.1, mul_comm]
    apply scale_total (P.demand_nn z)
    exact (single_le_sum (fun i _ => P.demand_nn i) (mem_univ z)).trans_eq P.balance.2

end Laws

namespace Flow

variable {P : Laws Ω} (T : Flow P)

theorem total : (∑ y, ∑ z, T.t y z) = P.τ / 2 := by
  simp_rw [T.row]
  exact P.balance.1

theorem supported {y z : Ω} (h : 0 < T.t y z) : 0 < P.b y ∧ P.b z < 0 := by
  have hy := h.trans_le ((single_le_sum (fun i _ => T.nonneg y i) (mem_univ z)).trans_eq
    (T.row y))
  have hz := h.trans_le ((single_le_sum (fun i _ => T.nonneg i z) (mem_univ y)).trans_eq
    (T.col z))
  constructor
  · by_contra! h'
    simp [Laws.supply, max_eq_right h'] at hy
  · by_contra! h'
    simp [Laws.demand, max_eq_right (neg_nonpos.mpr h')] at hz

/-- Charge a function to both ends of each edge and then sum by symbol. -/
theorem endpoints (f : Ω → ℝ) :
    (∑ y, ∑ z, T.t y z * (f y + f z)) = ∑ x, P.p x * |P.b x| * f x := by
  have left (y : Ω) : ∑ z, T.t y z * f y = P.supply y * f y := by
    rw [← sum_mul, T.row]
  have right (z : Ω) : ∑ y, T.t y z * f z = P.demand z * f z := by
    rw [← sum_mul, T.col]
  simp_rw [mul_add, sum_add_distrib, left]
  rw [sum_comm (f := fun y z => T.t y z * f z)]
  simp_rw [right]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [← add_mul, (P.parts x).1]

end Flow

namespace Laws

variable (P : Laws Ω)

/-- Reliability, success chance (6), and chance of a positive sign given success. -/
def r (y z : Ω) : ℝ := max (Real.sqrt P.L) (max (P.b y) |P.b z|)
def s (y z : Ω) : ℝ := 2 * P.L / (3 * P.r y z ^ 2)
def q (g : Bool) (y z : Ω) : ℝ := (1 + sign g * P.r y z) / 2

theorem L_pos (h : 0 < P.I) : 0 < P.L := mul_pos (by norm_num) h

theorem sqrt_le_r (y z : Ω) : Real.sqrt P.L ≤ P.r y z := le_max_left _ _

theorem r_pos (h : 0 < P.I) (y z : Ω) : 0 < P.r y z :=
  (Real.sqrt_pos_of_pos (P.L_pos h)).trans_le (P.sqrt_le_r y z)

theorem r_le_one (u : P.I ≤ 1 / 64) (y z : Ω) : P.r y z ≤ 1 := by
  have hL : P.L ≤ 1 := by unfold L; linarith
  exact max_le (Real.sqrt_le_one.mpr hL)
    (max_le ((le_abs_self _).trans (P.b_bound y)) (P.b_bound z))

theorem s_bounds (h : 0 < P.I) (y z : Ω) : 0 < P.s y z ∧ P.s y z ≤ 2 / 3 := by
  have hd : 0 < 3 * P.r y z ^ 2 := mul_pos (by norm_num) (pow_pos (P.r_pos h y z) _)
  have hs : P.L ≤ P.r y z ^ 2 := by
    calc
      P.L = Real.sqrt P.L ^ 2 := (Real.sq_sqrt (P.L_pos h).le).symm
      _ ≤ _ := pow_le_pow_left (Real.sqrt_nonneg _) (P.sqrt_le_r y z) _
  exact ⟨div_pos (mul_pos (by norm_num) (P.L_pos h)) hd, (div_le_iff hd).mpr (by linarith)⟩

theorem q_mem (u : P.I ≤ 1 / 64) (g : Bool) (y z : Ω) :
    P.q g y z ∈ Set.Icc (0 : ℝ) 1 := by
  have hr := P.r_le_one u y z
  have hn := (Real.sqrt_nonneg _).trans (P.sqrt_le_r y z)
  cases g <;> simp only [q, sign, Bool.false_eq_true, if_false, if_true, Set.mem_Icc] <;>
    constructor <;> linarith

theorem q_mean (g : Bool) (y z : Ω) :
    P.q g y z - (1 - P.q g y z) = sign g * P.r y z := by
  unfold q
  ring

/-- For any oracle, total mass, success chance and conditional sign mean
force precisely the three joint masses used in the sampler. -/
theorem oracle_law (g : Bool) (y z : Ω) {pos neg fail : ℝ}
    (total : pos + neg + fail = 1) (success : pos + neg = P.s y z)
    (moment : pos - neg = (pos + neg) * (sign g * P.r y z)) :
    pos = P.s y z * P.q g y z ∧ neg = P.s y z * (1 - P.q g y z) ∧
    fail = 1 - P.s y z := by
  rw [success] at moment
  unfold q
  constructor
  · linarith
  constructor <;> linarith

/-- Outside the weak regime this particular conditional coin cannot exist. -/
theorem invalid_above (u : 1 / 64 < P.I) (y z : Ω) : 1 < P.q true y z := by
  have hL : 1 < P.L := by unfold L; linarith
  have hr := (lt_of_not_ge (mt Real.sqrt_le_one.mp (not_le.mpr hL))).trans_le (P.sqrt_le_r y z)
  simp only [q, sign, if_true]
  linarith

end Laws

namespace Flow

variable {P : Laws Ω} (T : Flow P)

/-- The branch distribution is independent of the true sign. -/
def w (y z : Ω) : ℝ := 2 * T.t y z / (P.r y z * P.s y z)
def W : ℝ := ∑ y, ∑ z, T.w y z
def cost : ℝ := ∑ y, ∑ z, T.t y z * P.r y z

theorem w_nonneg (h : 0 < P.I) (y z : Ω) : 0 ≤ T.w y z :=
  (div_nonneg (mul_nonneg (by norm_num) (T.nonneg y z))
    (mul_nonneg (P.r_pos h y z).le (P.s_bounds h y z).1.le))

theorem w_formula (h : 0 < P.I) (y z : Ω) :
    T.w y z = 3 / P.L * (T.t y z * P.r y z) := by
  unfold w Laws.s
  field_simp [(P.r_pos h y z).ne', (P.L_pos h).ne']
  ring

theorem W_formula (h : 0 < P.I) : T.W = 3 / P.L * T.cost := by
  unfold W cost
  simp_rw [T.w_formula h, mul_sum]

/-- The charge estimate as printed in the manuscript. -/
theorem cost_bound : T.cost ≤ Real.sqrt P.L * P.τ / 2 + P.I := by
  have hI : (∑ x, P.p x * |P.b x| * |P.b x|) = P.I := by
    apply sum_congr rfl
    intro x _
    rw [mul_assoc, ← sq, sq_abs]
  calc
    T.cost ≤ ∑ y, ∑ z, (T.t y z * Real.sqrt P.L + T.t y z * (|P.b y| + |P.b z|)) := by
      apply sum_le_sum
      intro y _
      apply sum_le_sum
      intro z _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (T.nonneg y z)
      have hy := abs_nonneg (P.b y)
      have hz := abs_nonneg (P.b z)
      have hl := Real.sqrt_nonneg P.L
      exact max_le (by linarith) (max_le (by linarith [le_abs_self (P.b y)]) (by linarith))
    _ = _ := by
      simp_rw [sum_add_distrib, ← sum_mul]
      rw [T.total, T.endpoints (fun x => |P.b x|), hI]
      ring

theorem paper_bound (h : 0 < P.I) :
    T.W ≤ 3 / P.L * (Real.sqrt P.L * P.τ / 2 + P.I) ∧
    3 / P.L * (Real.sqrt P.L * P.τ / 2 + P.I) ≤ 3 / 16 + 3 / 64 ∧
    (3 : ℝ) / 16 + 3 / 64 < 1 := by
  have hl := P.L_pos h
  have ht : 8 * P.τ ≤ Real.sqrt P.L := by
    apply (Real.le_sqrt (mul_nonneg (by norm_num) P.τ_nonneg) hl.le).mpr
    unfold Laws.L
    nlinarith [P.τ_sq_le_I]
  have hprod := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg P.L)
  have hs := Real.sq_sqrt hl.le
  have he : P.L = 64 * P.I := rfl
  refine ⟨?_, ?_, by norm_num⟩
  · rw [T.W_formula h]
    exact mul_le_mul_of_nonneg_left T.cost_bound (div_nonneg (by norm_num) hl.le)
  · rw [div_mul_eq_mul_div, div_le_iff hl]
    linarith

/-!
A sharper estimate. Split the baseline reliability evenly between the two ends.
The charge at a symbol of absolute bias x is x * (max ρ x - ρ/2), for ρ = √L.
-/
private theorem charge_bound {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) :
    x * (max ρ x - ρ / 2) ≤ 2 * x ^ 2 + ρ ^ 2 / 32 := by
  rcases le_total x ρ with h | h
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (x - ρ / 8)]
  · rw [max_eq_right h]
    nlinarith [mul_nonneg hx hρ, sq_nonneg x, sq_nonneg ρ]

theorem cost_sharp : T.cost ≤ 4 * P.I := by
  let ρ := Real.sqrt P.L
  let f := fun x => max ρ |P.b x| - ρ / 2
  have hs : ρ ^ 2 = 64 * P.I := Real.sq_sqrt (mul_nonneg (by norm_num) P.I_nonneg)
  have edge (y z : Ω) : P.r y z ≤ f y + f z := by
    have hy := le_max_left ρ |P.b y|
    have hz := le_max_left ρ |P.b z|
    change max ρ (max (P.b y) |P.b z|) ≤ _
    dsimp only [f]
    apply max_le
    · linarith
    apply max_le
    · linarith [(le_abs_self _).trans (le_max_right ρ |P.b y|)]
    · linarith [le_max_right ρ |P.b z|]
  calc
    T.cost ≤ ∑ y, ∑ z, T.t y z * (f y + f z) :=
      sum_le_sum fun y _ => sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (edge y z) (T.nonneg y z)
    _ = _ := T.endpoints f
    _ ≤ ∑ x, (2 * (P.p x * P.b x ^ 2) + P.p x * (ρ ^ 2 / 32)) := by
      apply sum_le_sum
      intro x _
      have hc : |P.b x| * f x ≤ 2 * |P.b x| ^ 2 + ρ ^ 2 / 32 :=
        charge_bound (Real.sqrt_nonneg _) (abs_nonneg _)
      rw [sq_abs] at hc
      linarith [mul_le_mul_of_nonneg_left hc (P.p_nonneg x)]
    _ = 4 * P.I := by
      rw [sum_add_distrib, ← mul_sum, ← sum_mul, P.p_total, hs]
      change 2 * P.I + 1 * (64 * P.I / 32) = _
      ring

theorem W_sharp (h : 0 < P.I) : T.W ≤ 3 / 16 := by
  rw [T.W_formula h, div_mul_eq_mul_div, div_le_iff (P.L_pos h)]
  unfold Laws.L
  linarith [T.cost_sharp]

theorem W_eq (h : 0 < P.I) (he : P.τ ^ 2 = P.I) : T.W = 3 / 16 := by
  have hs : Real.sqrt P.L = 8 * P.τ := by
    have hl : P.L = (8 * P.τ) ^ 2 := by unfold Laws.L; rw [← he]; ring
    rw [hl, Real.sqrt_sq (mul_nonneg (by norm_num) P.τ_nonneg)]
  have lower : 4 * P.I ≤ T.cost := by
    calc
      4 * P.I = ∑ y, ∑ z, T.t y z * Real.sqrt P.L := by
        simp_rw [← sum_mul]
        rw [T.total, hs, ← he]
        ring
      _ ≤ T.cost := sum_le_sum fun y _ => sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (P.sqrt_le_r y z) (T.nonneg y z)
  rw [T.W_formula h, le_antisymm T.cost_sharp lower, div_mul_eq_mul_div,
    div_eq_iff (P.L_pos h).ne']
  unfold Laws.L
  ring

/-- Unsigned mass deposited at *each* endpoint by a successful branch. -/
def debit (y z : Ω) : ℝ := T.t y z / P.r y z
def base (x : Ω) : ℝ := (∑ z, T.debit x z) + ∑ y, T.debit y x
def residual (x : Ω) : ℝ := P.p x - T.base x
def unused : ℝ := 1 - T.W
def failures : ℝ := ∑ y, ∑ z, T.w y z * (1 - P.s y z)
def pool : ℝ := T.unused + T.failures
def fallback (x : Ω) : ℝ := T.residual x / T.pool

theorem debit_nonneg (h : 0 < P.I) (y z : Ω) : 0 ≤ T.debit y z :=
  div_nonneg (T.nonneg y z) (P.r_pos h y z).le

theorem success_mass (h : 0 < P.I) (y z : Ω) :
    T.w y z * P.s y z = T.debit y z + T.debit y z := by
  unfold w debit
  field_simp [(P.r_pos h y z).ne', (P.s_bounds h y z).1.ne']
  ring

/-- Use a strictly positive multiplier even at symbols with zero bias. -/
theorem base_le (h : 0 < P.I) (x : Ω) : T.base x ≤ P.p x := by
  let m := max (Real.sqrt P.L) |P.b x|
  have hm : 0 < m := (Real.sqrt_pos_of_pos (P.L_pos h)).trans_le (le_max_left _ _)
  have edge (y z : Ω) (he : 0 < T.t y z → m ≤ P.r y z) :
      T.debit y z * m ≤ T.t y z := by
    rcases (T.nonneg y z).eq_or_lt with ht | ht
    · simp [debit, ← ht]
    calc
      T.debit y z * m ≤ T.debit y z * P.r y z :=
        mul_le_mul_of_nonneg_left (he ht) (T.debit_nonneg h y z)
      _ = T.t y z := div_mul_cancel₀ _ (P.r_pos h y z).ne'
  apply le_of_mul_le_mul_right _ hm
  calc
    T.base x * m ≤ (∑ z, T.t x z) + ∑ y, T.t y x := by
      rw [base, add_mul, sum_mul, sum_mul]
      apply add_le_add
      · apply sum_le_sum
        intro z _
        apply edge
        intro ht
        apply max_le (P.sqrt_le_r x z)
        rw [abs_of_pos (T.supported ht).1]
        exact (le_max_left _ _).trans (le_max_right _ _)
      · exact sum_le_sum fun y _ => edge y x fun _ =>
          max_le (P.sqrt_le_r y x) ((le_max_right _ _).trans (le_max_right _ _))
    _ = P.p x * |P.b x| := by rw [T.row, T.col, (P.parts x).1]
    _ ≤ P.p x * m := mul_le_mul_of_nonneg_left (le_max_right _ _) (P.p_nonneg x)

theorem residual_nonneg (h : 0 < P.I) (x : Ω) : 0 ≤ T.residual x :=
  sub_nonneg.mpr (T.base_le h x)

theorem failures_nonneg (h : 0 < P.I) : 0 ≤ T.failures :=
  sum_nonneg fun y _ => sum_nonneg fun z _ => mul_nonneg (T.w_nonneg h y z)
    (sub_nonneg.mpr ((P.s_bounds h y z).2.trans (by norm_num)))

theorem pool_pos (h : 0 < P.I) : 0 < T.pool := by
  unfold pool unused
  linarith [T.W_sharp h, T.failures_nonneg h]

/-- The common mass left over is exactly the chance of reaching the fallback. -/
theorem residual_total (h : 0 < P.I) : ∑ x, T.residual x = T.pool := by
  have he : ∑ x, T.base x = T.W - T.failures := by
    unfold base W failures
    rw [sum_add_distrib, sum_comm (f := fun x y => T.debit y x),
      ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    rw [← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    rw [← T.success_mass h, mul_sub, mul_one, sub_sub_cancel]
  unfold residual pool unused
  rw [sum_sub_distrib, P.p_total, he]
  ring

theorem pool_le_one (h : 0 < P.I) : T.pool ≤ 1 := by
  rw [← T.residual_total h, ← P.p_total]
  apply sum_le_sum
  intro x _
  exact sub_le_self _ (add_nonneg (sum_nonneg fun z _ => T.debit_nonneg h x z)
    (sum_nonneg fun y _ => T.debit_nonneg h y x))

theorem fallback_total (h : 0 < P.I) : ∑ x, T.fallback x = 1 := by
  unfold fallback
  rw [← sum_div, T.residual_total h, div_self (T.pool_pos h).ne']

theorem fallback_mem (h : 0 < P.I) (x : Ω) : T.fallback x ∈ Set.Icc (0 : ℝ) 1 := by
  have hf (i : Ω) : 0 ≤ T.fallback i :=
    div_nonneg (T.residual_nonneg h i) (T.pool_pos h).le
  exact ⟨hf x, (single_le_sum (fun i _ => hf i) (mem_univ x)).trans_eq (T.fallback_total h)⟩

theorem w_mem (h : 0 < P.I) (y z : Ω) : T.w y z ∈ Set.Icc (0 : ℝ) 1 := by
  have a : T.w y z ≤ ∑ i, T.w y i := single_le_sum (fun i _ => T.w_nonneg h y i) (mem_univ z)
  have b : (∑ i, T.w y i) ≤ T.W :=
    single_le_sum (fun i _ => sum_nonneg (fun j _ => T.w_nonneg h i j)) (mem_univ y)
  exact ⟨T.w_nonneg h y z, a.trans (b.trans ((T.W_sharp h).trans (by norm_num)))⟩

theorem unused_mem (h : 0 < P.I) : T.unused ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : 0 ≤ T.W := sum_nonneg fun y _ => sum_nonneg fun z _ => T.w_nonneg h y z
  unfold unused
  constructor <;> linarith [T.W_sharp h]

/-- The joint mass of choosing an edge, succeeding and seeing a positive sign. -/
theorem positive_mass (h : 0 < P.I) (g : Bool) (y z : Ω) :
    T.w y z * P.s y z * P.q g y z = T.debit y z + sign g * T.t y z := by
  rw [T.success_mass h]
  have hd : T.debit y z * P.r y z = T.t y z := div_mul_cancel₀ _ (P.r_pos h y z).ne'
  calc
    _ = T.debit y z + sign g * (T.debit y z * P.r y z) := by unfold Laws.q; ring
    _ = _ := by rw [hd]

theorem negative_mass (h : 0 < P.I) (g : Bool) (y z : Ω) :
    T.w y z * P.s y z * (1 - P.q g y z) = T.debit y z - sign g * T.t y z := by
  rw [mul_sub, mul_one, T.positive_mass h, T.success_mass h]
  ring

open scoped Classical in
def hit (x y : Ω) : ℝ := if x = y then 1 else 0

/-- Expand the actual sampling procedure before simplifying any probabilities.
An unused branch and a flagged failure both draw from the same fallback law. -/
def output (g : Bool) (x : Ω) : ℝ :=
  T.unused * T.fallback x +
    ∑ y, ∑ z, T.w y z *
      (P.s y z * (P.q g y z * hit x y + (1 - P.q g y z) * hit x z) +
       (1 - P.s y z) * T.fallback x)

private theorem hit_sum (x : Ω) (A B : Ω → Ω → ℝ) :
    (∑ y, ∑ z, (A y z * hit x y + B y z * hit x z)) =
      (∑ z, A x z) + ∑ y, B y x := by
  simp_rw [sum_add_distrib]
  rw [sum_comm (f := fun y z => A y z * hit x y)]
  classical
  simp [hit, mul_ite, Finset.sum_ite_eq]

theorem routes (g : Bool) (x : Ω) :
    T.output g x = T.pool * T.fallback x +
      ((∑ z, T.w x z * P.s x z * P.q g x z) +
        ∑ y, T.w y x * P.s y x * (1 - P.q g y x)) := by
  let A := fun y z => T.w y z * P.s y z * P.q g y z
  let B := fun y z => T.w y z * P.s y z * (1 - P.q g y z)
  have split : T.output g x = T.unused * T.fallback x +
      ((∑ y, ∑ z, (A y z * hit x y + B y z * hit x z)) + T.failures * T.fallback x) := by
    unfold output failures
    rw [sum_mul, ← sum_add_distrib]
    apply congrArg (T.unused * T.fallback x + ·)
    apply sum_congr rfl
    intro y _
    rw [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    dsimp only [A, B]
    ring
  rw [split, hit_sum, pool]
  dsimp only [A, B]
  ring

/-- Pointwise equality for either input bit, including arbitrary null symbols. -/
theorem exact_law (h : 0 < P.I) (g : Bool) (x : Ω) : T.output g x = P.π g x := by
  have hf : T.pool * T.fallback x = T.residual x := by
    rw [fallback, mul_comm, div_mul_cancel₀ _ (T.pool_pos h).ne']
  rw [T.routes, hf]
  simp_rw [T.positive_mass h, T.negative_mass h]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, T.row, T.col,
    ← P.reconstruct g x, ← (P.parts x).2, residual, base]
  ring

/-- Every stochastic choice and the induced law, for the very same flow. -/
structure Certified (T : Flow P) : Prop where
  reliability : ∀ y z, P.r y z ∈ Set.Icc (Real.sqrt P.L) 1
  success : ∀ y z, 0 < P.s y z ∧ P.s y z ≤ 2 / 3
  coin : ∀ g y z, P.q g y z ∈ Set.Icc (0 : ℝ) 1
  mean : ∀ g y z, P.q g y z - (1 - P.q g y z) = sign g * P.r y z
  branch : ∀ y z, T.w y z ∈ Set.Icc (0 : ℝ) 1
  skip : T.unused ∈ Set.Icc (0 : ℝ) 1
  total : T.unused + (∑ y, ∑ z, T.w y z) = 1
  budget : T.W ≤ 3 / 16
  common : 0 < T.pool ∧ T.pool ≤ 1 ∧ (∑ x, T.residual x) = T.pool
  fallback : ∀ x, T.fallback x ∈ Set.Icc (0 : ℝ) 1
  normalized : ∑ x, T.fallback x = 1
  correct : ∀ g x, T.output g x = P.π g x

theorem certified (h : 0 < P.I) (u : P.I ≤ 1 / 64) : T.Certified where
  reliability y z := ⟨P.sqrt_le_r y z, P.r_le_one u y z⟩
  success := P.s_bounds h
  coin := P.q_mem u
  mean := P.q_mean
  branch := T.w_mem h
  skip := T.unused_mem h
  total := sub_add_cancel _ _
  budget := T.W_sharp h
  common := ⟨T.pool_pos h, T.pool_le_one h, T.residual_total h⟩
  fallback := T.fallback_mem h
  normalized := T.fallback_total h
  correct := T.exact_law h

end Flow

namespace Laws

variable (P : Laws Ω)

/-- No matching, moment bounds or marginal identities are needed from the caller. -/
theorem weak_sampler (h : 0 < P.I) (u : P.I ≤ 1 / 64) : P.productFlow.Certified :=
  P.productFlow.certified h u

def sample (g : Bool) (x : Ω) : ℝ :=
  if P.I = 0 then P.p x else P.productFlow.output g x

theorem sample_exact (u : P.I ≤ 1 / 64) (g : Bool) (x : Ω) : P.sample g x = P.π g x := by
  unfold sample
  rcases P.I_nonneg.eq_or_lt with h | h
  · rw [if_pos h.symm, P.zero_info h.symm]
  · rw [if_neg h.ne', (P.weak_sampler h u).correct]

end Laws

/-! A parametric witness for sharpness within the admissible regime. -/
namespace Symmetric

/-- Flip the input bit with probability (1-a)/2. -/
def channel (a : ℝ) (ha : 0 < a) (hu : a ≤ 1 / 8) : Laws Bool where
  π g x := if g = x then (1 + a) / 2 else (1 - a) / 2
  nonneg g x := by dsimp only; split <;> linarith
  total g := by cases g <;> simp [Fintype.sum_bool] <;> ring

variable (a : ℝ) (ha : 0 < a) (hu : a ≤ 1 / 8)

theorem moments : (channel a ha hu).τ = a ∧ (channel a ha hu).I = a ^ 2 := by
  have hp (x : Bool) : (channel a ha hu).p x = 1 / 2 := by
    cases x <;> simp [Laws.p, channel] <;> ring
  have hb (x : Bool) : |(channel a ha hu).b x| = a := by
    have eqn : (channel a ha hu).b x = if x then a else -a := by
      rw [Laws.b, hp]
      cases x <;> simp [channel] <;> ring
    rw [eqn]
    split <;> simp [abs_of_pos ha]
  have hb2 (x : Bool) : (channel a ha hu).b x ^ 2 = a ^ 2 := by rw [← sq_abs, hb]
  unfold Laws.τ Laws.I
  simp_rw [hp, hb, hb2, Fintype.sum_bool]
  constructor <;> ring

theorem attained (T : Flow (channel a ha hu)) : T.Certified ∧ T.W = 3 / 16 := by
  obtain ⟨ht, hi⟩ := moments a ha hu
  have h : 0 < (channel a ha hu).I := hi.symm ▸ pow_pos ha 2
  have u : (channel a ha hu).I ≤ 1 / 64 := by
    rw [hi]
    nlinarith [mul_le_mul_of_nonneg_left hu ha.le]
  exact ⟨T.certified h u, T.W_eq h (by rw [ht, hi])⟩

end Symmetric

end WeakFlow

#print axioms WeakFlow.Laws.τ_overlap
#print axioms WeakFlow.Laws.I_le_τ
#print axioms WeakFlow.Laws.oracle_law
#print axioms WeakFlow.Laws.weak_sampler
#print axioms WeakFlow.Laws.sample_exact
#print axioms WeakFlow.Flow.exact_law
#print axioms WeakFlow.Flow.certified
#print axioms WeakFlow.Flow.paper_bound
#print axioms WeakFlow.Flow.W_sharp
#print axioms WeakFlow.Symmetric.attained
#print axioms WeakFlow.Laws.invalid_above
