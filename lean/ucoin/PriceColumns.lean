import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding LP prices into normalized sign columns
Section 3 of `monograph/derivations/uniform-price.md`. The first argument of a
kernel is its centre, so summing its second argument sums one column.
-/

noncomputable section
open Finset Real

namespace PriceColumns

variable {ι : Type*}

abbrev Cube (ι : Type*) := ι → Bool

structure Channel (ι : Type*) where
  rate : ι → ℝ
  pos : ∀ i, 0 < rate i
  lt_one : ∀ i, rate i < 1

namespace Channel

variable (c : Channel ι)

def step (i : ι) : ℝ := log ((1 + c.rate i) / (1 - c.rate i))
def weight (i : ι) : ℝ := 1 / (c.rate i * c.step i)

theorem step_pos (i : ι) : 0 < c.step i := by
  apply Real.log_pos
  rw [one_lt_div (sub_pos.mpr (c.lt_one i))]
  linarith [c.pos i]

theorem weight_pos (i : ι) : 0 < c.weight i :=
  one_div_pos.mpr (mul_pos (c.pos i) (c.step_pos i))

theorem weight_step (i : ι) : c.weight i * c.step i = 1 / c.rate i := by
  unfold weight
  field_simp [(c.pos i).ne', (c.step_pos i).ne']
  ring

variable [Fintype ι]

def W : ℝ := ∑ i, c.weight i
def p (i : ι) : ℝ := c.weight i / c.W
def q (i : ι) : ℝ := c.p i / 8
def gamma : ℝ := 4 * c.W
def entropy : ℝ := ∑ i, c.p i * log (1 / c.p i)
def linear (t : ι → ℝ) : ℝ := ∑ i, c.weight i * t i
def cost (t : ι → ℝ) : ℝ := ∑ i, c.weight i * t i * tanh (t i / 2)
def shift (t : ι → ℝ) (i : ι) : ℝ := t i + log (8 / c.p i)
def ticks (t : ι → ℝ) (i : ι) : ℕ := ⌈c.shift t i / c.step i⌉₊
def level (t : ι → ℝ) (i : ι) : ℝ := (c.ticks t i : ℝ) * c.step i
def overhead : ℝ := c.W * (c.entropy + log 8) + ∑ i, 1 / c.rate i

theorem cost_le_linear {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) : c.cost t ≤ c.linear t := by
  refine sum_le_sum fun i _ => mul_le_of_le_one_right
    (mul_nonneg (c.weight_pos i).le (ht i)) ?_
  rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-(t i / 2))]

theorem shift_le_level (t : ι → ℝ) (i : ι) : c.shift t i ≤ c.level t i :=
  (div_le_iff (c.step_pos i)).mp (Nat.le_ceil _)

theorem ticks_le_iff (t : ι → ℝ) (i : ι) (k : ℕ) :
    c.ticks t i ≤ k ↔ c.shift t i ≤ (k : ℝ) * c.step i :=
  Nat.ceil_le.trans (div_le_iff (c.step_pos i))

theorem level_nonneg (t : ι → ℝ) (i : ι) : 0 ≤ c.level t i :=
  mul_nonneg (Nat.cast_nonneg _) (c.step_pos i).le

variable [Nonempty ι]

theorem W_pos : 0 < c.W := sum_pos (fun i _ => c.weight_pos i) univ_nonempty
theorem gamma_pos : 0 < c.gamma := mul_pos (by norm_num) c.W_pos
theorem p_pos (i : ι) : 0 < c.p i := div_pos (c.weight_pos i) c.W_pos
theorem q_pos (i : ι) : 0 < c.q i := div_pos (c.p_pos i) (by norm_num)

theorem sum_p : ∑ i, c.p i = 1 := by
  unfold p
  rw [← sum_div]
  exact div_self c.W_pos.ne'

theorem sum_q : ∑ i, c.q i = 1 / 8 := by
  unfold q
  rw [← sum_div, c.sum_p]

theorem p_le_one (i : ι) : c.p i ≤ 1 := by
  rw [← c.sum_p]
  exact single_le_sum (f := c.p) (fun j _ => (c.p_pos j).le) (mem_univ i)

theorem le_shift (t : ι → ℝ) (i : ι) : t i ≤ c.shift t i := by
  apply le_add_of_nonneg_right
  apply Real.log_nonneg
  rw [one_le_div (c.p_pos i)]
  exact (c.p_le_one i).trans (by norm_num)

theorem level_lt {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (i : ι) :
    c.level t i < c.shift t i + c.step i := by
  have h := (ht i).trans (c.le_shift t i)
  have hc := Nat.ceil_lt_add_one (div_nonneg h (c.step_pos i).le)
  have hm := mul_lt_mul_of_pos_right hc (c.step_pos i)
  rw [add_mul, one_mul, div_mul_cancel₀ _ (c.step_pos i).ne'] at hm
  exact hm

/-- The continuous surcharge is an equality before taking ceilings. -/
theorem linear_shift (t : ι → ℝ) :
    c.linear (c.shift t) = c.linear t + c.W * (c.entropy + log 8) := by
  have hlog (i : ι) : log (8 / c.p i) = log (1 / c.p i) + log 8 := by
    rw [Real.log_div (by norm_num) (c.p_pos i).ne',
      Real.log_div (by norm_num) (c.p_pos i).ne', Real.log_one]
    ring
  have hp (i : ι) : c.W * c.p i = c.weight i := by
    unfold p
    rw [mul_div_cancel₀ _ c.W_pos.ne']
  unfold linear shift entropy
  rw [mul_add c.W, mul_sum]
  simp_rw [hlog, mul_add, ← mul_assoc c.W (c.p _), hp, sum_add_distrib]
  rw [← sum_mul]
  rfl

/-- No comparison with the optimum is needed for this price increase. -/
theorem linear_level {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    c.linear (c.level t) ≤ c.linear t + c.overhead := by
  unfold overhead
  rw [← add_assoc, ← c.linear_shift, linear, linear, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← c.weight_step, ← mul_add]
  exact mul_le_mul_of_nonneg_left (c.level_lt ht i).le (c.weight_pos i).le

theorem cost_level {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    c.cost (c.level t) ≤ c.linear t + c.overhead :=
  (c.cost_le_linear (c.level_nonneg t)).trans (c.linear_level ht)

end Channel

variable [Fintype ι]

/-- The coordinate set D(x,z) is symmetric, including when it is empty. -/
def diff (x z : Cube ι) : Finset ι := univ.filter (fun i => x i ≠ z i)

def mass (r : ι → ℝ) (x z : Cube ι) : ℝ := ∏ i ∈ diff x z, r i

def partition (r : ι → ℝ) : ℝ := ∏ i, (1 + r i)

/-- The full normalized kernel of the threshold experiment. -/
def K (t : ι → ℝ) (x z : Cube ι) : ℝ :=
  exp (-(∑ i ∈ diff x z, t i)) / partition (fun i => exp (-t i))

theorem mass_self (r : ι → ℝ) (x : Cube ι) : mass r x x = 1 := by
  simp [mass, diff]

theorem diff_symm (x z : Cube ι) : diff x z = diff z x := by
  ext i
  simp [diff, ne_comm]

theorem mass_symm (r : ι → ℝ) (x z : Cube ι) : mass r x z = mass r z x := by
  rw [mass, mass, diff_symm x z]

theorem partition_le_exp {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    partition r ≤ exp (∑ i, r i) := by
  rw [Real.exp_sum]
  refine prod_le_prod (fun i _ => add_nonneg zero_le_one (hr i)) fun i _ => ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

theorem partition_ge_one {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) : 1 ≤ partition r := by
  calc
    (1 : ℝ) = ∏ _i : ι, (1 : ℝ) := by simp
    _ ≤ partition r := prod_le_prod (fun _ _ => zero_le_one)
      (fun i _ => le_add_of_nonneg_right (hr i))

theorem K_pos (t : ι → ℝ) (x z : Cube ι) : 0 < K t x z :=
  div_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one
    (partition_ge_one (fun i => (Real.exp_pos (-t i)).le)))

theorem K_le_numerator (t : ι → ℝ) (x z : Cube ι) :
    K t x z ≤ exp (-(∑ i ∈ diff x z, t i)) :=
  div_le_self (Real.exp_pos _).le (partition_ge_one (fun i => (Real.exp_pos (-t i)).le))

variable [DecidableEq ι]

/-- Each subset of flipped bits occurs exactly once. -/
theorem sum_mass (r : ι → ℝ) (x : Cube ι) : ∑ z, mass r x z = partition r := by
  let f (i : ι) (b : Bool) : ℝ := if x i ≠ b then r i else 1
  have hf (i : ι) : (∑ b, f i b) = 1 + r i := by
    rw [Fintype.sum_bool]
    cases h : x i <;> simp [f, h, add_comm]
  simp only [mass, diff, prod_filter]
  change (∑ z : Cube ι, ∏ i, f i (z i)) = _
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) f]
  simp only [hf, partition]

theorem sum_mass_off (r : ι → ℝ) (x : Cube ι) :
    ∑ z ∈ univ.erase x, mass r x z = partition r - 1 := by
  rw [sum_erase_eq_sub (mem_univ x), sum_mass, mass_self]

theorem sum_K (t : ι → ℝ) (x : Cube ι) : ∑ z, K t x z = 1 := by
  have h (z : Cube ι) :
      exp (-(∑ i ∈ diff x z, t i)) = mass (fun i => exp (-t i)) x z := by
    rw [← sum_neg_distrib, Real.exp_sum, mass]
  unfold K
  simp_rw [h]
  rw [← sum_div, sum_mass]
  exact div_self (lt_of_lt_of_le zero_lt_one
    (partition_ge_one (fun i => (Real.exp_pos (-t i)).le))).ne'

theorem K_le_one (t : ι → ℝ) (x z : Cube ι) : K t x z ≤ 1 := by
  rw [← sum_K t x]
  exact single_le_sum (f := K t x) (fun j _ => (K_pos t x j).le) (mem_univ z)

namespace Channel

variable (c : Channel ι)

/-- Argument of the logarithm in (1). The diagonal has no LP constraint. -/
def barrier (ρ v : Cube ι → ℝ) (x z : Cube ι) : ℝ :=
  max 1 (max (ρ x / ρ z) ((v x - v z) / c.gamma))

def Feasible (ρ v : Cube ι → ℝ) (x : Cube ι) (t : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ t i) ∧ ∀ z, z ≠ x →
    log (c.barrier ρ v x z) ≤ ∑ i ∈ diff x z, t i

/-- Rounding a whole family. The order of the two cube arguments is (x,z). -/
def column (t : Cube ι → ι → ℝ) (x z : Cube ι) : ℝ := K (c.level (t x)) x z

theorem barrier_le_exp {ρ v : Cube ι → ℝ} {x z : Cube ι} {t : ι → ℝ}
    (ht : c.Feasible ρ v x t) (hz : z ≠ x) :
    c.barrier ρ v x z ≤ exp (∑ i ∈ diff x z, t i) := by
  have hb : 0 < c.barrier ρ v x z := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact (Real.log_le_iff_le_exp hb).mp (ht.2 z hz)

variable [Nonempty ι]

theorem level_feasible {ρ v : Cube ι → ℝ} {x : Cube ι} {t : ι → ℝ}
    (ht : c.Feasible ρ v x t) : c.Feasible ρ v x (c.level t) := by
  refine ⟨c.level_nonneg t, fun z hz => (ht.2 z hz).trans ?_⟩
  exact sum_le_sum fun i _ => (c.le_shift t i).trans (c.shift_le_level t i)

theorem exp_neg_shift (t : ι → ℝ) (i : ι) :
    exp (-c.shift t i) = exp (-t i) * c.q i := by
  unfold shift q
  rw [neg_add, Real.exp_add, Real.exp_neg (log _),
    Real.exp_log (div_pos (by norm_num) (c.p_pos i)), inv_div]

theorem exp_neg_level (t : ι → ℝ) (i : ι) :
    exp (-c.level t i) ≤ exp (-t i) * c.q i := by
  rw [← c.exp_neg_shift, Real.exp_le_exp]
  exact neg_le_neg (c.shift_le_level t i)

/-- The shift contributes exactly q_D before rounding. -/
theorem K_level_le (t : ι → ℝ) (x z : Cube ι) :
    K (c.level t) x z ≤ exp (-(∑ i ∈ diff x z, t i)) * mass c.q x z := by
  apply (K_le_numerator _ _ _).trans
  rw [← sum_neg_distrib, ← sum_neg_distrib, Real.exp_sum, Real.exp_sum, mass,
    ← prod_mul_distrib]
  exact prod_le_prod (fun i _ => (Real.exp_pos _).le) (fun i _ => c.exp_neg_level t i)

/-- One inequality pays for both probability and downhill price. -/
theorem K_mul_barrier {ρ v : Cube ι → ℝ} {x z : Cube ι} {t : ι → ℝ}
    (ht : c.Feasible ρ v x t) (hz : z ≠ x) :
    K (c.level t) x z * c.barrier ρ v x z ≤ mass c.q x z := by
  have hb : 0 ≤ c.barrier ρ v x z := zero_le_one.trans (le_max_left _ _)
  have hm : 0 ≤ mass c.q x z := prod_nonneg (fun i _ => (c.q_pos i).le)
  calc
    _ ≤ (exp (-(∑ i ∈ diff x z, t i)) * mass c.q x z) *
          exp (∑ i ∈ diff x z, t i) :=
      mul_le_mul (c.K_level_le t x z) (c.barrier_le_exp ht hz) hb
        (mul_nonneg (Real.exp_pos _).le hm)
    _ = mass c.q x z := by
      rw [mul_right_comm, ← Real.exp_add]
      simp

theorem K_ratio {ρ v : Cube ι → ℝ} {x z : Cube ι} {t : ι → ℝ}
    (hρ : ∀ y, 0 < ρ y) (ht : c.Feasible ρ v x t) (hz : z ≠ x) :
    K (c.level t) x z ≤ mass c.q x z * ρ z / ρ x := by
  have h : K (c.level t) x z * (ρ x / ρ z) ≤ mass c.q x z :=
    (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left _ _))
      (K_pos _ _ _).le).trans (c.K_mul_barrier ht hz)
  rw [← mul_div_assoc, div_le_iff (hρ z)] at h
  exact (le_div_iff (hρ x)).mpr h

theorem K_price {ρ v : Cube ι → ℝ} {x z : Cube ι} {t : ι → ℝ}
    (ht : c.Feasible ρ v x t) (hz : z ≠ x) :
    K (c.level t) x z * max (v x - v z) 0 ≤ c.gamma * mass c.q x z := by
  have hb : max (v x - v z) 0 / c.gamma ≤ c.barrier ρ v x z := by
    apply (div_le_iff c.gamma_pos).mpr
    exact max_le ((div_le_iff c.gamma_pos).mp (le_max_of_le_right (le_max_right _ _)))
      (mul_nonneg (zero_le_one.trans (le_max_left _ _)) c.gamma_pos.le)
  have h := (mul_le_mul_of_nonneg_left hb (K_pos (c.level t) x z).le).trans
    (c.K_mul_barrier ht hz)
  rw [← mul_div_assoc, div_le_iff c.gamma_pos, mul_comm _ c.gamma] at h
  exact h

theorem K_diag {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (x : Cube ι) :
    7 / 8 ≤ K (c.level t) x x := by
  have hi (i : ι) : exp (-c.level t i) ≤ c.q i :=
    (c.exp_neg_level t i).trans (mul_le_of_le_one_left (c.q_pos i).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ht i))))
  have hd := (partition_le_exp (fun i => (Real.exp_pos (-c.level t i)).le)).trans
    (Real.exp_le_exp.mpr (sum_le_sum (fun i _ => hi i)))
  rw [c.sum_q] at hd
  have hp := partition_ge_one (fun i => (Real.exp_pos (-c.level t i)).le)
  simp only [K, diff, ne_eq, not_true_eq_false, filter_False, sum_empty, neg_zero, Real.exp_zero]
  calc
    (7 : ℝ) / 8 ≤ exp (-(1 / 8)) := by linarith [Real.add_one_le_exp (-(1 / 8))]
    _ = 1 / exp (1 / 8) := by simp [Real.exp_neg, one_div]
    _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (zero_lt_one.trans_le hp) hd

theorem partition_q : partition c.q ≤ exp (1 / 8) := by
  rw [← c.sum_q]
  exact partition_le_exp (fun i => (c.q_pos i).le)

/-- Absolute row sum of D⁻¹ K D - I, with D = diag(ρ). -/
def rowError (t : Cube ι → ι → ℝ) (ρ : Cube ι → ℝ) (z : Cube ι) : ℝ :=
  ∑ x, |c.column t x z * ρ x / ρ z - (if x = z then 1 else 0)|

theorem rowError_le {ρ v : Cube ι → ℝ} {t : Cube ι → ι → ℝ}
    (hρ : ∀ y, 0 < ρ y) (ht : ∀ x, c.Feasible ρ v x (t x)) (z : Cube ι) :
    c.rowError t ρ z ≤ 1 / 8 + (exp (1 / 8) - 1) := by
  let r (x : Cube ι) := |c.column t x z * ρ x / ρ z - (if x = z then 1 else 0)|
  have diag : r z ≤ 1 / 8 := by
    dsimp [r, column]
    rw [if_pos rfl, mul_div_cancel_right₀ _ (hρ z).ne',
      abs_of_nonpos (sub_nonpos.mpr (K_le_one _ _ _))]
    linarith [c.K_diag (ht z).1 z]
  have off (x : Cube ι) (hx : x ∈ univ.erase z) : r x ≤ mass c.q z x := by
    have h := (mem_erase.mp hx).1
    have hpos : 0 < c.column t x z * ρ x / ρ z :=
      div_pos (mul_pos (K_pos _ _ _) (hρ x)) (hρ z)
    dsimp only [r]
    rw [if_neg h, sub_zero, abs_of_pos hpos, mass_symm, div_le_iff (hρ z)]
    exact (le_div_iff (hρ x)).mp (c.K_ratio hρ (ht x) (Ne.symm h))
  change ∑ x, r x ≤ _
  rw [← add_sum_erase _ _ (mem_univ z)]
  refine add_le_add diag ((sum_le_sum off).trans ?_)
  rw [sum_mass_off]
  exact sub_le_sub_right c.partition_q 1

theorem rowError_lt_third {ρ v : Cube ι → ℝ} {t : Cube ι → ι → ℝ}
    (hρ : ∀ y, 0 < ρ y) (ht : ∀ x, c.Feasible ρ v x (t x)) (z : Cube ι) :
    c.rowError t ρ z < 1 / 3 := by
  apply (c.rowError_le hρ ht z).trans_lt
  have he := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) / (1 - 1 / 8) = 8 / 7 by norm_num] at he
  linarith

/-- The centrewise charge uses only off-diagonal mass. -/
theorem column_charge {ρ v : Cube ι → ℝ} {t : ι → ℝ} {x : Cube ι}
    (ht : c.Feasible ρ v x t) :
    ∑ z, K (c.level t) x z * max (v x - v z) 0 ≤ c.gamma * (partition c.q - 1) := by
  rw [← add_sum_erase _ _ (mem_univ x), sub_self, max_self, mul_zero, zero_add,
    ← sum_mass_off c.q x, mul_sum]
  exact sum_le_sum fun z hz => c.K_price ht (mem_erase.mp hz).1

end Channel

/-! The lattice term used at the end of §3. -/

namespace Channel

variable (c : Channel ι)

theorem step_loss (i : ι) : c.step i * (1 - c.rate i) ≤ 2 / exp 1 := by
  let u := (1 + c.rate i) / (1 - c.rate i)
  have h : 0 < 1 - c.rate i := sub_pos.mpr (c.lt_one i)
  have hu : 0 < u := div_pos (add_pos zero_lt_one (c.pos i)) h
  have he := Real.exp_pos 1
  have hl := Real.log_le_sub_one_of_pos (div_pos hu he)
  rw [Real.log_div hu.ne' he.ne', Real.log_exp] at hl
  have hlog : c.step i ≤ u / exp 1 := sub_le_sub_iff_right 1 |>.mp hl
  calc
    _ ≤ u / exp 1 * (1 - c.rate i) := mul_le_mul_of_nonneg_right hlog h.le
    _ = (1 + c.rate i) / exp 1 := by
      rw [div_mul_eq_mul_div, show u * (1 - c.rate i) = 1 + c.rate i from
        div_mul_cancel₀ _ h.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [c.lt_one i]) he.le

theorem lattice_price (i : ι) : 1 / c.rate i ≤ 1 + c.weight i * (2 / exp 1) := by
  have h := mul_le_mul_of_nonneg_left (c.step_loss i) (c.weight_pos i).le
  rw [← mul_assoc, c.weight_step, mul_sub, mul_one, div_mul_cancel₀ _ (c.pos i).ne'] at h
  linarith

theorem lattice_sum :
    (∑ i, 1 / c.rate i) ≤ (Fintype.card ι : ℝ) + c.W * (2 / exp 1) := by
  refine (sum_le_sum (s := univ) (fun i _ => c.lattice_price i)).trans ?_
  rw [sum_add_distrib, ← sum_mul]
  simp [W]

end Channel

/-! Joint weights and marginal accounting on arbitrary finite spaces. -/

section Joint

variable {A B : Type*} [Fintype A] [Fintype B]

def mean (a f : A → ℝ) : ℝ := ∑ x, a x * f x

def joint (a : A → ℝ) (k : A → B → ℝ) (x : A) (z : B) : ℝ := a x * k x z

theorem first_marginal {k : A → B → ℝ} (hk : ∀ x, ∑ z, k x z = 1)
    (a : A → ℝ) (x : A) : ∑ z, joint a k x z = a x := by
  unfold joint
  rw [← mul_sum, hk, mul_one]

theorem mixture_mass {a : A → ℝ} {ρ : B → ℝ} {k : A → B → ℝ}
    (hk : ∀ x, ∑ z, k x z = 1) (hm : ∀ z, ∑ x, joint a k x z = ρ z)
    (hρ : ∑ z, ρ z = 1) : ∑ x, a x = 1 := by
  calc
    _ = ∑ x, ∑ z, joint a k x z := sum_congr rfl fun x _ => (first_marginal hk a x).symm
    _ = ∑ z, ρ z := by rw [sum_comm]; simp_rw [hm]
    _ = 1 := hρ

theorem transport_identity {a : A → ℝ} {ρ : B → ℝ} {k : A → B → ℝ}
    (hk : ∀ x, ∑ z, k x z = 1) (hm : ∀ z, ∑ x, joint a k x z = ρ z)
    (f : A → ℝ) (g : B → ℝ) :
    mean a f - mean ρ g = ∑ x, ∑ z, joint a k x z * (f x - g z) := by
  have hleft : (∑ x, ∑ z, joint a k x z * f x) = mean a f := by
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, first_marginal hk]
  have hright : (∑ x, ∑ z, joint a k x z * g z) = mean ρ g := by
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_mul, hm]
  simp_rw [mul_sub, sum_sub_distrib]
  rw [hleft, hright]

theorem mean_le_add {a f g : A → ℝ} {b : ℝ}
    (ha : ∀ x, 0 ≤ a x) (ha1 : ∑ x, a x = 1) (h : ∀ x, f x ≤ g x + b) :
    mean a f ≤ mean a g + b := by
  calc
    _ ≤ ∑ x, a x * (g x + b) :=
      sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (ha x))
    _ = _ := by simp_rw [mul_add, sum_add_distrib, ← sum_mul, ha1, one_mul, mean]

end Joint

namespace Channel

variable (c : Channel ι) [Nonempty ι]
variable {ρ v α : Cube ι → ℝ} {t : Cube ι → ι → ℝ}

/-- Exact output equation Kα = ρ, using the normalized columns above. -/
def Solves (t : Cube ι → ι → ℝ) (ρ α : Cube ι → ℝ) : Prop :=
  ∀ z, ∑ x, joint α (c.column t) x z = ρ z

theorem column_sum (t : Cube ι → ι → ℝ) (x : Cube ι) :
    ∑ z, c.column t x z = 1 := sum_K _ _

theorem alpha_mass (hs : c.Solves t ρ α) (hρ : ∑ z, ρ z = 1) : ∑ x, α x = 1 :=
  mixture_mass (c.column_sum t) hs hρ

/-- Even discarding every negative price difference leaves a bounded charge. -/
theorem joint_charge (ht : ∀ x, c.Feasible ρ v x (t x))
    (ha : ∀ x, 0 ≤ α x) (ha1 : ∑ x, α x = 1) :
    ∑ x, ∑ z, joint α (c.column t) x z * max (v x - v z) 0 ≤
      c.gamma * (exp (1 / 8) - 1) := by
  calc
    _ ≤ ∑ x, α x * (c.gamma * (partition c.q - 1)) := by
      refine sum_le_sum fun x _ => ?_
      simp only [joint, column, mul_assoc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (c.column_charge (ht x)) (ha x)
    _ = c.gamma * (partition c.q - 1) := by rw [← sum_mul, ha1, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right c.partition_q 1) c.gamma_pos.le

theorem price_identity (hs : c.Solves t ρ α) (v : Cube ι → ℝ) :
    mean α v - mean ρ v = ∑ x, ∑ z, joint α (c.column t) x z * (v x - v z) :=
  transport_identity (c.column_sum t) hs v v

theorem price_increase (ht : ∀ x, c.Feasible ρ v x (t x))
    (ha : ∀ x, 0 ≤ α x) (hs : c.Solves t ρ α) (hρ : ∑ z, ρ z = 1) :
    mean α v - mean ρ v ≤ c.gamma * (exp (1 / 8) - 1) := by
  rw [c.price_identity hs]
  refine le_trans ?_ (c.joint_charge ht ha (c.alpha_mass hs hρ))
  exact sum_le_sum fun x _ => sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (ha x) (K_pos _ _ _).le)

/-- Mean of the actual threshold costs, including the hyperbolic tangent. -/
def mixtureCost (t : Cube ι → ι → ℝ) (α : Cube ι → ℝ) : ℝ :=
  mean α fun x => c.cost (c.level (t x))

/-- Arbitrary feasible witnesses keep their signed objective gaps. -/
theorem feasible_bound (ht : ∀ x, c.Feasible ρ v x (t x))
    (ha : ∀ x, 0 ≤ α x) (hs : c.Solves t ρ α) (hρ : ∑ z, ρ z = 1) :
    c.mixtureCost t α ≤ mean ρ v + mean α (fun x => c.linear (t x) - v x)
      + c.overhead + c.gamma * (exp (1 / 8) - 1) := by
  have hcost : c.mixtureCost t α ≤ mean α (fun x => c.linear (t x)) + c.overhead :=
    mean_le_add ha (c.alpha_mass hs hρ) (fun x => c.cost_level (ht x).1)
  have hgap : mean α (fun x => c.linear (t x) - v x) =
      mean α (fun x => c.linear (t x)) - mean α v := by
    simp only [mean, mul_sub, sum_sub_distrib]
  rw [hgap]
  linarith only [hcost, c.price_increase ht ha hs hρ]

/-- A uniform bound on the signed gaps suffices, even without optimality. -/
theorem uniform_bound {η : ℝ} (ht : ∀ x, c.Feasible ρ v x (t x))
    (hg : ∀ x, c.linear (t x) ≤ v x + η)
    (ha : ∀ x, 0 ≤ α x) (hs : c.Solves t ρ α) (hρ : ∑ z, ρ z = 1) :
    c.mixtureCost t α ≤ mean ρ v + c.W * c.entropy + Fintype.card ι +
      c.W * (log 8 + 2 / exp 1 + 4 * (exp (1 / 8) - 1)) + η := by
  have hgap : mean α (fun x => c.linear (t x) - v x) ≤ η := by
    calc
      _ ≤ ∑ x, α x * η :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by linarith [hg x]) (ha x)
      _ = _ := by rw [← sum_mul, c.alpha_mass hs hρ, one_mul]
  have hb := c.feasible_bound ht ha hs hρ
  unfold overhead gamma at hb
  linarith only [hb, hgap, c.lattice_sum]

/-! Connecting arbitrary witnesses to the LP in (1). -/

/-- The infimum is attained below, before we use it as the value of (1). -/
def F (ρ v : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  sInf (c.linear '' {u | c.Feasible ρ v x u})

theorem feasible_exists (ρ v : Cube ι → ℝ) (x : Cube ι) :
    ∃ u, c.Feasible ρ v x u := by
  let b (z : Cube ι) := log (c.barrier ρ v x z)
  have hb (z : Cube ι) : 0 ≤ b z := Real.log_nonneg (le_max_left _ _)
  let m := ∑ z, b z
  have hm : 0 ≤ m := sum_nonneg (fun z _ => hb z)
  refine ⟨fun _ => m, fun _ => hm, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hz)
  have hi' : i ∈ diff x z := mem_filter.mpr ⟨mem_univ _, hi⟩
  have hbz : b z ≤ m := single_le_sum (f := b) (fun y _ => hb y) (mem_univ z)
  exact hbz.trans (single_le_sum (f := fun _ => m) (fun _ _ => hm) hi')

theorem feasible_closed (ρ v : Cube ι → ℝ) (x : Cube ι) :
    IsClosed {u | c.Feasible ρ v x u} := by
  unfold Feasible
  simp only [Set.setOf_and, Set.setOf_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_finset_sum _ fun i _ => continuous_apply i)

/-- A feasible sublevel fits in a compact box because every weight is positive. -/
theorem minimum_exists (ρ v : Cube ι → ℝ) (x : Cube ι) :
    ∃ u, c.Feasible ρ v x u ∧ c.linear u = c.F ρ v x := by
  obtain ⟨u₀, h₀⟩ := c.feasible_exists ρ v x
  let box := Set.Icc (0 : ι → ℝ) (fun i => c.linear u₀ / c.weight i)
  let S := box ∩ {u | c.Feasible ρ v x u}
  have hbox (u : ι → ℝ) (hu : c.Feasible ρ v x u) (hle : c.linear u ≤ c.linear u₀) :
      u ∈ S := by
    refine ⟨⟨hu.1, fun i => (le_div_iff (c.weight_pos i)).mpr ?_⟩, hu⟩
    rw [mul_comm]
    exact (single_le_sum (f := fun j => c.weight j * u j)
      (fun j _ => mul_nonneg (c.weight_pos j).le (hu.1 j)) (mem_univ i)).trans hle
  have hc : IsCompact S := isCompact_Icc.inter_right (c.feasible_closed ρ v x)
  have hf : Continuous c.linear :=
    continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)
  have h₀' := hbox u₀ h₀ le_rfl
  obtain ⟨u, hu, hmin⟩ := hc.exists_isMinOn ⟨u₀, h₀'⟩ hf.continuousOn
  refine ⟨u, hu.2, Eq.symm (IsLeast.csInf_eq ?_)⟩
  refine ⟨⟨u, hu.2, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rcases le_total (c.linear w) (c.linear u₀) with h | h
  · exact hmin (hbox w hw h)
  · exact (show c.linear u ≤ c.linear u₀ from hmin h₀').trans h

theorem residual_le (ρ v : Cube ι → ℝ) (x : Cube ι) :
    c.F ρ v x ≤ v x + ‖v - c.F ρ v‖ := by
  have h := norm_le_pi_norm (v - c.F ρ v) x
  rw [Pi.sub_apply, Real.norm_eq_abs] at h
  linarith only [(abs_le.mp h).1]

theorem optimal_column {u : ι → ℝ} {x : Cube ι} (hu : c.Feasible ρ v x u)
    (hmin : c.linear u = c.F ρ v x) :
    c.cost (c.level u) ≤ v x + ‖v - c.F ρ v‖ + c.overhead := by
  apply (c.cost_level hu.1).trans
  rw [hmin]
  exact add_le_add (c.residual_le ρ v x) le_rfl

/-- An LP-optimal family exists. Only the inverse step supplying α is external. -/
theorem section_three (ρ v : Cube ι → ℝ) (hpos : ∀ z, 0 < ρ z) (hρ : ∑ z, ρ z = 1) :
    ∃ t : Cube ι → ι → ℝ,
      (∀ x, c.Feasible ρ v x (t x) ∧ c.linear (t x) = c.F ρ v x) ∧
      (∀ z, c.rowError t ρ z < 1 / 3) ∧
      ∀ α, (∀ x, 0 ≤ α x) → c.Solves t ρ α →
        (∑ x, α x = 1) ∧
        c.mixtureCost t α ≤ mean ρ v + c.W * c.entropy + Fintype.card ι +
          c.W * (log 8 + 2 / exp 1 + 4 * (exp (1 / 8) - 1)) + ‖v - c.F ρ v‖ := by
  choose t ht using c.minimum_exists ρ v
  have hf := fun x => (ht x).1
  refine ⟨t, ht, c.rowError_lt_third hpos hf, fun α ha hs =>
    ⟨c.alpha_mass hs hρ, c.uniform_bound hf ?_ ha hs hρ⟩⟩
  intro x
  rw [(ht x).2]
  exact c.residual_le ρ v x

end Channel

/-! A stress test of the optimality hypothesis, using actual costs and an exact mixture. -/

section Sharpness

def uniformLaw (_ : Cube ι) : ℝ := 1 / (Fintype.card (Cube ι) : ℝ)

theorem uniform_pos (x : Cube ι) : 0 < uniformLaw x := by
  unfold uniformLaw
  exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem uniform_sum : ∑ x : Cube ι, uniformLaw x = 1 := by
  have h : 0 < (Fintype.card (Cube ι) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold uniformLaw
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ h.ne'

theorem tanh_loss (s : ℝ) : s * (1 - tanh (s / 2)) ≤ 2 / exp 1 := by
  have eq : 1 - tanh (s / 2) = 2 / (exp s + 1) := by
    have hp := Real.exp_pos (s / 2)
    have hn := Real.exp_pos (-(s / 2))
    have he := Real.exp_pos s
    have hmul : exp s * exp (-(s / 2)) = exp (s / 2) := by
      rw [← Real.exp_add, show s + -(s / 2) = s / 2 by ring]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp [(add_pos hp hn).ne', (add_pos he zero_lt_one).ne']
    rw [← neg_div] at hmul
    linarith only [hmul]
  have he := Real.exp_pos 1
  have h := Real.add_one_le_exp (s - 1)
  rw [Real.exp_sub, sub_add_cancel, le_div_iff he] at h
  rw [eq, ← mul_div_assoc, div_le_div_iff (add_pos (Real.exp_pos s) zero_lt_one) he]
  linarith only [h]

namespace Channel

variable (c : Channel ι)

/-- A uniform lower bound prevents large linear prices from hiding in the tanh factor. -/
theorem linear_le_cost_add (t : ι → ℝ) :
    c.linear t ≤ c.cost t + c.W * (2 / exp 1) := by
  unfold linear cost W
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (tanh_loss (t i)) (c.weight_pos i).le
  rw [← mul_assoc, mul_sub, mul_one] at h
  linarith only [h]

theorem uniform_feasible {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (x : Cube ι) :
    c.Feasible uniformLaw 0 x u := by
  refine ⟨hu, fun z _ => ?_⟩
  have hr : uniformLaw x / uniformLaw z = 1 := div_self (uniform_pos z).ne'
  simp only [barrier, hr, Pi.zero_apply, sub_self, zero_div, max_eq_left zero_le_one,
    max_self, Real.log_one]
  exact sum_nonneg fun i _ => hu i

theorem uniform_fixed : c.F uniformLaw 0 = 0 := by
  funext x
  have hleast : IsLeast (c.linear '' {w | c.Feasible uniformLaw 0 x w}) 0 := by
    refine ⟨⟨0, c.uniform_feasible (fun _ => le_rfl) x, by simp [linear]⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact sum_nonneg fun i _ => mul_nonneg (c.weight_pos i).le (hw.1 i)
  exact hleast.csInf_eq

theorem uniform_solves (u : ι → ℝ) :
    c.Solves (fun _ => u) uniformLaw uniformLaw := by
  intro z
  have h (x : Cube ι) :
      joint uniformLaw (c.column (fun _ => u)) x z = uniformLaw z * K (c.level u) z x := by
    simp only [joint, column, K, diff_symm x z, uniformLaw]
  simp_rw [h, ← mul_sum, sum_K, mul_one]

/-- On the uniform fixed point the residual vanishes. Substituting an arbitrary
feasible vector for a minimizer can nevertheless make the mixture cost unbounded. -/
theorem feasible_unbounded [Nonempty ι] (M : ℝ) :
    ∃ t : Cube ι → ι → ℝ, (∀ x, c.Feasible uniformLaw 0 x (t x)) ∧
      c.Solves t uniformLaw uniformLaw ∧ M < c.mixtureCost t uniformLaw := by
  let L := (|M| + 1 + c.W * (2 / exp 1)) / c.W
  have hL : 0 ≤ L := div_nonneg
    (add_nonneg (add_nonneg (abs_nonneg M) zero_le_one)
      (mul_nonneg c.W_pos.le (div_nonneg (by norm_num) (Real.exp_pos 1).le))) c.W_pos.le
  let u : ι → ℝ := fun _ => L
  refine ⟨fun _ => u, c.uniform_feasible (u := u) (fun _ => hL), c.uniform_solves u, ?_⟩
  have hlin : |M| + 1 + c.W * (2 / exp 1) ≤ c.linear (c.level u) := by
    calc
      _ = c.W * L := (mul_div_cancel₀ _ c.W_pos.ne').symm
      _ = c.linear u := by rw [W, sum_mul]; rfl
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        ((c.le_shift u i).trans (c.shift_le_level u i)) (c.weight_pos i).le
  simp only [mixtureCost, mean, ← sum_mul, uniform_sum, one_mul]
  linarith only [hlin, le_abs_self M, c.linear_le_cost_add (c.level u)]

end Channel

end Sharpness

end PriceColumns

#print axioms PriceColumns.Channel.ticks_le_iff
#print axioms PriceColumns.Channel.level_lt
#print axioms PriceColumns.Channel.linear_shift
#print axioms PriceColumns.Channel.linear_level
#print axioms PriceColumns.Channel.cost_level
#print axioms PriceColumns.sum_K
#print axioms PriceColumns.Channel.K_mul_barrier
#print axioms PriceColumns.Channel.K_ratio
#print axioms PriceColumns.Channel.K_price
#print axioms PriceColumns.Channel.K_diag
#print axioms PriceColumns.Channel.rowError_lt_third
#print axioms PriceColumns.Channel.lattice_sum
#print axioms PriceColumns.Channel.joint_charge
#print axioms PriceColumns.Channel.price_identity
#print axioms PriceColumns.Channel.price_increase
#print axioms PriceColumns.Channel.feasible_bound
#print axioms PriceColumns.Channel.uniform_bound
#print axioms PriceColumns.Channel.minimum_exists
#print axioms PriceColumns.Channel.optimal_column
#print axioms PriceColumns.Channel.section_three
#print axioms PriceColumns.Channel.uniform_fixed
#print axioms PriceColumns.Channel.feasible_unbounded
