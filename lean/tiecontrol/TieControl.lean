import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite feedback with one change of tie rule

The series variable here is x = z/3. A coefficient of degree n therefore
includes the factor 3^n. We write T = t/2 and V = uT, half the paper's v.
All series identities are formal. No convergence or asymptotics are used.
-/

open Finset PowerSeries
open scoped BigOperators

namespace TieControl

noncomputable section

/-- The supported values of the unsigned coefficient. -/
def bin (l q : ℕ) : ℝ :=
  ((l : ℝ) + 1) / ((l : ℝ) + 3*q + 1) * ((l + 3*q + 1).choose q : ℝ) * 4^q

def h (n l : ℕ) : ℝ :=
  if n = l + 3 * ((n-l)/3) then bin l ((n-l)/3) else 0

theorem h_on (l q : ℕ) : h (l+3*q) l = bin l q := by
  unfold h
  rw [show (l + 3*q - l)/3 = q by omega, if_pos rfl]

theorem h_off {n l : ℕ} (hn : ∀ q, n ≠ l + 3*q) : h n l = 0 :=
  if_neg (hn _)

theorem bin_pos (l q : ℕ) : 0 < bin l q := by
  have hc := Nat.choose_pos (show q ≤ l + 3*q + 1 by omega)
  unfold bin
  positivity

theorem h_nonneg (n l : ℕ) : 0 ≤ h n l := by
  unfold h
  split
  · exact (bin_pos _ _).le
  · exact le_rfl

theorem h_diag (l : ℕ) : h l l = 1 := by
  simp [h, bin, div_self (show (l : ℝ) + 1 ≠ 0 by positivity)]

private theorem choose_step (n q : ℕ) (hq : q ≤ n) :
    (n.choose (q+1) : ℝ) * (q+1) = (n.choose q : ℝ) * (n-q : ℝ) := by
  have e := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_succ_right_eq n q)
  push_cast [Nat.cast_sub hq] at e
  exact e

/-- Shift the smaller index by three to avoid truncated subtraction. -/
theorem h_ratio (l q : ℕ) :
    h (l+3+3*q) (l+3) / h (l+3+3*q) l =
      ((l : ℝ)+4)/(l+1) * ((q+1)/(4*(l+2*q+4))) := by
  rw [h_on, show l+3+3*q = l+3*(q+1) by omega, h_on]
  have hc := choose_step (l+3+3*q+1) q (by omega)
  have hp : (0 : ℝ) < ((l+3+3*q+1).choose q : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  unfold bin
  rw [show l+3*(q+1)+1 = l+3+3*q+1 by omega, pow_succ]
  push_cast at hc ⊢
  rw [(eq_div_iff (show (q : ℝ)+1 ≠ 0 by positivity)).mpr hc,
    show (l : ℝ)+3+3*q+1-q = l+2*q+4 by ring]
  field_simp
  ring

theorem h_ratio_lt_one (l q : ℕ) :
    h (l+3+3*q) (l+3) / h (l+3+3*q) l < 1 := by
  rw [h_ratio, div_mul_div_comm, div_lt_one (by positivity)]
  nlinarith [show (0 : ℝ) ≤ l by positivity, show (0 : ℝ) ≤ q by positivity,
    show (0 : ℝ) ≤ l*q by positivity]

/- A reflection count makes Pascal's rule available even on the boundary. -/
private def ballot (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | q+1 => (n.choose (q+1) : ℝ) - 2 * (n.choose q : ℝ)

private theorem ballot_pascal (n q : ℕ) :
    ballot (n+1) (q+1) = ballot n (q+1) + ballot n q := by
  cases q <;> simp [ballot, Nat.choose_succ_succ'] <;> ring

private theorem ballot_boundary (q : ℕ) : ballot (3*q+2) (q+1) = 0 := by
  have hc := choose_step (3*q+2) q (by omega)
  push_cast at hc
  simp only [ballot]
  apply mul_right_cancel₀ (show (q : ℝ)+1 ≠ 0 by positivity)
  linarith

private theorem bin_ballot (l q : ℕ) :
    bin l q = ballot (l+3*q) q * 4^q := by
  cases q with
  | zero => simp [ballot, bin, div_self (show (l : ℝ) + 1 ≠ 0 by positivity)]
  | succ q =>
    unfold bin ballot
    congr 1
    rw [Nat.choose_succ_succ']
    have hc := choose_step (l+3*(q+1)) q (by omega)
    push_cast at hc ⊢
    field_simp
    linarith

theorem h_step (n l : ℕ) :
    h (n+1) (l+1) = h n l + 4 * h n (l+3) := by
  by_cases hs : ∃ q, n = l + 3*q
  · obtain ⟨q, rfl⟩ := hs
    cases q with
    | zero => rw [Nat.mul_zero, Nat.add_zero l, h_diag, h_diag, h_off (by intro q; omega)]; ring
    | succ q =>
      rw [show l+3*(q+1)+1 = l+1+3*(q+1) by omega, h_on, h_on,
        show l+3*(q+1) = l+3+3*q by omega, h_on, bin_ballot, bin_ballot, bin_ballot,
        show l+1+3*(q+1) = l+3*(q+1)+1 by omega,
        show l+3+3*q = l+3*(q+1) by omega, ballot_pascal, pow_succ]
      ring
  · push_neg at hs
    rw [h_off (by intro q; specialize hs q; omega), h_off hs,
      h_off (by intro q; specialize hs (q+1); omega)]
    ring

theorem h_boundary (n : ℕ) : h (n+1) 0 = 4 * h n 2 := by
  by_cases hs : ∃ q, n = 2 + 3*q
  · obtain ⟨q, rfl⟩ := hs
    rw [show 2+3*q+1 = 0+3*(q+1) by omega, h_on, h_on, bin_ballot, bin_ballot,
      show 0+3*(q+1) = 3*q+2+1 by omega, show 2+3*q = 3*q+2 by omega,
      ballot_pascal, ballot_boundary, pow_succ]
    ring
  · push_neg at hs
    rw [h_off (by intro q; specialize hs (q-1); omega), h_off hs, mul_zero]


/- Pair the entire alternating polynomial, including its right boundary. -/

def pair (u : ℝ) (n j : ℕ) : ℝ :=
  u^(2*j) * h n (2*j) - u^(2*j+3) * h n (2*j+3)

variable {u : ℝ}

theorem pair_pos (hu : 0 < u) (hu' : u ≤ 1) (j q : ℕ) :
    0 < pair u (2*j+3*q) j := by
  unfold pair
  cases q with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero, h_diag, h_off (by intro k; omega), mul_zero, sub_zero]
    positivity
  | succ q =>
    rw [show 2*j+3*(q+1) = 2*j+3+3*q by omega, pow_add, mul_assoc, ← mul_sub]
    have hp : 0 < h (2*j+3+3*q) (2*j) := by
      rw [show 2*j+3+3*q = 2*j+3*(q+1) by omega, h_on]
      exact bin_pos _ _
    have hs := (div_lt_one hp).mp (h_ratio_lt_one (2*j) q)
    refine mul_pos (pow_pos hu _) (sub_pos.mpr (lt_of_le_of_lt ?_ hs))
    exact mul_le_of_le_one_left (h_nonneg _ _) (pow_le_one 3 hu.le hu')

theorem pair_nonneg (hu : 0 < u) (hu' : u ≤ 1) (n j : ℕ) : 0 ≤ pair u n j := by
  by_cases hs : ∃ q, n = 2*j + 3*q
  · obtain ⟨q, rfl⟩ := hs
    exact (pair_pos hu hu' _ _).le
  · push_neg at hs
    unfold pair
    rw [h_off hs, h_off (by intro q; specialize hs (q+1); omega)]
    simp

def paired (u : ℝ) (n : ℕ) := ∑ j ∈ range (n+1), pair u n j

theorem paired_nonneg (hu : 0 < u) (hu' : u ≤ 1) (n : ℕ) : 0 ≤ paired u n :=
  sum_nonneg fun j _ => pair_nonneg hu hu' n j

theorem paired_pos (hu : 0 < u) (hu' : u ≤ 1) (j q : ℕ) :
    0 < paired u (2*j+3*q) :=
  sum_pos' (fun k _ => pair_nonneg hu hu' _ k)
    ⟨j, mem_range.mpr (by omega), pair_pos hu hu' j q⟩

/-- Finite reindexing. The last negative term is kept until it vanishes. -/
private theorem pair_partial (u : ℝ) (n m : ℕ) :
    (∑ l ∈ range (2*m), (-u)^l * h n l) =
      (∑ j ∈ range m, pair u n j) - u*h n 1 + u^(2*m+1)*h n (2*m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, pow_succ (-u), pow_mul (-u), neg_sq, ← pow_mul]
    rw [show 2*m+1+1+1 = 2*m+3 by omega]
    unfold pair
    ring

theorem pairing (u : ℝ) (n : ℕ) :
    (∑ l ∈ range (2*(n+1)), (-u)^l * h n l) = paired u n - u*h n 1 := by
  rw [pair_partial, h_off (n := n) (l := 2*(n+1)+1) (by intro q; omega),
    mul_zero, add_zero]
  rfl

/-- Ratio H₁ / T at n = 3q+1. In the paper's variables the ratio for
t^4 / t is twice this ratio minus two. -/
theorem linear_ratio (q : ℕ) :
    h (1+3*q) 1 / h (3*q) 0 = (3*(q : ℝ)+1)/(q+1) := by
  have hc := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_mul_succ_eq (3*q+1) q)
  have hp : (0 : ℝ) < ((3*q+1).choose q : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  push_cast [Nat.cast_sub (show q ≤ 3*q+1+1 by omega)] at hc
  rw [h_on, show 3*q = 0+3*q by omega, h_on]
  unfold bin
  rw [show 1+3*q+1 = 3*q+1+1 by omega, zero_add]
  push_cast
  rw [show (3 : ℝ)*q+1+1-q = 2*(q+1) by ring] at hc
  rw [(eq_div_iff (show (2 : ℝ)*(q+1) ≠ 0 by positivity)).mpr hc.symm]
  field_simp
  ring


/- Power series from the binomial counts, proved by coefficient induction. -/

abbrev S := PowerSeries ℝ

def H (l : ℕ) : S := mk fun n => h n l
def T : S := X * H 0
def V (u : ℝ) : S := C ℝ u * T

@[simp] theorem H_coeff (n l : ℕ) : coeff ℝ n (H l) = h n l := coeff_mk _ _

private theorem c_two (n : ℕ) (f : S) : coeff ℝ n (2*f) = 2*coeff ℝ n f := by
  rw [two_mul, map_add, two_mul]

private theorem c_four (n : ℕ) (f : S) : coeff ℝ n (4*f) = 4*coeff ℝ n f := by
  rw [show (4 : S)*f = 2*(2*f) by ring, c_two, c_two]
  ring

private theorem H_succ (l : ℕ) : H (l+1) = X * (H l + 4*H (l+3)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => rw [H_coeff, h_off (by intro q; omega), coeff_zero_X_mul]
  | succ n => rw [coeff_succ_X_mul, map_add, c_four, H_coeff, H_coeff, H_coeff, h_step]

private theorem H_base : H 0 = 1 + X * (4*H 2) := by
  apply PowerSeries.ext
  intro n
  rw [H_coeff, map_add, coeff_one]
  cases n with
  | zero => simp [h_diag]
  | succ n => rw [coeff_succ_X_mul, c_four, H_coeff, h_boundary, if_neg (by omega), zero_add]

theorem H_shift (i : ℕ) : H (i+1) = T * H i := by
  suffices ∀ n j, coeff ℝ n (H (j+1)) = coeff ℝ n (T * H j) from
    PowerSeries.ext (fun n => this n i)
  intro n
  induction n with
  | zero =>
    intro j
    rw [H_succ, T, mul_assoc, coeff_zero_X_mul, coeff_zero_X_mul]
  | succ n ih =>
    intro j
    cases j with
    | zero =>
      have aux : T * H 0 = X * (H 0 + 4*(T * H 2)) := by
        calc
          _ = T * (1 + X * (4*H 2)) := congrArg (T * ·) H_base
          _ = _ := by unfold T; ring
      rw [H_succ, aux, coeff_succ_X_mul, coeff_succ_X_mul, map_add, map_add, c_four, c_four,
        ← ih 2]
    | succ j =>
      have aux : T * H (j+1) = X * (T * H j + 4*(T * H (j+3))) := by
        rw [H_succ j]
        ring
      rw [H_succ (j+1), aux, coeff_succ_X_mul, coeff_succ_X_mul, map_add, map_add, c_four,
        c_four, ih j, ← ih (j+3)]

theorem H_pow (i : ℕ) : H i = T^i * H 0 := by
  induction i with
  | zero => simp
  | succ i ih => rw [H_shift, ih, pow_succ']; ring

theorem kernel : H 0 = 1 + 4*T^3 := by
  calc
    _ = 1 + X * (4 * H 2) := H_base
    _ = _ := by rw [H_pow 2]; unfold T; ring

theorem small_kernel : 2*T = X * (2+(2*T)^3) := by
  calc
    _ = 2*(X*(1+4*T^3)) := congrArg (fun f : S => 2*(X*f)) kernel
    _ = _ := by ring

/-- Interior transfer from a recurrence, without a division in the series ring. -/
private theorem shift {f : ℕ → S} (rec : ∀ i, f (i+1) = X * (2*f i + f (i+3))) :
    ∀ i, f (i+1) = 2*T * f i := by
  suffices ∀ n i (p : S), coeff ℝ n (p*f (i+1)) = coeff ℝ n (p*(2*T)*f i) by
    intro i
    exact PowerSeries.ext fun n => by simpa only [one_mul] using this n i 1
  intro n
  induction n with
  | zero =>
    intro i p
    rw [rec, small_kernel, mul_left_comm p X, mul_left_comm p X, mul_assoc X,
      coeff_zero_X_mul, coeff_zero_X_mul]
  | succ n ih =>
    intro i p
    have step : coeff ℝ n (p*f (i+3)) = coeff ℝ n (p*(2*T)^3*f i) := by
      rw [ih (i+2), ih (i+1), ih i]
      congr 1
      ring
    rw [rec, small_kernel, mul_left_comm p X, mul_left_comm p X, mul_assoc X,
      coeff_succ_X_mul, coeff_succ_X_mul, mul_add, mul_add, add_mul, map_add, map_add,
      step, mul_assoc p 2]

/- Folded walks. The orientation b multiplies only the crossing steps.
At state zero the initial weight is one. The next arrival is computed
from the preceding vector by reset. The first index is time. -/

def walk (u b : ℝ) (reset : ℕ → (ℕ → ℝ) → ℝ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | n+1, i =>
    let w := walk u b reset n
    match i with
    | 0 => reset n w
    | 1 => 2*w 0 + b*u*w 1 + w 3
    | 2 => b*u^2*w 0 + 2*w 1 + w 4
    | j+3 => 2*w (j+2) + w (j+5)

def folded (u : ℝ) := walk u 1 (fun _ w => w 2)

/-- At a later tie the sign must be reset from the *unsigned* arrival. -/
def signed (u : ℝ) := walk u (-1) (fun n _ => -folded u (n+1) 0)

def series (w : ℕ → ℕ → ℝ) (i : ℕ) : S := mk fun n => w n i

def W (u : ℝ) := series (folded u)
def D (u : ℝ) := series (signed u)

@[simp] theorem series_coeff (w : ℕ → ℕ → ℝ) (i n : ℕ) :
    coeff ℝ n (series w i) = w n i := coeff_mk _ _

@[simp] theorem W_coeff (u : ℝ) (i n : ℕ) :
    coeff ℝ n (W u i) = folded u n i := series_coeff _ _ _

@[simp] theorem D_coeff (u : ℝ) (i n : ℕ) :
    coeff ℝ n (D u i) = signed u n i := series_coeff _ _ _

private theorem transfer {f g : S} (eq : f = X * (g + (2*T)^2 * f)) : f = T*g := by
  have e : T = X * (1+4*T^3) := congrArg (fun f : S => X*f) kernel
  linear_combination (1+4*T^3)*eq - (g+4*T^2*f)*e

/-- Eliminate all states above two and solve the two remaining boundary rows. -/
theorem walk_system (u b : ℝ) (reset : ℕ → (ℕ → ℝ) → ℝ) :
    let f := series (walk u b reset)
    (∀ i, f (i+3) = 2*T*f (i+2)) ∧
    f 2 = 2*T*f 1 + C ℝ (b*u^2)*T*f 0 ∧
    f 1 = 2*T*f 0 + C ℝ (b*u)*T*f 1 + 2*C ℝ (b*u^2)*T^3*f 0 := by
  intro f
  have interior : ∀ i, f (i+3) = 2*T*f (i+2) := by
    apply shift (f := fun i => f (i+2))
    intro i
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => rw [coeff_zero_X_mul]; simp [f, walk]
    | succ n => rw [coeff_succ_X_mul, map_add, c_two]; simp only [f, series_coeff, walk]
  have e₂ : f 2 = X * (C ℝ (b*u^2)*f 0 + 2*f 1 + f 4) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => rw [coeff_zero_X_mul]; simp [f, walk]
    | succ n =>
      rw [coeff_succ_X_mul, map_add, map_add, c_two, coeff_C_mul]
      simp only [f, series_coeff, walk]
  have e₁ : f 1 = X * (2*f 0 + C ℝ (b*u)*f 1 + f 3) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => rw [coeff_zero_X_mul]; simp [f, walk]
    | succ n =>
      rw [coeff_succ_X_mul, map_add, map_add, c_two, coeff_C_mul]
      simp only [f, series_coeff, walk]
  have s₂ : f 2 = T * (C ℝ (b*u^2)*f 0 + 2*f 1) := by
    apply transfer
    calc
      _ = _ := e₂
      _ = _ := by rw [interior 1, interior 0]; ring
  have s₁ : f 1 = T * (2*f 0 + C ℝ (b*u)*f 1 + 2*C ℝ (b*u^2)*T^2*f 0) := by
    apply transfer
    calc
      _ = _ := e₁
      _ = _ := by rw [interior 0, s₂]; ring
  exact ⟨interior, by rw [s₂]; ring, by linear_combination s₁⟩

theorem W_return (u : ℝ) : W u 0 = 1 + X * W u 2 := by
  apply PowerSeries.ext
  intro n
  rw [map_add, coeff_one]
  cases n with
  | zero => rw [coeff_zero_X_mul, if_pos rfl, add_zero]; simp [folded, walk]
  | succ n => rw [if_neg (by omega), zero_add, coeff_succ_X_mul]; simp [folded, walk]

theorem D_reset (u : ℝ) : D u 0 = 2 - W u 0 := by
  apply PowerSeries.ext
  intro n
  rw [show (2 : S) - W u 0 = 2*1 - W u 0 by ring, map_sub, c_two, coeff_one, D_coeff, W_coeff]
  cases n <;> norm_num [signed, folded, walk]

/-- This residual isolates the non-alternating part of J. -/
def E (u : ℝ) : S := V u*T^2*(W u 1 + 2*T*(1+V u)*W u 0)
def A (u : ℝ) : S := (1 - V u)*W u 0 - E u

theorem W_system (u : ℝ) :
    W u 1 = 2*T*W u 0 + V u*W u 1 + 2*(V u)^2*T*W u 0 ∧
    W u 0 = H 0 + (V u)^2*W u 0 + (1+V u)*E u := by
  obtain ⟨_, e₂, e₁⟩ := walk_system u 1 (fun _ w => w 2)
  change W u 2 = 2*T*W u 1 + C ℝ (1*u^2)*T*W u 0 at e₂
  change W u 1 = 2*T*W u 0 + C ℝ (1*u)*T*W u 1 + 2*C ℝ (1*u^2)*T^3*W u 0 at e₁
  simp only [one_mul, map_pow] at e₁ e₂
  have first : W u 1 = 2*T*W u 0 + V u*W u 1 + 2*(V u)^2*T*W u 0 := by
    unfold V
    linear_combination e₁
  have balance : (1+4*T^3)*W u 0 = H 0 + T*W u 2 := by
    rw [← kernel, W_return, T]
    ring
  have second : W u 0 = H 0 + (V u)^2*W u 0 + 2*T^2*(W u 1 - 2*T*W u 0) := by
    unfold V
    linear_combination balance + T*e₂
  refine ⟨first, ?_⟩
  unfold E
  linear_combination second + T^2*(2+V u)*first

theorem alternating (u : ℝ) : (1+V u)*A u = H 0 := by
  unfold A
  linear_combination (W_system u).2


private theorem vanishes (p f : S) {n m : ℕ} (hn : n < m) :
    coeff ℝ n ((p*T)^m * f) = 0 := by
  rw [show (p*T)^m*f = X^m*((p*H 0)^m*f) by unfold T; rw [← mul_assoc, mul_pow]; ring,
    coeff_X_pow_mul', if_neg (by omega)]

/-- Telescoping truncates exactly because T has order at least one. -/
theorem A_coeff (u : ℝ) (n : ℕ) :
    coeff ℝ n (A u) = paired u n - u*h n 1 := by
  let f := fun l : ℕ => coeff ℝ n ((-V u)^l * A u)
  have term (l : ℕ) : (-u)^l * h n l = f l - f (l+1) := by
    dsimp only [f]
    rw [← map_sub, pow_succ, show (-V u)^l * A u - (-V u)^l * -V u * A u =
        (-V u)^l * ((1+V u)*A u) by ring, alternating,
      show -V u = C ℝ (-u) * T by rw [map_neg, neg_mul, V],
      mul_pow, mul_assoc, ← map_pow, ← H_pow, coeff_C_mul, H_coeff]
  rw [← pairing, sum_congr rfl (fun l _ => term l), sum_range_sub']
  dsimp only [f, V]
  rw [pow_zero, one_mul, ← neg_mul, vanishes _ _ (by omega : n < 2*(n+1)), sub_zero]

/-- Coefficientwise nonnegativity. -/
def NN (f : S) : Prop := ∀ n, 0 ≤ coeff ℝ n f

private theorem NN.add {f g : S} (hf : NN f) (hg : NN g) : NN (f+g) := by
  intro n
  rw [map_add]
  exact add_nonneg (hf n) (hg n)

private theorem NN.mul {f g : S} (hf : NN f) (hg : NN g) : NN (f*g) := by
  intro n
  rw [coeff_mul]
  exact sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

private theorem NN.two {f : S} (hf : NN f) : NN (2*f) := by
  rw [two_mul]
  exact hf.add hf

private theorem T_nn : NN T := by
  intro n
  cases n with
  | zero => rw [T, coeff_zero_X_mul]
  | succ n => rw [T, coeff_succ_X_mul, H_coeff]; exact h_nonneg _ _

private theorem V_nn (hu : 0 ≤ u) : NN (V u) := by
  intro n
  rw [V, coeff_C_mul]
  exact mul_nonneg hu (T_nn _)

theorem folded_nonneg (hu : 0 ≤ u) (n i : ℕ) : 0 ≤ folded u n i := by
  unfold folded
  induction n generalizing i with
  | zero => simp only [walk]; split <;> simp
  | succ n ih =>
    cases i with
    | zero => rw [walk]; exact ih 2
    | succ i =>
      cases i with
      | zero =>
        rw [walk]
        exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (ih 0))
          (mul_nonneg (mul_nonneg zero_le_one hu) (ih 1))) (ih 3)
      | succ i =>
        cases i with
        | zero =>
          rw [walk]
          exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (ih 0))
            (mul_nonneg (by norm_num) (ih 1))) (ih 4)
        | succ j =>
          rw [walk]
          exact add_nonneg (mul_nonneg (by norm_num) (ih _)) (ih _)

private theorem W_nn (hu : 0 ≤ u) (i : ℕ) : NN (W u i) := by
  intro n
  rw [W_coeff]
  exact folded_nonneg hu _ _

/-- Lower bounds for the residual and for the full tie series. -/
theorem residuals (hu : 0 ≤ u) :
    NN (E u - V u*(H 0 - 1)) ∧ NN (W u 0 - H 0 - V u*(H 0 - 1) - (V u)^2*H 0) := by
  have t := T_nn
  have v := V_nn hu
  have w := W_nn hu 0
  have y := W_nn hu 1
  have w' : NN (W u 0 - 1) := by
    rw [W_return, add_sub_cancel_left]
    intro n
    cases n with
    | zero => rw [coeff_zero_X_mul]
    | succ n => rw [coeff_succ_X_mul]; exact W_nn hu 2 _
  have first : NN (W u 1 - 2*T) := by
    have eq : W u 1 - 2*T =
        2*T*(W u 0-1) + V u*W u 1 + 2*(V u*V u)*T*W u 0 := by
      linear_combination (W_system u).1
    rw [eq]
    exact ((t.two.mul w').add (v.mul y)).add (((v.mul v).two.mul t).mul w)
  have e : NN (E u) := by
    unfold E
    rw [sq, mul_add (2*T), mul_one]
    exact (v.mul (t.mul t)).mul (y.add ((t.two.add (t.two.mul v)).mul w))
  have low : NN (E u - V u*(H 0 - 1)) := by
    have eq : E u - V u*(H 0 - 1) =
        V u*(T*T)*((W u 1 - 2*T) + 2*T*((W u 0-1) + V u*W u 0)) := by
      unfold E
      rw [kernel]
      ring
    rw [eq]
    exact (v.mul (t.mul t)).mul (first.add (t.two.mul (w'.add (v.mul w))))
  refine ⟨low, ?_⟩
  have eq : W u 0 - H 0 - V u*(H 0 - 1) =
      V u*V u*W u 0 + V u*E u + (E u - V u*(H 0 - 1)) := by
    linear_combination (W_system u).2
  have wk : NN (W u 0 - H 0) := by
    have ek : W u 0 - H 0 = V u*V u*W u 0 + E u + V u*E u := by
      linear_combination (W_system u).2
    rw [ek]
    exact (((v.mul v).mul w).add e).add (v.mul e)
  rw [eq, show V u*V u*W u 0 + V u*E u + (E u - V u*(H 0 - 1)) - V u^2*H 0 =
    V u*V u*(W u 0-H 0) + V u*E u + (E u - V u*(H 0 - 1)) by ring]
  exact (((v.mul v).mul wk).add (v.mul e)).add low

def Jplus (u : ℝ) := (1-V u)*W u 0 + 2*V u
def Bminus (u : ℝ) := (1+V u)*W u 0 - 2*V u

theorem margin_bounds (hu : 0 ≤ u) :
    NN (Jplus u - (A u + V u*H 0 + V u)) ∧
    NN (Bminus u - (H 0 + 2*(V u*H 0) - 3*V u + V u^2*H 0)) := by
  obtain ⟨he, hw⟩ := residuals hu
  have hv := V_nn hu
  have hk : NN (H 0 - 1) := by
    rw [kernel, add_sub_cancel_left, show (4 : S)*T^3 = 2*(2*(T*T*T)) by ring]
    exact ((T_nn.mul T_nn).mul T_nn).two.two
  constructor
  · rwa [show Jplus u - (A u + V u*H 0 + V u) = E u - V u*(H 0-1) by unfold Jplus A; ring]
  · rw [show Bminus u - (H 0 + 2*(V u*H 0) - 3*V u + V u^2*H 0) =
        (W u 0 - H 0 - V u*(H 0-1) - V u^2*H 0) +
        V u*((W u 0 - H 0 - V u*(H 0-1) - V u^2*H 0) + V u*(H 0-1) +
          V u*V u*H 0) by unfold Bminus; ring]
    have h0 : NN (H 0) := fun n => by rw [H_coeff]; exact h_nonneg _ _
    exact hw.add (hv.mul ((hw.add (hv.mul hk)).add ((hv.mul hv).mul h0)))


theorem T_residue (q : ℕ) : coeff ℝ (1+3*q) T = h (3*q) 0 := by
  rw [add_comm, T, coeff_succ_X_mul, H_coeff]

theorem T_pos (q : ℕ) : 0 < coeff ℝ (1+3*q) T := by
  rw [T_residue, show 3*q = 0+3*q by omega, h_on]
  exact bin_pos _ _

theorem fourth_ratio (q : ℕ) :
    coeff ℝ (1+3*q) ((2*T)^4) / coeff ℝ (1+3*q) (2*T) =
      4*(q : ℝ)/(q+1) := by
  have p := T_pos q
  have eq : (2*T)^4 = 4*(H 1 - T) := by rw [H_shift 0, kernel]; ring
  rw [eq, c_four, map_sub, H_coeff, c_two]
  have r := linear_ratio q
  rw [← T_residue] at r
  rw [(div_eq_iff p.ne').mp r]
  field_simp
  ring

theorem linear_pos {q : ℕ} (hq : 1 ≤ q) :
    0 < 2*h (1+3*q) 1 - 3*coeff ℝ (1+3*q) T := by
  have r := linear_ratio q
  rw [← T_residue] at r
  have p := T_pos q
  have bound : (3:ℝ)/2 < (3*(q : ℝ)+1)/(q+1) := by
    rw [lt_div_iff (by positivity)]
    have : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [← r, lt_div_iff p] at bound
  linarith

private theorem T_off {n : ℕ} (hn : ∀ q, n ≠ 1+3*q) : coeff ℝ n T = 0 := by
  cases n with
  | zero => rw [T, coeff_zero_X_mul]
  | succ n =>
    rw [T, coeff_succ_X_mul, H_coeff, h_off (by intro q; specialize hn q; omega)]

theorem lower_coeff (hu : 0 ≤ u) (n : ℕ) :
    paired u n + u*coeff ℝ n T ≤ coeff ℝ n (Jplus u) ∧
    h n 0 + u*(2*h n 1 - 3*coeff ℝ n T) + u^2*h n 2 ≤ coeff ℝ n (Bminus u) := by
  have c : coeff ℝ n (V u*H 0) = u*h n 1 := by
    rw [V, mul_assoc, ← H_shift 0, coeff_C_mul, H_coeff]
  have v : coeff ℝ n (V u) = u*coeff ℝ n T := coeff_C_mul _ _ _
  have t : coeff ℝ n (3*V u) = 3*coeff ℝ n (V u) := by
    rw [show (3 : S)*V u = 2*V u + V u by ring, map_add, c_two]; ring
  obtain ⟨a,b⟩ := margin_bounds hu
  specialize a n
  specialize b n
  rw [map_sub, map_add, map_add, A_coeff, c, v] at a
  have d : coeff ℝ n (V u^2*H 0) = u^2*h n 2 := by
    rw [V, mul_pow, mul_assoc, ← H_pow, ← map_pow, coeff_C_mul, H_coeff]
  rw [map_sub, map_add, map_sub, map_add, H_coeff, c_two, c, t, v, d] at b
  constructor <;> linarith


theorem margin_pos (hu : 0 < u) (hu' : u ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    0 < coeff ℝ n (Jplus u) ∧ 0 < coeff ℝ n (Bminus u) := by
  obtain ⟨j,b⟩ := lower_coeff hu.le n
  refine ⟨lt_of_lt_of_le ?_ j, lt_of_lt_of_le ?_ b⟩
  · by_cases hs : ∃ q, n = 1+3*q
    · obtain ⟨q,rfl⟩ := hs
      exact add_pos_of_nonneg_of_pos (paired_nonneg hu hu' _) (mul_pos hu (T_pos q))
    · push_neg at hs
      rw [T_off hs, mul_zero, add_zero]
      obtain ⟨i,q,rfl⟩ : ∃ i q, n = 2*i+3*q := by
        specialize hs (n/3)
        by_cases hq : n = 3*(n/3)
        · exact ⟨0,n/3,by omega⟩
        · exact ⟨1,n/3,by omega⟩
      exact paired_pos hu hu' _ _
  · by_cases hs : ∃ q, n = 1+3*q
    · obtain ⟨q,rfl⟩ := hs
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (h_nonneg _ _) (mul_pos hu (linear_pos (by omega))))
        (mul_nonneg (sq_nonneg _) (h_nonneg _ _))
    · push_neg at hs
      rw [T_off hs, h_off hs, mul_zero, mul_zero, sub_zero, mul_zero, add_zero]
      specialize hs (n/3)
      have cases' : (∃ q, n = 0+3*q) ∨ (∃ q, n = 2+3*q) := by
        by_cases hq : n = 3*(n/3)
        · exact Or.inl ⟨n/3, by omega⟩
        · exact Or.inr ⟨n/3, by omega⟩
      rcases cases' with ⟨q,rfl⟩ | ⟨q,rfl⟩
      · rw [h_on]
        exact add_pos_of_pos_of_nonneg (bin_pos _ _) (mul_nonneg (sq_nonneg _) (h_nonneg _ _))
      · rw [h_on]
        exact add_pos_of_nonneg_of_pos (h_nonneg _ _) (mul_pos (pow_pos hu _) (bin_pos _ _))

/- Signed endpoints and actual finite sums. -/

theorem D_system (u : ℝ) :
    (∀ i, D u (i+3) = 2*T*D u (i+2)) ∧
    D u 2 = 2*T*D u 1 - C ℝ u ^2*T*D u 0 ∧
    D u 1 = 2*T*(1 - V u)*D u 0 := by
  obtain ⟨interior,e₂,e₁⟩ := walk_system u (-1) (fun n _ => -folded u (n+1) 0)
  change D u 2 = 2*T*D u 1 + C ℝ (-1*u^2)*T*D u 0 at e₂
  change D u 1 = 2*T*D u 0 + C ℝ (-1*u)*T*D u 1 + 2*C ℝ (-1*u^2)*T^3*D u 0 at e₁
  simp only [neg_one_mul, map_neg, map_pow] at e₁ e₂
  have hn : 1+V u ≠ 0 := by
    intro h0
    have x := congrArg (constantCoeff ℝ) h0
    simp [V, T] at x
  refine ⟨interior, by linear_combination e₂, mul_left_cancel₀ hn ?_⟩
  unfold V
  linear_combination e₁

/-- Remaining signed mass after separating state one. -/
def tail (u a : ℝ) : S := V u*D u 0 - C ℝ a * D u 1

variable {a : ℝ}

theorem tail_identity (ha : 2*a = u + a^2*u^2) :
    C ℝ a ^2 * D u 2 = (1-C ℝ a * (2*T)) * tail u a := by
  obtain ⟨_,e₂,e₁⟩ := D_system u
  have rel := congrArg (C ℝ) ha
  simp only [map_mul, map_ofNat, map_add, map_pow] at rel
  unfold tail
  rw [e₂,e₁]
  unfold V
  linear_combination T*D u 0*rel

theorem tail_sum (ha : 2*a = u + a^2*u^2) (m : ℕ) :
    (∑ i ∈ range m, C ℝ a ^ (i+2) * D u (i+2)) =
      tail u a - (C ℝ a * (2*T))^m * tail u a := by
  have step (i : ℕ) : C ℝ a ^ (i+2) * D u (i+2) =
      (C ℝ a * (2*T))^i * (C ℝ a ^2 * D u 2) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show i+1+2 = i+2+1 by omega, pow_succ (C ℝ a), pow_succ (C ℝ a * (2*T)),
        (D_system u).1 i]
      linear_combination C ℝ a * (2*T)*ih
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, step, tail_identity ha, pow_succ]
    ring

/-- Nonties. Index 1 is displayed separately, followed by 2 through n+1.
Endpoint n+1 is necessary because the initial second output jumps to 2. -/
def excess (u a : ℝ) (n : ℕ) : ℝ :=
  a*signed u n 1 + ∑ i ∈ range n, a^(i+2) * signed u n (i+2)

theorem signed_support (u : ℝ) (n i : ℕ) (hi : n+1 < i) : signed u n i = 0 := by
  unfold signed
  induction n generalizing i with
  | zero => rw [walk, if_neg (by omega)]
  | succ n ih =>
    obtain ⟨j,rfl⟩ : ∃ j, i = j+3 := ⟨i-3, by omega⟩
    rw [walk]
    simp only [ih (j+2) (by omega), ih (j+5) (by omega), mul_zero, add_zero]

theorem signed_identity (ha : 2*a = u + a^2*u^2) (n : ℕ) :
    excess u a n = coeff ℝ n (V u * D u 0) := by
  have ts := congrArg (coeff ℝ n) (tail_sum ha (n+1))
  rw [map_sum, map_sub, show C ℝ a * (2*T) = (2*C ℝ a)*T by ring,
    vanishes _ _ (by omega : n < n+1), sub_zero] at ts
  simp only [← map_pow, coeff_C_mul, D_coeff] at ts
  rw [sum_range_succ, signed_support u n (n+2) (by omega), mul_zero, add_zero, tail,
    map_sub, coeff_C_mul, D_coeff] at ts
  unfold excess
  linarith


theorem strict_margins (hu : 0 < u) (hu' : u ≤ 1) (ha : 2*a = u + a^2*u^2)
    {n : ℕ} (hn : 2 ≤ n) :
    0 < folded u n 0 + excess u a n ∧ folded u n 0 + excess u a n < 2*folded u n 0 := by
  obtain ⟨j,b⟩ := margin_pos hu hu' hn
  rw [show Jplus u = W u 0 + V u*D u 0 by unfold Jplus; rw [D_reset]; ring,
    map_add, W_coeff, ← signed_identity ha] at j
  rw [show Bminus u = W u 0 - V u*D u 0 by unfold Bminus; rw [D_reset]; ring,
    map_sub, W_coeff, ← signed_identity ha] at b
  exact ⟨j, by linarith⟩

theorem balance {x y z : ℝ} (h₁ : 0 < y-x) (h₂ : y-x < 2*z) :
    let θ := (y-x)/(2*z)
    0 < θ ∧ θ < 1 ∧ x + θ*z = (x+y)/2 ∧ y - θ*z = (x+y)/2 := by
  have hz : 0 < z := by linarith
  refine ⟨div_pos h₁ (by positivity), (div_lt_one (by positivity)).mpr h₂, ?_, ?_⟩ <;>
    field_simp <;> ring

/- The binary channel, with rows selected by the side of the current state.
true labels message one or the positive side. At zero the side specifies
the encoder orientation, not a decoder decision. -/

def Z (r : ℝ) := r^2+r+1

def up (r : ℝ) (m b : Bool) : ℝ :=
  (if m = b then r*(r+1) else r+1) / Z r

def down (r : ℝ) (m b : Bool) : ℝ :=
  (if m = b then 1 else r^2) / Z r

/-- Probability at (distance i, side b) after n outputs, conditional on m.
The initial side is positive. Every return to zero sets it to negative.
Crossings into distances 1 and 2 come from the opposite side. -/
def law (r : ℝ) (m : Bool) : ℕ → ℕ → Bool → ℝ
  | 0, i, b => if i = 0 ∧ b = true then 1 else 0
  | n+1, i, b =>
    let w := law r m n
    match i with
    | 0 => if b then 0 else down r m true * w 2 true + down r m false * w 2 false
    | 1 => up r m b * w 0 b + down r m (!b) * w 1 (!b) + down r m b * w 3 b
    | 2 => down r m (!b) * w 0 (!b) + up r m b * w 1 b + down r m b * w 4 b
    | j+3 => up r m b * w (j+2) b + down r m b * w (j+5) b

def piece (u : ℝ) (n i : ℕ) (b : Bool) : ℝ :=
  (folded u n i + (if b then signed u n i else -signed u n i))/2

theorem piece_step (u : ℝ) (n : ℕ) (b : Bool) :
    piece u (n+1) 0 b = (if b then 0 else piece u n 2 true + piece u n 2 false) ∧
    piece u (n+1) 1 b = 2*piece u n 0 b + u*piece u n 1 (!b) + piece u n 3 b ∧
    piece u (n+1) 2 b = u^2*piece u n 0 (!b) + 2*piece u n 1 b + piece u n 4 b ∧
    ∀ j, piece u (n+1) (j+3) b = 2*piece u n (j+2) b + piece u n (j+5) b := by
  cases b <;> refine ⟨?_, ?_, ?_, fun j => ?_⟩ <;>
    simp [piece, folded, signed, walk] <;> ring

/-- The algebraic conditions on the tilt, with scale = exp(-h)/3. -/
structure Tilt (r a u s : ℝ) : Prop where
  a_pos : 0 < a
  u_pos : 0 < u
  u_le : u ≤ 1
  s_pos : 0 < s
  relation : 2*a = u + a^2*u^2
  cross : u*r*a^2 = 1
  scale : 2*s*a*Z r = r+1
  back : s*Z r = r^2*a^2

variable {r s : ℝ}

theorem Z_pos (hr : 1 < r) : 0 < Z r := by
  unfold Z
  linarith [sq_nonneg r]

theorem tilt_exists (hr : 1 < r) : ∃ a u s, Tilt r a u s := by
  have pz := Z_pos hr
  have h : r+1 ∈ Set.Icc ((2:ℝ)*r^2*0^3) (2*r^2*1^3) := by
    constructor <;> nlinarith
  obtain ⟨a,ha,hc⟩ := intermediate_value_Icc (f := fun x : ℝ => 2*r^2*x^3)
    zero_le_one (continuous_const.mul (continuous_id.pow 3)).continuousOn h
  change 2*r^2*a^3 = r+1 at hc
  have pa : 0 < a := by
    apply lt_of_le_of_ne ha.1
    intro e
    rw [← e] at hc
    nlinarith
  have cube : 1 < (r*a^2)^3 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*r by positivity)
    calc
      _ < (r+1)^2 := by nlinarith
      _ = _ := by rw [← hc]; ring
  have unit : 1 < r*a^2 := by
    by_contra! hle
    exact (not_le_of_gt cube) (pow_le_one 3 (by positivity) hle)
  refine ⟨a,1/(r*a^2),r^2*a^2/Z r, pa, by positivity, (div_le_one (by positivity)).mpr unit.le,
    by positivity, ?_, ?_, ?_, ?_⟩
  · calc
      2*a = (r+1)/(r^2*a^2) := by apply (eq_div_iff (by positivity)).mpr; linear_combination hc
      _ = _ := by field_simp; ring
  · field_simp
  · field_simp
    linear_combination hc
  · field_simp


def factor (r a : ℝ) (m b : Bool) := if m = b then r*a else a

private theorem moves (hr : 1 < r) (h : Tilt r a u s) (m b : Bool) :
    up r m b = 2*s*factor r a m b ∧ down r m b * factor r a m b ^2 = s := by
  have z := (Z_pos hr).ne'
  by_cases hm : m = b
  · simp only [up, down, factor, if_pos hm]
    constructor
    · apply (div_eq_iff z).mpr
      linear_combination -r*h.scale
    · rw [div_mul_eq_mul_div]
      apply (div_eq_iff z).mpr
      linear_combination -h.back
  · simp only [up, down, factor, if_neg hm]
    constructor
    · apply (div_eq_iff z).mpr
      linear_combination -h.scale
    · rw [div_mul_eq_mul_div]
      apply (div_eq_iff z).mpr
      linear_combination -h.back

private theorem crossings (hr : 1 < r) (h : Tilt r a u s) (m b : Bool) :
    down r m (!b)*factor r a m (!b) = s*u*factor r a m b ∧
    down r m (!b) = s*u^2*factor r a m b ^2 := by
  have e : u*factor r a m b*factor r a m (!b) = 1 := by
    cases m <;> cases b <;> simp [factor] <;> linear_combination h.cross
  have first : down r m (!b)*factor r a m (!b) = s*u*factor r a m b := by
    linear_combination u*factor r a m b*(moves hr h m (!b)).2 -
      down r m (!b)*factor r a m (!b)*e
  refine ⟨first, ?_⟩
  linear_combination u*factor r a m b*first - down r m (!b)*e

/-- Conjugacy between the channel recurrence and the two folded walks. -/
theorem law_eq (hr : 1 < r) (h : Tilt r a u s) (m : Bool) (n i : ℕ) (b : Bool) :
    law r m n i b = s^n * factor r a m b ^ i * piece u n i b := by
  induction n generalizing i b with
  | zero =>
    cases b <;> by_cases hi : i = 0 <;>
      simp [law, piece, folded, signed, walk, hi]
  | succ n ih =>
    have back (c : Bool) (j : ℕ) :
        down r m c*law r m n (j+2) c =
        s^(n+1)*factor r a m c ^ j * piece u n (j+2) c := by
      rw [ih, pow_add, pow_succ]
      linear_combination s^n * factor r a m c ^ j * piece u n (j+2) c * (moves hr h m c).2
    have forward (j : ℕ) :
        up r m b*law r m n j b =
        s^(n+1)*factor r a m b ^ (j+1) * (2*piece u n j b) := by
      rw [ih, (moves hr h m b).1, pow_succ, pow_succ]; ring
    obtain ⟨e₀,e₁,e₂,ei⟩ := piece_step u n b
    cases i with
    | zero =>
      rw [law, e₀]
      dsimp only
      rw [back true 0, back false 0]
      cases b <;> simp
      ring
    | succ i =>
      cases i with
      | zero =>
        rw [law, e₁]
        dsimp only
        rw [back b 1, forward 0, ih, pow_one, pow_one, pow_succ]
        linear_combination s^n * piece u n 1 (!b) * (crossings hr h m b).1
      | succ i =>
        cases i with
        | zero =>
          rw [law, e₂]
          dsimp only
          rw [back b 2, forward 1, ih, pow_zero, (crossings hr h m b).2, pow_succ]
          ring
        | succ j =>
          rw [law, ei]
          dsimp only
          rw [back b (j+3), forward (j+2)]
          ring


theorem law_support (r : ℝ) (m : Bool) (n i : ℕ) (b : Bool) (hi : n+1 < i) :
    law r m n i b = 0 := by
  induction n generalizing i with
  | zero => simp [law, show i ≠ 0 by omega]
  | succ n ih =>
    obtain ⟨j,rfl⟩ : ∃ j, i = j+3 := ⟨i-3, by omega⟩
    rw [law]
    simp only [ih (j+2) (by omega), ih (j+5) (by omega), mul_zero, add_zero]

def tieMass (r : ℝ) (n : ℕ) (m : Bool) := law r m n 0 true + law r m n 0 false

def wrong (r : ℝ) (n : ℕ) (m : Bool) :=
  ∑ i ∈ range (n+1), law r m n (i+1) (!m)

/-- θ is the probability of message two at a terminal tie. -/
def risk (r : ℝ) (n : ℕ) (m : Bool) (θ : ℝ) :=
  wrong r n m + (if m then θ else 1-θ)*tieMass r n m

def overlap (r : ℝ) (n : ℕ) := risk r n true 0 + risk r n false 0

theorem tie_eq (hr : 1 < r) (h : Tilt r a u s) (n : ℕ) (m : Bool) :
    tieMass r n m = s^n * folded u n 0 := by
  unfold tieMass
  rw [law_eq hr h, law_eq hr h]
  simp [piece]
  ring

theorem wrong_eq (hr : 1 < r) (h : Tilt r a u s) (n : ℕ) :
    wrong r n false - wrong r n true = s^n * excess u a n := by
  unfold wrong
  rw [← sum_sub_distrib]
  have term (i : ℕ) :
      law r false n (i+1) (!false) - law r true n (i+1) (!true) =
      s^n * (a^(i+1) * signed u n (i+1)) := by
    rw [law_eq hr h, law_eq hr h]
    simp [piece, factor]
    ring
  rw [sum_congr rfl (fun i _ => term i), ← mul_sum, sum_range_succ']
  unfold excess
  simp only [zero_add, pow_one]
  rw [add_comm _ (a * signed u n 1)]

theorem risk_margins (hr : 1 < r) {n : ℕ} (hn : 2 ≤ n) :
    0 < risk r n false 0 - risk r n true 0 ∧
    risk r n false 0 - risk r n true 0 < 2*tieMass r n true := by
  obtain ⟨a,u,s,h⟩ := tilt_exists hr
  obtain ⟨p,q⟩ := strict_margins h.u_pos h.u_le h.relation hn
  have ps := pow_pos h.s_pos n
  have e : risk r n false 0 - risk r n true 0 = s^n*(folded u n 0 + excess u a n) := by
    simp [risk, tie_eq hr h]
    linear_combination wrong_eq hr h n
  rw [e, tie_eq hr h]
  exact ⟨mul_pos ps p, by linarith only [mul_lt_mul_of_pos_left q ps]⟩

theorem risk_affine (hr : 1 < r) (n : ℕ) (θ : ℝ) :
    risk r n true θ = risk r n true 0 + θ*tieMass r n true ∧
    risk r n false θ = risk r n false 0 - θ*tieMass r n true := by
  obtain ⟨a,u,s,h⟩ := tilt_exists hr
  simp [risk, tie_eq hr h]
  ring

/-- The exact private decoder for the switched encoder, including the
strict interior property. The baseline sum is specific to this encoder. -/
theorem private_feedback (hr : 1 < r) {n : ℕ} (hn : 2 ≤ n) :
    let θ := (risk r n false 0 - risk r n true 0)/(2*tieMass r n true)
    0 < θ ∧ θ < 1 ∧ risk r n true θ = overlap r n/2 ∧
      risk r n false θ = overlap r n/2 := by
  intro θ
  obtain ⟨p,q⟩ := risk_margins hr hn
  obtain ⟨a₁,a₂,e₁,e₂⟩ := balance p q
  rw [(risk_affine hr n θ).1, (risk_affine hr n θ).2]
  exact ⟨a₁,a₂,e₁,e₂⟩

theorem tie_lower (hr : 1 < r) (n : ℕ) (θ : ℝ) :
    overlap r n/2 ≤ max (risk r n true θ) (risk r n false θ) := by
  obtain ⟨x,y⟩ := risk_affine hr n θ
  unfold overlap
  linarith [le_max_left (risk r n true θ) (risk r n false θ),
    le_max_right (risk r n true θ) (risk r n false θ)]


/- Stochastic checks for the finite-state semantics. -/

theorem rows (hr : 1 < r) (m b : Bool) :
    0 ≤ up r m b ∧ 0 ≤ down r m b ∧ up r m b + down r m b = 1 := by
  have pz := Z_pos hr
  unfold up down
  split <;> refine ⟨by positivity, by positivity, ?_⟩ <;>
    rw [← add_div, div_eq_iff pz.ne'] <;> unfold Z <;> ring

theorem law_nonneg (hr : 1 < r) (m : Bool) (n i : ℕ) (b : Bool) :
    0 ≤ law r m n i b := by
  induction n generalizing i b with
  | zero => rw [law]; split <;> simp
  | succ n ih =>
    have f (i : ℕ) (c : Bool) := mul_nonneg (rows hr m c).1 (ih i c)
    have d (i : ℕ) (c : Bool) := mul_nonneg (rows hr m c).2.1 (ih i c)
    match i with
    | 0 =>
      rw [law]
      cases b
      · exact add_nonneg (d 2 true) (d 2 false)
      · exact le_rfl
    | 1 => rw [law]; exact add_nonneg (add_nonneg (f 0 b) (d 1 (!b))) (d 3 b)
    | 2 => rw [law]; exact add_nonneg (add_nonneg (d 0 (!b)) (f 1 b)) (d 4 b)
    | j+3 => rw [law]; exact add_nonneg (f (j+2) b) (d (j+5) b)

/-- The two reflected arrivals at distances 1 and 2, the return to 0,
and the interior give a mass-preserving rearrangement. -/
private theorem rearrange (n : ℕ) (w f d : ℕ → ℝ)
    (e₀ : w 0 = d 2) (e₁ : w 1 = f 0+d 1+d 3) (e₂ : w 2 = d 0+f 1+d 4)
    (es : ∀ j, w (j+3) = f (j+2)+d (j+5))
    (ed : ∀ i, n+1 < i → d i = 0) :
    ∑ i ∈ range (n+3), w i = ∑ i ∈ range (n+2), (f i + d i) := by
  have step (k : ℕ) : ∑ i ∈ range (k+3), w i =
      (∑ i ∈ range (k+2), f i) + ∑ i ∈ range (k+5), d i := by
    induction k with
    | zero =>
      simp only [zero_add, sum_range_succ, range_zero, sum_empty, e₀, e₁, e₂]
      ring
    | succ k ih =>
      rw [sum_range_succ w (k+3), sum_range_succ f (k+2), sum_range_succ d (k+5), ih, es]
      ring
  rw [step, sum_add_distrib, sum_range_succ d (n+4), sum_range_succ d (n+3),
    sum_range_succ d (n+2), ed (n+4) (by omega), ed (n+3) (by omega),
    ed (n+2) (by omega), add_zero, add_zero, add_zero]

theorem law_normalized (hr : 1 < r) (m : Bool) (n : ℕ) :
    ∑ i ∈ range (n+2), (law r m n i true + law r m n i false) = 1 := by
  induction n with
  | zero => norm_num [sum_range_succ, law]
  | succ n ih =>
    let w i := law r m (n+1) i true + law r m (n+1) i false
    let f i := up r m true * law r m n i true + up r m false * law r m n i false
    let d i := down r m true * law r m n i true + down r m false * law r m n i false
    have sum (i : ℕ) : f i + d i = law r m n i true + law r m n i false := by
      dsimp only [f, d]
      linear_combination law r m n i true * (rows hr m true).2.2 +
        law r m n i false * (rows hr m false).2.2
    have support : ∀ i, n+1 < i → d i = 0 := by
      intro i hi
      simp [d, law_support r m n i true hi, law_support r m n i false hi]
    calc
      _ = ∑ i ∈ range (n+2), (f i + d i) := by
        apply rearrange n w f d _ _ _ _ support
        · simp [w, d, law]
        · simp [w, f, d, law]; ring
        · simp [w, f, d, law]; ring
        · intro j; simp [w, f, d, law]; ring
      _ = 1 := by simp_rw [sum]; exact ih

/-- On either side, the indicated likelihood ratio is r^i. -/
theorem likelihood (hr : 1 < r) (n i : ℕ) (b : Bool) :
    law r b n i b = r^i * law r (!b) n i b := by
  obtain ⟨a,u,s,h⟩ := tilt_exists hr
  rw [law_eq hr h, law_eq hr h]
  cases b <;> simp [factor, mul_pow] <;> ring

theorem minimum (hr : 1 < r) (n i : ℕ) (b : Bool) :
    min (law r b n i b) (law r (!b) n i b) = law r (!b) n i b := by
  apply min_eq_right
  rw [likelihood hr]
  exact le_mul_of_one_le_left (law_nonneg hr _ _ _ _) (one_le_pow_of_one_le hr.le _)


/- One use. Each message has its own probability of using row p. The
decoder selects two with probabilities x and y on the two outputs. -/

def chooseTwo (r x y : ℝ) (b : Bool) :=
  up r true b * x + down r true b * y

def mixed (r x y p : ℝ) :=
  p*chooseTwo r x y true + (1-p)*chooseTwo r x y false

private theorem mix_bounds {x y p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    min x y ≤ p*x + (1-p)*y ∧ p*x + (1-p)*y ≤ max x y := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp.2
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (min_le_left x y) hp.1,
      mul_le_mul_of_nonneg_left (min_le_right x y) hq]
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left x y) hp.1,
      mul_le_mul_of_nonneg_left (le_max_right x y) hq]

private theorem weighted_lower (hr : 1 < r) (x y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ chooseTwo r x y true + r*(1-chooseTwo r x y false) ∧
    1 ≤ r*chooseTwo r x y false + (1-chooseTwo r x y true) := by
  have z := Z_pos hr
  have e : chooseTwo r x y true - r*chooseTwo r x y false = -(r-1)*y := by
    simp [chooseTwo, up, down]
    field_simp
    unfold Z
    ring
  constructor <;> nlinarith only [e, mul_nonneg (sub_nonneg.mpr hr.le) hy.1,
    mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hy.2)]

/-- Lower bound against all independent private mixtures of the two rows.
The decoder's first-output parameter cancels in both weighted bounds. -/
theorem one_lower (hr : 1 < r) (x y p q : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    1/(r+1) ≤ max (mixed r x y p) (1-mixed r x y q) := by
  let A := chooseTwo r x y true
  let B := chooseTwo r x y false
  have lb : min A B ≤ mixed r x y p := (mix_bounds hp).1
  have ub : mixed r x y q ≤ max A B := (mix_bounds hq).2
  have rp : 0 < r := by linarith
  have den : (1/(r+1))*(r+1) = 1 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨e,f⟩ := weighted_lower hr x y hy
  change 1 ≤ A + r*(1-B) at e
  change 1 ≤ r*B + (1-A) at f
  by_contra! h
  obtain ⟨l,m⟩ := max_lt_iff.mp h
  have l' := lt_of_le_of_lt lb l
  have m' := lt_of_le_of_lt (sub_le_sub_left ub 1) m
  rcases le_total A B with ab | ba
  · rw [min_eq_left ab] at l'
    rw [max_eq_right ab] at m'
    linarith only [e,den,l',mul_lt_mul_of_pos_left m' rp]
  · rw [min_eq_right ba] at l'
    rw [max_eq_left ba] at m'
    linarith only [f,den,m',mul_lt_mul_of_pos_left l' rp]

theorem one_attains (hr : 1 < r) :
    let x := r/(r+1)^2
    x ∈ Set.Icc (0:ℝ) 1 ∧ mixed r x 1 1 = 1/(r+1) ∧ 1-mixed r x 1 0 = 1/(r+1) := by
  intro x
  have z := Z_pos hr
  refine ⟨⟨by dsimp [x]; positivity, ?_⟩, ?_, ?_⟩
  · apply (div_le_one (by positivity)).mpr
    nlinarith
  · simp [mixed, chooseTwo, up, down, x]
    field_simp
    unfold Z
    ring
  · simp [mixed, chooseTwo, up, down, x]
    field_simp
    unfold Z
    ring

theorem one_baseline (r : ℝ) :
    tieMass r 1 true = 0 ∧ tieMass r 1 false = 0 ∧ overlap r 1 = (r+2)/Z r := by
  norm_num [tieMass, overlap, risk, wrong, sum_range_succ, law, up, down]
  ring

theorem one_gap (hr : 1 < r) :
    1/(r+1) - overlap r 1/2 = r*(r-1)/(2*Z r*(r+1)) ∧ overlap r 1/2 < 1/(r+1) := by
  have z := Z_pos hr
  have e : 1/(r+1) - overlap r 1/2 = r*(r-1)/(2*Z r*(r+1)) := by
    rw [(one_baseline r).2.2]
    field_simp
    unfold Z
    ring
  refine ⟨e, sub_pos.mp ?_⟩
  rw [e]
  have pr := sub_pos.mpr hr
  positivity


/-- Every independent pair of row mixtures has at least this total risk. -/
theorem one_total (hr : 1 < r) (x y p q : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    overlap r 1 ≤ mixed r x y p + (1-mixed r x y q) := by
  let A := chooseTwo r x y true
  let B := chooseTwo r x y false
  have lb : min A B ≤ mixed r x y p := (mix_bounds hp).1
  have ub : mixed r x y q ≤ max A B := (mix_bounds hq).2
  have z := Z_pos hr
  have diff : A-B = (1-overlap r 1)*(x-y) := by
    simp [A,B,chooseTwo,up,down,(one_baseline r).2.2]
    field_simp
    unfold Z
    ring
  have c : 0 ≤ 1-overlap r 1 := by
    rw [(one_baseline r).2.2, sub_nonneg, div_le_iff z]
    unfold Z
    nlinarith
  rcases le_total A B with ab | ba
  · rw [min_eq_left ab] at lb
    rw [max_eq_right ab] at ub
    linarith [mul_le_mul_of_nonneg_left (show -1 ≤ x-y by linarith [hx.1,hy.2]) c]
  · rw [min_eq_right ba] at lb
    rw [max_eq_left ba] at ub
    linarith [mul_le_mul_of_nonneg_left (show x-y ≤ 1 by linarith [hx.2,hy.1]) c]

theorem one_impossible (hr : 1 < r) (θ : ℝ) :
    risk r 1 true θ < overlap r 1/2 ∧ overlap r 1/2 < risk r 1 false θ := by
  have z := Z_pos hr
  rw [(risk_affine hr 1 θ).1, (risk_affine hr 1 θ).2, (one_baseline r).1]
  have e : risk r 1 false 0 - risk r 1 true 0 = r/Z r := by
    norm_num [risk, wrong, tieMass, sum_range_succ, law, up, down]
    ring
  have pos : 0 < r/Z r := by positivity
  unfold overlap
  constructor <;> linarith

/-- Exact threshold for positive blocklengths and this switched encoder. -/
theorem balance_iff (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) :
    (∃ θ ∈ Set.Icc (0:ℝ) 1, risk r n true θ = overlap r n/2 ∧
        risk r n false θ = overlap r n/2) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨θ,_,e,_⟩
    by_contra! lt
    obtain rfl : n = 1 := by omega
    exact (ne_of_lt (one_impossible hr θ).1) e
  · intro h
    obtain ⟨p,q,e,f⟩ := private_feedback hr h
    exact ⟨_, ⟨p.le,q.le⟩,e,f⟩

theorem two_fair (r : ℝ) :
    tieMass r 2 true = r^2/Z r^2 ∧
    risk r 2 false 0 - risk r 2 true 0 = tieMass r 2 true ∧
    risk r 2 true (1/2) = risk r 2 false (1/2) := by
  norm_num [risk, wrong, tieMass, sum_range_succ, law, up, down]
  constructor
  · ring
  constructor <;> ring

/-- Express the sum of baseline risks as an overlap on the state space. -/
theorem overlap_min (hr : 1 < r) (n : ℕ) :
    overlap r n = ∑ i ∈ range (n+2),
      (min (law r true n i true) (law r false n i true) +
       min (law r true n i false) (law r false n i false)) := by
  have pos (i : ℕ) :
      min (law r true n i true) (law r false n i true) = law r false n i true :=
    minimum hr n i true
  have neg (i : ℕ) :
      min (law r true n i false) (law r false n i false) = law r true n i false := by
    rw [min_comm]
    exact minimum hr n i false
  have zero : law r true n 0 false = law r false n 0 false := by
    simpa using (likelihood hr n 0 false).symm
  simp_rw [pos, neg]
  rw [sum_range_succ', sum_add_distrib]
  simp [overlap, risk, wrong, tieMass, zero]
  ring


/-- Total conditional error under an arbitrary randomized state decoder.
d i b is the probability of announcing message two in state (i,b). -/
def decoderSum (r : ℝ) (n : ℕ) (d : ℕ → Bool → ℝ) :=
  let loss i b := law r true n i b * d i b + law r false n i b * (1-d i b)
  ∑ i ∈ range (n+2), (loss i true + loss i false)

theorem decoder_lower (hr : 1 < r) (n : ℕ) (d : ℕ → Bool → ℝ)
    (hd : ∀ i b, d i b ∈ Set.Icc (0:ℝ) 1) :
    overlap r n ≤ decoderSum r n d := by
  rw [overlap_min hr]
  have lower (i : ℕ) (b : Bool) :
      min (law r true n i b) (law r false n i b) ≤
        law r true n i b * d i b + law r false n i b * (1-d i b) := by
    rw [mul_comm (law r true n i b), mul_comm (law r false n i b)]
    exact (mix_bounds (hd i b)).1
  exact sum_le_sum (fun i _ => add_le_add (lower i true) (lower i false))

end

#print axioms h_ratio
#print axioms h_ratio_lt_one
#print axioms pairing
#print axioms paired_pos
#print axioms fourth_ratio
#print axioms margin_pos
#print axioms signed_identity
#print axioms strict_margins
#print axioms tilt_exists
#print axioms law_eq
#print axioms law_normalized
#print axioms private_feedback
#print axioms balance_iff
#print axioms decoder_lower
#print axioms one_lower
#print axioms one_attains
#print axioms one_total
#print axioms one_gap
#print axioms two_fair

end TieControl
