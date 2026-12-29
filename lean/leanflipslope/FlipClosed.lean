import ReflectedSwitch
import BernoulliThreshold
import Mathlib.Data.Nat.Choose.Central
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The finite symmetric flip envelope

Write A for the ordinary series of increments of the endpoint total variation.
The two-step recursion for these increments gives a quadratic first integral.
It determines the second differences of the switch envelope, including the
two degenerate probability pairs. All series operations are formal.
-/

open Finset PowerSeries
noncomputable section

namespace Switch.Repeat.FlipClosed

/-- Forward differences indexed by their left endpoint. -/
def inc (u : ℕ → ℝ) (n : ℕ) := u (n+1) - u n

section Endpoints

open Binomial

theorem fv_zero (d : ℝ) : fv d 0 = 0 := by
  simp [fv, v, tv, iid]

private theorem prob_bern {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) : Prob (bern p) := by
  constructor
  · intro z
    cases z <;> simp [bern, h, h']
  · simp [Fintype.sum_bool, bern]

theorem flip_rec {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) : Rec (fv d) (fr d) := by
  unfold fv fr
  exact Reflected.repeated_rec (prob_bern (by linarith) (by linarith))
    (prob_bern (by linarith) (by linarith))

variable {d : ℝ}

theorem inc_even (hd : 0 ≤ d) (hd1 : d ≤ 1) (j : ℕ) :
    inc (fv d) (2*j) = d * j.centralBinom * ((1-d^2)/4)^j := by
  rw [inc, fv_odd hd hd1, add_sub_cancel_left, Binomial.mass, Binomial.word, Nat.centralBinom_eq_two_mul_choose,
    show 2*j-j = j by omega, ← mul_pow,
    show (1+d)/2 * (1-(1+d)/2) = (1-d^2)/4 by ring, mul_assoc]

theorem inc_odd (hd : 0 ≤ d) (hd1 : d ≤ 1) (j : ℕ) : inc (fv d) (2*j+1) = 0 := by
  have h := fv_even hd hd1 (j+1)
  rw [show 2*(j+1) = 2*j+1+1 by omega, Nat.add_sub_cancel] at h
  exact sub_eq_zero.mpr h

theorem inc_zero (hd : 0 ≤ d) (hd1 : d ≤ 1) : inc (fv d) 0 = d := by
  simpa [Nat.centralBinom_eq_two_mul_choose] using inc_even hd hd1 0

/-- The coefficient law has no division by either endpoint parameter. -/
theorem inc_step (hd : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ) :
    ((n:ℝ)+2) * inc (fv d) (n+2) = (1-d^2) * ((n:ℝ)+1) * inc (fv d) n := by
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, show 2*j+2 = 2*(j+1) by omega, inc_even hd hd1, inc_even hd hd1, pow_succ]
    have h : ((j:ℝ)+1) * (↑(j+1).centralBinom : ℝ) =
        2 * (2*(j:ℝ)+1) * (j.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    push_cast
    linear_combination (d * ((1-d^2)/4)^j * (1-d^2) / 2) * h
  · rw [show 2*j+1+2 = 2*(j+1)+1 by omega, inc_odd hd hd1, inc_odd hd hd1, mul_zero, mul_zero]

/-- Already at n = 0 the proposed equality fails for every negative d. -/
theorem negative_fails (hd : d < 0) : (1+d) * fr d 0 < 1 + fv d 1 := by
  have h0 : fr d 0 = 1 := Reflected.walk_zero _ _ (fun x _ => x)
  have hv : 0 ≤ fv d 1 := by
    unfold fv v tv
    exact sum_nonneg fun _ _ => le_max_right _ _
  rw [h0, mul_one]
  exact add_lt_add_left (hd.trans_le hv) _

end Endpoints

section Series

local notation "D" => PowerSeries.derivative ℝ

private theorem coeff_X_D (F : ℝ⟦X⟧) (n : ℕ) :
    coeff ℝ n (X * D F) = (n:ℝ) * coeff ℝ n F := by
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

/-- A formal first-order equation with leading coefficient 1 - X has at
most one solution for each constant term. -/
theorem unique_series {B F G : ℝ⟦X⟧}
    (hF : (1-X) * D F = B * F) (hG : (1-X) * D G = B * G)
    (h0 : constantCoeff ℝ F = constantCoeff ℝ G) : F = G := by
  have h (Y : ℝ⟦X⟧) (hY : (1-X) * D Y = B * Y) (n : ℕ) :
      coeff ℝ (n+1) Y * ((n:ℝ)+1) = (n:ℝ) * coeff ℝ n Y +
        ∑ k ∈ range (n+1), coeff ℝ k B * coeff ℝ (n-k) Y := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add'] at hY
    rw [← coeff_derivative, hY, map_add, coeff_X_D, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff ℝ i B * coeff ℝ j Y)]
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using h0
    | succ n =>
      apply mul_right_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
      rw [h F hF, h G hG, ih n (Nat.lt_succ_self _)]
      congr 1
      exact sum_congr rfl fun k _ => by rw [ih (n-k) (by omega)]

/-- Turn the actual finite sum in Rec into an ordinary series identity. -/
theorem rec_series {u r : ℕ → ℝ} (hr : Rec u r) (hu : u 0 = 0) :
    (1-X) * D (mk r) = (1 + mk (inc u)) * mk r := by
  let B := mk fun k => 1 + u (k+1)
  have e : D (mk r) = B * mk r := by
    apply PowerSeries.ext
    intro n
    rw [coeff_derivative, coeff_mk, mul_comm, hr.2 n, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff ℝ i B * coeff ℝ j (mk r))]
    simp only [B, coeff_mk]
  have b : (1-X) * B = 1 + mk (inc u) := by
    apply PowerSeries.ext
    intro n
    rw [sub_mul, one_mul, map_sub, map_add]
    cases n with
    | zero => simp [B, coeff_zero_X_mul, coeff_zero_one, inc, hu]
    | succ n =>
      rw [coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero _)]
      simp only [B, coeff_mk, inc]
      ring
  rw [e, ← mul_assoc, b]

/-- Translate the coefficient law into a differential equation. -/
theorem inc_series {a : ℕ → ℝ} {c : ℝ} (h1 : a 1 = 0)
    (hs : ∀ n : ℕ, ((n:ℝ)+2) * a (n+2) = c * ((n:ℝ)+1) * a n) :
    (1 - C ℝ c * X^2) * D (mk a) = C ℝ c * X * mk a := by
  have e : D (mk a) = C ℝ c * (X * (X * D (mk a) + mk a)) := by
    apply PowerSeries.ext
    intro n
    rw [coeff_derivative, coeff_mk, coeff_C_mul]
    cases n with
    | zero => rw [coeff_zero_X_mul, h1, zero_mul, mul_zero]
    | succ n =>
      rw [coeff_succ_X_mul, map_add, coeff_X_D, coeff_mk, Nat.cast_succ]
      linear_combination hs n
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  calc
    _ = _ := e
    _ = _ := by ring

/-- Multiplying by the quadratic factor reverses the sign in the
differential equation. -/
private theorem product_deriv {A : ℝ⟦X⟧} {c : ℝ}
    (ha : (1 - C ℝ c * X^2) * D A = C ℝ c * X * A) :
    D ((1 - C ℝ c * X^2) * A) = -(C ℝ c * X * A) := by
  rw [Derivation.leibniz, smul_eq_mul, ha, smul_eq_mul, map_sub,
    Derivation.map_one_eq_zero, Derivation.leibniz, pow_two, Derivation.leibniz,
    derivative_X, derivative_C]
  simp only [smul_eq_mul]
  ring

/-- The first integral is valid even when the initial increment vanishes. -/
theorem first_integral {A : ℝ⟦X⟧} {c d : ℝ} (h0 : constantCoeff ℝ A = d)
    (ha : (1 - C ℝ c * X^2) * D A = C ℝ c * X * A) :
    (1 - C ℝ c * X^2) * A * A = C ℝ (d^2) := by
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, product_deriv ha, derivative_C]
    calc
      _ = A * ((1 - C ℝ c * X^2) * D A) + A * -(C ℝ c * X * A) := by ring
      _ = 0 := by rw [ha]; ring
  · simp [h0, pow_two]

private theorem candidate_eq {A : ℝ⟦X⟧} {c d : ℝ} (hc : c = 1-d^2)
    (h0 : constantCoeff ℝ A = d) (ha : (1 - C ℝ c * X^2) * D A = C ℝ c * X * A) :
    (1-X) * D (1 - C ℝ c * X + (1 - C ℝ c * X^2) * A) =
      (A-1) * (1 - C ℝ c * X + (1 - C ℝ c * X^2) * A) := by
  have h := first_integral h0 ha
  rw [show d^2 = 1-c by rw [hc]; ring, map_sub, map_one] at h
  rw [map_add, product_deriv ha, map_sub, Derivation.map_one_eq_zero,
    Derivation.leibniz, derivative_X, derivative_C, smul_eq_mul, smul_eq_mul]
  linear_combination -h

/-- The numerator of the switch series depends only on endpoint increments.
The coefficient of X^(n+2) is its scaled second difference. -/
theorem numerator {A F : ℝ⟦X⟧} {c d : ℝ} (hc : c = 1-d^2)
    (h0 : constantCoeff ℝ A = d) (ha : (1 - C ℝ c * X^2) * D A = C ℝ c * X * A)
    (f0 : constantCoeff ℝ F = 1) (hf : (1-X) * D F = (1+A) * F) :
    C ℝ (1+d) * ((1-X)^2 * F) = 1 - C ℝ c * X + (1 - C ℝ c * X^2) * A := by
  refine unique_series ?_ (candidate_eq hc h0 ha) ?_
  · rw [pow_two]
    simp only [Derivation.leibniz, smul_eq_mul, map_sub, Derivation.map_one_eq_zero,
      derivative_C, derivative_X]
    linear_combination C ℝ (1+d) * (1-(X : ℝ⟦X⟧))^2 * hf
  · simp [h0, f0]

end Series

private theorem coeff_diff (F : ℝ⟦X⟧) (n : ℕ) :
    coeff ℝ (n+1) ((1-X) * F) = coeff ℝ (n+1) F - coeff ℝ n F := by
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]

private theorem extract {r a : ℕ → ℝ} {c d : ℝ}
    (h : C ℝ (1+d) * ((1-X)^2 * mk r) = 1 - C ℝ c * X + (1 - C ℝ c * X^2) * mk a)
    (n : ℕ) : (1+d) * (inc r (n+1) - inc r n) = a (n+2) - c * a n := by
  have e := congrArg (coeff ℝ (n+2)) h
  rw [coeff_C_mul, pow_two, mul_assoc, coeff_diff, coeff_diff, coeff_diff,
    map_add, map_sub, coeff_one, if_neg (by omega), coeff_C_mul, coeff_X, if_neg (by omega),
    sub_mul, one_mul, map_sub, pow_two, mul_assoc, coeff_C_mul, mul_assoc,
    coeff_succ_X_mul, coeff_succ_X_mul] at e
  simpa only [coeff_mk, mul_zero, sub_zero, zero_add, inc] using e

section Sequences

variable {u r : ℕ → ℝ} {d : ℝ}

/-- General coefficient result for any pair of real sequences satisfying
the finite recurrence and the two-step law for endpoint increments. -/
theorem second_diff (hr : Rec u r) (hu : u 0 = 0)
    (h0 : inc u 0 = d) (h1 : inc u 1 = 0)
    (hs : ∀ n : ℕ, ((n:ℝ)+2) * inc u (n+2) = (1-d^2) * ((n:ℝ)+1) * inc u n)
    (n : ℕ) : (1+d) * (inc r (n+1) - inc r n) =
      inc u (n+2) - (1-d^2) * inc u n := by
  have h := numerator rfl (A := mk (inc u)) (d := d) (by rw [constantCoeff_mk, h0])
    (inc_series h1 hs) (by rw [constantCoeff_mk, hr.1]) (rec_series hr hu)
  exact extract h n

/-- One discrete summation gives a local formula for the slope. -/
theorem slope_of_rec (hr : Rec u r) (hu : u 0 = 0)
    (h0 : inc u 0 = d) (h1 : inc u 1 = 0)
    (hs : ∀ n : ℕ, ((n:ℝ)+2) * inc u (n+2) = (1-d^2) * ((n:ℝ)+1) * inc u n)
    (n : ℕ) : (1+d) * inc r n = d^2 + u (n+2) - (1-d^2) * u n := by
  induction n with
  | zero =>
    have hu1 : u 1 = d := by simpa [inc, hu] using h0
    have hu2 : u 2 = d := by simpa [inc, hu1, sub_eq_zero] using h1
    have hr1 : r 1 = 1 + d := by simpa [hu1, hr.1] using hr.2 0
    rw [inc, hr1, hr.1, hu2, hu]
    ring
  | succ n ih =>
    have e := second_diff hr hu h0 h1 hs n
    unfold inc at e ih ⊢
    linear_combination e + ih

/-- The weighted endpoint expression has exactly the preceding slope. -/
theorem closed_of_rec (hr : Rec u r) (hu : u 0 = 0)
    (h0 : inc u 0 = d) (h1 : inc u 1 = 0)
    (hs : ∀ n : ℕ, ((n:ℝ)+2) * inc u (n+2) = (1-d^2) * ((n:ℝ)+1) * inc u n)
    (n : ℕ) : (1+d) * r n =
      1 + (n:ℝ)*d^2 + ((n:ℝ)+1)*u (n+1) - (n:ℝ)*(1-d^2)*u (n-1) := by
  induction n with
  | zero =>
    have hu1 : u 1 = d := by simpa [inc, hu] using h0
    simp [hr.1, hu1]
  | succ n ih =>
    have e : ((n:ℝ)+1) * inc u (n+1) = (1-d^2) * (n:ℝ) * (u n - u (n-1)) := by
      cases n with
      | zero => simp [h1]
      | succ k =>
        rw [Nat.succ_sub_one, Nat.cast_succ, show (k:ℝ)+1+1 = (k:ℝ)+2 by ring]
        exact hs k
    have s := slope_of_rec hr hu h0 h1 hs n
    rw [Nat.succ_sub_one, Nat.cast_succ]
    unfold inc at s e
    linear_combination ih + s - e

end Sequences

/-- The marginal increase is determined by two endpoint variations. -/
theorem slope {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ) :
    (1+d) * (fr d (n+1) - fr d n) = d^2 + fv d (n+2) - (1-d^2) * fv d n :=
  slope_of_rec (flip_rec hd hd1) (fv_zero d) (inc_zero hd hd1) (inc_odd hd hd1 0)
    (inc_step hd hd1) n

/-- The drop in consecutive marginal increases, with 1+d cancelled. -/
theorem curvature {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ) :
    ((n:ℝ)+2) * (inc (fr d) n - inc (fr d) (n+1)) = (1-d) * inc (fv d) n := by
  have e := second_diff (flip_rec hd hd1) (fv_zero d) (inc_zero hd hd1)
    (inc_odd hd hd1 0) (inc_step hd hd1) n
  apply mul_left_cancel₀ (show 1+d ≠ 0 by linarith)
  linear_combination -((n:ℝ)+2) * e - inc_step hd hd1 n

/-- The finite symmetric flip identity for the original switch envelope
and the total variations of the two product laws. -/
theorem closed {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ) :
    (1+d) * fr d n = 1 + (n:ℝ)*d^2 + ((n:ℝ)+1)*fv d (n+1) - (n:ℝ)*(1-d^2)*fv d (n-1) :=
  closed_of_rec (flip_rec hd hd1) (fv_zero d) (inc_zero hd hd1) (inc_odd hd hd1 0)
    (inc_step hd hd1) n

/-- The two consecutive steps straddling n contain a single central tie.
At n = 0, the index on the left truncates to zero. -/
theorem two_steps {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ) :
    fv d (n+1) - fv d (n-1) =
      d * (n/2).centralBinom * ((1-d^2)/4)^(n/2) := by
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, show 2*j/2 = j by omega, ← Binomial.fv_even hd hd1 j]
    exact inc_even hd hd1 j
  · rw [show (2*j+1)/2 = j by omega, Nat.add_sub_cancel,
      show 2*j+1+1 = 2*(j+1) by omega, Binomial.fv_even hd hd1 (j+1),
      show 2*(j+1)-1 = 2*j+1 by omega]
    exact inc_even hd hd1 j

/-- A single endpoint test and a central binomial term suffice.
This form removes the subtraction of two weighted total variations. -/
theorem one_endpoint {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ) :
    (1+d) * fr d n = (1+(n:ℝ)*d^2) * (1+fv d (n+1)) +
      (n:ℝ)*(1-d^2) * (d * (n/2).centralBinom * ((1-d^2)/4)^(n/2)) := by
  rw [closed hd hd1, ← two_steps hd hd1]
  ring

#print axioms negative_fails
#print axioms closed_of_rec
#print axioms slope
#print axioms curvature
#print axioms closed
#print axioms one_endpoint

end Switch.Repeat.FlipClosed
