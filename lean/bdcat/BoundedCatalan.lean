import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two stopped walks for bounded-score (4) and (5)

Depth is minus the position. The up and down weights are independent real
parameters until the probabilistic specialization. Taking both to be one
counts paths without dividing by any transition probability.
-/

namespace BoundedCatalan
open Finset

noncomputable section

/-- Real Catalan numbers, using the natural numbers from mathlib. -/
def C (i : ℕ) : ℝ := catalan i

@[simp] theorem C_zero : C 0 = 1 := by simp [C]

theorem C_closed (i : ℕ) : C i = ((2 * i).choose i : ℝ) / (i + 1 : ℝ) := by
  apply (eq_div_iff (by positivity : (i : ℝ) + 1 ≠ 0)).2
  rw [mul_comm, C, ← Nat.centralBinom_eq_two_mul_choose]
  exact_mod_cast succ_mul_catalan_eq_centralBinom i

theorem C_pos (i : ℕ) : 0 < C i := by
  rw [C_closed, ← Nat.centralBinom_eq_two_mul_choose]
  have h := Nat.centralBinom_pos i
  positivity

theorem C_conv (i : ℕ) : ∑ j ∈ range (i + 1), C j * C (i-j) = C (i+1) := by
  unfold C
  rw [catalan_succ', Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y => catalan x * catalan y) i]
  simp only [Nat.cast_sum, Nat.cast_mul]

theorem C_step (i : ℕ) :
    ((i : ℝ) + 2) * C (i+1) = (4 * (i : ℝ) + 2) * C i := by
  have h := Nat.succ_mul_centralBinom_succ i
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  have hr : ((i : ℝ) + 1) * ((i + 1 + 1 : ℝ) * C (i+1)) =
      2 * (2 * (i : ℝ) + 1) * ((i + 1 : ℝ) * C i) := by
    unfold C
    exact_mod_cast h
  apply mul_left_cancel₀ (by positivity : (i : ℝ) + 1 ≠ 0)
  linarith only [hr]

theorem C_ratio (i : ℕ) :
    C (i+1) / C i = (4 * (i : ℝ) + 2) / ((i : ℝ) + 2) := by
  rw [div_eq_div_iff (C_pos i).ne' (by positivity), mul_comm]
  exact C_step i

/-- The probability in (5), including the initial toss. -/
def coin (i : ℕ) : ℝ := (i + 2 : ℝ) / (i + 8 : ℝ)

theorem coin_bounds (i : ℕ) : 0 < coin i ∧ coin i < 1 := by
  unfold coin
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- Pair consecutive times without any assumption on odd-time weights. -/
theorem pairs (f : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ range (2*k), f j = ∑ i ∈ range k, (f (2*i) + f (2*i+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

theorem evens (f : ℕ → ℝ) (k : ℕ) (h : ∀ i < k, f (2*i+1) = 0) :
    ∑ j ∈ range (2*k+1), f j = ∑ i ∈ range (k+1), f (2*i) := by
  rw [sum_range_succ, pairs, sum_range_succ]
  congr 1
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi), add_zero]

/-- Boundary indicator. -/
def atZero (d : ℕ) : ℝ := if d = 0 then 1 else 0

/-- One move acting on a terminal payoff. An up move from depth zero
exits the half-line and pays nothing in this operator. -/
def step (u v : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => v * w 1
  | d+1 => u * w d + v * w (d+2)

variable (u v : ℝ)

/-- Mass of all n-step paths from depth d to zero, killed upon crossing. -/
def free : ℕ → ℕ → ℝ
  | 0 => atZero
  | n+1 => step u v (free n)

/-- Split at the first move from depth one to zero. Up to that move,
subtracting one from all depths gives the same half-line problem. -/
theorem first_return (n d : ℕ) :
    free u v (n+1) (d+1) =
      ∑ i ∈ range (n+1), free u v i d * u * free u v (n-i) 0 := by
  induction n generalizing d with
  | zero =>
    cases d <;> simp [free, step, atZero]
  | succ n ih =>
    rw [sum_range_succ']
    cases d with
    | zero =>
      change u * free u v (n+1) 0 + v * free u v (n+1) 2 = _
      rw [ih 1, add_comm]
      simp only [free, step, atZero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, if_true,
        mul_sum]
      congr 1
      · exact sum_congr rfl fun i _ => by ring
      · ring
    | succ d =>
      change u * free u v (n+1) (d+1) + v * free u v (n+1) (d+3) = _
      rw [ih d, ih (d+2)]
      simp only [free, step, atZero, Nat.succ_sub_succ_eq_sub, Nat.succ_ne_zero, if_false,
        zero_mul, add_zero, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring

theorem free_conv (n : ℕ) :
    free u v (n+2) 0 =
      u*v * ∑ i ∈ range (n+1), free u v i 0 * free u v (n-i) 0 := by
  rw [free, step, first_return u v n 0, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Parity and total mass of all surviving balanced prefixes. -/
theorem free_return (k : ℕ) :
    free u v (2*k) 0 = C k * (u*v)^k ∧ free u v (2*k+1) 0 = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [free, step, atZero]
    | succ k =>
      rw [Nat.mul_succ]
      constructor
      · rw [free_conv, evens _ k, ← C_conv, pow_succ, sum_mul, mul_sum]
        · apply sum_congr rfl
          intro i hi
          have h := mem_range.mp hi
          rw [← Nat.mul_sub, (ih i h).1, (ih (k-i) (by omega)).1]
          rw [show (u*v)^k * (u*v) = (u*v)^i * (u*v)^(k-i) * (u*v) by
            rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ k)]]
          ring
        · intro i hi
          rw [(ih i (by omega)).2, zero_mul]
      · rw [show 2*k+2+1 = (2*k+1)+2 by omega, free_conv,
          show 2*k+1+1 = 2*(k+1) by omega, pairs]
        suffices (∑ i ∈ range (k+1), (free u v (2*i) 0 * free u v (2*k+1-2*i) 0 +
            free u v (2*i+1) 0 * free u v (2*k+1-(2*i+1)) 0)) = 0 by rw [this, mul_zero]
        apply sum_eq_zero
        intro i hi
        have h := mem_range.mp hi
        rw [show 2*k+1-2*i = 2*(k-i)+1 by omega, (ih (k-i) (by omega)).2,
          (ih i h).2, mul_zero, zero_mul, add_zero]

/-- A toss is made at zero only. -/
def keep (f : ℕ → ℝ) (t d : ℕ) : ℝ := 1 - f t * atZero d

variable (f : ℕ → ℝ)

/-- Weighted evaluation of a test function just *before* the time-t toss.
Extending by one move first discards successful tosses, then paths that
cross the upper boundary. Time zero is a unit mass at the origin. -/
def live : ℕ → (ℕ → ℝ) → ℝ
  | 0, w => w 0
  | t+1, w => live t (fun d => keep f t d * step u v w d)

theorem live_linear (t : ℕ) (a : ℝ) (w z : ℕ → ℝ) :
    live u v f t (fun d => a * w d + z d) =
      a * live u v f t w + live u v f t z := by
  induction t generalizing w z with
  | zero => rfl
  | succ t ih =>
    rw [live, live, live, ← ih]
    congr 1
    funext d
    cases d <;> simp only [step] <;> ring

theorem live_scale (t : ℕ) (a : ℝ) (w : ℕ → ℝ) :
    live u v f t (fun d => a * w d) = a * live u v f t w := by
  have h := live_linear u v f t (a-1) w w
  simp only [sub_mul, one_mul, sub_add_cancel] at h
  exact h

theorem live_nonneg (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : ∀ t, f t ≤ 1)
    (t : ℕ) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d) : 0 ≤ live u v f t w := by
  induction t generalizing w with
  | zero => exact hw 0
  | succ t ih =>
    rw [live]
    apply ih
    intro d
    apply mul_nonneg
    · cases d <;> simp [keep, atZero, hf]
    · cases d with
      | zero => exact mul_nonneg hv (hw 1)
      | succ d => exact add_nonneg (mul_nonneg hu (hw d)) (mul_nonneg hv (hw (d+2)))

/-- Mass that first exits through a successful toss at step t. -/
def success (t : ℕ) : ℝ := f t * live u v f t atZero

theorem success_nonneg (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    (t : ℕ) : 0 ≤ success u v f t :=
  mul_nonneg (hf t).1 (live_nonneg u v f hu hv (fun j => (hf j).2) t atZero
    (by intro d; unfold atZero; split <;> norm_num))

/-- A successful toss removes exactly one point mass from the free update. -/
theorem live_step (t : ℕ) (w : ℕ → ℝ) :
    live u v f (t+1) w =
      live u v f t (step u v w) - success u v f t * step u v w 0 := by
  have h : (fun d => keep f t d * step u v w d) =
      (fun d => (-(f t * step u v w 0)) * atZero d + step u v w d) := by
    funext d
    cases d <;> simp [keep, atZero]
    ring
  rw [live, h, live_linear, success]
  ring

/-- Restore every earlier first success with a free continuation of the
remaining length. The parameter m counts additional free moves at the end. -/
theorem restore (t m : ℕ) :
    live u v f t (free u v m) +
      ∑ j ∈ range t, success u v f j * free u v (m + (t-j)) 0 =
      free u v (m+t) 0 := by
  induction t generalizing m with
  | zero => simp [live]
  | succ t ih =>
    rw [live_step, ← free.eq_2, sum_range_succ, Nat.add_sub_cancel_left,
      show m+(t+1) = m+1+t by omega, ← ih]
    have h : (∑ j ∈ range t, success u v f j * free u v (m+(t+1-j)) 0) =
        ∑ j ∈ range t, success u v f j * free u v (m+1+(t-j)) 0 := by
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [show m+(t+1-j) = m+1+(t-j) by omega]
    rw [h]
    ring

theorem prior_exits (t : ℕ) :
    live u v f t atZero + ∑ j ∈ range t, success u v f j * free u v (t-j) 0 =
      free u v t 0 := by
  simpa only [zero_add, free.eq_1] using restore u v f t 0

/-- The second walk has no scheduled toss at odd times. -/
def schedule (t : ℕ) : ℝ := if t % 2 = 0 then coin (t / 2) else 0

@[simp] theorem schedule_even (i : ℕ) : schedule (2*i) = coin i := by
  simp [schedule, Nat.mul_div_cancel_left]

@[simp] theorem schedule_odd (i : ℕ) : schedule (2*i+1) = 0 := by
  simp [schedule, show (2*i+1)%2 = 1 by omega]

theorem schedule_bounds (t : ℕ) : 0 ≤ schedule t ∧ schedule t ≤ 1 := by
  unfold schedule
  split
  · exact ⟨(coin_bounds _).1.le, (coin_bounds _).2.le⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Mass waiting at zero before the toss at time 2i. -/
def waiting (i : ℕ) : ℝ := live u v schedule (2*i) atZero

/-- Weighted form of the subtraction in the text, with no cancellation. -/
theorem waiting_rec (i : ℕ) :
    waiting u v i = C i * (u*v)^i -
      ∑ j ∈ range i, success u v schedule (2*j) * (C (i-j) * (u*v)^(i-j)) := by
  have h := prior_exits u v schedule (2*i)
  rw [pairs, (free_return u v i).1] at h
  unfold waiting
  refine (eq_sub_iff_add_eq).2 ?_
  refine Eq.trans ?_ h
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← Nat.mul_sub, (free_return u v (i-j)).1]
  simp [success]

/-- The Catalan ratio determines the toss that takes a quarter of C i. -/
theorem coin_identity (i : ℕ) :
    coin i * ((5 * C i - C (i+1)) / 4) = C i / 4 := by
  rw [coin, div_mul_eq_mul_div, div_eq_iff (by positivity)]
  linarith only [C_step i]

/-- The unique solution of the triangular exit recurrence for any real
per-pair weight x. This lemma has no probability or path assumptions. -/
theorem solve_exits (x : ℝ) (a : ℕ → ℝ)
    (h : ∀ i, a i = coin i * (C i * x^i -
      ∑ j ∈ range i, a j * (C (i-j) * x^(i-j)))) (i : ℕ) :
    a i = C i / 4 * x^i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hconv := C_conv i
    rw [sum_range_succ, Nat.sub_self, C_zero, mul_one] at hconv
    have terms : (∑ j ∈ range i, a j * (C (i-j) * x^(i-j))) =
        (C (i+1) - C i) * x^i / 4 := by
      rw [← eq_sub_iff_add_eq.mpr hconv, sum_mul, sum_div]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [ih j hj']
      calc
        _ = C j * C (i-j) * (x^j * x^(i-j)) / 4 := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hj'.le]
    rw [h, terms, ← coin_identity i]
    ring

theorem success_even (i : ℕ) :
    success u v schedule (2*i) = C i / 4 * (u*v)^i := by
  refine solve_exits (u*v) (fun j => success u v schedule (2*j)) ?_ i
  intro j
  change schedule (2*j) * waiting u v j = _
  rw [schedule_even, waiting_rec]

theorem waiting_closed (i : ℕ) :
    waiting u v i = (5 * C i - C (i+1)) / 4 * (u*v)^i := by
  have h := success_even u v i
  unfold success at h
  rw [schedule_even] at h
  apply mul_left_cancel₀ (coin_bounds i).1.ne'
  unfold waiting
  rw [h, ← mul_assoc, coin_identity]

/-- Unit step weights remove the common factor symbolically, including
when an actual transition has probability zero. Toss weights are retained. -/
def a (i : ℕ) : ℝ := success 1 1 schedule (2*i)

theorem a_rec (i : ℕ) :
    a i = coin i * (C i - ∑ j ∈ range i, a j * C (i-j)) := by
  change schedule (2*i) * waiting 1 1 i = _
  rw [schedule_even, waiting_rec]
  simp [a]

theorem a_quarter (i : ℕ) : a i = C i / 4 := by
  simpa [a] using success_even 1 1 i

theorem success_factor (i : ℕ) :
    success u v schedule (2*i) = a i * (u*v)^i := by
  rw [a_quarter, success_even]

theorem waiting_nonneg (hu : 0 ≤ u) (hv : 0 ≤ v) (i : ℕ) :
    0 ≤ waiting u v i :=
  live_nonneg u v schedule hu hv (fun j => (schedule_bounds j).2) _ atZero
    (by intro d; unfold atZero; split <;> norm_num)

/-! ## Finite tree semantics

Starting at clock t and depth d, allow n more moves. A successful toss
pays s. Crossing the upper boundary pays b. After the final boundary
toss, all unfinished branches pay zero. The recursion below enumerates
the branches directly, independently of the prefix calculation.
-/

/-- Evaluate a stopped tree by its branch weights. -/
def tree (s b : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, t, d => f t * s * atZero d
  | n+1, t, 0 => f t * s + (1 - f t) * (u * b + v * tree s b n (t+1) 1)
  | n+1, t, d+1 => u * tree s b n (t+1) d + v * tree s b n (t+1) (d+2)

/-- Immediate contribution at zero when at least one move remains. -/
def reward (s b : ℝ) (t : ℕ) : ℝ := f t * s + (1 - f t) * (u * b)

variable (s b : ℝ)

theorem tree_step (n t : ℕ) :
    tree u v f s b (n+1) t = fun d =>
      reward u f s b t * atZero d + keep f t d * step u v (tree u v f s b n (t+1)) d := by
  funext d
  cases d <;> simp [tree, reward, keep, step, atZero]
  ring

/-- Unroll an arbitrary tree into disjoint exits, with the last toss
shown separately because there is no subsequent move. -/
theorem tree_exits (n t : ℕ) :
    live u v f t (tree u v f s b n t) =
      (∑ j ∈ range n, reward u f s b (t+j) * live u v f (t+j) atZero) +
        f (t+n) * s * live u v f (t+n) atZero := by
  induction n generalizing t with
  | zero =>
    simp only [range_zero, sum_empty, zero_add, Nat.add_zero]
    exact live_scale u v f t (f t * s) atZero
  | succ n ih =>
    rw [tree_step, live_linear, ← live.eq_2, ih, sum_range_succ']
    simp only [Nat.add_zero, ← Nat.add_assoc, Nat.add_right_comm t 1]
    ring

theorem tree_origin (n : ℕ) :
    tree u v f s b n 0 0 =
      (∑ j ∈ range n, reward u f s b j * live u v f j atZero) +
        f n * s * live u v f n atZero := by
  simpa only [live.eq_1, Nat.zero_add] using tree_exits u v f s b n 0

/-- A convex combination of probabilities is a probability. -/
private theorem mix {p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ p * x + q * y ∧ p * x + q * y ≤ 1 := by
  refine ⟨add_nonneg (mul_nonneg hp hx.1) (mul_nonneg hq hy.1), ?_⟩
  calc
    _ ≤ p * 1 + q * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 hp)
      (mul_le_mul_of_nonneg_left hy.2 hq)
    _ = _ := by simpa using hpq

theorem tree_bounds (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (n t d : ℕ) : 0 ≤ tree u v f s b n t d ∧ tree u v f s b n t d ≤ 1 := by
  induction n generalizing t d with
  | zero =>
    cases d with
    | zero =>
      simp only [tree, atZero, if_true, mul_one]
      exact ⟨mul_nonneg (hf t).1 hs.1,
        (mul_le_of_le_one_right (hf t).1 hs.2).trans (hf t).2⟩
    | succ d => simp [tree, atZero]
  | succ n ih =>
    cases d with
    | zero =>
      exact mix (hf t).1 (sub_nonneg.mpr (hf t).2) (by ring) hs
        (mix hu hv huv hb (ih (t+1) 1))
    | succ d => exact mix hu hv huv (ih (t+1) d) (ih (t+1) (d+2))

/-- First walk with unit payoff only for crossing. -/
def hitWeight (k : ℕ) : ℝ := tree u v (fun _ => 0) 0 1 (2*k+1) 0 0

/-- Second walk with unit payoff only for a successful toss. -/
def tossWeight (k : ℕ) : ℝ := tree u v schedule 1 0 (2*k) 0 0

theorem uncut (t : ℕ) : live u v (fun _ => 0) t atZero = free u v t 0 := by
  simpa [success] using prior_exits u v (fun _ => 0) t

theorem hit_sum (k : ℕ) :
    hitWeight u v k = u * ∑ i ∈ range (k+1), C i * (u*v)^i := by
  rw [hitWeight, tree_origin]
  simp only [reward, zero_mul, zero_add, sub_zero, mul_one, one_mul, add_zero, uncut]
  rw [← mul_sum, evens _ k]
  · simp only [(free_return u v _).1]
  · exact fun i _ => (free_return u v i).2

theorem toss_exits (k : ℕ) :
    tossWeight u v k = (∑ j ∈ range (2*k), success u v schedule j) +
      success u v schedule (2*k) := by
  rw [tossWeight, tree_origin]
  simp only [reward, mul_zero, add_zero, mul_one, success]

theorem toss_sum (k : ℕ) :
    tossWeight u v k = ∑ i ∈ range (k+1), C i / 4 * (u*v)^i := by
  rw [toss_exits, pairs, sum_range_succ, success_even]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [success_even]
  simp [success]

/-- Algebraic comparison, valid even for unnormalized branch weights. -/
theorem weight_identity (k : ℕ) : 4 * u * tossWeight u v k = hitWeight u v k := by
  rw [toss_sum, hit_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- When one direction has zero weight, no positive-length balanced
prefix contributes. In particular the initial toss still contributes. -/
theorem no_pairs (huv : u*v = 0) (k : ℕ) :
    hitWeight u v k = u ∧ tossWeight u v k = 1/4 := by
  rw [hit_sum, toss_sum, huv, sum_range_succ', sum_range_succ']
  simp

/-! ## Bernoulli specialization -/

def H (p : ℝ) (k : ℕ) : ℝ := hitWeight p (1-p) k
def B (p : ℝ) (k : ℕ) : ℝ := tossWeight p (1-p) k

variable (p : ℝ)

/-- Equation (4) for the crossing tree, including k = 0. -/
theorem H_formula (k : ℕ) :
    H p k = p * ∑ i ∈ range (k+1), C i * (p * (1-p))^i :=
  hit_sum p (1-p) k

/-- Equation (5) used on the stopped tree, including both endpoint tosses. -/
theorem B_formula (k : ℕ) :
    B p k = ∑ i ∈ range (k+1), C i / 4 * (p * (1-p))^i :=
  toss_sum p (1-p) k

theorem probability_bounds (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) :
    (0 ≤ H p k ∧ H p k ≤ 1) ∧ (0 ≤ B p k ∧ B p k ≤ 1) := by
  have hv := sub_nonneg.mpr hp'
  have h : p + (1-p) = 1 := by ring
  exact ⟨tree_bounds p (1-p) (fun _ => 0) 0 1 hp hv h (by intro; norm_num)
    (by norm_num) (by norm_num) (2*k+1) 0 0,
    tree_bounds p (1-p) schedule 1 0 hp hv h schedule_bounds
      (by norm_num) (by norm_num) (2*k) 0 0⟩

theorem B_scaled (k : ℕ) : 4 * p * B p k = H p k := weight_identity p (1-p) k

theorem B_ratio (hp : 0 < p) (k : ℕ) : B p k = H p k / (4*p) := by
  rw [eq_div_iff (by positivity), mul_comm]
  exact B_scaled p k

theorem sure_up (k : ℕ) : H 1 k = 1 ∧ B 1 k = 1/4 :=
  no_pairs 1 (1-1) (by norm_num) k

/-- Omitting positivity of p in the ratio would be false in Lean,
where division by zero yields zero. -/
theorem zero_counterexample (k : ℕ) :
    H 0 k = 0 ∧ B 0 k = 1/4 ∧ B 0 k ≠ H 0 k / (4*0) := by
  have h : H 0 k = 0 ∧ B 0 k = 1/4 := no_pairs 0 (1-0) (by norm_num) k
  exact ⟨h.1, h.2, by rw [h.2, h.1]; norm_num⟩

/-- Exact shortfall if the second walk omits its terminal toss. -/
theorem last_toss (k : ℕ) :
    B p k - ∑ j ∈ range (2*k), success p (1-p) schedule j =
      C k / 4 * (p * (1-p))^k := by
  rw [B, toss_exits, success_even]
  ring

theorem premature_stop (hp : 0 < p) (hp' : p < 1) (k : ℕ) :
    (∑ j ∈ range (2*k), success p (1-p) schedule j) < H p k / (4*p) := by
  rw [← B_ratio p hp, ← sub_pos, last_toss]
  exact mul_pos (div_pos (C_pos k) (by norm_num))
    (pow_pos (mul_pos hp (sub_pos.mpr hp')) k)

/-! ## Conservation check for a general schedule -/

/-- All earlier exits plus the mass just before the time-n toss. -/
theorem prefix_mass (n : ℕ) :
    (∑ j ∈ range n, reward p f 1 1 j * live p (1-p) f j atZero) +
      live p (1-p) f n (fun _ => 1) = 1 := by
  have move : step p (1-p) (fun _ => 1) = (fun d => -p * atZero d + 1) := by
    funext d
    cases d <;> simp only [step, atZero, if_true, Nat.succ_ne_zero, if_false] <;> ring
  induction n with
  | zero => simp [live]
  | succ n ih =>
    refine Eq.trans ?_ ih
    rw [sum_range_succ, live_step, move, live_linear, success, reward]
    simp only [show atZero 0 = 1 from rfl]
    ring

/-- Mutually exclusive outcomes of a single tree are success by toss,
crossing, and surviving the last toss without a crossing. -/
theorem partition (n : ℕ) :
    tree p (1-p) f 1 0 n 0 0 + tree p (1-p) f 0 1 n 0 0 +
      live p (1-p) f n (keep f n) = 1 := by
  have last : live p (1-p) f n (keep f n) =
      -(f n) * live p (1-p) f n atZero + live p (1-p) f n (fun _ => 1) := by
    rw [← live_linear]
    congr 1
    funext d
    unfold keep
    ring
  refine Eq.trans ?_ (prefix_mass f p n)
  rw [tree_origin, tree_origin, last]
  simp only [reward, mul_one, mul_zero, add_zero, zero_add, add_mul, sum_add_distrib]
  ring

/-- Failure A of the first walk is exactly its mass still on the half-line. -/
theorem A_survival (k : ℕ) :
    live p (1-p) (fun _ => 0) (2*k+1) (fun _ => 1) = 1 - H p k := by
  have h := partition (fun _ => 0) p (2*k+1)
  have stay : keep (fun _ => 0) (2*k+1) = fun _ => 1 := by
    funext d
    simp [keep]
  rw [tree_origin, stay] at h
  simp only [reward, zero_mul, mul_zero, add_zero, sum_const_zero, zero_add] at h
  exact eq_sub_of_add_eq' h

end

-- Kernel dependency audit for the path and probability statements.
#print axioms C_closed
#print axioms C_conv
#print axioms C_ratio
#print axioms first_return
#print axioms free_return
#print axioms prior_exits
#print axioms solve_exits
#print axioms success_nonneg
#print axioms waiting_nonneg
#print axioms waiting_closed
#print axioms a_rec
#print axioms a_quarter
#print axioms success_factor
#print axioms tree_exits
#print axioms weight_identity
#print axioms H_formula
#print axioms B_formula
#print axioms B_scaled
#print axioms B_ratio
#print axioms probability_bounds
#print axioms sure_up
#print axioms zero_counterexample
#print axioms premature_stop
#print axioms partition
#print axioms A_survival

end BoundedCatalan
