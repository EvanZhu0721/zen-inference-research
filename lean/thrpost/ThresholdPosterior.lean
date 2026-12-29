import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moving noisy requests, finite terminal experiments

A sign is a Boolean, with false encoding +1. XOR is multiplication.
All masses are real. The private input is held fixed throughout each comparison.
-/

noncomputable section
open Finset
namespace ThresholdPosterior

abbrev Table (I : Type*) := I → Bool
variable {I H T Y : Type*}

def shift (g a : Table I) : Table I := fun i => xor (g i) (a i)

theorem shift_self (g : Table I) : shift g g = fun _ => false := by
  funext i
  exact Bool.xor_self _

def translate (a : Table I) : Table I ≃ Table I where
  toFun g := shift g a
  invFun b := shift b a
  left_inv g := by funext i; simp [shift, Bool.xor_assoc]
  right_inv b := by funext i; simp [shift, Bool.xor_assoc]

/-- A left action of the Boolean cube on answers. -/
structure SignAction (I Y : Type*) where
  act : Table I → Y → Y
  unit : ∀ y, act (fun _ => false) y = y
  comp : ∀ g b y, act (shift g b) y = act g (act b y)

theorem SignAction.undo (A : SignAction I Y) (g : Table I) (y : Y) :
    A.act g (A.act g y) = y := by
  rw [← A.comp, shift_self, A.unit]

theorem SignAction.move (A : SignAction I Y) (g : Table I) (x y : Y) :
    A.act g x = y ↔ x = A.act g y := by
  constructor
  · intro h
    rw [← h, A.undo]
  · intro h
    rw [h, A.undo]

/-- The arbitrary value on a null coordinate is a fair coin. -/
def normalize (w : Bool → ℝ) (b : Bool) : ℝ :=
  if (∑ c, w c) = 0 then 1 / 2 else w b / ∑ c, w c

theorem normalize_sum (w : Bool → ℝ) : ∑ b, normalize w b = 1 := by
  by_cases hz : (∑ c, w c) = 0
  · simp only [normalize, if_pos hz]
    rw [Fintype.sum_bool]
    ring
  · simp only [normalize, if_neg hz]
    rw [← sum_div, div_self hz]

theorem normalize_nonneg {w : Bool → ℝ} (hw : ∀ b, 0 ≤ w b) (b : Bool) :
    0 ≤ normalize w b := by
  unfold normalize
  split
  · exact div_nonneg zero_le_one zero_le_two
  · exact div_nonneg (hw b) (sum_nonneg fun c _ => hw c)

theorem normalize_cancel {w : Bool → ℝ} (hw : ∀ b, 0 ≤ w b) (b : Bool) :
    (∑ c, w c) * normalize w b = w b := by
  unfold normalize
  split
  next hz =>
    rw [hz, zero_mul]
    rw [Fintype.sum_bool] at hz
    cases b <;> linarith [hw true, hw false]
  next hz => exact mul_div_cancel₀ _ hz

variable [Fintype I] [DecidableEq I] [Fintype T]

def average (f : Table I → ℝ) : ℝ := (∑ b, f b) / Fintype.card (Table I)

theorem average_const (x : ℝ) : average (fun _ : Table I => x) = x := by
  have h : (Fintype.card (Table I) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [average, sum_const, card_univ, nsmul_eq_mul]
  exact (div_eq_iff h).mpr (mul_comm _ _)

theorem average_shift (a : Table I) (f : Table I → ℝ) :
    average (fun g => f (shift g a)) = average f := by
  unfold average
  rw [show (∑ g, f (shift g a)) = ∑ b, f b from (translate a).sum_comp f]

/-- A finite terminal experiment at one fixed private input. The coefficient
may include randomized tape weights, but cannot depend on the table. -/
structure Experiment (I T : Type*) [Fintype I] [Fintype T] where
  prob : Table I → T → ℝ
  coeff : T → ℝ
  weight : T → I → Bool → ℝ
  coeff_nonneg : ∀ t, 0 ≤ coeff t
  weight_nonneg : ∀ t i b, 0 ≤ weight t i b
  total : ∀ b, ∑ t, prob b t = 1
  factor : ∀ b t, prob b t = coeff t * ∏ i, weight t i (b i)

namespace Experiment
variable (E : Experiment I T)

/-- Distribution of the transcript on a fictitious uniform table. -/
def marginal (t : T) : ℝ := average (fun b => E.prob b t)

theorem prob_nonneg (b : Table I) (t : T) : 0 ≤ E.prob b t := by
  rw [E.factor]
  exact mul_nonneg (E.coeff_nonneg t) (prod_nonneg fun i _ => E.weight_nonneg t i _)

theorem marginal_nonneg (t : T) : 0 ≤ E.marginal t :=
  div_nonneg (sum_nonneg fun b _ => E.prob_nonneg b t) (Nat.cast_nonneg _)

theorem marginal_total : ∑ t, E.marginal t = 1 := by
  unfold marginal average
  rw [← sum_div, sum_comm]
  simp only [E.total]
  exact average_const (I := I) 1

/-- Posterior sampling weights for the fictitious table. -/
def posterior (t : T) (b : Table I) : ℝ := ∏ i, normalize (E.weight t i) (b i)

theorem posterior_total (t : T) : ∑ b, E.posterior t b = 1 := by
  unfold posterior
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun i => normalize (E.weight t i))]
  simp only [normalize_sum, prod_const_one]

/-- A disintegration without division by the probability of a transcript. -/
theorem posterior_joint (t : T) (b : Table I) :
    E.marginal t * E.posterior t b = E.prob b t / Fintype.card (Table I) := by
  unfold marginal average posterior
  simp only [E.factor]
  rw [← mul_sum, ← Fintype.prod_sum (κ := fun _ : I => Bool) (E.weight t),
    div_mul_eq_mul_div, mul_assoc, ← prod_mul_distrib]
  simp only [normalize_cancel (E.weight_nonneg t _)]

/-- Product distribution of the new transform, indexed by the actual table.
The threshold implementation below avoids reading that table directly. -/
def draw (t : T) (a g : Table I) : ℝ :=
  ∏ i, normalize (E.weight t i) (xor (g i) (a i))

theorem draw_nonneg (t : T) (a g : Table I) : 0 ≤ E.draw t a g :=
  prod_nonneg fun i _ => normalize_nonneg (E.weight_nonneg t i) _

theorem draw_total (t : T) (a : Table I) : ∑ g, E.draw t a g = 1 :=
  ((translate a).sum_comp (E.posterior t)).trans (E.posterior_total t)

theorem draw_joint (t : T) (a g : Table I) :
    E.marginal t * E.draw t a g = E.prob (shift g a) t / Fintype.card (Table I) :=
  E.posterior_joint t (shift g a)

theorem draw_conditional (t : T) (ht : 0 < E.marginal t) (a g : Table I) :
    E.draw t a g = (E.prob (shift g a) t / Fintype.card (Table I)) / E.marginal t := by
  rw [eq_div_iff ht.ne', mul_comm, E.draw_joint]

/-- Test the two experiments with any real function of the pair (t, g). -/
theorem resample (a : Table I) (f : T → Table I → ℝ) :
    (∑ t, E.marginal t * ∑ g, E.draw t a g * f t g) =
      average (fun g => ∑ t, E.prob (shift g a) t * f t g) := by
  unfold average
  simp only [sum_div, mul_sum, ← mul_assoc, draw_joint, div_mul_eq_mul_div]
  rw [sum_comm]

/-- Includes the law of any private flag by using an indicator as f. -/
theorem private_average (f : T → ℝ) :
    (∑ t, E.marginal t * f t) = average (fun b => ∑ t, E.prob b t * f t) := by
  unfold marginal average
  simp only [div_mul_eq_mul_div, sum_mul, sum_div]
  rw [sum_comm]

end Experiment

section Visible
variable [DecidableEq Y]

def atom (x y : Y) : ℝ := if x = y then 1 else 0

def oldMass (E : Experiment I T) (answer : T → Y) (a : Table I) (y : Y) : ℝ :=
  ∑ t, E.prob a t * atom (answer t) y

def movedMass (E : Experiment I T) (answer : T → Y) (A : SignAction I Y)
    (q : T → Table I → ℝ) (y : Y) : ℝ :=
  ∑ t, E.marginal t * ∑ g, q t g * atom (A.act g (answer t)) y

/-- Exactness for a fixed private input. No distribution on H is needed.
The two hypotheses refer only to the original policy and its target. -/
theorem moved_exact (E : H → Experiment I T) (answer : H → T → Y)
    (A : SignAction I Y) (target : H → Table I → Y → ℝ) (h : H)
    (old : ∀ b y, oldMass (E h) (answer h) b y = target h b y)
    (cov : ∀ g b y, target h (shift g b) (A.act g y) = target h b y)
    (a : Table I) (y : Y) :
    movedMass (E h) (answer h) A (fun t g => (E h).draw t a g) y = target h a y := by
  unfold movedMass
  rw [(E h).resample a (fun t g => atom (A.act g (answer h t)) y)]
  have at_g (g : Table I) :
      (∑ t, (E h).prob (shift g a) t * atom (A.act g (answer h t)) y) = target h a y := by
    simp only [atom, A.move]
    exact (old (shift g a) (A.act g y)).trans (cov g a y)
  simp only [at_g, average_const]

end Visible

/-- Integrate any one-coordinate statistic against an independent product. -/
theorem product_coordinate (q : I → Bool → ℝ) (hq : ∀ i, ∑ b, q i b = 1)
    (j : I) (f : Bool → ℝ) :
    (∑ b : Table I, (∏ i, q i (b i)) * f (b j)) = ∑ c, q j c * f c := by
  let r (i : I) (c : Bool) := q i c * if i = j then f c else 1
  calc
    _ = ∑ b : Table I, ∏ i, r i (b i) := by
      refine sum_congr rfl fun b _ => ?_
      simp only [r, prod_mul_distrib]
      rw [prod_ite_eq' univ j (fun i => f (b i)), if_pos (mem_univ j)]
    _ = ∏ i, ∑ c, r i c := (Fintype.prod_sum (κ := fun _ : I => Bool) r).symm
    _ = _ := by
      rw [prod_eq_single_of_mem j (mem_univ j)]
      · simp only [r, if_true]
      · intro i _ hn
        simp only [r, if_neg hn, mul_one, hq]

/-- Posterior mean identity with the null cases still included in the sum. -/
theorem posterior_moment (E : Experiment I T) (j : I) (f : T → Bool → ℝ) :
    average (fun b => ∑ t, E.prob b t * f t (b j)) =
      ∑ t, E.marginal t * ∑ c, normalize (E.weight t j) c * f t c := by
  unfold average
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [← product_coordinate (fun i => normalize (E.weight t i))
    (fun i => normalize_sum _) j (f t)]
  simp only [sum_div, mul_sum, ← mul_assoc]
  refine sum_congr rfl fun b _ => ?_
  change _ = E.marginal t * E.posterior t b * f t (b j)
  rw [E.posterior_joint, div_mul_eq_mul_div]

/-! ## Specialization to noisy signs -/

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_xor (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> simp [sign]

/-- Correct and incorrect reply probabilities, p = (1 + λ)/2, q = (1 - λ)/2. -/
structure Channel where
  p : ℝ
  q : ℝ
  q_pos : 0 < q
  better : q < p
  total : p + q = 1

/-- Counts in one column. There are n+k votes for d and n against it.
The value of d at a tie has no effect. -/
structure Votes where
  d : Bool
  n : ℕ
  k : ℕ

def Votes.count (v : Votes) : ℝ := (v.n + v.k : ℝ) + v.n
def Votes.signedSum (v : Votes) : ℝ := sign v.d * v.k

def Votes.likelihood (v : Votes) (C : Channel) (b : Bool) : ℝ :=
  (if b = v.d then C.p else C.q) ^ (v.n + v.k) *
  (if b = v.d then C.q else C.p) ^ v.n

namespace Channel
variable (C : Channel)

def drift : ℝ := C.p - C.q

theorem drift_pos : 0 < C.drift := sub_pos.mpr C.better
theorem p_pos : 0 < C.p := C.q_pos.trans C.better

def denom (k : ℕ) : ℝ := C.p ^ k + C.q ^ k

theorem denom_pos (k : ℕ) : 0 < C.denom k :=
  add_pos (pow_pos C.p_pos _) (pow_pos C.q_pos _)

/-- Algebraic form of the reliability, valid also at k = 0. -/
def reliability (k : ℕ) : ℝ := (C.p ^ k - C.q ^ k) / C.denom k

def response (k : ℕ) (a s : Bool) : ℝ :=
  (if s = a then C.p ^ k else C.q ^ k) / C.denom k

def price (k : ℕ) : ℝ := k * C.reliability k / C.drift

theorem response_nonneg (k : ℕ) (a s : Bool) : 0 ≤ C.response k a s := by
  unfold response
  apply div_nonneg _ (C.denom_pos k).le
  split
  · exact (pow_pos C.p_pos _).le
  · exact (pow_pos C.q_pos _).le

theorem response_sum (k : ℕ) (a : Bool) : ∑ s, C.response k a s = 1 := by
  rw [Fintype.sum_bool]
  unfold response
  rw [div_add_div_same, div_eq_iff (C.denom_pos _).ne', one_mul]
  cases a <;> simp [denom, add_comm]

theorem response_mean (k : ℕ) (a : Bool) :
    (∑ s, C.response k a s * sign s) = sign a * C.reliability k := by
  rw [Fintype.sum_bool]
  cases a <;> simp [response, sign, reliability, sub_div] <;> ring

theorem price_nonneg (k : ℕ) : 0 ≤ C.price k := by
  have hm : 0 ≤ C.reliability k :=
    div_nonneg (sub_nonneg.mpr (pow_le_pow_left C.q_pos.le C.better.le k)) (C.denom_pos k).le
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) hm) C.drift_pos.le

end Channel

/-- The paired votes cancel in the normalized likelihood. -/
theorem Votes.normalized (v : Votes) (C : Channel) (b : Bool) :
    normalize (v.likelihood C) b = C.response v.k v.d b := by
  let r := C.p ^ v.n * C.q ^ v.n
  have hr : 0 < r := mul_pos (pow_pos C.p_pos _) (pow_pos C.q_pos _)
  have hv (x : Bool) :
      v.likelihood C x = r * (if x = v.d then C.p ^ v.k else C.q ^ v.k) := by
    unfold Votes.likelihood
    rw [pow_add]
    simp only [r]
    split <;> ring
  have hz : (∑ x, v.likelihood C x) = r * C.denom v.k := by
    rw [Fintype.sum_bool, hv, hv, ← mul_add]
    cases v.d <;> simp [Channel.denom, add_comm]
  unfold normalize Channel.response
  rw [hz, if_neg (mul_pos hr (C.denom_pos _)).ne', hv, mul_div_mul_left _ _ hr.ne']

/-- Actual noisy counts are an extra interface beyond generic factorization. -/
structure Counts (E : Experiment I T) where
  noise : I → Channel
  obs : T → I → Votes
  weights : ∀ t i, E.weight t i = (obs t i).likelihood (noise i)

namespace Counts
variable {E : Experiment I T} (D : Counts E)

def orientation (t : T) : Table I := fun i => (D.obs t i).d

/-- Only the threshold sizes depend on t. Each response law uses just
the true bit at its own label as an index for the noisy oracle law. -/
def replies (t : T) (a s : Table I) : ℝ :=
  ∏ i, (D.noise i).response (D.obs t i).k (a i) (s i)

theorem replies_total (t : T) (a : Table I) : ∑ s, D.replies t a s = 1 := by
  unfold replies
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool)
    (fun i => (D.noise i).response (D.obs t i).k (a i))]
  simp only [Channel.response_sum, prod_const_one]

theorem posterior_mean (t : T) (i : I) :
    (∑ c, normalize (E.weight t i) c * sign c) =
      sign (D.obs t i).d * (D.noise i).reliability (D.obs t i).k := by
  simp only [D.weights, Votes.normalized, Channel.response_mean]

/-- For every s the product of independent response probabilities is the
posterior weight of the transform g = s * sign(K). -/
theorem replies_draw (t : T) (a s : Table I) :
    D.replies t a s = E.draw t a (shift s (D.orientation t)) := by
  unfold replies Experiment.draw
  refine prod_congr rfl fun i _ => ?_
  rw [D.weights, Votes.normalized]
  simp only [Channel.response, shift, orientation]
  have unmask (x y d : Bool) : xor (xor x d) y = d ↔ x = y := by
    cases x <;> cases y <;> cases d <;> simp
  simp only [unmask]

/-- Change variables in the actual sampling procedure, with no division by
a transcript probability and no posterior assumption on the responses. -/
theorem redraw (t : T) (a : Table I) (f : Table I → ℝ) :
    (∑ s, D.replies t a s * f (shift s (D.orientation t))) =
      ∑ g, E.draw t a g * f g := by
  simp only [D.replies_draw]
  exact (translate (D.orientation t)).sum_comp (fun g => E.draw t a g * f g)

theorem transform_mean (t : T) (a : Table I) (i : I) :
    (∑ g, E.draw t a g * sign (g i)) =
      sign (a i) * sign (D.obs t i).d * (D.noise i).reliability (D.obs t i).k := by
  rw [← D.redraw t a (fun g => sign (g i))]
  unfold replies shift orientation
  rw [product_coordinate (fun j => (D.noise j).response (D.obs t j).k (a j))
    (fun j => Channel.response_sum _ _ _) i (fun c => sign (xor c (D.obs t i).d))]
  simp only [sign_xor, ← mul_assoc, ← sum_mul, Channel.response_mean]
  ring

end Counts

/-- Visible output law of the explicit algorithm using s, not an oracle for g. -/
theorem threshold_exact [DecidableEq Y] (E : H → Experiment I T) (answer : H → T → Y)
    (A : SignAction I Y) (target : H → Table I → Y → ℝ) (h : H)
    (old : ∀ b y, oldMass (E h) (answer h) b y = target h b y)
    (cov : ∀ g b y, target h (shift g b) (A.act g y) = target h b y)
    (D : Counts (E h)) (a : Table I) (y : Y) :
    (∑ t, (E h).marginal t * ∑ s, D.replies t a s *
      atom (A.act (shift s (D.orientation t)) (answer h t)) y) = target h a y := by
  refine Eq.trans ?_ (moved_exact E answer A target h old cov a y)
  refine sum_congr rfl fun t _ => ?_
  exact congrArg ((E h).marginal t * ·)
    (D.redraw t a (fun g => atom (A.act g (answer h t)) y))

/-! ## Finite truncations of the threshold test

Use coordinates increasing toward the true sign. In the interval [0, 2k]
the start is k. The test itself observes the two boundaries without knowing
which one is correct. No infinite paths or optional stopping are used here.
-/

namespace Channel
variable (C : Channel)

def Subharmonic (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ j, j + 2 ≤ n → f (j + 1) ≤ C.p * f (j + 2) + C.q * f j

/-- Adjacent increments obey a geometric inequality. -/
theorem increment {n : ℕ} {f : ℕ → ℝ} (hf : C.Subharmonic n f) (j r : ℕ)
    (h : j + r + 1 ≤ n) :
    C.p ^ r * (f (j + r + 1) - f (j + r)) ≥ C.q ^ r * (f (j + 1) - f j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step : C.p * (f (j + r + 2) - f (j + r + 1)) ≥
        C.q * (f (j + r + 1) - f (j + r)) := by
      have ht := congrArg (fun x => x * f (j + r + 1)) C.total
      dsimp only at ht
      linarith only [hf (j + r) (by omega), ht]
    rw [Nat.add_succ j r, pow_succ, mul_assoc, pow_succ C.q, mul_comm (C.q ^ r), mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) C.q_pos.le) ?_
    rw [mul_left_comm C.q]
    exact mul_le_mul_of_nonneg_left step (pow_pos C.p_pos _).le

/-- Sum the increment inequality over an arbitrary span. -/
theorem span {n : ℕ} {f : ℕ → ℝ} (hf : C.Subharmonic n f) (r m : ℕ)
    (h : m + r ≤ n) :
    C.p ^ r * (f (m + r) - f r) ≥ C.q ^ r * (f m - f 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add]
    linarith only [ih (by omega), C.increment hf m r (by omega)]

theorem midpoint (k : ℕ) (f : ℕ → ℝ) (hf : C.Subharmonic (k + k) f) :
    C.denom k * f k ≤ C.p ^ k * f (k + k) + C.q ^ k * f 0 := by
  unfold denom
  linarith only [C.span hf k k le_rfl]

/-- Expected payoff at cutoff n, starting at j. Pay the boundary value L or R
on absorption, and charge fee for each request actually made. An unresolved
interior position at cutoff has zero additional payoff. -/
def value (k : ℕ) (L R fee : ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then L else if j = k + k then R else 0
  | n + 1, j => if j = 0 then L else if j = k + k then R else
      fee + (C.p * value k L R fee n (j + 1) + C.q * value k L R fee n (j - 1))

theorem value_left (k n : ℕ) (L R fee : ℝ) : C.value k L R fee n 0 = L := by
  cases n <;> simp [value]

theorem value_right {k : ℕ} (hk : k ≠ 0) (n : ℕ) (L R fee : ℝ) :
    C.value k L R fee n (k + k) = R := by
  have h : k + k ≠ 0 := by omega
  cases n <;> simp [value, h]

theorem value_step {k j : ℕ} (hj : j + 2 ≤ k + k) (n : ℕ) (L R fee : ℝ) :
    C.value k L R fee (n + 1) (j + 1) =
      fee + (C.p * C.value k L R fee n (j + 2) + C.q * C.value k L R fee n j) := by
  have h : j + 1 ≠ k + k := by omega
  rw [value, if_neg (Nat.succ_ne_zero j), if_neg h, Nat.add_sub_cancel]

theorem value_nonneg (k : ℕ) {L R fee : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ R) (hc : 0 ≤ fee)
    (n j : ℕ) : 0 ≤ C.value k L R fee n j := by
  induction n generalizing j with
  | zero =>
    rw [value]
    split_ifs
    · exact hl
    · exact hr
    · exact le_rfl
  | succ n ih =>
    rw [value]
    split_ifs
    · exact hl
    · exact hr
    · exact add_nonneg hc (add_nonneg (mul_nonneg C.p_pos.le (ih _)) (mul_nonneg C.q_pos.le (ih _)))

theorem value_mono (k : ℕ) {L R fee : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ R) (hc : 0 ≤ fee)
    (n j : ℕ) : C.value k L R fee n j ≤ C.value k L R fee (n + 1) j := by
  induction n generalizing j with
  | zero =>
    by_cases h : j = 0
    · simp [h, value_left]
    by_cases h' : j = k + k
    · simp [value, h, h']
    rw [value, if_neg h, if_neg h']
    exact C.value_nonneg k hl hr hc _ _
  | succ n ih =>
    conv_lhs => rw [value]
    conv_rhs => rw [value]
    split_ifs <;> try exact le_rfl
    exact add_le_add_left (add_le_add
      (mul_le_mul_of_nonneg_left (ih _) C.p_pos.le)
      (mul_le_mul_of_nonneg_left (ih _) C.q_pos.le)) _

/-- At k = 0 both events have mass one half. The left endpoint is tested first. -/
def hit (k : ℕ) := C.value k (if k = 0 then 1 / 2 else 0) 1 0
def miss (k : ℕ) := C.value k (if k = 0 then 1 / 2 else 1) 0 0
def spent (k : ℕ) := C.value k 0 0 1

theorem boundary_bound {k : ℕ} (hk : k ≠ 0) (n : ℕ) {L R : ℝ}
    (hl : 0 ≤ L) (hr : 0 ≤ R) :
    C.value k L R 0 n k ≤ (C.p ^ k * R + C.q ^ k * L) / C.denom k := by
  have hs : C.Subharmonic (k + k) (C.value k L R 0 n) := by
    intro j hj
    have h := C.value_mono k hl hr le_rfl n (j + 1)
    rw [C.value_step hj, zero_add] at h
    exact h
  have h := C.midpoint k _ hs
  rw [C.value_left, C.value_right hk] at h
  rw [le_div_iff (C.denom_pos _), mul_comm]
  exact h

theorem hit_bound (k n : ℕ) : C.hit k n k ≤ C.p ^ k / C.denom k := by
  by_cases hk : k = 0
  · subst k
    simp [hit, value_left, denom, one_add_one_eq_two]
  · simpa [hit, hk] using C.boundary_bound hk n (le_refl (0 : ℝ)) zero_le_one

theorem miss_bound (k n : ℕ) : C.miss k n k ≤ C.q ^ k / C.denom k := by
  by_cases hk : k = 0
  · subst k
    simp [miss, value_left, denom, one_add_one_eq_two]
  · simpa [miss, hk] using C.boundary_bound hk n zero_le_one (le_refl (0 : ℝ))

/-- Adding position to drift times time cancels the unit request fee. -/
theorem spent_bound (k n : ℕ) : C.spent k n k ≤ C.price k := by
  by_cases hk : k = 0
  · subst k
    simp [spent, value_left, price]
  let f (j : ℕ) := C.drift * C.spent k n j + j
  have hs : C.Subharmonic (k + k) f := by
    intro j hj
    have hm := C.value_mono k le_rfl le_rfl zero_le_one n (j + 1)
    rw [C.value_step hj] at hm
    have ht := congrArg (fun x : ℝ => x * ((j : ℝ) + 1)) C.total
    dsimp only at ht
    simp only [f, spent, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have hd := mul_le_mul_of_nonneg_left hm C.drift_pos.le
    unfold drift at hd ⊢
    linarith only [hd, ht]
  have hm := C.midpoint k f hs
  simp only [f, spent, value_left, value_right C hk, Nat.cast_add, Nat.cast_zero, mul_zero,
    zero_add, add_zero, denom] at hm
  unfold price reliability spent
  rw [le_div_iff C.drift_pos, ← mul_div_assoc, le_div_iff (C.denom_pos k)]
  unfold denom
  linarith only [hm]

/-- Induction over the cutoff, distinguishing the boundaries before time zero. -/
theorem interval_induction {k : ℕ} (P : ℕ → ℕ → Prop)
    (left : ∀ n, P n 0) (right : k ≠ 0 → ∀ n, P n (k + k))
    (start : ∀ j, j + 2 ≤ k + k → P 0 (j + 1))
    (step : ∀ n j, j + 2 ≤ k + k → P n (j + 2) → P n j → P (n + 1) (j + 1))
    (n j : ℕ) (hj : j ≤ k + k) : P n j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => exact left _
    | succ j =>
      by_cases h : j + 1 = k + k
      · rw [h]; exact right (by omega) _
      exact start j (by omega)
  | succ n ih =>
    cases j with
    | zero => exact left _
    | succ j =>
      by_cases h : j + 1 = k + k
      · rw [h]; exact right (by omega) _
      exact step n j (by omega) (ih _ (by omega)) (ih _ (by omega))

/-- Unresolved mass times the cutoff is at most the expected work so far. -/
theorem pending_bound (k n j : ℕ) (hj : j ≤ k + k) :
    n * (1 - C.hit k n j - C.miss k n j) ≤ C.spent k n j := by
  refine interval_induction (k := k)
    (fun r x => r * (1 - C.hit k r x - C.miss k r x) ≤ C.spent k r x)
    ?_ ?_ ?_ ?_ n j hj
  · intro m
    simp only [hit, miss, spent, C.value_left]
    split <;> ring_nf <;> exact le_rfl
  · intro hk m
    simp [hit, miss, spent, C.value_right hk]
  · intro x _
    simp [spent, value]
  · intro m x hx up down
    have hp := mul_le_mul_of_nonneg_left up C.p_pos.le
    have hq := mul_le_mul_of_nonneg_left down C.q_pos.le
    have hs : 0 ≤ C.hit k (m + 1) (x + 1) + C.miss k (m + 1) (x + 1) := by
      have hh : (0 : ℝ) ≤ 1 / 2 := div_nonneg zero_le_one zero_le_two
      exact add_nonneg
        (C.value_nonneg k (by split <;> first | exact hh | exact le_rfl) zero_le_one le_rfl _ _)
        (C.value_nonneg k (by split <;> first | exact hh | exact zero_le_one) le_rfl le_rfl _ _)
    have ht := congrArg (fun y : ℝ => y * m) C.total
    dsimp only at ht
    simp only [hit, miss, spent, C.value_step hx, Nat.cast_succ] at hp hq hs ⊢
    linarith only [hp, hq, hs, ht]

/-- A correct exit has already reached height 2k. The expected position
is the starting height plus drift times expected work. -/
theorem progress_bound (k n j : ℕ) (hj : j ≤ k + k) :
    (k + k : ℝ) * C.hit k n j ≤ C.drift * C.spent k n j + j := by
  refine interval_induction (k := k)
    (fun r x => (k + k : ℝ) * C.hit k r x ≤ C.drift * C.spent k r x + x)
    ?_ ?_ ?_ ?_ n j hj
  · intro m
    by_cases hk : k = 0 <;> simp [hit, spent, C.value_left, hk]
  · intro hk m
    simp [hit, spent, C.value_right hk]
  · intro x hx
    have h : x + 1 ≠ k + k := by omega
    simp [hit, spent, value, h]
    exact add_nonneg (Nat.cast_nonneg x) zero_le_one
  · intro m x hx up down
    have hp := mul_le_mul_of_nonneg_left up C.p_pos.le
    have hq := mul_le_mul_of_nonneg_left down C.q_pos.le
    have ht := congrArg (fun y : ℝ => y * ((x : ℝ) + 1)) C.total
    dsimp only at ht
    simp only [hit, spent, C.value_step hx, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      drift] at hp hq ⊢
    linarith only [hp, hq, ht]

def exitMass (k n : ℕ) (a s : Bool) : ℝ := if s = a then C.hit k n k else C.miss k n k

theorem powers_sum (k : ℕ) : C.p ^ k / C.denom k + C.q ^ k / C.denom k = 1 := by
  rw [div_add_div_same]
  exact div_self (C.denom_pos k).ne'

/-- Both signs have errors bounded by the unresolved mass. -/
theorem response_error (k n : ℕ) (a s : Bool) :
    0 ≤ C.response k a s - C.exitMass k n a s ∧
    n * (C.response k a s - C.exitMass k n a s) ≤ C.price k := by
  have h : C.response k a s - C.exitMass k n a s ≤ 1 - C.hit k n k - C.miss k n k := by
    unfold response exitMass
    split <;> linarith only [C.powers_sum k, C.hit_bound k n, C.miss_bound k n]
  constructor
  · unfold response exitMass
    split
    · exact sub_nonneg.mpr (C.hit_bound k n)
    · exact sub_nonneg.mpr (C.miss_bound k n)
  · exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans
      ((C.pending_bound k n k (by omega)).trans (C.spent_bound k n))

theorem price_identity (k : ℕ) :
    C.drift * C.price k + k = (k + k : ℝ) * (C.p ^ k / C.denom k) := by
  unfold price reliability
  rw [mul_div_cancel₀ _ C.drift_pos.ne', ← mul_div_assoc, ← mul_div_assoc,
    ← eq_sub_iff_add_eq, div_eq_iff (C.denom_pos k).ne', sub_mul,
    div_mul_cancel₀ _ (C.denom_pos k).ne']
  unfold denom
  ring

theorem time_error (k n : ℕ) :
    0 ≤ C.price k - C.spent k n k ∧
    n * (C.price k - C.spent k n k) ≤ (k + k : ℝ) * C.price k / C.drift := by
  refine ⟨sub_nonneg.mpr (C.spent_bound k n), ?_⟩
  have he := (C.response_error k n false false).2
  simp only [response, exitMass, if_true] at he
  have h := C.progress_bound k n k (by omega)
  have hgap : C.drift * (C.price k - C.spent k n k) ≤
      (k + k : ℝ) * (C.p ^ k / C.denom k - C.hit k n k) := by
    linarith only [C.price_identity k, h]
  have hn := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n)
  have hk := mul_le_mul_of_nonneg_left he (add_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg k))
  rw [le_div_iff C.drift_pos]
  linarith only [hn, hk]

theorem limit_of_bound {x B : ℝ} {f : ℕ → ℝ}
    (bound : ∀ n : ℕ, 0 ≤ x - f n ∧ n * (x - f n) ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |f n - x| < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (B / ε)
  refine ⟨m + 1, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h : B < n * ε := (div_lt_iff hε).mp (hm.trans (Nat.cast_lt.mpr (by omega)))
  rw [abs_sub_comm, abs_of_nonneg (bound n).1]
  exact (mul_lt_mul_left hn').mp ((bound n).2.trans_lt h)

/-- The claimed response and price are limits of the finite cutoff experiments. -/
theorem response_limit (k : ℕ) (a s : Bool) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |C.exitMass k n a s - C.response k a s| < ε :=
  limit_of_bound (fun n => C.response_error k n a s) ε hε

theorem time_limit (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |C.spent k n k - C.price k| < ε :=
  limit_of_bound (C.time_error k) ε hε

end Channel

/-! ## Cost of a finite adaptive policy

Fix the actual table and one coordinate. A history witnesses a finite tree
for this coordinate. Its indices are the count so far, agreements minus
disagreements so far, and the expectation operator on terminal statistics.
Other labels, private reads and randomization can use arbitrary mixtures.
-/

inductive History (C : Channel) (a : Bool) (v : T → Votes) :
    ℝ → ℝ → ((T → ℝ) → ℝ) → Prop where
  | stop (t : T) :
      History C a v (v t).count (sign a * (v t).signedSum) (fun f => f t)
  | mix {n z : ℝ} {P Q : (T → ℝ) → ℝ} (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
      (left : History C a v n z P) (right : History C a v n z Q) :
      History C a v n z (fun f => r * P f + (1 - r) * Q f)
  | request {n z : ℝ} {P Q : (T → ℝ) → ℝ}
      (agree : History C a v (n + 1) (z + 1) P)
      (disagree : History C a v (n + 1) (z - 1) Q) :
      History C a v n z (fun f => C.p * P f + C.q * Q f)

/-- Centering is preserved at each node, including nodes whose children
make different numbers of future requests. -/
theorem History.centered {C : Channel} {a : Bool} {v : T → Votes}
    {n z : ℝ} {P : (T → ℝ) → ℝ} (tree : History C a v n z P) :
    P (fun t => sign a * (v t).signedSum - C.drift * (v t).count) = z - C.drift * n := by
  induction tree with
  | stop => rfl
  | mix _ _ _ _ _ hl hr =>
    simp only [hl, hr]
    ring
  | @request n z _ _ _ _ hl hr =>
    simp only [hl, hr]
    calc
      _ = (C.p + C.q) * (z - C.drift * (n + 1)) + (C.p - C.q) := by ring
      _ = _ := by rw [C.total]; unfold Channel.drift; ring

namespace Counts
variable {E : Experiment I T} (D : Counts E)

/-- The extra operational witness required for costs, coordinate by coordinate.
Only finite trees are represented. Exact output requires no such witness. -/
def Tracked (i : I) : Prop :=
  ∀ b : Table I, History (D.noise i) (b i) (fun t => D.obs t i) 0 0
    (fun f => ∑ t, E.prob b t * f t)

theorem wald (i : I) (tree : D.Tracked i) (b : Table I) :
    (∑ t, E.prob b t * (sign (b i) * (D.obs t i).signedSum)) =
      (D.noise i).drift * ∑ t, E.prob b t * (D.obs t i).count := by
  have hc := (tree b).centered
  simp only [mul_sub, sum_sub_distrib, mul_zero, sub_zero] at hc
  rw [sub_eq_zero.mp hc, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  exact mul_left_comm _ _ _

theorem posterior_score (t : T) (i : I) :
    (∑ c, normalize (E.weight t i) c * (sign c * (D.obs t i).signedSum)) =
       (D.obs t i).k * (D.noise i).reliability (D.obs t i).k := by
  simp only [← mul_assoc, ← sum_mul, D.posterior_mean]
  unfold Votes.signedSum
  cases (D.obs t i).d <;> simp [sign] <;> ring

def oldCost (i : I) : ℝ :=
  average (fun b => ∑ t, E.prob b t * (D.obs t i).count)

/-- Equation (1). The first equality uses a finite history, the second
only the likelihood and the posterior identity. -/
theorem terminal_cost (i : I) (tree : D.Tracked i) :
    (D.noise i).drift * D.oldCost i =
      ∑ t, E.marginal t * ((D.obs t i).k * (D.noise i).reliability (D.obs t i).k) := by
  calc
    _ = average (fun b =>
        ∑ t, E.prob b t * (sign (b i) * (D.obs t i).signedSum)) := by
      simp only [D.wald i tree, oldCost, average, ← mul_sum, mul_div_assoc]
    _ = _ := by
      rw [posterior_moment E i (fun t c => sign c * (D.obs t i).signedSum)]
      simp only [D.posterior_score]

theorem expected_cost (i : I) (tree : D.Tracked i) :
    (∑ t, E.marginal t * (D.noise i).price (D.obs t i).k) = D.oldCost i := by
  simp only [Channel.price, ← mul_div_assoc, ← sum_div, ← D.terminal_cost i tree]
  rw [div_eq_iff (D.noise i).drift_pos.ne', mul_comm]

/-- Expected requests in one column when the new test is forcibly stopped
after at most n steps. No actual-table averaging is used in this test. -/
def truncatedCost (i : I) (n : ℕ) : ℝ :=
  ∑ t, E.marginal t * (D.noise i).spent (D.obs t i).k n (D.obs t i).k

theorem expected_requests (i : I) (tree : D.Tracked i) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |D.truncatedCost i n - D.oldCost i| < ε := by
  let error (t : T) :=
    let k := (D.obs t i).k
    (k + k : ℝ) * (D.noise i).price k / (D.noise i).drift
  refine Channel.limit_of_bound (B := ∑ t, E.marginal t * error t) ?_ ε hε
  intro n
  rw [← D.expected_cost i tree]
  unfold truncatedCost
  rw [← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun t _ => ?_
    rw [← mul_sub]
    exact mul_nonneg (E.marginal_nonneg _) ((D.noise i).time_error _ _).1
  · rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [← mul_sub, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((D.noise i).time_error _ _).2 (E.marginal_nonneg _)

/-- At a cut before a free read, only return branches pay for tests.
Apply this to the experiment of prefixes, counting requests up to the cut. -/
theorem erase_read (i : I) (tree : D.Tracked i) (read : T → Bool) :
    let cost := fun t => (D.noise i).price (D.obs t i).k
    (∑ t, E.marginal t * (if read t then 0 else cost t)) =
      D.oldCost i - (∑ t, E.marginal t * (if read t then cost t else 0)) ∧
    (∑ t, E.marginal t * (if read t then 0 else cost t)) ≤ D.oldCost i := by
  dsimp only
  rw [← D.expected_cost i tree]
  constructor
  · rw [← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    cases read t <;> simp
  · refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (E.marginal_nonneg t)
    split
    · exact Channel.price_nonneg _ _
    · exact le_rfl

end Counts

/-- A prefix ends at a private read or a return. On a read the free table
permits direct posterior draws and continuation at the transformed table.
Only the return branch needs the threshold responses. -/
theorem cut_exact [DecidableEq Y] (E : H → Experiment I T)
    (read : H → T → Bool) (answer : H → T → Y)
    (resume : H → Table I → T → Y → ℝ) (A : SignAction I Y)
    (target : H → Table I → Y → ℝ) (h : H)
    (old : ∀ b y, (∑ t, (E h).prob b t *
      (if read h t then resume h b t y else atom (answer h t) y)) = target h b y)
    (cov : ∀ g b y, target h (shift g b) (A.act g y) = target h b y)
    (D : Counts (E h)) (a : Table I) (y : Y) :
    (∑ t, (E h).marginal t *
      (if read h t then
        ∑ g, (E h).draw t a g * resume h (shift g a) t (A.act g y)
      else
        ∑ s, D.replies t a s * atom (A.act (shift s (D.orientation t)) (answer h t)) y)) =
      target h a y := by
  let f (t : T) (g : Table I) :=
    if read h t then resume h (shift g a) t (A.act g y) else atom (answer h t) (A.act g y)
  have each (g : Table I) :
      (∑ t, (E h).prob (shift g a) t * f t g) = target h a y :=
    (old (shift g a) (A.act g y)).trans (cov g a y)
  calc
    _ = ∑ t, (E h).marginal t * ∑ g, (E h).draw t a g * f t g := by
      refine sum_congr rfl fun t _ => ?_
      cases ht : read h t with
      | true => simp only [f, ht, if_true]
      | false =>
        have hr := D.redraw t a (fun g => atom (A.act g (answer h t)) y)
        simp only [atom, A.move] at hr
        simp only [f, ht, Bool.false_eq_true, if_false, atom, A.move, hr]
    _ = _ := by
      rw [(E h).resample a f]
      simp only [each, average_const]

/-! ## End-to-end cutoff error

At a finite cutoff an unfinished test yields no answer. Carry this loss of
mass through the product and then through the visible map, without paying
a factor for the number of possible sign vectors.
-/

theorem Channel.exit_nonneg (C : Channel) (k n : ℕ) (a s : Bool) :
    0 ≤ C.exitMass k n a s := by
  have hh : (0 : ℝ) ≤ 1 / 2 := div_nonneg zero_le_one zero_le_two
  unfold exitMass hit miss
  split
  · exact C.value_nonneg k (by split <;> first | exact hh | exact le_rfl) zero_le_one le_rfl _ _
  · exact C.value_nonneg k (by split <;> first | exact hh | exact zero_le_one) le_rfl le_rfl _ _

theorem Channel.exit_total (C : Channel) (k n : ℕ) (a : Bool) :
    (∑ s, C.exitMass k n a s) ≤ 1 ∧ n * (1 - ∑ s, C.exitMass k n a s) ≤ C.price k := by
  constructor
  · rw [← C.response_sum k a]
    exact sum_le_sum fun s _ => sub_nonneg.mp (C.response_error k n a s).1
  · have hp := (C.pending_bound k n k (by omega)).trans (C.spent_bound k n)
    rw [Fintype.sum_bool]
    cases a <;> simp [exitMass] <;> linarith only [hp]

theorem product_deficit (q : I → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1)
    (s : Finset I) : 1 - (∏ i ∈ s, q i) ≤ ∑ i ∈ s, (1 - q i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have hp : (∏ j ∈ s, q j) ≤ 1 := prod_le_one (fun j _ => h0 j) (fun j _ => h1 j)
    have hx := mul_nonneg (sub_nonneg.mpr (h1 i)) (sub_nonneg.mpr hp)
    linarith only [ih, hx]

namespace Counts
variable {E : Experiment I T} (D : Counts E)

def completed (t : T) (a : Table I) (n : ℕ) (s : Table I) : ℝ :=
  ∏ i, (D.noise i).exitMass (D.obs t i).k n (a i) (s i)

theorem missing (t : T) (a : Table I) (n : ℕ) :
    n * (1 - ∑ s, D.completed t a n s) ≤ ∑ i, (D.noise i).price (D.obs t i).k := by
  let q (i : I) := ∑ b, (D.noise i).exitMass (D.obs t i).k n (a i) b
  have h0 (i : I) : 0 ≤ q i := sum_nonneg fun b _ => Channel.exit_nonneg _ _ _ _ _
  have h1 (i : I) : q i ≤ 1 := ((D.noise i).exit_total _ _ _).1
  unfold completed
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool)
    (fun i => (D.noise i).exitMass (D.obs t i).k n (a i))]
  refine (mul_le_mul_of_nonneg_left (product_deficit q h0 h1 univ) (Nat.cast_nonneg n)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => ((D.noise i).exit_total _ _ _).2

theorem event_error [DecidableEq Y] (t : T) (a : Table I) (n : ℕ)
    (out : Table I → Y) (y : Y) :
    let lost := (∑ s, D.replies t a s * atom (out s) y) -
                (∑ s, D.completed t a n s * atom (out s) y)
    0 ≤ lost ∧ n * lost ≤ ∑ i, (D.noise i).price (D.obs t i).k := by
  have gap (s : Table I) : 0 ≤ D.replies t a s - D.completed t a n s :=
    sub_nonneg.mpr (prod_le_prod (fun i _ => Channel.exit_nonneg _ _ _ _ _)
      (fun i _ => sub_nonneg.mp ((D.noise i).response_error _ _ _ _).1))
  dsimp only
  rw [← sum_sub_distrib]
  simp only [← sub_mul]
  constructor
  · refine sum_nonneg fun s _ => mul_nonneg (gap s) ?_
    unfold atom
    split <;> first | exact zero_le_one | exact le_rfl
  · refine le_trans ?_ (D.missing t a n)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [← D.replies_total t a, ← sum_sub_distrib]
    refine sum_le_sum fun s _ => ?_
    unfold atom
    split
    · rw [mul_one]
    · rw [mul_zero]; exact gap s

def totalPrice : ℝ := ∑ t, E.marginal t * ∑ i, (D.noise i).price (D.obs t i).k

theorem totalPrice_eq (trees : ∀ i, D.Tracked i) : D.totalPrice = ∑ i, D.oldCost i := by
  unfold totalPrice
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => D.expected_cost i (trees i)

def completedMass [DecidableEq Y] (answer : T → Y) (A : SignAction I Y)
    (a : Table I) (y : Y) (n : ℕ) : ℝ :=
  ∑ t, E.marginal t * ∑ s, D.completed t a n s *
    atom (A.act (shift s (D.orientation t)) (answer t)) y

end Counts

theorem threshold_cutoff [DecidableEq Y] (E : H → Experiment I T) (answer : H → T → Y)
    (A : SignAction I Y) (target : H → Table I → Y → ℝ) (h : H)
    (old : ∀ b y, oldMass (E h) (answer h) b y = target h b y)
    (cov : ∀ g b y, target h (shift g b) (A.act g y) = target h b y)
    (D : Counts (E h)) (a : Table I) (y : Y) (n : ℕ) :
    0 ≤ target h a y - D.completedMass (answer h) A a y n ∧
    n * (target h a y - D.completedMass (answer h) A a y n) ≤ D.totalPrice := by
  have he (t : T) := D.event_error t a n
    (fun s => A.act (shift s (D.orientation t)) (answer h t)) y
  rw [← threshold_exact E answer A target h old cov D a y]
  unfold Counts.completedMass Counts.totalPrice
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  constructor
  · exact sum_nonneg fun t _ => mul_nonneg ((E h).marginal_nonneg t) (he t).1
  · rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he t).2 ((E h).marginal_nonneg t)

theorem threshold_limit [DecidableEq Y] (E : H → Experiment I T) (answer : H → T → Y)
    (A : SignAction I Y) (target : H → Table I → Y → ℝ) (h : H)
    (old : ∀ b y, oldMass (E h) (answer h) b y = target h b y)
    (cov : ∀ g b y, target h (shift g b) (A.act g y) = target h b y)
    (D : Counts (E h)) (a : Table I) (y : Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |D.completedMass (answer h) A a y n - target h a y| < ε :=
  Channel.limit_of_bound (threshold_cutoff E answer A target h old cov D a y) ε hε

/-! ## Why the cost theorem needs more than a factored likelihood -/

namespace Obstruction

/-- Either no observations or one cancelling pair. -/
def record (t : Bool) : Votes := ⟨false, if t then 1 else 0, 0⟩

variable (C : Channel)

theorem small : C.p * C.q ≤ 1 := by
  have hp : C.p ≤ 1 := by linarith [C.total, C.q_pos]
  have hq : C.q ≤ 1 := by linarith [C.total, C.p_pos]
  exact (mul_le_mul hp hq C.q_pos.le zero_le_one).trans (one_mul (1 : ℝ)).le

/-- Normalized for both tables, even with coefficients at most one. -/
def experiment : Experiment Unit Bool where
  prob _ t := if t then C.p * C.q else 1 - C.p * C.q
  coeff t := if t then 1 else 1 - C.p * C.q
  weight t _ := (record t).likelihood C
  coeff_nonneg t := by
    cases t
    · exact sub_nonneg.mpr (small C)
    · exact zero_le_one
  weight_nonneg t _ b := by
    cases t <;> cases b <;> simp [record, Votes.likelihood]
    · exact mul_nonneg C.p_pos.le C.q_pos.le
    · exact mul_nonneg C.q_pos.le C.p_pos.le
  total b := by rw [Fintype.sum_bool]; simp
  factor b t := by
    cases t <;> cases hb : b () <;> simp [record, Votes.likelihood, hb, mul_comm]

def data : Counts (experiment C) where
  noise _ := C
  obs t _ := record t
  weights _ _ := rfl

theorem cost_gap :
    (∀ t, (experiment C).coeff t ≤ 1) ∧
    (∑ t, (experiment C).marginal t * C.price (record t).k) = 0 ∧
    0 < (data C).oldCost () ∧ ¬ (data C).Tracked () := by
  have hz : (∑ t, (experiment C).marginal t * C.price (record t).k) = 0 := by
    simp [record, Channel.price]
  have ho : 0 < (data C).oldCost () := by
    simp only [Counts.oldCost, data, experiment, average_const]
    rw [Fintype.sum_bool]
    simp [record, Votes.count]
    exact mul_pos C.p_pos C.q_pos
  refine ⟨?_, hz, ho, ?_⟩
  · intro t
    cases t
    · exact sub_le_self _ (mul_nonneg C.p_pos.le C.q_pos.le)
    · exact le_rfl
  · intro tree
    exact ho.ne' (((data C).expected_cost () tree).symm.trans hz)

end Obstruction

/-! ## Dependency audit -/

#print axioms Experiment.marginal_total
#print axioms Experiment.posterior_total
#print axioms Experiment.posterior_joint
#print axioms Experiment.draw_nonneg
#print axioms Experiment.draw_total
#print axioms Experiment.draw_joint
#print axioms Experiment.draw_conditional
#print axioms Experiment.resample
#print axioms Experiment.private_average
#print axioms moved_exact
#print axioms posterior_moment
#print axioms Votes.normalized
#print axioms Counts.posterior_mean
#print axioms Counts.replies_draw
#print axioms Counts.transform_mean
#print axioms threshold_exact
#print axioms Channel.response_error
#print axioms Channel.time_error
#print axioms Channel.response_limit
#print axioms Channel.time_limit
#print axioms History.centered
#print axioms Counts.wald
#print axioms Counts.terminal_cost
#print axioms Counts.expected_cost
#print axioms Counts.expected_requests
#print axioms Counts.erase_read
#print axioms cut_exact
#print axioms Counts.missing
#print axioms Counts.event_error
#print axioms Counts.totalPrice_eq
#print axioms threshold_cutoff
#print axioms threshold_limit
#print axioms Obstruction.cost_gap

end ThresholdPosterior
