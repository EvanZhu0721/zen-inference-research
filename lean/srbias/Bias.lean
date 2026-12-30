import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A Huber bound for adaptive binary experiments. All alphabets are finite.
The root weights of a tree are the two conditional probabilities of reaching
that node under a fixed hidden sign. Zero columns and impossible histories
are retained throughout.
-/

open scoped BigOperators

noncomputable section

namespace SRBias

/-- Projection onto the allowed interval of slopes. -/
def clip (t x : ℝ) : ℝ := max (-t) (min x t)

def payoff (x u : ℝ) : ℝ := u * x - u ^ 2 / 2

def huber (t x : ℝ) : ℝ := payoff x (clip t x)

def charge (t x : ℝ) : ℝ := |x| * min |x| t

variable {t x u m b : ℝ}

theorem clip_mem (ht : 0 ≤ t) (x : ℝ) : |clip t x| ≤ t := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private theorem projection (hu : |u| ≤ t) (x : ℝ) :
    (x - clip t x) * (u - clip t x) ≤ 0 := by
  obtain ⟨lo, hi⟩ := abs_le.mp hu
  unfold clip
  rcases le_total x t with h | h
  · rw [min_eq_left h]
    rcases le_total (-t) x with k | k
    · rw [max_eq_right k, sub_self, zero_mul]
    · rw [max_eq_left k]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) (sub_nonneg.mpr lo)
  · rw [min_eq_right h, max_eq_right (lo.trans hi)]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr hi)

/-- The maximum is attained, with a quantitative bound on the gap. -/
theorem payoff_gap (hu : |u| ≤ t) (x : ℝ) :
    payoff x u + (u - clip t x) ^ 2 / 2 ≤ huber t x := by
  unfold huber payoff
  linarith only [projection hu x]

theorem huber_max (ht : 0 ≤ t) (x : ℝ) :
    IsGreatest {v : ℝ | ∃ u : ℝ, |u| ≤ t ∧ v = payoff x u} (huber t x) := by
  refine ⟨⟨clip t x, clip_mem ht x, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  linarith only [payoff_gap hu x, sq_nonneg (u - clip t x)]

theorem huber_zero (ht : 0 ≤ t) : huber t 0 = 0 := by
  unfold huber payoff clip
  rw [min_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
  ring

theorem charge_le_twice (ht : 0 ≤ t) (x : ℝ) : charge t x ≤ 2 * huber t x := by
  have h : |clip t x| = min |x| t ∧ clip t x * x = |clip t x| * |x| := by
    unfold clip
    rcases le_total 0 x with hx | hx
    · have hmin := le_min hx ht
      rw [max_eq_right ((neg_nonpos.mpr ht).trans hmin), abs_of_nonneg hx,
        abs_of_nonneg hmin]
      exact ⟨rfl, rfl⟩
    · rw [min_eq_left (hx.trans ht), abs_of_nonpos hx,
        abs_of_nonpos (max_le (neg_nonpos.mpr ht) hx), neg_mul_neg]
      refine ⟨?_, rfl⟩
      rcases le_total (-t) x with h | h
      · rw [max_eq_right h, min_eq_left (by linarith)]
      · rw [max_eq_left h, min_eq_right (by linarith), neg_neg]
  have hsq := mul_le_mul_of_nonneg_left (h.1.le.trans (min_le_left _ _)) (abs_nonneg (clip t x))
  unfold charge huber payoff
  rw [← h.1, h.2]
  nlinarith only [hsq, sq_abs (clip t x)]

/-- The value on a zero predictive factor is immaterial (real division gives zero). -/
def post (m b : ℝ) : ℝ := (m + b) / (1 + m * b)

private theorem variance_nonneg (hm : |m| ≤ 1) : 0 ≤ 1 - m ^ 2 := by
  nlinarith only [mul_self_le_mul_self (abs_nonneg m) hm, sq_abs m]

/-- No strict positivity is needed, even when the prior is concentrated. -/
theorem post_mass (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    (1 + m * b) * post m b = m + b := by
  unfold post
  by_cases hd : 1 + m * b = 0
  · rw [hd, zero_mul]
    have hz : (m + b) ^ 2 ≤ 0 := by
      linarith only [hd, variance_nonneg hm, variance_nonneg hb]
    exact (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))).symm
  · rw [mul_comm]
    exact div_mul_cancel₀ _ hd

/-- A weighted posterior increment identity that also holds on null events. -/
theorem post_increment (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    (1 + m * b) * (post m b - m) = (1 - m ^ 2) * b := by
  rw [mul_sub, post_mass hm hb]
  ring

private theorem variance_bound (hb : |b| ≤ 1) (m : ℝ) :
    1 - m ^ 2 ≤ 2 * (1 + m * b) := by
  linarith only [sq_nonneg (m + b), variance_nonneg hb]

private theorem factor_nonneg (hm : |m| ≤ 1) (hb : |b| ≤ 1) : 0 ≤ 1 + m * b := by
  linarith only [variance_bound hb m, variance_nonneg hm]

/-- The part of the Huber increment left after removing the supporting line at m. -/
def rem (t m z : ℝ) : ℝ := huber t z - huber t m - clip t m * (z - m)

private theorem rem_gap (ht : 0 ≤ t) (m z : ℝ) :
    rem t m z ≤ (clip t z - clip t m) * (z - m) - (clip t z - clip t m) ^ 2 / 2 := by
  have h := payoff_gap (clip_mem ht z) m
  unfold rem huber payoff
  unfold huber payoff at h
  linarith only [h]

private theorem slope_bound {w : ℝ} (hw : |w| ≤ 2 * t) (b : ℝ) :
    w * b - w ^ 2 / 4 ≤ |b| * min |b| (2 * t) := by
  rcases le_total |b| (2 * t) with h | h
  · rw [min_eq_left h, ← sq, sq_abs]
    linarith only [sq_nonneg (w - 2 * b)]
  · rw [min_eq_right h]
    have hwb := mul_le_mul_of_nonneg_right hw (abs_nonneg b)
    rw [← abs_mul] at hwb
    linarith only [(le_abs_self _).trans hwb, sq_nonneg w]

/-- Keep the predictive factor attached to the gap. This avoids dividing by
a quantity that can vanish. The quadratic branch costs at most one copy of b². -/
theorem atom_bound (ht : 0 ≤ t) (hm : |m| ≤ 1) (hb : |b| ≤ 1) :
    (1 + m * b) * rem t m (post m b) ≤ (1 - m ^ 2) * charge (2 * t) b := by
  let w := clip t (post m b) - clip t m
  have hw : |w| ≤ 2 * t := by
    dsimp only [w]
    linarith only [abs_sub (clip t (post m b)) (clip t m), clip_mem ht (post m b),
      clip_mem ht m]
  calc
    _ ≤ (1 + m * b) * (w * (post m b - m) - w ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (rem_gap ht _ _) (factor_nonneg hm hb)
    _ = w * ((1 + m * b) * (post m b - m)) - (1 + m * b) * w ^ 2 / 2 := by ring
    _ ≤ (1 - m ^ 2) * (w * b - w ^ 2 / 4) := by
      rw [post_increment hm hb]
      have hw2 := mul_le_mul_of_nonneg_right (variance_bound hb m) (sq_nonneg w)
      dsimp only [w] at hw2 ⊢
      linarith only [hw2]
    _ ≤ _ := mul_le_mul_of_nonneg_left (slope_bound hw b) (variance_nonneg hm)

theorem charge_double (t b : ℝ) : charge (2 * t) b ≤ 2 * charge t b := by
  unfold charge
  rw [mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg b)
  rcases le_total |b| t with h | h
  · rw [min_eq_left h]
    linarith only [min_le_left |b| (2 * t), abs_nonneg b]
  · rw [min_eq_right h]
    exact min_le_right _ _

theorem post_mem (hm : |m| ≤ 1) (hb : |b| ≤ 1) : |post m b| ≤ 1 := by
  by_cases hd : 1 + m * b = 0
  · unfold post
    rw [hd, div_zero, abs_zero]
    exact zero_le_one
  have hp := lt_of_le_of_ne (factor_nonneg hm hb) (Ne.symm hd)
  obtain ⟨hm₀, hm₁⟩ := abs_le.mp hm
  obtain ⟨hb₀, hb₁⟩ := abs_le.mp hb
  unfold post
  refine abs_le.mpr ⟨(le_div_iff hp).mpr ?_, (div_le_iff hp).mpr ?_⟩
  · linarith only [mul_nonneg (sub_nonneg.mpr hm₀) (sub_nonneg.mpr hb₀)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hm₁) (sub_nonneg.mpr hb₁)]

section Step

variable {Y : Type} [Fintype Y] {p s : Y → ℝ}

def predict (m : ℝ) (p s : Y → ℝ) (y : Y) : ℝ := p y * (1 + m * s y)

def signal (t : ℝ) (p s : Y → ℝ) : ℝ := ∑ y, p y * charge t (s y)

def gain (t m : ℝ) (p s : Y → ℝ) : ℝ :=
  ∑ y, predict m p s y * (huber t (post m (s y)) - huber t m)

theorem predict_sum (h₁ : ∑ y, p y = 1) (hc : ∑ y, p y * s y = 0) (m : ℝ) :
    ∑ y, predict m p s y = 1 := by
  calc
    _ = ∑ y, (p y + m * (p y * s y)) := by
      apply Finset.sum_congr rfl
      intro y _
      unfold predict
      ring
    _ = 1 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc, h₁, mul_zero, add_zero]

theorem mean_increment (hm : |m| ≤ 1) (hs : ∀ y, |s y| ≤ 1)
    (hc : ∑ y, p y * s y = 0) :
    ∑ y, predict m p s y * (post m (s y) - m) = 0 := by
  calc
    _ = ∑ y, (1 - m ^ 2) * (p y * s y) := by
      apply Finset.sum_congr rfl
      intro y _
      unfold predict
      rw [mul_assoc, post_increment hm (hs y)]
      ring
    _ = 0 := by rw [← Finset.mul_sum, hc, mul_zero]

/-- The scale on the right doubles, with no loss for small signals.
Centering suffices because this statement is homogeneous in p. -/
theorem step_refined (ht : 0 ≤ t) (hm : |m| ≤ 1) (hp : ∀ y, 0 ≤ p y)
    (hs : ∀ y, |s y| ≤ 1) (hc : ∑ y, p y * s y = 0) :
    gain t m p s ≤ (1 - m ^ 2) * signal (2 * t) p s := by
  calc
    _ = ∑ y, p y * ((1 + m * s y) * rem t m (post m (s y))) := by
      conv_lhs =>
        rw [← sub_zero (gain _ _ _ _), ← mul_zero (clip t m), ← mean_increment hm hs hc]
      unfold gain predict rem
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ ≤ ∑ y, p y * ((1 - m ^ 2) * charge (2 * t) (s y)) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (atom_bound ht hm (hs y)) (hp y)
    _ = _ := by
      unfold signal
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _

private theorem signal_nonneg (ht : 0 ≤ t) (hp : ∀ y, 0 ≤ p y) (s : Y → ℝ) :
    0 ≤ signal t p s :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hp y)
    (mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) ht))

theorem step_variance (ht : 0 ≤ t) (hm : |m| ≤ 1) (hp : ∀ y, 0 ≤ p y)
    (hs : ∀ y, |s y| ≤ 1) (hc : ∑ y, p y * s y = 0) :
    gain t m p s ≤ (1 - m ^ 2) * (2 * signal t p s) := by
  refine (step_refined ht hm hp hs hc).trans ?_
  apply mul_le_mul_of_nonneg_left _ (variance_nonneg hm)
  unfold signal
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (charge_double _ _) (hp y)

/-- The requested single-step inequality. Normalization makes this an expectation. -/
theorem step (ht : 0 ≤ t) (hm : |m| ≤ 1) (hp : ∀ y, 0 ≤ p y)
    (hs : ∀ y, |s y| ≤ 1) (hc : ∑ y, p y * s y = 0) :
    gain t m p s ≤ 2 * signal t p s := by
  refine (step_variance ht hm hp hs hc).trans ?_
  exact mul_le_of_le_one_left (mul_nonneg zero_le_two (signal_nonneg ht hp s))
    (sub_le_self _ (sq_nonneg _))

end Step

/-! ## From the two raw rows to centered signals -/

/-- Mean mass and signed bias of a pair of nonnegative weights. -/
def neutral (a c : ℝ) : ℝ := (a + c) / 2

def bias (a c : ℝ) : ℝ := (a - c) / (a + c)

variable {a c : ℝ}

private theorem neutral_nonneg (ha : 0 ≤ a) (hc : 0 ≤ c) : 0 ≤ neutral a c :=
  div_nonneg (add_nonneg ha hc) zero_le_two

theorem bias_mem (ha : 0 ≤ a) (hc : 0 ≤ c) : |bias a c| ≤ 1 := by
  unfold bias
  rcases (add_nonneg ha hc).eq_or_lt with h | h
  · rw [← h, div_zero, abs_zero]
    exact zero_le_one
  exact abs_le.mpr ⟨(le_div_iff h).mpr (by linarith), (div_le_iff h).mpr (by linarith)⟩

theorem mass_bias (ha : 0 ≤ a) (hc : 0 ≤ c) :
    neutral a c * bias a c = (a - c) / 2 := by
  unfold neutral bias
  rcases (add_nonneg ha hc).eq_or_lt with h | h
  · rw [← h, div_zero, mul_zero]
    linarith
  have he := div_mul_cancel₀ (a - c) (ne_of_gt h)
  linarith only [he]

/-- A node may use any conditional probability rows for the two hidden signs. -/
structure Rows (Y : Type) [Fintype Y] where
  plus : Y → ℝ
  minus : Y → ℝ
  plus_nonneg : ∀ y, 0 ≤ plus y
  minus_nonneg : ∀ y, 0 ≤ minus y
  plus_sum : ∑ y, plus y = 1
  minus_sum : ∑ y, minus y = 1

namespace Rows

variable {Y : Type} [Fintype Y] (e : Rows Y)

def p (y : Y) : ℝ := neutral (e.plus y) (e.minus y)

def s (y : Y) : ℝ := bias (e.plus y) (e.minus y)

theorem p_nonneg (y : Y) : 0 ≤ e.p y :=
  neutral_nonneg (e.plus_nonneg y) (e.minus_nonneg y)

theorem s_mem (y : Y) : |e.s y| ≤ 1 :=
  bias_mem (e.plus_nonneg y) (e.minus_nonneg y)

theorem p_sum : ∑ y, e.p y = 1 := by
  unfold p neutral
  rw [← Finset.sum_div, Finset.sum_add_distrib, e.plus_sum, e.minus_sum]
  norm_num

theorem centered : ∑ y, e.p y * e.s y = 0 := by
  calc
    _ = ∑ y, (e.plus y - e.minus y) / 2 :=
      Finset.sum_congr rfl fun y _ => mass_bias (e.plus_nonneg y) (e.minus_nonneg y)
    _ = 0 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, e.plus_sum, e.minus_sum, sub_self,
        zero_div]

/-- The predictive distribution is the mixture with sign probabilities (1±m)/2. -/
theorem mixture (m : ℝ) (y : Y) :
    predict m e.p e.s y = ((1 + m) * e.plus y + (1 - m) * e.minus y) / 2 := by
  unfold predict p s
  rw [mul_add, mul_left_comm _ m, mass_bias (e.plus_nonneg y) (e.minus_nonneg y)]
  unfold neutral
  ring

theorem gain_le (ht : 0 ≤ t) (hm : |m| ≤ 1) :
    gain t m e.p e.s ≤ 2 * signal t e.p e.s :=
  step ht hm e.p_nonneg e.s_mem e.centered

/-- Multiplying conditional rows advances the two path weights. -/
theorem advance (ha : 0 ≤ a) (hc : 0 ≤ c) (y : Y) :
    neutral a c * predict (bias a c) e.p e.s y =
      neutral (a * e.plus y) (c * e.minus y) := by
  rw [e.mixture]
  have h := mass_bias ha hc
  unfold neutral at *
  linarith only [congrArg (fun z => z * (e.plus y - e.minus y)) h]

/-- Equality of posterior means is only needed after multiplication by mass.
This formulation allows histories and columns of probability zero. -/
theorem advance_test (ha : 0 ≤ a) (hc : 0 ≤ c) (y : Y) (f : ℝ → ℝ) :
    neutral a c * predict (bias a c) e.p e.s y * f (post (bias a c) (e.s y)) =
      neutral (a * e.plus y) (c * e.minus y) *
        f (bias (a * e.plus y) (c * e.minus y)) := by
  have h : neutral a c * predict (bias a c) e.p e.s y * post (bias a c) (e.s y) =
      neutral (a * e.plus y) (c * e.minus y) * bias (a * e.plus y) (c * e.minus y) := by
    rw [mass_bias (mul_nonneg ha (e.plus_nonneg y)) (mul_nonneg hc (e.minus_nonneg y))]
    unfold predict
    rw [← mul_assoc, mul_assoc, post_mass (bias_mem ha hc) (e.s_mem y)]
    rw [mul_add, mul_right_comm _ _ (bias a c), mass_bias ha hc, mul_assoc]
    unfold p s
    rw [mass_bias (e.plus_nonneg y) (e.minus_nonneg y)]
    unfold neutral
    ring
  rw [e.advance ha hc y] at h ⊢
  by_cases hz : neutral (a * e.plus y) (c * e.minus y) = 0
  · rw [hz, zero_mul, zero_mul]
  · rw [mul_left_cancel₀ hz h]

theorem fork_bound (ht : 0 ≤ t) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (∑ y, neutral (a * e.plus y) (c * e.minus y) *
      huber t (bias (a * e.plus y) (c * e.minus y))) ≤
    neutral a c * huber t (bias a c) + 2 * (neutral a c * signal t e.p e.s) := by
  have h := e.gain_le ht (bias_mem ha hc)
  unfold gain at h
  simp_rw [mul_sub] at h
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
    predict_sum e.p_sum e.centered, one_mul] at h
  calc
    _ = ∑ y, neutral a c * predict (bias a c) e.p e.s y * huber t (post (bias a c) (e.s y)) :=
      Finset.sum_congr rfl fun y _ => (e.advance_test ha hc y (huber t)).symm
    _ ≤ _ := by
      simp_rw [mul_assoc (neutral a c) (predict _ _ _ _)]
      rw [← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left h (neutral_nonneg ha hc)]

end Rows

/-! ## Finite adaptive trees

The next experiment, its alphabet and the decision to stop may all depend
on the observed history. Arguments a and c are the two likelihoods of
reaching this subtree. Start both at one for the fair hidden sign.
-/

inductive Tree : Type 1 where
  | leaf
  | node {Y : Type} [Fintype Y] (e : Rows Y) (next : Y → Tree)

namespace Tree

/-- Sum over leaves of mixture mass times a test of the full path bias. -/
def terminal (f : ℝ → ℝ) : Tree → ℝ → ℝ → ℝ
  | leaf, a, c => neutral a c * f (bias a c)
  | node e next, a, c => ∑ y, terminal f (next y) (a * e.plus y) (c * e.minus y)

/-- Each internal node incurs its local neutral J at the probability of reaching it. -/
def budget (t : ℝ) : Tree → ℝ → ℝ → ℝ
  | leaf, _, _ => 0
  | node e next, a, c => neutral a c * signal t e.p e.s +
      ∑ y, budget t (next y) (a * e.plus y) (c * e.minus y)

/-- The leaf weights sum to the initial mass, in particular to one at (1,1). -/
theorem terminal_mass (T : Tree) (a c : ℝ) :
    terminal (fun _ => 1) T a c = neutral a c := by
  induction T generalizing a c with
  | leaf => simp [terminal]
  | node e next ih =>
    rw [terminal]
    simp_rw [ih, neutral]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      e.plus_sum, e.minus_sum, mul_one, mul_one]

/-- Telescoping holds from any subtree, including one reached with probability zero. -/
theorem huber_le (T : Tree) (ht : 0 ≤ t) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    terminal (huber t) T a c ≤ neutral a c * huber t (bias a c) + 2 * budget t T a c := by
  induction T generalizing a c with
  | leaf => simp [terminal, budget]
  | node e next ih =>
    rw [terminal, budget]
    have h := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
      ih y (mul_nonneg ha (e.plus_nonneg y)) (mul_nonneg hc (e.minus_nonneg y))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h.trans (by linarith only [e.fork_bound ht ha hc])

theorem fair_huber (T : Tree) (ht : 0 ≤ t) :
    terminal (huber t) T 1 1 ≤ 2 * budget t T 1 1 := by
  have h := T.huber_le ht zero_le_one zero_le_one
  rw [show bias 1 1 = 0 by unfold bias; rw [sub_self, zero_div],
    huber_zero ht, mul_zero, zero_add] at h
  exact h

private theorem terminal_compare (T : Tree) (ht : 0 ≤ t) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    terminal (charge t) T a c ≤ 2 * terminal (huber t) T a c := by
  induction T generalizing a c with
  | leaf =>
    rw [terminal, terminal, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (charge_le_twice ht _) (neutral_nonneg ha hc)
  | node e next ih =>
    rw [terminal, terminal, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ =>
      ih y (mul_nonneg ha (e.plus_nonneg y)) (mul_nonneg hc (e.minus_nonneg y))

/-- With a fair hidden label, the transcript's J is at most four times
the expected sum of the neutral J values of the experiments actually run. -/
theorem fair_signal (T : Tree) (ht : 0 ≤ t) :
    terminal (charge t) T 1 1 ≤ 4 * budget t T 1 1 := by
  linarith only [T.terminal_compare ht zero_le_one zero_le_one, T.fair_huber ht]

end Tree

/-! ## Sharpness of the uniform single-step constant -/

/-- Every centered signal with positive neutral masses gives two genuine rows.
The positivity condition permits recovering the bias at every column. -/
theorem Rows.realize {Y : Type} [Fintype Y] {p s : Y → ℝ}
    (hp : ∀ y, 0 < p y) (hs : ∀ y, |s y| ≤ 1)
    (h₁ : ∑ y, p y = 1) (hc : ∑ y, p y * s y = 0) :
    ∃ e : Rows Y, e.p = p ∧ e.s = s := by
  let e : Rows Y := {
    plus := predict 1 p s
    minus := predict (-1) p s
    plus_nonneg := fun y => mul_nonneg (hp y).le (factor_nonneg (by simp) (hs y))
    minus_nonneg := fun y => mul_nonneg (hp y).le (factor_nonneg (by simp) (hs y))
    plus_sum := predict_sum h₁ hc _
    minus_sum := predict_sum h₁ hc _ }
  have he : e.p = p := by
    funext y
    dsimp only [Rows.p, e, neutral, predict]
    ring
  refine ⟨e, he, ?_⟩
  funext y
  apply mul_left_cancel₀ (hp y).ne'
  have h : e.p y * e.s y = (e.plus y - e.minus y) / 2 :=
    mass_bias (e.plus_nonneg y) (e.minus_nonneg y)
  rw [he] at h
  rw [h]
  dsimp only [e, predict]
  ring

/-- Every allowed posterior, including those used below, can occur from
a fair prior at a first observation with probability one half. -/
theorem fair_reaches (hm : |m| ≤ 1) :
    ∃ e : Rows Bool, predict 0 e.p e.s true = 1 / 2 ∧ post 0 (e.s true) = m := by
  let p := fun _ : Bool => (1 : ℝ) / 2
  let s := fun y : Bool => if y then m else -m
  have hp : ∀ y, 0 < p y := by intro y; norm_num [p]
  have hs : ∀ y, |s y| ≤ 1 := by
    intro y
    cases y <;> simpa [s] using hm
  have h₁ : ∑ y, p y = 1 := by norm_num [Fintype.sum_bool, p]
  have hc : ∑ y, p y * s y = 0 := by simp [Fintype.sum_bool, p, s]
  obtain ⟨e, ep, es⟩ := Rows.realize hp hs h₁ hc
  refine ⟨e, ?_⟩
  rw [ep, es]
  simp [predict, post, p, s]

private def rareMass (t r : ℝ) (y : Bool) : ℝ := if y then r * t ^ 2 else r

private def rareBias (t : ℝ) (y : Bool) : ℝ := if y then -1 else t ^ 2

private theorem rare_values (ht : 0 < t) (h₁ : t < 1) (r : ℝ) :
    gain t t (rareMass t r) (rareBias t) = r * t ^ 2 * t * (2 * (1 - t)) ∧
    signal t (rareMass t r) (rareBias t) = r * t ^ 2 * t * (1 + t) := by
  have hsq : t ^ 2 ≤ t := by nlinarith only [ht, h₁]
  have hb : |t ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq.trans h₁.le
  have hm : |t| ≤ 1 := by rw [abs_of_pos ht]; exact h₁.le
  have hl : post t (-1) = -1 := by
    apply (div_eq_iff (show 1 + t * (-1) ≠ 0 by linarith)).mpr
    ring
  have hr : t ≤ post t (t ^ 2) := by
    have hd : 0 < 1 + t * t ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg ht.le (sq_nonneg _))
    apply (le_div_iff hd).mpr
    linarith only [mul_nonneg (variance_nonneg hm) (sq_nonneg t)]
  have sat (z : ℝ) (hz : t ≤ z) : huber t z = t * z - t ^ 2 / 2 := by
    unfold huber payoff clip
    rw [min_eq_right hz, max_eq_right (by linarith)]
  have hneg : huber t (-1) = t - t ^ 2 / 2 := by
    unfold huber payoff clip
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  constructor
  · simp only [gain, Fintype.sum_bool, predict, rareMass, rareBias, Bool.false_eq_true,
      if_false, if_true, hl, hneg, sat _ hr, sat t le_rfl]
    calc
      _ = r * t ^ 2 * (1 - t) * (t - t ^ 2) +
          r * t * ((1 + t * t ^ 2) * (post t (t ^ 2) - t)) := by ring
      _ = _ := by rw [post_increment hm hb]; ring
  · simp only [signal, Fintype.sum_bool, rareMass, rareBias, Bool.false_eq_true, if_false,
      if_true, charge, abs_neg, abs_one, min_eq_right h₁.le, abs_of_nonneg (sq_nonneg t),
      min_eq_left hsq]
    ring

/-- No constant below two works uniformly, even on a two-symbol experiment
at the interior posterior m = t. -/
theorem sharp (C : ℝ) (hC : C < 2) :
    ∃ (t : ℝ) (e : Rows Bool), 0 < t ∧ t < 1 ∧
      C * signal t e.p e.s < gain t t e.p e.s := by
  let t := (2 - max C 0) / 4
  have ht : 0 < t := by
    dsimp only [t]
    linarith only [max_lt hC (show (0 : ℝ) < 2 by norm_num)]
  have h₁ : t < 1 := by
    dsimp only [t]
    linarith only [le_max_right C 0]
  have hcut : C * (1 + t) < 2 * (1 - t) := by
    have h := mul_lt_mul_of_pos_right hC ht
    have h' : 4 * t ≤ 2 - C := by dsimp only [t]; linarith only [le_max_left C 0]
    linarith only [h, h']
  let r := 1 / (1 + t ^ 2)
  have hd : 0 < 1 + t ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have hr : 0 < r := one_div_pos.mpr hd
  have hsq := pow_pos ht 2
  have hp (y : Bool) : 0 < rareMass t r y := by
    cases y
    · exact hr
    · exact mul_pos hr hsq
  have hs (y : Bool) : |rareBias t y| ≤ 1 := by
    cases y
    · change |t ^ 2| ≤ 1
      rw [abs_of_pos hsq]
      nlinarith only [ht, h₁]
    · simp [rareBias]
  have hsum : ∑ y, rareMass t r y = 1 := by
    rw [Fintype.sum_bool]
    change r * t ^ 2 + r = 1
    have h : r * (1 + t ^ 2) = 1 := div_mul_cancel₀ _ hd.ne'
    linarith only [h]
  have hc : ∑ y, rareMass t r y * rareBias t y = 0 := by
    simp [Fintype.sum_bool, rareMass, rareBias]
  obtain ⟨e, ep, es⟩ := Rows.realize hp hs hsum hc
  refine ⟨t, e, ht, h₁, ?_⟩
  obtain ⟨hg, hj⟩ := rare_values ht h₁ r
  rw [ep, es, hg, hj]
  linarith only [mul_lt_mul_of_pos_left hcut (mul_pos (mul_pos hr hsq) ht)]

end SRBias

#print axioms SRBias.huber_max
#print axioms SRBias.post_mass
#print axioms SRBias.post_mem
#print axioms SRBias.atom_bound
#print axioms SRBias.predict_sum
#print axioms SRBias.mean_increment
#print axioms SRBias.step_refined
#print axioms SRBias.step_variance
#print axioms SRBias.step
#print axioms SRBias.Rows.mixture
#print axioms SRBias.Rows.gain_le
#print axioms SRBias.Rows.advance_test
#print axioms SRBias.Tree.terminal_mass
#print axioms SRBias.Tree.huber_le
#print axioms SRBias.Tree.fair_huber
#print axioms SRBias.Tree.fair_signal
#print axioms SRBias.fair_reaches
#print axioms SRBias.sharp
