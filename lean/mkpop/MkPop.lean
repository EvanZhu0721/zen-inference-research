import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-population accounting for adaptive purchases

Random splits are free. They describe both private coins and the outcomes of
a purchase. A purchase's child is the entire distribution after paying and
before the next decision. All prices and potential values are real.
-/

namespace MkPop

def mix (p a b : ℝ) : ℝ := p * a + (1 - p) * b

theorem mix_mono {p a b c d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : a ≤ c) (k : b ≤ d) : mix p a b ≤ mix p c d :=
  add_le_add (mul_le_mul_of_nonneg_left h hp)
    (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hp'))

@[simp] theorem mix_same (p a : ℝ) : mix p a a = a := by
  unfold mix
  ring

inductive Tree where
  | stop (v : ℝ)
  | split (p : ℝ) (left right : Tree)
  | buy (v d fresh : ℝ) (next : Tree)

namespace Tree

/-- Expected potential at entry. A random split has no intervening charge. -/
def start : Tree → ℝ
  | stop v => v
  | split p s t => mix p s.start t.start
  | buy v _ _ _ => v

/-- Expectation of any payoff on (future count, future spend, final potential). -/
def expect : Tree → (ℕ → ℝ → ℝ → ℝ) → ℝ
  | stop v, f => f 0 0 v
  | split p s t, f => mix p (s.expect f) (t.expect f)
  | buy _ d _ t, f => t.expect (fun n c x => f (n + 1) (d + c) x)

theorem expect_const (t : Tree) (a : ℝ) :
    t.expect (fun _ _ _ => a) = a := by
  induction t <;> simp [expect, *]

theorem expect_add (t : Tree) (f g : ℕ → ℝ → ℝ → ℝ) :
    t.expect (fun n c x => f n c x + g n c x) = t.expect f + t.expect g := by
  induction t generalizing f g with
  | stop => rfl
  | split p s t ihs iht => simp only [expect, ihs, iht, mix]; ring
  | buy _ d _ _ ih =>
    exact ih (fun n c x => f (n + 1) (d + c) x) (fun n c x => g (n + 1) (d + c) x)

def value (t : Tree) := t.expect fun _ _ v => v
def cost (t : Tree) := t.expect fun _ c _ => c
def count (t : Tree) := t.expect fun n _ _ => (n : ℝ)
def pairs (t : Tree) := t.expect fun n _ _ => (n.choose 2 : ℝ)
def tail (t : Tree) := t.expect fun n _ _ => ((n - 1 : ℕ) : ℝ)
def hit (t : Tree) := t.expect fun n _ _ => if 1 ≤ n then (1 : ℝ) else 0
def second (t : Tree) := t.expect fun n _ _ => if 2 ≤ n then (1 : ℝ) else 0

/-- The conditional quantities here include the purchase being decided. -/
@[simp] theorem cost_buy (v d a : ℝ) (t : Tree) :
    (buy v d a t).cost = d + t.cost := by
  unfold cost
  rw [expect, expect_add t (fun _ _ _ => d) (fun _ c _ => c), expect_const]

@[simp] theorem count_buy (v d a : ℝ) (t : Tree) :
    (buy v d a t).count = t.count + 1 := by
  simp only [count, expect, Nat.cast_add, Nat.cast_one]
  rw [expect_add t (fun n _ _ => (n : ℝ)) (fun _ _ _ => 1), expect_const]

@[simp] theorem pairs_buy (v d a : ℝ) (t : Tree) :
    (buy v d a t).pairs = t.count + t.pairs := by
  simp only [pairs, count, expect, Nat.choose_succ_succ' _ 1, Nat.choose_one_right,
    Nat.cast_add]
  exact expect_add t (fun n _ _ => (n : ℝ)) (fun n _ _ => (n.choose 2 : ℝ))

@[simp] theorem tail_buy (v d a : ℝ) (t : Tree) :
    (buy v d a t).tail = t.count := by simp [tail, count, expect]

@[simp] theorem hit_buy (v d a : ℝ) (t : Tree) :
    (buy v d a t).hit = 1 := by simp [hit, expect, expect_const]

@[simp] theorem second_buy (v d a : ℝ) (t : Tree) :
    (buy v d a t).second = t.hit := by
  simp only [second, hit, expect, Nat.succ_le_succ_iff]

theorem hit_add_tail (t : Tree) : t.hit + t.tail = t.count := by
  unfold hit tail count
  rw [← expect_add]
  congr 1
  funext n _ _
  cases n <;> simp [add_comm]

/-- Natural upper limit for a finite sum, with no additional stopping rule. -/
def depth : Tree → ℕ
  | stop _ => 0
  | split _ s t => max s.depth t.depth
  | buy _ _ _ t => t.depth + 1

/-- In the book's sum k = j + 2. Truncated subtraction is zero off the
event T ≥ k and gives T - k + 1 on that event. -/
theorem pair_identity (t : Tree) {b : ℕ} (hb : t.depth ≤ b) :
    t.pairs = ∑ j ∈ Finset.range b, t.expect (fun n _ _ => ((n - (j+1) : ℕ) : ℝ)) := by
  induction t generalizing b with
  | stop => simp [pairs, expect]
  | split p s t ihs iht =>
    obtain ⟨hs, ht⟩ := max_le_iff.mp hb
    change mix p s.pairs t.pairs = _
    rw [ihs hs, iht ht]
    simp only [expect, mix, Finset.sum_add_distrib, Finset.mul_sum]
  | buy _ _ _ t ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hb)
    | succ b =>
      rw [pairs_buy, add_comm, Finset.sum_range_succ']
      simp only [expect, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      exact congrArg (fun z => z + t.count) (ih (Nat.le_of_succ_le_succ hb))

/-- At every retained purchase, the conditional expected number remaining
is at most M. No bound is required before resolving a private coin. -/
def Limited (M : ℝ) : Tree → Prop
  | stop _ => True
  | split p s t => 0 ≤ p ∧ p ≤ 1 ∧ Limited M s ∧ Limited M t
  | buy v d a t => (buy v d a t).count ≤ M ∧ Limited M t

theorem count_le_hit {M : ℝ} {t : Tree} (h : t.Limited M) :
    t.count ≤ M * t.hit := by
  induction t with
  | stop => simp [count, hit, expect]
  | split p s t ihs iht =>
    obtain ⟨hp, hp', hs, ht⟩ := h
    change mix p s.count t.count ≤ M * mix p s.hit t.hit
    refine (mix_mono hp hp' (ihs hs) (iht ht)).trans_eq ?_
    unfold mix
    ring
  | buy v d a t =>
    rw [hit_buy, mul_one]
    exact h.1

/-- Charge the pair i < j at decision i + 1, counting j among the remaining
purchases. The second decision has its own conditional cap. -/
theorem pair_bounds {M : ℝ} {t : Tree} (h : t.Limited M) :
    t.pairs ≤ M * t.tail ∧ t.tail ≤ M * t.second := by
  induction t with
  | stop => simp [pairs, tail, second, expect]
  | split p s t ihs iht =>
    obtain ⟨hp, hp', hs, ht⟩ := h
    obtain ⟨ps, qs⟩ := ihs hs
    obtain ⟨pt, qt⟩ := iht ht
    constructor
    · change mix p s.pairs t.pairs ≤ M * mix p s.tail t.tail
      refine (mix_mono hp hp' ps pt).trans_eq ?_
      unfold mix
      ring
    · change mix p s.tail t.tail ≤ M * mix p s.second t.second
      refine (mix_mono hp hp' qs qt).trans_eq ?_
      unfold mix
      ring
  | buy _ _ _ t ih =>
    have ht : t.Limited M := h.2
    rw [pairs_buy, tail_buy, second_buy]
    have hc := count_le_hit ht
    refine ⟨(add_le_add hc (ih ht).1).trans_eq ?_, hc⟩
    rw [← mul_add, hit_add_tail]

/-- The bonus is available at exactly one index of the original history. -/
def bonus (δ : ℝ) (r : ℕ) : ℝ := if r = 1 then δ else 0

/-- Local hypotheses only. At a purchase, fresh is the expected posterior
potential in the reference experiment with the current prior. The child
uses the actual experiment. The history has r preceding purchases. -/
def Valid (M e δ : ℝ) : Tree → ℕ → Prop
  | stop v, _ => 0 ≤ v ∧ v ≤ M
  | split p s t, r => 0 ≤ p ∧ p ≤ 1 ∧ Valid M e δ s r ∧ Valid M e δ t r
  | buy v d fresh t, r =>
    0 ≤ v ∧ v ≤ M ∧ 1 ≤ d ∧ fresh - v ≤ d - bonus δ r ∧
      t.start - fresh ≤ e * r ∧ Valid M e δ t (r + 1)

variable {M e δ A : ℝ} {t : Tree} {r : ℕ}

theorem Valid.bounds (h : t.Valid M e δ r) :
    t.value ≤ M ∧ t.count ≤ t.cost ∧ 0 ≤ t.hit ∧ 0 ≤ t.second := by
  induction t generalizing r with
  | stop v =>
    change 0 ≤ v ∧ v ≤ M at h
    simp [value, count, cost, hit, second, expect, h.2]
  | split p s t ihs iht =>
    obtain ⟨hp, hp', hs, ht⟩ := h
    obtain ⟨vs, cs, hs', ss⟩ := ihs hs
    obtain ⟨vt, ct, ht', st⟩ := iht ht
    refine ⟨(mix_mono hp hp' vs vt).trans_eq (mix_same _ _), mix_mono hp hp' cs ct,
      ?_, ?_⟩
    · exact (mix_same p 0).symm.le.trans (mix_mono hp hp' hs' ht')
    · exact (mix_same p 0).symm.le.trans (mix_mono hp hp' ss st)
  | buy _ _ _ t ih =>
    obtain ⟨_, _, hd, _, _, ht⟩ := h
    obtain ⟨vt, ct, hh, _⟩ := ih ht
    rw [count_buy, cost_buy, hit_buy, second_buy, add_comm t.count]
    exact ⟨vt, add_le_add hd ct, zero_le_one, hh⟩

/-- Backward pruning tests expected price *after* pruning descendants.
The current purchase is included. -/
noncomputable def prune (M : ℝ) : Tree → Tree
  | stop v => stop v
  | split p s t => split p (s.prune M) (t.prune M)
  | buy v d a t =>
      if M < d + (t.prune M).cost then stop v else buy v d a (t.prune M)

@[simp] theorem start_prune (t : Tree) (M : ℝ) : (t.prune M).start = t.start := by
  induction t with
  | stop => rfl
  | split p s t ihs iht => simp only [prune, start, ihs, iht]
  | buy => rw [prune]; split <;> rfl

theorem Valid.pruned (h : t.Valid M e δ r) :
    (t.prune M).Valid M e δ r ∧ (t.prune M).Limited M := by
  induction t generalizing r with
  | stop => exact ⟨h, trivial⟩
  | split p s t ihs iht =>
    obtain ⟨hp, hp', hs, ht⟩ := h
    obtain ⟨vs, ls⟩ := ihs hs
    obtain ⟨vt, lt⟩ := iht ht
    exact ⟨⟨hp, hp', vs, vt⟩, ⟨hp, hp', ls, lt⟩⟩
  | buy v d a t ih =>
    obtain ⟨hv, hm, hd, ha, he, ht⟩ := h
    obtain ⟨vt, lt⟩ := ih ht
    rw [prune]
    split
    · exact ⟨⟨hv, hm⟩, trivial⟩
    · rename_i keep
      have ok : (buy v d a (t.prune M)).Valid M e δ r :=
        ⟨hv, hm, hd, ha, by rw [start_prune]; exact he, vt⟩
      refine ⟨ok, ok.bounds.2.1.trans ?_, lt⟩
      rw [cost_buy]
      exact le_of_not_gt keep

def score (A : ℝ) (t : Tree) : ℝ := t.value - A * t.cost

theorem score_split (A p : ℝ) (s t : Tree) :
    (split p s t).score A = mix p (s.score A) (t.score A) := by
  simp only [score, value, cost, expect, mix]
  ring

theorem score_buy (A v d a : ℝ) (t : Tree) :
    (buy v d a t).score A = t.score A - A * d := by
  rw [score, cost_buy, score]
  change t.value - A * (d + t.cost) = _
  ring

/-- A single pruning rule improves every score with coefficient at least one.
No output constraint on the pruned tree is used. -/
theorem Valid.score_prune (h : t.Valid M e δ r) (hM : 0 ≤ M) (hA : 1 ≤ A) :
    t.score A ≤ (t.prune M).score A := by
  induction t generalizing r with
  | stop => exact le_rfl
  | split p s t ihs iht =>
    obtain ⟨hp, hp', hs, ht⟩ := h
    rw [prune, score_split, score_split]
    exact mix_mono hp hp' (ihs hs) (iht ht)
  | buy v d a t ih =>
    obtain ⟨hv, _, _, _, _, ht⟩ := h
    have step : (buy v d a t).score A ≤ (buy v d a (t.prune M)).score A := by
      rw [score_buy, score_buy]
      exact sub_le_sub_right (ih ht) _
    refine step.trans ?_
    rw [prune]
    split
    · rename_i cut
      have vt := ht.pruned.1.bounds.1
      have pay := le_mul_of_one_le_left (hM.trans cut.le) hA
      rw [score, cost_buy, score]
      change (t.prune M).value - A * (d + (t.prune M).cost) ≤ v - A * 0
      linarith only [vt, cut, pay, hv]
    · exact le_rfl

/-- Probability of encountering the second purchase in this subtree when
r purchases have already occurred. A past saving must never be counted again. -/
def eligible (r : ℕ) (t : Tree) : ℝ :=
  if r = 0 then t.second else if r = 1 then t.hit else 0

theorem eligible_split (r : ℕ) (p : ℝ) (s t : Tree) :
    (split p s t).eligible r = mix p (s.eligible r) (t.eligible r) := by
  unfold eligible
  split
  · rfl
  · split
    · rfl
    · exact (mix_same p 0).symm

theorem bonus_buy (r : ℕ) (δ v d a : ℝ) (t : Tree) :
    δ * (buy v d a t).eligible r = bonus δ r + δ * t.eligible (r + 1) := by
  cases r with
  | zero => simp [eligible, bonus]
  | succ r => cases r <;> simp [eligible, bonus]

/-- At depth r, each future purchase also pairs with all r past purchases. -/
theorem Valid.drift_from (h : t.Valid M e δ r) :
    t.value - t.start - t.cost ≤
      e * (t.pairs + (r : ℝ) * t.count) - δ * t.eligible r := by
  induction t generalizing r with
  | stop v =>
    simp [value, start, cost, pairs, count, eligible, second, hit, expect]
  | split p s t ihs iht =>
    obtain ⟨hp, hp', hs, ht⟩ := h
    have hm := mix_mono hp hp' (ihs hs) (iht ht)
    rw [eligible_split]
    change mix p s.value t.value - mix p s.start t.start - mix p s.cost t.cost ≤
      e * (mix p s.pairs t.pairs + (r : ℝ) * mix p s.count t.count) -
      δ * mix p (s.eligible r) (t.eligible r)
    unfold mix at hm ⊢
    linarith only [hm]
  | buy v d a t ih =>
    obtain ⟨_, _, _, ha, he, ht⟩ := h
    have child := ih ht
    rw [Nat.cast_add, Nat.cast_one] at child
    rw [cost_buy, pairs_buy, count_buy, bonus_buy]
    change t.value - v - (d + t.cost) ≤ _
    linarith only [child, ha, he]

theorem Valid.total_drift (h : t.Valid M e δ 0) :
    t.value - t.start - t.cost ≤ e * t.pairs - δ * t.second := by
  simpa [eligible] using h.drift_from

theorem pairs_le_second (h : t.Limited M) (hM : 0 ≤ M) :
    t.pairs ≤ M ^ 2 * t.second := by
  obtain ⟨hp, ht⟩ := pair_bounds h
  exact hp.trans ((mul_le_mul_of_nonneg_left ht hM).trans_eq (by rw [sq, mul_assoc]))

/-- Keep the residual coefficient visible even when the saving is insufficient. -/
theorem Valid.residual (h : t.Valid M e δ 0) (lim : t.Limited M)
    (hM : 0 ≤ M) (he : 0 ≤ e) :
    t.value - t.start - t.cost ≤ (e * M ^ 2 - δ) * t.second := by
  have hpair := mul_le_mul_of_nonneg_left (pairs_le_second lim hM) he
  linarith only [h.total_drift, hpair]

theorem Valid.tail_le_cost (h : t.Valid M e δ r) : t.tail ≤ t.cost := by
  have hb := h.bounds
  rw [← hit_add_tail] at hb
  exact (le_add_of_nonneg_left hb.2.2.1).trans hb.2.1

/-- Full compensation. The initial potential need not be zero. -/
theorem Valid.exact_price (h : t.Valid M e δ 0) (hM : 0 ≤ M) (he : 0 ≤ e)
    (hsave : e * M ^ 2 ≤ δ) : t.value ≤ t.start + t.cost := by
  obtain ⟨ok, lim⟩ := h.pruned
  have rem := ok.residual lim hM he
  have hs := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsave) ok.bounds.2.2.2
  have imp := h.score_prune hM (le_refl 1)
  rw [start_prune] at rem
  unfold score at imp
  linarith only [imp, rem, hs]

/-- The inflation bound uses only the first pair inequality. -/
theorem Valid.inflated_price (h : t.Valid M e δ 0) (hM : 0 ≤ M) (he : 0 ≤ e)
    (hδ : 0 ≤ δ) : t.value ≤ t.start + (1 + e * M) * t.cost := by
  obtain ⟨ok, lim⟩ := h.pruned
  have hpair := mul_le_mul_of_nonneg_left
    ((pair_bounds lim).1.trans (mul_le_mul_of_nonneg_left ok.tail_le_cost hM)) he
  have hs := mul_nonneg hδ ok.bounds.2.2.2
  have imp := h.score_prune hM (le_add_of_nonneg_right (mul_nonneg he hM) : 1 ≤ 1 + e * M)
  have dr := ok.total_drift
  rw [start_prune] at dr
  unfold score at imp
  linarith only [imp, dr, hpair, hs]

/-- A bound on expected purchases at the root alone does not suffice.
With probability 1/3, make three unit purchases, otherwise make none. -/
theorem root_only_fails :
    ∃ s : Tree, s.cost = 1 ∧ s.count = 1 ∧
      1 * s.tail < s.pairs ∧ (1 : ℝ) ^ 2 * s.second < s.pairs := by
  refine ⟨split (1/3) (buy 0 1 0 (buy 0 1 0 (buy 0 1 0 (stop 0)))) (stop 0), ?_⟩
  norm_num [cost, count, pairs, tail, second, expect, mix, Nat.choose]

end Tree

/-- Error per previous purchase for a table of size N. -/
noncomputable def rate (M L N : ℝ) := 2 * (M + 2 * L) / N

/-- Only values on the posterior interval are used. -/
structure Regular (V : ℝ → ℝ) (M L : ℝ) : Prop where
  bounded : ∀ x, |x| ≤ 1 → 0 ≤ V x ∧ V x ≤ M
  lip : ∀ x y, |x| ≤ 1 → |y| ≤ 1 → |V x - V y| ≤ L * |x - y|

noncomputable def post (u v : ℝ) := (u - v) / (u + v)

/-- The contribution of an absent symbol is zero by the outside factor. -/
noncomputable def term (V : ℝ → ℝ) (u v : ℝ) := (u + v) * V (post u v)

section Estimates

variable {M L : ℝ} {V : ℝ → ℝ} {u v s t : ℝ}

theorem post_spec (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |post u v| ≤ 1 ∧ (u + v) * post u v = u - v := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · have zu : u = 0 := by linarith
    have zv : v = 0 := by linarith
    simp [post, zu, zv]
  unfold post
  rw [abs_div, abs_of_pos h, div_le_iff h, one_mul, mul_div_cancel₀ _ h.ne']
  exact ⟨abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩, rfl⟩

/-- Compare joint masses without dividing a bound by a symbol probability.
Using the actual mass as the common factor works in either mass ordering. -/
theorem Regular.term_bound (h : Regular V M L) (hL : 0 ≤ L)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |term V u v - term V s t| ≤ (M + 2 * L) * (|u - s| + |v - t|) := by
  obtain ⟨hx, ex⟩ := post_spec hu hv
  obtain ⟨hy, ey⟩ := post_spec hs ht
  have hp := add_nonneg hu hv
  let b := |u - s| + |v - t|
  have mass : |(u + v) - (s + t)| ≤ b := by
    rw [show u + v - (s + t) = (u - s) + (v - t) by ring]
    exact abs_add _ _
  have signed : |(u - v) - (s - t)| ≤ b := by
    rw [show u - v - (s - t) = (u - s) - (v - t) by ring]
    exact abs_sub _ _
  have dist : (u + v) * |post u v - post s t| ≤ b + b := by
    calc
      _ = |(u + v) * (post u v - post s t)| := by rw [abs_mul, abs_of_nonneg hp]
      _ = |((u - v) - (s - t)) - ((u + v) - (s + t)) * post s t| := by
        congr 1
        rw [mul_sub, ex, sub_mul, ey]
        ring
      _ ≤ _ := by
        refine (abs_sub _ _).trans (add_le_add signed ?_)
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans (by simpa using mass)
  have val : |V (post s t)| ≤ M := by
    obtain ⟨a, b'⟩ := h.bounded _ hy
    rwa [abs_of_nonneg a]
  unfold term
  rw [show (u + v) * V (post u v) - (s + t) * V (post s t) =
      ((u + v) - (s + t)) * V (post s t) + (u + v) * (V (post u v) - V (post s t)) by ring]
  refine (abs_add _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hp]
  calc
    _ ≤ b * M + (u + v) * (L * |post u v - post s t|) :=
      add_le_add (mul_le_mul mass val (abs_nonneg _) ((abs_nonneg _).trans mass))
        (mul_le_mul_of_nonneg_left (h.lip _ _ hx hy) hp)
    _ ≤ (M + 2 * L) * b := by
      linarith only [mul_le_mul_of_nonneg_left dist hL]

open scoped BigOperators
open Finset

/-- Counts of each symbol under one label, at one purchase history.
Repeated symbol values are allowed. At least one position is still unseen. -/
structure Stock (k N r : ℕ) where
  left : Fin k → ℕ
  gone : Fin k → ℕ
  live : 0 < ∑ i, left i
  size : (∑ i, left i) + (∑ i, gone i) = N
  used : (∑ i, gone i) ≤ r

variable {k N r : ℕ}

namespace Stock

/-- Joint masses include the current prior weight w of the label. -/
noncomputable def actual (a : Stock k N r) (w : ℝ) (i : Fin k) : ℝ :=
  w * (a.left i : ℝ) / ((∑ j, a.left j : ℕ) : ℝ)

noncomputable def fresh (a : Stock k N r) (w : ℝ) (i : Fin k) : ℝ :=
  w * ((a.left i : ℝ) + (a.gone i : ℝ)) / (N : ℝ)

variable (a : Stock k N r) {w : ℝ}

theorem actual_nonneg (hw : 0 ≤ w) (i : Fin k) : 0 ≤ a.actual w i :=
  div_nonneg (mul_nonneg hw (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem fresh_nonneg (hw : 0 ≤ w) (i : Fin k) : 0 ≤ a.fresh w i :=
  div_nonneg (mul_nonneg hw (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (Nat.cast_nonneg _)

theorem actual_total (w : ℝ) : (∑ i, a.actual w i) = w := by
  have hl : 0 < ((∑ i, a.left i : ℕ) : ℝ) := Nat.cast_pos.mpr a.live
  unfold actual
  rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum, mul_div_cancel_right₀ _ hl.ne']

/-- Direct comparison by removed counts. No probability of an individual
symbol appears in a denominator. -/
theorem variation (hw : 0 ≤ w) :
    (N : ℝ) * ∑ i, |a.actual w i - a.fresh w i| ≤ 2 * w * r := by
  let l := ((∑ i, a.left i : ℕ) : ℝ)
  let g := ((∑ i, a.gone i : ℕ) : ℝ)
  have hl : 0 < l := Nat.cast_pos.mpr a.live
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hn : l + g = N := by rw [← a.size]; exact (Nat.cast_add _ _).symm
  have hn' : 0 < (N : ℝ) := hn ▸ add_pos_of_pos_of_nonneg hl hg
  have hgr : g ≤ (r : ℝ) := Nat.cast_le.mpr a.used
  have one (i : Fin k) :
      (N : ℝ) * |a.actual w i - a.fresh w i| ≤
        g * a.actual w i + w * (a.gone i : ℝ) := by
    have e1 : l * a.actual w i = w * (a.left i : ℝ) :=
      mul_div_cancel₀ _ hl.ne'
    have e2 : (N : ℝ) * a.fresh w i = w * ((a.left i : ℝ) + (a.gone i : ℝ)) :=
      mul_div_cancel₀ _ hn'.ne'
    have eq : (N : ℝ) * (a.actual w i - a.fresh w i) =
        g * a.actual w i - w * (a.gone i : ℝ) := by
      rw [mul_sub, e2, ← hn, add_mul, e1]
      ring
    rw [← abs_of_pos hn', ← abs_mul, eq]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (mul_nonneg hg (a.actual_nonneg hw i)),
          abs_of_nonneg (mul_nonneg hw (Nat.cast_nonneg _))])
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => one i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    a.actual_total, ← Nat.cast_sum]
  change g * w + w * g ≤ 2 * w * r
  linarith only [mul_le_mul_of_nonneg_left hgr hw]

end Stock

/-- Expectation after seeing the symbol, for joint masses conditional
only on the pre-purchase history. -/
noncomputable def after (V : ℝ → ℝ) (a b : Fin k → ℝ) := ∑ i, term V (a i) (b i)

theorem Regular.table_error (h : Regular V M L) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hN : 0 < N) (a b : Stock k N r) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    after V (a.actual p) (b.actual (1-p)) - after V (a.fresh p) (b.fresh (1-p)) ≤
      rate M L N * r := by
  have hq := sub_nonneg.mpr hp'
  have hK : 0 ≤ M + 2 * L := by linarith
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold after rate
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (fun i _ => (le_abs_self _).trans
    (h.term_bound hL (a.actual_nonneg hp i) (b.actual_nonneg hq i)
      (a.fresh_nonneg hp i) (b.fresh_nonneg hq i)))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, div_mul_eq_mul_div, le_div_iff hn]
  have hab := add_le_add (a.variation hp) (b.variation hq)
  linarith only [mul_le_mul_of_nonneg_left hab hK]

/-- A certificate at every node. The child distribution need only realize
the actual expected post-purchase potential. Both fresh inequalities concern
the original counts and the *same* prior as the actual experiment. -/
inductive Tables (V : ℝ → ℝ) (N : ℕ) (δ : ℝ) : ℕ → Tree → Prop where
  | stop {m : ℝ} {r : ℕ} (hm : |m| ≤ 1) :
      Tables V N δ r (.stop (V m))
  | split {r : ℕ} {p : ℝ} {s t : Tree} (hp : 0 ≤ p) (hp' : p ≤ 1)
      (left : Tables V N δ r s) (right : Tables V N δ r t) :
      Tables V N δ r (.split p s t)
  | buy {k r : ℕ} {p d : ℝ} {t : Tree} (a b : Stock k N r)
      (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : 1 ≤ d)
      (realize : t.start = after V (a.actual p) (b.actual (1-p)))
      (price : after V (a.fresh p) (b.fresh (1-p)) - V (2*p-1) ≤ d)
      (slack : r = 1 → after V (a.fresh p) (b.fresh (1-p)) - V (2*p-1) ≤ d - δ)
      (next : Tables V N δ (r+1) t) :
      Tables V N δ r (.buy (V (2*p-1)) d (after V (a.fresh p) (b.fresh (1-p))) t)

variable {δ : ℝ} {tree : Tree}

theorem Regular.nonneg (h : Regular V M L) : 0 ≤ M :=
  (h.bounded 0 (by simp)).1.trans (h.bounded 0 (by simp)).2

theorem Tables.valid (cert : Tables V N δ r tree) (h : Regular V M L)
    (hL : 0 ≤ L) (hN : 0 < N) : tree.Valid M (rate M L N) δ r := by
  induction cert with
  | stop hm => exact h.bounded _ hm
  | split hp hp' _ _ hs ht => exact ⟨hp, hp', hs, ht⟩
  | @buy k r p d t a b hp hp' hd actual price slack _ ih =>
    have hm : |2*p-1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨lo, hi⟩ := h.bounded _ hm
    refine ⟨lo, hi, hd, ?_, ?_, ih⟩
    · by_cases hr : r = 1
      · simpa only [Tree.bonus, if_pos hr] using slack hr
      · simpa only [Tree.bonus, if_neg hr, sub_zero] using price
    · rw [actual]
      exact h.table_error h.nonneg hL hN a b hp hp'

/-- The two conclusions of the finite-population lemma. Neither a cut-off
on the depth nor a lower bound on outcome probabilities occurs here. -/
theorem finite_population (h : Regular V M L) (hL : 0 ≤ L) (hN : 0 < N)
    (zero : V 0 = 0) (init : tree.start = V 0) (cert : Tables V N δ 0 tree) :
    (rate M L N * M ^ 2 ≤ δ → tree.value ≤ tree.cost) ∧
    (0 ≤ δ → tree.value ≤ (1 + rate M L N * M) * tree.cost) := by
  have ok := cert.valid h hL hN
  have he : 0 ≤ rate M L N := by
    unfold rate
    exact div_nonneg (by linarith [h.nonneg]) (Nat.cast_nonneg _)
  constructor
  · intro save
    simpa only [init, zero, zero_add] using ok.exact_price h.nonneg he save
  · intro save
    simpa only [init, zero, zero_add] using ok.inflated_price h.nonneg he save

section Constants

noncomputable def margin (a : ℝ) := a ^ 4 / 15

theorem margin_pos {a : ℝ} (ha : 0 < a) : 0 < margin a :=
  div_pos (pow_pos ha _) (by norm_num)

/-- The separate sign saving in the V_i estimate, before division by 15. -/
theorem sign_saving {a b c m u : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hb : a ≤ b) (hc : 1 ≤ c) (hm : a ≤ |m|) (hu : 0 < u) (hu' : u ≤ 1) :
    a ^ 4 ≤ c * m ^ 2 * min 1 (b ^ 2 / u ^ 2) := by
  have hsq : a ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs m]
    exact pow_le_pow_left ha.le hm 2
  have hmin : a ^ 2 ≤ min 1 (b ^ 2 / u ^ 2) := by
    refine le_min ?_ ((le_div_iff (pow_pos hu 2)).mpr ?_)
    · simpa using pow_le_pow_left ha.le ha' 2
    · have hu2 : u ^ 2 ≤ 1 := by simpa using pow_le_pow_left hu.le hu' 2
      exact (mul_le_of_le_one_right (sq_nonneg a) hu2).trans (pow_le_pow_left ha.le hb 2)
  rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring]
  exact mul_le_mul (hsq.trans (le_mul_of_one_le_left (sq_nonneg m) hc))
    hmin (sq_nonneg a) (mul_nonneg (zero_le_one.trans hc) (sq_nonneg m))

/-- The common margin covers V_i, V_{-1} and the mixed cell's price gap. -/
theorem common_margin {a b m : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hb : a ≤ b) (hm : a ≤ |m|) :
    margin a ≤ a ^ 4 ∧ margin a ≤ min b |m| / a ∧ 15 ≤ 16 - margin a := by
  have h4 : a ^ 4 ≤ 1 := by simpa using pow_le_pow_left ha.le ha' 4
  have hv : 1 ≤ min b |m| / a := (le_div_iff ha).mpr (by rw [one_mul]; exact le_min hb hm)
  unfold margin
  constructor
  · linarith [pow_pos ha 4]
  constructor <;> linarith

/-- For W one saving suffices, even if every other summand is tight. -/
theorem sum_margin {ι : Type*} {I : Finset ι} {i : ι} {a d : ℝ}
    {base drift : ι → ℝ} (hi : i ∈ I)
    (budget : (∑ j ∈ I, base j) ≤ 15 * d)
    (le : ∀ j ∈ I, drift j ≤ base j)
    (gap : a ^ 4 ≤ base i - drift i) :
    (∑ j ∈ I, drift j) / 15 ≤ d - margin a := by
  have save := Finset.single_le_sum
    (f := fun j => base j - drift j) (fun j hj => sub_nonneg.mpr (le j hj)) hi
  rw [Finset.sum_sub_distrib] at save
  have total := gap.trans save
  unfold margin
  linarith only [budget, total]

/-- Exact threshold for this sufficient condition, not a necessity claim
about what a particular potential or tree requires. -/
theorem size_iff {C n : ℝ} (hn : 0 < n) (hd : 0 < δ) :
    rate C (2*C) n * C ^ 2 ≤ δ ↔ 10 * C ^ 3 / δ ≤ n := by
  rw [rate, div_mul_eq_mul_div, div_le_iff hn, div_le_iff hd]
  ring_nf

theorem exact_for_signs {C a : ℝ} (ha : 0 < a) (hN : 0 < N)
    (big : 10 * C ^ 3 / margin a ≤ (N : ℝ)) (h : Regular V C (2*C))
    (zero : V 0 = 0) (init : tree.start = V 0) (cert : Tables V N (margin a) 0 tree) :
    tree.value ≤ tree.cost := by
  have hL : 0 ≤ 2*C := by linarith [h.nonneg]
  exact (finite_population h hL hN zero init cert).1
    ((size_iff (Nat.cast_pos.mpr hN) (margin_pos ha)).mpr big)

/-- The separate two-letter family. -/
theorem two_letter_rate {x : ℝ} (hx : 0 < x) :
    rate (4*x^4) (4*x^4) (4*x^15) * (4*x^4) = 24 / x^7 := by
  have hn : 0 < 4*x^15 := mul_pos (by norm_num) (pow_pos hx _)
  rw [rate, div_mul_eq_mul_div, div_eq_div_iff hn.ne' (pow_pos hx 7).ne']
  ring

theorem two_letter_price {x P : ℝ} (hx : 0 < x) (size : (N : ℝ) = 4*x^15)
    (h : Regular V (4*x^4) (4*x^4)) (zero : V 0 = 0) (init : tree.start = V 0)
    (cert : Tables V N 0 0 tree) (target : 2*(x-1) ≤ tree.value) (budget : tree.cost ≤ P) :
    2*(x-1) ≤ (1 + 24 / x^7) * P := by
  have hn : 0 < (N : ℝ) := by rw [size]; exact mul_pos (by norm_num) (pow_pos hx _)
  have bound := (finite_population h h.nonneg (Nat.cast_pos.mp hn) zero init cert).2 le_rfl
  rw [size, two_letter_rate hx] at bound
  have coeff : 0 ≤ 1 + 24 / x^7 :=
    add_nonneg zero_le_one (div_nonneg (by norm_num) (pow_pos hx _).le)
  exact (target.trans bound).trans (mul_le_mul_of_nonneg_left budget coeff)

end Constants

end Estimates

namespace ThreeCells

/-!
A positive fresh saving need not pay for depletion. Under X = +1 the
table is ++-, under X = -1 it is +--. Buy two distinct positions for one
each. At the second draw, name the symbol agreeing with the first one 0.
-/

def V (x : ℝ) : ℝ := 9 * x ^ 2

theorem regular : Regular V 9 18 := by
  constructor
  · intro x hx
    have h : x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa using pow_le_pow_left (abs_nonneg _) hx 2
    unfold V
    constructor <;> linarith [sq_nonneg x]
  · intro x y hx hy
    have h : |x + y| ≤ 2 := (abs_add _ _).trans (by linarith)
    unfold V
    rw [show 9 * x ^ 2 - 9 * y ^ 2 = 9 * ((x + y) * (x - y)) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
    linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg (x - y))]

def row (x y r : ℕ) (live : 0 < x + y) (size : x + y + r = 3) : Stock 2 3 r where
  left i := if i = 0 then x else y
  gone i := if i = 0 then r else 0
  live := by simpa [Fin.sum_univ_two] using live
  size := by simpa [Fin.sum_univ_two] using size
  used := by simp [Fin.sum_univ_two]

def majority := row 2 1 0 (by decide) (by decide)
def minority := row 1 2 0 (by decide) (by decide)
def evenRow := row 1 1 1 (by decide) (by decide)
def opposite := row 0 2 1 (by decide) (by decide)

noncomputable def draw {r : ℕ} (a b : Stock 2 3 r) (p : ℝ) (t : Tree) : Tree :=
  .buy (V (2*p-1)) 1 (after V (a.fresh p) (b.fresh (1-p))) t

noncomputable def finish (m : ℝ) : Tree :=
  .split (1/3) (.stop (V m)) (.stop (V 0))

noncomputable def plus := draw evenRow opposite (2/3) (finish 1)
noncomputable def minus := draw opposite evenRow (1/3) (finish (-1))
noncomputable def sample := draw majority minority (1/2) (.split (1/2) plus minus)

theorem finish_ok {m : ℝ} (hm : |m| ≤ 1) : Tables V 3 (1/5) 2 (finish m) :=
  .split (by norm_num) (by norm_num) (.stop hm) (.stop (by norm_num))

theorem plus_ok : Tables V 3 (1/5) 1 plus := by
  refine Tables.buy evenRow opposite (by norm_num) (by norm_num) le_rfl ?_ ?_ ?_
    (finish_ok (by norm_num))
  all_goals norm_num [finish, Tree.start, mix, after, term, post, V, Stock.actual,
    Stock.fresh, evenRow, opposite, row, Fin.sum_univ_two]

theorem minus_ok : Tables V 3 (1/5) 1 minus := by
  refine Tables.buy opposite evenRow (by norm_num) (by norm_num) le_rfl ?_ ?_ ?_
    (finish_ok (by norm_num))
  all_goals norm_num [finish, Tree.start, mix, after, term, post, V, Stock.actual,
    Stock.fresh, evenRow, opposite, row, Fin.sum_univ_two]

theorem sample_ok : Tables V 3 (1/5) 0 sample := by
  refine Tables.buy majority minority (by norm_num) (by norm_num) le_rfl ?_ ?_ ?_
    (.split (by norm_num) (by norm_num) plus_ok minus_ok)
  all_goals norm_num [plus, minus, draw, Tree.start, mix, after, term, post, V,
    Stock.actual, Stock.fresh, majority, minority, row, Fin.sum_univ_two]

theorem positive_margin_fails :
    Regular V 9 18 ∧ V 0 = 0 ∧ sample.start = V 0 ∧ Tables V 3 (1/5) 0 sample ∧
    (0 : ℝ) < 1/5 ∧ (1 : ℝ)/5 < rate 9 18 3 * 9^2 ∧
    sample.value = 3 ∧ sample.cost = 2 ∧ sample.cost < sample.value := by
  refine ⟨regular, ?_, ?_, sample_ok, ?_⟩
  all_goals norm_num [sample, plus, minus, finish, draw, Tree.start, Tree.value, Tree.cost,
    Tree.expect, V, mix, rate]

end ThreeCells

#print axioms Tree.pair_identity
#print axioms Tree.pair_bounds
#print axioms Tree.pairs_le_second
#print axioms Tree.Valid.pruned
#print axioms Tree.Valid.score_prune
#print axioms Tree.Valid.drift_from
#print axioms Tree.Valid.total_drift
#print axioms Tree.Valid.residual
#print axioms Tree.Valid.exact_price
#print axioms Tree.Valid.inflated_price
#print axioms Tree.root_only_fails
#print axioms Regular.term_bound
#print axioms Stock.variation
#print axioms Regular.table_error
#print axioms Tables.valid
#print axioms finite_population
#print axioms sign_saving
#print axioms common_margin
#print axioms sum_margin
#print axioms size_iff
#print axioms exact_for_signs
#print axioms two_letter_rate
#print axioms two_letter_price
#print axioms ThreeCells.positive_margin_fails

end MkPop
