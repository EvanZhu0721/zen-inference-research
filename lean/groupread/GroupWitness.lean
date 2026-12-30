import Mathlib.Topology.Instances.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A three-bit witness for a stopped experiment

A record selects the first auxiliary query.  We verify the decision tree on
every input before assigning any probabilities to its paths.  All expectations
are finite sums.  The experiment and the exact evaluation are separate paid
operations, so restarting the latter requires no extension property.
-/

noncomputable section

open Finset
open scoped Classical

namespace GroupWitness

variable {U R α : Type*}

/-- A probability law with explicit masses, including any zero entries. -/
@[ext] structure Law (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace Law

variable [Fintype α]

def mean (μ : Law α) (f : α → ℝ) : ℝ := ∑ a, μ.mass a * f a

theorem mean_const (μ : Law α) (c : ℝ) : μ.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, μ.total, one_mul]

theorem mean_add (μ : Law α) (f g : α → ℝ) :
    μ.mean (fun a => f a + g a) = μ.mean f + μ.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (μ : Law α) (f g : α → ℝ) :
    μ.mean (fun a => f a - g a) = μ.mean f - μ.mean g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_scale (μ : Law α) (c : ℝ) (f : α → ℝ) :
    μ.mean (fun a => c * f a) = c * μ.mean f := by
  simp only [mean, mul_sum, mul_left_comm c]

theorem mean_mono (μ : Law α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    μ.mean f ≤ μ.mean g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (μ.nonneg a)

theorem mean_nonneg (μ : Law α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ μ.mean f :=
  sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) (h a)

def point (a : α) : Law α where
  mass b := if b = a then 1 else 0
  nonneg b := by by_cases h : b = a <;> simp [h]
  total := by simp

theorem mean_point (a : α) (f : α → ℝ) : (point a).mean f = f a := by
  simp [point, mean]

/-- The second component has weight t. -/
def mix (μ ν : Law α) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : Law α where
  mass a := (1 - t) * μ.mass a + t * ν.mass a
  nonneg a := add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (μ.nonneg a))
    (mul_nonneg ht (ν.nonneg a))
  total := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, μ.total, ν.total]; ring

theorem mean_mix (μ ν : Law α) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (f : α → ℝ) :
    (μ.mix ν t ht ht').mean f = (1 - t) * μ.mean f + t * ν.mean f := by
  simp only [mean, mix, add_mul, mul_assoc, sum_add_distrib, mul_sum]

variable [Fintype R]

/-- The full record law, including records never reached. -/
def push (μ : Law α) (s : α → R) : Law R where
  mass r := ∑ a, if s a = r then μ.mass a else 0
  nonneg r := sum_nonneg fun a _ => by split; exact μ.nonneg a; exact le_rfl
  total := by rw [sum_comm]; simpa using μ.total

theorem mean_push (μ : Law α) (s : α → R) (f : R → ℝ) :
    (μ.push s).mean f = μ.mean (fun a => f (s a)) := by
  simp only [mean, push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem nonempty (μ : Law α) : (univ : Finset α).Nonempty := by
  by_contra h
  have ht := μ.total
  rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at ht
  exact zero_ne_one ht

end Law

def flag (b : Bool) : ℝ := if b then 1 else 0

section Variation

variable [Fintype R] (μ ν : Law R)

def prob (E : R → Bool) : ℝ := μ.mean fun r => flag (E r)

def tv : ℝ := (∑ r, |μ.mass r - ν.mass r|) / 2

/-- Ties go to the first law. -/
def bestEvent (r : R) : Bool := decide (ν.mass r ≤ μ.mass r)

theorem tv_eq_one_sub_overlap :
    tv μ ν = 1 - ∑ r, min (μ.mass r) (ν.mass r) := by
  have h : (∑ r, |μ.mass r - ν.mass r|) =
      ∑ r, (μ.mass r + ν.mass r - 2 * min (μ.mass r) (ν.mass r)) := by
    refine sum_congr rfl fun r _ => ?_
    rcases le_total (μ.mass r) (ν.mass r) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [tv, h, sum_sub_distrib, sum_add_distrib, ← mul_sum, μ.total, ν.total]
  ring

private theorem signed_sum (E : R → Bool) :
    (∑ r, (2 * flag (E r) - 1) * (μ.mass r - ν.mass r)) =
      2 * (prob μ E - prob ν E) := by
  calc
    _ = ∑ r, (2 * (μ.mass r * flag (E r) - ν.mass r * flag (E r)) -
        (μ.mass r - ν.mass r)) := sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, μ.total, ν.total]
      simp [prob, Law.mean]

theorem prob_gap_le_tv (E : R → Bool) :
    |prob μ E - prob ν E| ≤ tv μ ν := by
  have h := abs_sum_le_sum_abs
    (fun r => (2 * flag (E r) - 1) * (μ.mass r - ν.mass r)) univ
  rw [signed_sum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  have he : ∀ r, |(2 * flag (E r) - 1) * (μ.mass r - ν.mass r)| =
      |μ.mass r - ν.mass r| := by
    intro r
    rw [abs_mul]
    cases E r <;> norm_num [flag]
  simp only [he] at h
  unfold tv
  linarith

theorem bestEvent_attains :
    prob μ (bestEvent μ ν) - prob ν (bestEvent μ ν) = tv μ ν := by
  have h := signed_sum μ ν (bestEvent μ ν)
  have he : ∀ r, (2 * flag (bestEvent μ ν r) - 1) * (μ.mass r - ν.mass r) =
      |μ.mass r - ν.mass r| := by
    intro r
    by_cases hr : ν.mass r ≤ μ.mass r
    · rw [abs_of_nonneg (sub_nonneg.mpr hr)]
      norm_num [flag, bestEvent, hr]
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hr))]
      norm_num [flag, bestEvent, hr]
  simp only [he] at h
  unfold tv
  linarith

end Variation

/-! ## Prices and physical access -/

/-- The label prior and the proposed direct price. -/
structure Rates where
  p : ℝ
  c : ℝ
  p_pos : 0 < p
  p_lt : p < 1
  c_pos : 0 < c

namespace Rates

variable (t : Rates)

def Q : ℝ := t.c / (t.p * (1 - t.p))

/-- The surcharge for reading B instead of A. -/
def d : ℝ := t.p * t.Q

def ε (N : ℝ) : ℝ := t.Q / (N + t.d)

theorem Q_pos : 0 < t.Q :=
  div_pos t.c_pos (mul_pos t.p_pos (sub_pos.mpr t.p_lt))

theorem d_pos : 0 < t.d := mul_pos t.p_pos t.Q_pos

theorem balance : (1 - t.p) * t.d = t.c := by
  rw [d, ← mul_assoc, mul_comm (1 - t.p), Q, mul_div_cancel₀]
  exact (mul_pos t.p_pos (sub_pos.mpr t.p_lt)).ne'

variable {N : ℝ}

theorem ε_range (hN : t.Q ≤ N) : 0 < t.ε N ∧ t.ε N < 1 := by
  have hn := lt_of_lt_of_le t.Q_pos hN
  have hb := add_pos hn t.d_pos
  exact ⟨div_pos t.Q_pos hb, (div_lt_one hb).mpr (lt_of_le_of_lt hN
    (lt_add_of_pos_right _ t.d_pos))⟩

theorem ε_cancel (hN : t.Q ≤ N) : t.ε N * (N + t.d) = t.Q :=
  div_mul_cancel₀ _ (add_pos (lt_of_lt_of_le t.Q_pos hN) t.d_pos).ne'

end Rates

/-- Auxiliary coordinates in the order A, B, H. -/
abbrev Bits := Bool × Bool × Bool

inductive Bit where
  | A | B | H

def Bit.read (y : Bits) : Bit → Bool
  | .A => y.1
  | .B => y.2.1
  | .H => y.2.2

def Bit.price (t : Rates) (N : ℝ) : Bit → ℝ
  | .A => N
  | .B => N + t.d
  | .H => 2 * t.Q

theorem Bit.price_pos (t : Rates) {N : ℝ} (hN : t.Q ≤ N) (i : Bit) :
    0 < i.price t N := by
  have hn := lt_of_lt_of_le t.Q_pos hN
  cases i
  · exact hn
  · exact add_pos hn t.d_pos
  · exact mul_pos (by norm_num) t.Q_pos

/-- Two available physical operations. Their costs may vary with the input.
The stopped record is the only result returned by the first operation. -/
structure Block (U R : Type*) where
  label : U → Bool
  record : U → R
  stopCost : U → ℝ
  evaluate : U → Bool
  evalCost : U → ℝ
  exact_eval : ∀ u, evaluate u = label u
  stop_nonneg : ∀ u, 0 ≤ stopCost u
  eval_nonneg : ∀ u, 0 ≤ evalCost u

/-- A continuation can depend only on the answer to its query. -/
inductive Tree (R : Type*) where
  | done (answer : Bool)
  | stop (next : R → Tree R)
  | solve (next : Bool → Tree R)
  | ask (i : Bit) (next : Bool → Tree R)

structure Outcome where
  answer : Bool
  bill : ℝ

def Outcome.pay (c : ℝ) (o : Outcome) : Outcome := ⟨o.answer, c + o.bill⟩

def run (b : Block U R) (t : Rates) (N : ℝ) (u : U) (y : Bits) : Tree R → Outcome
  | .done a => ⟨a, 0⟩
  | .stop k => Outcome.pay (b.stopCost u) (run b t N u y (k (b.record u)))
  | .solve k => Outcome.pay (b.evalCost u) (run b t N u y (k (b.evaluate u)))
  | .ask i k => Outcome.pay (i.price t N) (run b t N u y (k (i.read y)))

def target (x : Bool) (y : Bits) : Bool := y.1 && y.2.1 && (x || y.2.2)

open Tree in
/-- On the event, a failed A query ends the computation. After a successful
A query, pay for a fresh evaluation and H before deciding whether to buy B.
Off the event, B is tested first, with a complete fallback on B = 1. -/
def strategy (E : R → Bool) : Tree R :=
  stop fun r =>
    if E r then
      ask .A fun a =>
        if a then solve fun x => ask .H fun h =>
          if x || h then ask .B done else done false
        else done false
    else
      ask .B fun b =>
        if b then ask .A fun a =>
          if a then solve fun x => ask .H fun h => done (x || h)
          else done false
        else done false

/-- Correctness includes inputs outside both the block and auxiliary supports. -/
theorem strategy_correct (b : Block U R) (t : Rates) (N : ℝ)
    (E : R → Bool) (u : U) (y : Bits) :
    (run b t N u y (strategy E)).answer = target (b.label u) y := by
  obtain ⟨a, v, h⟩ := y
  cases he : E (b.record u) <;> cases a <;> cases v <;>
    simp [strategy, run, he, Bit.read, Outcome.pay, target, b.exact_eval] <;>
    split <;> simp_all [run, Outcome.pay, Bit.read]

/-! ## The priced paths -/

def common : Bits := (false, false, true)
def rare : Bits := (true, false, false)

/-- The auxiliary law on all eight rows, with mass on exactly two. -/
def Rates.rows (t : Rates) {N : ℝ} (hN : t.Q ≤ N) : Law Bits :=
  (Law.point common).mix (Law.point rare) (t.ε N)
    (t.ε_range hN).1.le (t.ε_range hN).2.le

namespace Block

variable (b : Block U R) (t : Rates) (N : ℝ) (E : R → Bool) (u : U)

/-- The cost of evaluating from scratch and then buying H. -/
def completion : ℝ := b.evalCost u + 2 * t.Q

def extra : ℝ := flag (E (b.record u)) * b.completion t u

theorem common_bill :
    (run b t N u common (strategy E)).bill =
      b.stopCost u + (N + t.d) - t.d * flag (E (b.record u)) := by
  cases he : E (b.record u) <;>
    simp [strategy, run, common, Bit.price, Bit.read, Outcome.pay, flag, he]
  ring

/-- Relative to the common row, the rare row adds one completion on E,
and one B query precisely when both E and the true label hold. -/
theorem rare_bill :
    (run b t N u rare (strategy E)).bill =
      (run b t N u common (strategy E)).bill + b.extra t E u +
        (N + t.d) * (flag (b.label u) * flag (E (b.record u))) := by
  rw [b.common_bill]
  cases he : E (b.record u) <;> cases hx : b.label u <;>
    simp [strategy, run, rare, Bit.price, Bit.read, Outcome.pay, flag, he, b.exact_eval,
      hx, extra, completion] <;> ring

/-- Sum over the auxiliary law at a fixed physical input. -/
theorem row_mean {N : ℝ} (hN : t.Q ≤ N) :
    (t.rows hN).mean (fun y => (run b t N u y (strategy E)).bill) =
      b.stopCost u + (N + t.d) - t.d * flag (E (b.record u)) +
        t.Q * (flag (b.label u) * flag (E (b.record u))) +
        t.ε N * b.extra t E u := by
  rw [Rates.rows, Law.mean_mix, Law.mean_point, Law.mean_point, b.rare_bill, b.common_bill]
  rw [← t.ε_cancel hN]
  ring

end Block

/-! ## Averaging over physical inputs -/

variable [Fintype U]

/-- Each conditional law is supported on its label fiber. Points in that
fiber may have zero mass. -/
structure Model (U R : Type*) [Fintype U] where
  block : Block U R
  fiber : Bool → Law U
  support : ∀ x u, block.label u ≠ x → (fiber x).mass u = 0

namespace Model

variable (m : Model U R) (t : Rates)

def prior : Law U := (m.fiber false).mix (m.fiber true) t.p t.p_pos.le t.p_lt.le

/-- The complete product sum over the prior and an independent auxiliary law. -/
def spend (N : ℝ) (π : Law Bits) (T : Tree R) : ℝ :=
  (m.prior t).mean fun u => π.mean fun y => (run m.block t N u y T).bill

def stoppedMean : ℝ := (m.prior t).mean m.block.stopCost

/-- Expected extra payment conditional on the rare row, excluding B. -/
def overhead (E : R → Bool) : ℝ := (m.prior t).mean (m.block.extra t E)

theorem stoppedMean_formula :
    m.stoppedMean t =
      (1 - t.p) * (m.fiber false).mean m.block.stopCost +
      t.p * (m.fiber true).mean m.block.stopCost := by
  rw [stoppedMean, prior, Law.mean_mix]

theorem fiber_label (x : Bool) (f : U → ℝ) :
    (m.fiber x).mean (fun u => flag (m.block.label u) * f u) =
      flag x * (m.fiber x).mean f := by
  rw [← Law.mean_scale]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : m.block.label u = x
  · simp [h]
  · simp [m.support x u h]

variable [Fintype R]

def records (x : Bool) : Law R := (m.fiber x).push m.block.record

def variation : ℝ := tv (m.records false) (m.records true)

def event : R → Bool := bestEvent (m.records false) (m.records true)

def witness : Tree R := strategy m.event

theorem witness_correct (N : ℝ) (u : U) (y : Bits) :
    (run m.block t N u y m.witness).answer = target (m.block.label u) y :=
  strategy_correct _ _ _ _ _ _

theorem event_attains :
    prob (m.records false) m.event - prob (m.records true) m.event = m.variation :=
  bestEvent_attains _ _

theorem event_mean (E : R → Bool) :
    (m.prior t).mean (fun u => flag (E (m.block.record u))) =
      (1 - t.p) * prob (m.records false) E + t.p * prob (m.records true) E := by
  rw [prior, Law.mean_mix]
  simp only [prob, records, Law.mean_push]

/-- Only label one pays for B after A on the rare row. -/
theorem label_event_mean (E : R → Bool) :
    (m.prior t).mean (fun u => flag (m.block.label u) * flag (E (m.block.record u))) =
      t.p * prob (m.records true) E := by
  rw [prior, Law.mean_mix, m.fiber_label, m.fiber_label]
  simp [flag, prob, records, Law.mean_push]

/-- The full bill for any choice of event. The final term retains the
dependence between the event and the input-dependent completion cost. -/
theorem spend_formula {N : ℝ} (hN : t.Q ≤ N) (E : R → Bool) :
    m.spend t N (t.rows hN) (strategy E) =
      N + t.d - (t.c * (prob (m.records false) E - prob (m.records true) E) -
        m.stoppedMean t) + t.ε N * m.overhead t E := by
  unfold spend
  simp only [m.block.row_mean t E _ hN]
  rw [Law.mean_add, Law.mean_add, Law.mean_sub, Law.mean_add, Law.mean_const,
    Law.mean_scale, Law.mean_scale, Law.mean_scale, m.event_mean, m.label_event_mean]
  unfold stoppedMean overhead
  rw [← t.balance, Rates.d]
  ring

/-- The exact cost of the event attaining total variation. -/
theorem witness_spend {N : ℝ} (hN : t.Q ≤ N) :
    m.spend t N (t.rows hN) m.witness =
      N + t.d - (t.c * m.variation - m.stoppedMean t) + t.ε N * m.overhead t m.event := by
  rw [witness, m.spend_formula, m.event_attains]

/-- A uniform bound independent of N, taken over every physical input. -/
def cap : ℝ :=
  univ.sup' (m.fiber false).nonempty (m.block.completion t)

theorem completion_range (u : U) :
    0 ≤ m.block.completion t u ∧ m.block.completion t u ≤ m.cap t :=
  ⟨add_nonneg (m.block.eval_nonneg u) (mul_nonneg (by norm_num) t.Q_pos.le),
    le_sup' (m.block.completion t) (mem_univ u)⟩

theorem overhead_range (E : R → Bool) :
    0 ≤ m.overhead t E ∧ m.overhead t E ≤ m.cap t := by
  have h (u : U) : 0 ≤ m.block.extra t E u ∧ m.block.extra t E u ≤ m.cap t := by
    obtain ⟨h₀, h₁⟩ := m.completion_range t u
    cases he : E (m.block.record u) <;>
      simp [Block.extra, flag, he, h₀, h₁, h₀.trans h₁]
  refine ⟨Law.mean_nonneg _ (fun u => (h u).1), ?_⟩
  exact ((m.prior t).mean_mono (g := fun _ => m.cap t) (fun u => (h u).2)).trans_eq
    ((m.prior t).mean_const _)

theorem witness_spend_le {N : ℝ} (hN : t.Q ≤ N) :
    m.spend t N (t.rows hN) m.witness ≤
      N + t.d - (t.c * m.variation - m.stoppedMean t) + t.ε N * m.cap t := by
  rw [m.witness_spend]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left (m.overhead_range t m.event).2 (t.ε_range hN).1.le) _

/-- The only direct-machine input to the saving bound is the direct price. -/
theorem saving_ge {N L : ℝ} (hN : t.Q ≤ N) (hL : L = N + t.d) :
    t.c * m.variation - m.stoppedMean t - t.ε N * m.cap t ≤
      L - m.spend t N (t.rows hN) m.witness := by
  linarith only [hL, m.witness_spend_le t hN]

end Model

open Filter Topology

/-- Applies both to the uniform cap and to the exact expected overhead. -/
theorem Rates.residual_tendsto (t : Rates) (J : ℝ) :
    Tendsto (fun N => t.ε N * J) atTop (𝓝 0) := by
  have hd : Tendsto (fun N : ℝ => N + t.d) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hq : Tendsto (fun N : ℝ => t.ε N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  simpa only [zero_mul] using hq.mul_const J

namespace Model

variable [Fintype R] (m : Model U R) (t : Rates)

/-- Every sufficiently large price realizes the prescribed saving to within
any positive tolerance, using the same pointwise correct tree. -/
theorem witness_approaches {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ hN : t.Q ≤ N,
      |(N + t.d - m.spend t N (t.rows hN) m.witness) -
        (t.c * m.variation - m.stoppedMean t)| < δ := by
  have h := t.residual_tendsto (m.overhead t m.event)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hδ))
  refine ⟨max K t.Q, fun N hn => ?_⟩
  obtain ⟨hk, hN⟩ := max_le_iff.mp hn
  refine ⟨hN, ?_⟩
  rw [m.witness_spend, show ∀ a b c : ℝ, a - (a - b + c) - b = -c from
    fun a b c => by ring, abs_neg, abs_of_nonneg (mul_nonneg
      (t.ε_range hN).1.le (m.overhead_range t m.event).1)]
  exact hK N hk

/-- A finite-price caution. If both record laws coincide, assigning all
ties to the event attains TV yet costs strictly more than testing B first. -/
theorem ties_can_cost_more {N : ℝ} (hN : t.Q ≤ N)
    (heq : m.records false = m.records true) :
    m.spend t N (t.rows hN) (strategy (fun _ => false)) <
      m.spend t N (t.rows hN) m.witness := by
  have hall (r : R) : m.event r = true := by
    simp [event, bestEvent, heq]
  have hzero : m.overhead t (fun _ => false) = 0 := by
    unfold overhead Block.extra
    simp [flag, Law.mean_const]
  have hpos : 0 < m.overhead t m.event := by
    have hlow : 2 * t.Q ≤ m.overhead t m.event := by
      convert (m.prior t).mean_mono (f := fun _ => 2 * t.Q)
        (g := m.block.extra t m.event) (fun u => ?_) using 1
      · rw [Law.mean_const]
      · simp [Block.extra, Block.completion, hall, flag, m.block.eval_nonneg u]
    exact lt_of_lt_of_le (mul_pos (by norm_num) t.Q_pos) hlow
  rw [witness, m.spend_formula, m.spend_formula, heq, hzero, mul_zero, add_zero,
    sub_self, sub_self]
  exact lt_add_of_pos_right _ (mul_pos (t.ε_range hN).1 hpos)

end Model

/-- An empty stopped experiment on a single physical bit. Full evaluation
reads that bit for the direct price. -/
def emptyStop (t : Rates) : Model Bool Unit where
  block := {
    label := id
    record := fun _ => ()
    stopCost := fun _ => 0
    evaluate := id
    evalCost := fun _ => t.c
    exact_eval := fun _ => rfl
    stop_nonneg := fun _ => le_rfl
    eval_nonneg := fun _ => t.c_pos.le }
  fiber := Law.point
  support := by
    intro x u h
    change u ≠ x at h
    simp [Law.point, h]

/-- The strict comparison is realized for every admissible set of prices. -/
theorem emptyStop_strict (t : Rates) {N : ℝ} (hN : t.Q ≤ N) :
    (emptyStop t).spend t N (t.rows hN) (strategy (fun _ => false)) <
      (emptyStop t).spend t N (t.rows hN) (emptyStop t).witness := by
  apply Model.ties_can_cost_more _ _ hN
  apply Law.ext
  funext r
  cases r
  simp [Model.records, emptyStop, Law.push, Law.point]

/-! ## Full support at fixed prices

One strict inequality on the two priced rows survives a common perturbation
for every competing nonnegative bill. This avoids a continuity assumption
about the optimum over direct algorithms.
-/

namespace Law

variable [Fintype α]

theorem mean_swap (μ : Law α) (ν : Law U) (f : α → U → ℝ) :
    μ.mean (fun a => ν.mean (f a)) = ν.mean (fun u => μ.mean (fun a => f a u)) := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The perturbation is chosen before the competitor. Only its cost on the
original law and nonnegativity on the added rows are needed. -/
theorem mix_preserves_gap (μ σ : Law α) (hσ : ∀ a, 0 < σ.mass a)
    (k : α → ℝ) {L z : ℝ} (hgap : z < L - μ.mean k) :
    ∃ π : Law α, (∀ a, 0 < π.mass a) ∧
      ∀ f : α → ℝ, (∀ a, 0 ≤ f a) → L ≤ μ.mean f → z < π.mean f - π.mean k := by
  let w := L - μ.mean k + σ.mean k
  have hw : 0 < |w| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg w) zero_lt_one
  obtain ⟨r, hr, hu⟩ := exists_between (lt_min zero_lt_one (div_pos (sub_pos.mpr hgap) hw))
  obtain ⟨hr₁, hr₂⟩ := lt_min_iff.mp hu
  have hloss : r * w < L - μ.mean k - z := by
    have hlt : w < |w| + 1 := lt_add_of_le_of_pos (le_abs_self w) zero_lt_one
    exact (mul_lt_mul_of_pos_left hlt hr).trans ((lt_div_iff hw).mp hr₂)
  refine ⟨μ.mix σ r hr.le hr₁.le, fun a => ?_, fun f hf hL => ?_⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr₁.le) (μ.nonneg a))
      (mul_pos hr (hσ a))
  · rw [mean_mix, mean_mix]
    have ha := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hr₁.le)
    have hb := mul_nonneg hr.le (σ.mean_nonneg hf)
    dsimp [w] at hloss
    linarith only [ha, hb, hloss]

end Law

def uniformBits : Law Bits where
  mass _ := 1 / 8
  nonneg _ := by norm_num
  total := by norm_num [Bits, card_univ, Fintype.card_prod]

/-- Fix a large price first and then give all eight rows positive mass.
A competitor f gives the conditional expected direct cost at each row.
The sole comparison premise concerns the original two-row pricing law. -/
theorem Model.full_support [Fintype R] (m : Model U R) (t : Rates)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℝ) (hN : t.Q ≤ N) (π : Law Bits), (∀ y, 0 < π.mass y) ∧
      ∀ f : Bits → ℝ, (∀ y, 0 ≤ f y) → N + t.d ≤ (t.rows hN).mean f →
        t.c * m.variation - m.stoppedMean t - δ <
          π.mean f - m.spend t N π m.witness := by
  obtain ⟨N, h⟩ := m.witness_approaches t hδ
  obtain ⟨hN, hnear⟩ := h N le_rfl
  let k := fun y => (m.prior t).mean fun u => (run m.block t N u y m.witness).bill
  have hswap (π : Law Bits) : m.spend t N π m.witness = π.mean k :=
    Law.mean_swap _ _ (fun u y => (run m.block t N u y m.witness).bill)
  rw [hswap] at hnear
  have hgap : t.c * m.variation - m.stoppedMean t - δ < N + t.d - (t.rows hN).mean k := by
    linarith only [(abs_lt.mp hnear).1]
  obtain ⟨π, hπ, hb⟩ := (t.rows hN).mix_preserves_gap uniformBits
    (fun _ => by norm_num [uniformBits]) k hgap
  refine ⟨N, hN, π, hπ, ?_⟩
  rw [hswap]
  exact hb

end GroupWitness

#print axioms GroupWitness.tv_eq_one_sub_overlap
#print axioms GroupWitness.prob_gap_le_tv
#print axioms GroupWitness.bestEvent_attains
#print axioms GroupWitness.Bit.price_pos
#print axioms GroupWitness.strategy_correct
#print axioms GroupWitness.Block.row_mean
#print axioms GroupWitness.Model.witness_correct
#print axioms GroupWitness.Model.event_attains
#print axioms GroupWitness.Model.spend_formula
#print axioms GroupWitness.Model.witness_spend
#print axioms GroupWitness.Model.witness_spend_le
#print axioms GroupWitness.Model.saving_ge
#print axioms GroupWitness.Rates.residual_tendsto
#print axioms GroupWitness.Model.witness_approaches
#print axioms GroupWitness.Model.ties_can_cost_more
#print axioms GroupWitness.emptyStop_strict
#print axioms GroupWitness.Model.full_support
