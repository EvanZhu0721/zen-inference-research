import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two iid auxiliary bits, physical side of (2) in `review/grpdual/two.md`.

A block tree sees only paid probe replies. A program can alternate block
trees and paid bit reads. Its result and bill come from the same run.
The label is consulted in the specification and in proofs, never as a
free operation of the program.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace TwoPhysical

/-- A finite law. Zero weights are allowed. -/
structure Law (U : Type) [Fintype U] where
  mass : U → ℝ
  nonneg : ∀ u, 0 ≤ mass u
  total : ∑ u, mass u = 1

variable {U R : Type} [Fintype U]

namespace Law

variable (μ : Law U)

def mean (f : U → ℝ) : ℝ := ∑ u, μ.mass u * f u

theorem mean_const (k : ℝ) : μ.mean (fun _ => k) = k := by
  rw [mean, ← sum_mul, μ.total, one_mul]

theorem mean_add (f g : U → ℝ) :
    μ.mean (fun u => f u + g u) = μ.mean f + μ.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (f g : U → ℝ) :
    μ.mean (fun u => f u - g u) = μ.mean f - μ.mean g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_scale (k : ℝ) (f : U → ℝ) :
    μ.mean (fun u => k * f u) = k * μ.mean f := by
  rw [mean, mean, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mean_congr {f g : U → ℝ} (h : ∀ u, μ.mass u ≠ 0 → f u = g u) :
    μ.mean f = μ.mean g := by
  apply sum_congr rfl
  intro u _
  by_cases hu : μ.mass u = 0
  · simp only [hu, zero_mul]
  · rw [h u hu]

theorem mean_mono {f g : U → ℝ} (h : ∀ u, f u ≤ g u) :
    μ.mean f ≤ μ.mean g :=
  sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (μ.nonneg u)

theorem mean_nonneg {f : U → ℝ} (h : ∀ u, 0 ≤ f u) : 0 ≤ μ.mean f :=
  sum_nonneg fun u _ => mul_nonneg (μ.nonneg u) (h u)

/-- The record type can be infinite. Only the image of the finite input
domain enters the half-L1 sum. -/
def push (f : U → R) (r : R) : ℝ := ∑ u, if f u = r then μ.mass u else 0

theorem push_mean (f : U → R) (g : R → ℝ) :
    μ.mean (fun u => g (f u)) = ∑ r ∈ univ.image f, μ.push f r * g r := by
  simp only [push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_ite_eq, if_pos (mem_image_of_mem f (mem_univ u))]

theorem push_total (f : U → R) : ∑ r ∈ univ.image f, μ.push f r = 1 := by
  simpa only [mul_one, mean_const] using (μ.push_mean f (fun _ => 1)).symm

end Law

def mark (b : Bool) : ℝ := if b then 1 else 0

def prob (μ : Law U) (f : U → R) (E : R → Bool) : ℝ :=
  μ.mean (fun u => mark (E (f u)))

def tv (μ ν : Law U) (f : U → R) : ℝ :=
  (∑ r ∈ univ.image f, |μ.push f r - ν.push f r|) / 2

/-- Positive part of the signed difference, with ties sent to the A-first side. -/
def witness (μ ν : Law U) (f : U → R) (r : R) : Bool :=
  if ν.push f r ≤ μ.push f r then true else false

theorem witness_gap (μ ν : Law U) (f : U → R) :
    prob μ f (witness μ ν f) - prob ν f (witness μ ν f) = tv μ ν f := by
  let E := witness μ ν f
  have point (r : R) :
      μ.push f r * mark (E r) - ν.push f r * mark (E r) =
        (|μ.push f r - ν.push f r| + (μ.push f r - ν.push f r)) / 2 := by
    by_cases h : ν.push f r ≤ μ.push f r
    · simp [E, witness, mark, h, abs_of_nonneg (sub_nonneg.mpr h)]
    · simp [E, witness, mark, h, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
  unfold prob
  rw [μ.push_mean f (fun r => mark (E r)), ν.push_mean f (fun r => mark (E r)),
      ← sum_sub_distrib]
  simp_rw [point]
  rw [← sum_div, sum_add_distrib, sum_sub_distrib, μ.push_total, ν.push_total,
      sub_self, add_zero]
  rfl

/-- Any record event is bounded by the one constructed above. -/
theorem event_le_tv (μ ν : Law U) (f : U → R) (E : R → Bool) :
    prob μ f E - prob ν f E ≤ tv μ ν f := by
  rw [← witness_gap]
  unfold prob
  rw [μ.push_mean f (fun r => mark (E r)), ν.push_mean f (fun r => mark (E r)),
    μ.push_mean f (fun r => mark (witness μ ν f r)),
    ν.push_mean f (fun r => mark (witness μ ν f r)),
    ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro r _
  rw [← sub_mul, ← sub_mul]
  by_cases h : ν.push f r ≤ μ.push f r
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
    cases E r <;> simp [mark, witness, h]
  · simp only [witness, if_neg h, show mark false = 0 from rfl, mul_zero]
    apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h))
    cases E r <;> simp [mark]

theorem tv_le_one (μ ν : Law U) (f : U → R) : tv μ ν f ≤ 1 := by
  rw [← witness_gap]
  let E := witness μ ν f
  have h₀ : 0 ≤ prob ν f E :=
    ν.mean_nonneg fun u => by unfold mark; split <;> norm_num
  have h₁ : prob μ f E ≤ μ.mean (fun _ => 1) :=
    μ.mean_mono fun u => by unfold mark; split <;> norm_num
  rw [μ.mean_const] at h₁
  exact (sub_le_self _ h₀).trans h₁


/-! Input, stopped trees and programs. -/

structure Block (U I : Type) [Fintype U] (V : I → Type) where
  label : U → Bool
  reply : (i : I) → U → V i
  price : I → ℝ
  positive : ∀ i, 0 < price i
  law : Bool → Law U
  fiber : ∀ x u, (law x).mass u ≠ 0 → label u = x

/-- Leaves can give a Boolean answer. A stopping rule may ignore it. -/
inductive Tree (I : Type) (V : I → Type) where
  | leaf (answer : Bool)
  | query (i : I) (next : V i → Tree I V)

variable {I : Type} {V : I → Type} (M : Block U I V)

namespace Tree

/-- Ordered probe names and replies, including the final probe if any. -/
def record : Tree I V → U → List (Sigma V)
  | .leaf _, _ => []
  | .query i k, u => ⟨i, M.reply i u⟩ :: (k (M.reply i u)).record u

def answer : Tree I V → U → Bool
  | .leaf y, _ => y
  | .query i k, u => (k (M.reply i u)).answer u

def cost : Tree I V → U → ℝ
  | .leaf _, _ => 0
  | .query i k, u => M.price i + (k (M.reply i u)).cost u

theorem cost_nonneg (t : Tree I V) (u : U) : 0 ≤ t.cost M u := by
  induction t with
  | leaf => exact le_rfl
  | query i k ih => exact add_nonneg (M.positive i).le (ih _)

/-- The path contains everything observable from the stopped run.
Neither the leaf output nor the bill needs a separate field in the record. -/
theorem record_determines (t : Tree I V) (u v : U)
    (h : t.record M u = t.record M v) :
    t.answer M u = t.answer M v ∧ t.cost M u = t.cost M v := by
  induction t with
  | leaf => exact ⟨rfl, rfl⟩
  | query i k ih =>
    simp only [record, List.cons.injEq] at h
    have hr : M.reply i u = M.reply i v := by simpa using h.1
    rw [hr] at h
    obtain ⟨hy, hc⟩ := ih _ h.2
    simp only [answer, cost, hr, hy, hc, and_self]

def Complete (t : Tree I V) : Prop := ∀ u, t.answer M u = M.label u

end Tree

/-- A continuation can use the full paid transcript and the leaf answer.
Two separate constructors indicate which auxiliary bit is being read. -/
inductive Plan (I : Type) (V : I → Type) where
  | out (y : Bool)
  | run (t : Tree I V) (next : List (Sigma V) → Bool → Plan I V)
  | readA (next : Bool → Plan I V)
  | readB (next : Bool → Plan I V)

def target (x A B : Bool) : Bool := B && (!A || x)

namespace Plan

def charge (k : ℝ) (z : Bool × ℝ) : Bool × ℝ := (z.1, k + z.2)

/-- Every read is charged even if the probe has already been made. -/
def execute (a b : ℝ) (u : U) (A B : Bool) : Plan I V → Bool × ℝ
  | .out y => (y, 0)
  | .run t k => charge (t.cost M u)
      (execute a b u A B (k (t.record M u) (t.answer M u)))
  | .readA k => charge a (execute a b u A B (k A))
  | .readB k => charge b (execute a b u A B (k B))

theorem bill_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u : U) (A B : Bool)
    (w : Plan I V) : 0 ≤ (w.execute M a b u A B).2 := by
  induction w with
  | out => exact le_rfl
  | run t k ih => exact add_nonneg (t.cost_nonneg M u) (ih _ _)
  | readA k ih => exact add_nonneg ha (ih _)
  | readB k ih => exact add_nonneg hb (ih _)

def Exact (a b : ℝ) (w : Plan I V) : Prop :=
  ∀ u A B, (w.execute M a b u A B).1 = target (M.label u) A B

end Plan

/-- First pay for A. On A = 1 pay for a complete block evaluation
before deciding whether B is necessary. -/
def aFirst (T : Tree I V) : Plan I V :=
  .readA fun A =>
    if A then .run T fun _ x => if x then .readB .out else .out false
    else .readB .out

/-- First pay for B. The only path reaching T is B = A = 1. -/
def bFirst (T : Tree I V) : Plan I V :=
  .readB fun B =>
    if B then .readA fun A => if A then .run T fun _ x => .out x else .out true
    else .out false

def strategy (S T : Tree I V) (E : List (Sigma V) → Bool) : Plan I V :=
  .run S fun r _ => if E r then aFirst T else bFirst T

variable (S T : Tree I V) (E : List (Sigma V) → Bool)

theorem strategy_exact (hT : T.Complete M) (a b : ℝ) :
    (strategy S T E).Exact M a b := by
  intro u A B
  cases he : E (S.record M u) <;> cases A <;> cases B <;> cases hx : M.label u <;>
    simp [strategy, Plan.execute, Plan.charge, he, aFirst, bFirst, hT u, hx, target]


/-! Pricing. The same inner expectation is used at every filling. -/

def mix (p x y : ℝ) : ℝ := (1 - p) * x + p * y

theorem mix_mono {p x y x' y' : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : x ≤ x') (hy : y ≤ y') : mix p x y ≤ mix p x' y' :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left hy hp)

theorem mix_const (p k : ℝ) : mix p k k = k := by unfold mix; ring

def bern (e : ℝ) (z : Bool) : ℝ := if z then e else 1 - e

def iid (e : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  mix e (mix e (f false false) (f false true)) (mix e (f true false) (f true true))

theorem iid_product (e : ℝ) (f : Bool → Bool → ℝ) :
    iid e f = ∑ A, ∑ B, bern e A * bern e B * f A B := by
  simp only [Fintype.sum_bool, iid, mix, bern, Bool.false_eq_true, if_false, if_true]
  ring

theorem iid_total (e : ℝ) : ∑ A, ∑ B, bern e A * bern e B = 1 := by
  simpa only [iid, mix_const, mul_one] using (iid_product e (fun _ _ => 1)).symm

theorem iid_full {e : ℝ} (he : 0 < e) (he' : e < 1) (A B : Bool) :
    0 < bern e A * bern e B := by
  have h (z) : 0 < bern e z := by
    unfold bern
    split
    · exact he
    · exact sub_pos.mpr he'
  exact mul_pos (h A) (h B)

def given (e a b : ℝ) (w : Plan I V) (x : Bool) : ℝ :=
  (M.law x).mean fun u => iid e fun A B => (w.execute M a b u A B).2

def expected (p e a b : ℝ) (w : Plan I V) : ℝ :=
  mix p (given M e a b w false) (given M e a b w true)

theorem expected_nonneg {p e a b : ℝ} (hp : 0 < p) (hp' : p < 1)
    (he : 0 < e) (he' : e < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (w : Plan I V) :
    0 ≤ expected M p e a b w := by
  have h (x) : 0 ≤ given M e a b w x := by
    apply Law.mean_nonneg
    intro u
    rw [iid_product]
    exact sum_nonneg fun A _ => sum_nonneg fun B _ =>
      mul_nonneg (iid_full he he' A B).le (w.bill_nonneg M ha hb u A B)
  exact (mix_const p 0).symm.le.trans (mix_mono hp.le hp'.le (h false) (h true))

def stopCost (p : ℝ) : ℝ :=
  mix p ((M.law false).mean (S.cost M)) ((M.law true).mean (S.cost M))

def distance : ℝ := tv (M.law false) (M.law true) (S.record M)

def bestEvent : List (Sigma V) → Bool :=
  witness (M.law false) (M.law true) (S.record M)

def score (p c : ℝ) : ℝ := c * distance M S - stopCost M S p

/-- Gain over paying b, excluding completion and the B-first read of A. -/
def gain (e a b : ℝ) (x : Bool) : ℝ := if x then -a else e * b - a

/-- Remaining charges, with t the from-scratch cost at this filling. -/
def extra (e a t : ℝ) (hit : Bool) : ℝ :=
  if hit then e * t else e * (a + e * t)

def conditionalExtra (e a : ℝ) (x : Bool) : ℝ :=
  (M.law x).mean fun u => extra e a (T.cost M u) (E (S.record M u))

def overhead (p e a : ℝ) : ℝ :=
  mix p (conditionalExtra M S T E e a false) (conditionalExtra M S T E e a true)

/-- Exact per-filling bill. In particular the B-first branch pays
e² times the completion bill, and pays e times the price of A. -/
theorem iid_bill (hT : T.Complete M) (e a b : ℝ) (u : U) :
    (iid e fun A B => ((strategy S T E).execute M a b u A B).2) =
      S.cost M u + b - gain e a b (M.label u) * mark (E (S.record M u)) +
        extra e a (T.cost M u) (E (S.record M u)) := by
  cases he : E (S.record M u) <;> cases hx : M.label u <;>
    simp [iid, mix, strategy, Plan.execute, Plan.charge, he, aFirst, bFirst, hT u, hx,
      gain, mark, extra] <;> ring

theorem conditional_bill (hT : T.Complete M) (e a b : ℝ) (x : Bool) :
    given M e a b (strategy S T E) x =
      (M.law x).mean (S.cost M) + b -
        gain e a b x * prob (M.law x) (S.record M) E + conditionalExtra M S T E e a x := by
  unfold given prob conditionalExtra
  rw [← (M.law x).mean_const b, ← Law.mean_scale, ← Law.mean_add, ← Law.mean_sub,
      ← Law.mean_add]
  apply Law.mean_congr
  intro u hu
  rw [iid_bill M S T E hT, M.fiber x u hu, Law.mean_const]


/-! Choice of prices and the exact cost identity. -/

def Q (p c : ℝ) : ℝ := c / (p * (1 - p))
def priceA (p c : ℝ) : ℝ := (1 - p) * Q p c
def priceB (p c e : ℝ) : ℝ := Q p c / e

variable {p c e J : ℝ}

theorem prices_positive (hp : 0 < p) (hp' : p < 1) (hc : 0 < c) (he : 0 < e) :
    0 < priceA p c ∧ 0 < priceB p c e := by
  have hq := div_pos hc (mul_pos hp (sub_pos.mpr hp'))
  exact ⟨mul_pos (sub_pos.mpr hp') hq, div_pos hq he⟩

theorem price_identities (hp : 0 < p) (hp' : p < 1) (he : 0 < e) (c : ℝ) :
    p * priceA p c = c ∧ (1 - p) * (e * priceB p c e) = priceA p c := by
  unfold priceA priceB Q
  constructor
  · rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hp (sub_pos.mpr hp')).ne']
  · rw [mul_div_cancel₀ _ he.ne']

theorem gain_identity (hp : 0 < p) (hp' : p < 1) (he : 0 < e) (c r₀ r₁ : ℝ) :
    mix p (gain e (priceA p c) (priceB p c e) false * r₀)
      (gain e (priceA p c) (priceB p c e) true * r₁) = c * (r₀ - r₁) := by
  obtain ⟨h₁, h₂⟩ := price_identities hp hp' he c
  change (1 - p) * ((e * priceB p c e - priceA p c) * r₀) +
    p * (-priceA p c * r₁) = _
  rw [← mul_assoc, mul_sub, h₂, sub_mul 1 p, one_mul, sub_sub_cancel, h₁,
    ← mul_assoc p, mul_neg, h₁]
  ring

/-- For every event and every full evaluator. No independence between the
stopped record and the cost of completion is needed. -/
theorem bill_identity (hT : T.Complete M) (hp : 0 < p) (hp' : p < 1) (he : 0 < e)
    (c : ℝ) :
    expected M p e (priceA p c) (priceB p c e) (strategy S T E) =
      priceB p c e + stopCost M S p -
        c * (prob (M.law false) (S.record M) E - prob (M.law true) (S.record M) E) +
          overhead M S T E p e (priceA p c) := by
  unfold expected
  rw [conditional_bill M S T E hT, conditional_bill M S T E hT,
      ← gain_identity hp hp' he c]
  unfold mix stopCost overhead
  unfold mix
  ring

def selected (M : Block U I V) (S T : Tree I V) : Plan I V :=
  strategy S T (bestEvent M S)

/-- The stopped score is the saving of this program plus its exact overhead. -/
theorem saving_identity (hT : T.Complete M) (hp : 0 < p) (hp' : p < 1)
    (he : 0 < e) (c : ℝ) :
    priceB p c e - expected M p e (priceA p c) (priceB p c e) (selected M S T) =
      score M S p c - overhead M S T (bestEvent M S) p e (priceA p c) := by
  unfold selected
  rw [bill_identity M S T _ hT hp hp' he]
  unfold score distance bestEvent
  rw [witness_gap]
  ring

theorem extra_bounds {a t : ℝ} (he : 0 < e) (he' : e < 1) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (htJ : t ≤ J) (hit : Bool) :
    0 ≤ extra e a t hit ∧ extra e a t hit ≤ e * (J + a) := by
  cases hit
  · have het := (mul_le_of_le_one_left ht he'.le).trans htJ
    exact ⟨mul_nonneg he.le (add_nonneg ha (mul_nonneg he.le ht)),
      mul_le_mul_of_nonneg_left (by linarith) he.le⟩
  · exact ⟨mul_nonneg he.le ht, mul_le_mul_of_nonneg_left
      (htJ.trans (le_add_of_nonneg_right ha)) he.le⟩

theorem overhead_bounds (hJ : ∀ u, T.cost M u ≤ J) (hp : 0 < p) (hp' : p < 1)
    (he : 0 < e) (he' : e < 1) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ overhead M S T E p e a ∧ overhead M S T E p e a ≤ e * (J + a) := by
  have h (u : U) := extra_bounds he he' ha (T.cost_nonneg M u) (hJ u) (E (S.record M u))
  have lo (x) : 0 ≤ conditionalExtra M S T E e a x :=
    (M.law x).mean_nonneg fun u => (h u).1
  have hi (x) : conditionalExtra M S T E e a x ≤ e * (J + a) :=
    ((M.law x).mean_mono (g := fun _ => e * (J + a)) fun u => (h u).2).trans
      ((M.law x).mean_const _).le
  exact ⟨(mix_const p 0).symm.le.trans (mix_mono hp.le hp'.le (lo false) (lo true)),
    (mix_mono hp.le hp'.le (hi false) (hi true)).trans (mix_const _ _).le⟩

/-- Both sides here concern this *one program*. The right side does
not bound the optimal saving. -/
theorem strategy_bounds (hT : T.Complete M) (hJ : ∀ u, T.cost M u ≤ J)
    (hp : 0 < p) (hp' : p < 1) (hc : 0 < c) (he : 0 < e) (he' : e < 1) :
    let saving := priceB p c e -
      expected M p e (priceA p c) (priceB p c e) (selected M S T)
    score M S p c - e * (J + priceA p c) ≤ saving ∧ saving ≤ score M S p c := by
  obtain ⟨lo, hi⟩ := overhead_bounds M S T (bestEvent M S) hJ hp hp' he he'
    (prices_positive hp hp' hc he).1.le
  dsimp only
  rw [saving_identity M S T hT hp hp' he]
  exact ⟨sub_le_sub_left hi _, sub_le_self _ lo⟩


/-! A finite private tape is a lottery over deterministic plans.
Exactness of the lottery is stated in terms of its output distribution. -/

structure Lottery (I : Type) (V : I → Type) where
  n : ℕ
  weights : Law (Fin n)
  play : Fin n → Plan I V

namespace Lottery

def Exact (a b : ℝ) (w : Lottery I V) : Prop :=
  ∀ u A B, (w.weights.mean fun i =>
    if ((w.play i).execute M a b u A B).1 = target (M.label u) A B
    then 0 else 1) = 0

def bill (p e a b : ℝ) (w : Lottery I V) : ℝ :=
  w.weights.mean fun i => expected M p e a b (w.play i)

def single (w : Plan I V) : Lottery I V where
  n := 1
  weights := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  play := fun _ => w

theorem single_exact {a b : ℝ} {w : Plan I V} (h : w.Exact M a b) :
    (single w).Exact M a b := by
  intro u A B
  simp only [single, h u A B, if_true, Law.mean_const]

theorem single_bill (p e a b : ℝ) (w : Plan I V) :
    (single w).bill M p e a b = expected M p e a b w := by
  exact (single w).weights.mean_const (expected M p e a b w)

/-- Zero-probability tapes need not be correct. Zero-probability inputs do. -/
theorem exact_of_positive {a b : ℝ} {w : Lottery I V} (h : w.Exact M a b)
    (i : Fin w.n) (hi : 0 < w.weights.mass i) : (w.play i).Exact M a b := by
  intro u A B
  let err (j : Fin w.n) : ℝ :=
    if ((w.play j).execute M a b u A B).1 = target (M.label u) A B then 0 else 1
  have hle : w.weights.mass i * err i ≤ w.weights.mean err := by
    apply single_le_sum (f := fun j => w.weights.mass j * err j) _ (mem_univ i)
    intro j _
    apply mul_nonneg (w.weights.nonneg j)
    dsimp only [err]
    split <;> norm_num
  have hz : w.weights.mean err = 0 := h u A B
  by_contra hbad
  rw [hz, show err i = 1 from if_neg hbad, mul_one] at hle
  exact hi.not_le hle

end Lottery

/-- Using an infimum avoids requiring an existence theorem for an optimizer. -/
def feasibleBills (p e a b : ℝ) : Set ℝ :=
  {z | ∃ w : Lottery I V, w.Exact M a b ∧ w.bill M p e a b = z}

def physical (p e a b : ℝ) : ℝ := sInf (feasibleBills M p e a b)

theorem physical_le {a b : ℝ} (hp : 0 < p) (hp' : p < 1) (he : 0 < e)
    (he' : e < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) {w : Plan I V} (hw : w.Exact M a b) :
    physical M p e a b ≤ expected M p e a b w := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨l, _, rfl⟩
    exact l.weights.mean_nonneg fun i =>
      expected_nonneg M hp hp' he he' ha hb (l.play i)
  · exact ⟨Lottery.single w, Lottery.single_exact M hw, Lottery.single_bill M p e a b w⟩

def gap (p c e : ℝ) : ℝ :=
  priceB p c e - physical M p e (priceA p c) (priceB p c e)

/-- The left side of (2), measured from b. Identifying b with the
direct optimum belongs to the direct side of the argument. -/
theorem eq_two_left (hT : T.Complete M) (hJ : ∀ u, T.cost M u ≤ J)
    (hp : 0 < p) (hp' : p < 1) (hc : 0 < c) (he : 0 < e) (he' : e < 1) :
    c * distance M S - stopCost M S p - e * (J + priceA p c) ≤
      priceB p c e - physical M p e (priceA p c) (priceB p c e) := by
  obtain ⟨ha, hb⟩ := prices_positive hp hp' hc he
  have h := physical_le M hp hp' he he' ha.le hb.le
    (strategy_exact M S T (bestEvent M S) hT (priceA p c) (priceB p c e))
  exact (strategy_bounds M S T hT hJ hp hp' hc he he').1.trans (sub_le_sub_left h _)


/-! Approximation. No uniform bound on the price of B is imposed. -/

/-- A finite, deliberately loose bound suffices even when T repeats probes. -/
def cap : ℝ := ∑ u, T.cost M u

theorem cap_nonneg : 0 ≤ cap M T := sum_nonneg fun u _ => T.cost_nonneg M u

theorem cost_le_cap (u : U) : T.cost M u ≤ cap M T :=
  single_le_sum (f := T.cost M) (fun v _ => T.cost_nonneg M v) (mem_univ u)

def stoppedValue (p c : ℝ) : ℝ := sSup (Set.range fun S => score M S p c)

theorem scores_bounded (hp : 0 < p) (hp' : p < 1) (hc : 0 < c) :
    BddAbove (Set.range fun S => score M S p c) := by
  refine ⟨c, ?_⟩
  rintro _ ⟨S, rfl⟩
  have h x := (M.law x).mean_nonneg (S.cost_nonneg M)
  have hS : 0 ≤ stopCost M S p :=
    (mix_const p 0).symm.le.trans (mix_mono hp.le hp'.le (h false) (h true))
  exact (sub_le_self _ hS).trans (mul_le_of_le_one_right hc.le (tv_le_one _ _ _))

theorem score_le_value (hp : 0 < p) (hp' : p < 1) (hc : 0 < c) :
    score M S p c ≤ stoppedValue M p c :=
  le_csSup (scores_bounded M hp hp' hc) (Set.mem_range_self S)

theorem above_threshold {z : ℝ} (hz : z < stoppedValue M p c) :
    ∃ S, z < score M S p c := by
  have hn : (Set.range fun S => score M S p c).Nonempty :=
    ⟨_, Set.mem_range_self (.leaf false)⟩
  obtain ⟨_, ⟨S, rfl⟩, h⟩ := exists_lt_of_lt_csSup hn hz
  exact ⟨S, h⟩

def saving (p c e : ℝ) : ℝ := priceB p c e -
  expected M p e (priceA p c) (priceB p c e) (selected M S T)

/-- A single stopped tree and a positive radius work for *every* e
in this interval. This statement also works for a negative threshold. -/
theorem near_score (hT : T.Complete M) (hp : 0 < p) (hp' : p < 1) (hc : 0 < c)
    {z : ℝ} (hz : z < score M S p c) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ e : ℝ, 0 < e → e < η →
      z < saving M S T p c e ∧ saving M S T p c e ≤ score M S p c ∧
        saving M S T p c e ≤ gap M p c e := by
  have ha := (prices_positive hp hp' hc zero_lt_one).1
  have hK := add_pos_of_nonneg_of_pos (cap_nonneg M T) ha
  let r := (score M S p c - z) / (cap M T + priceA p c)
  have hr : 0 < r := div_pos (sub_pos.mpr hz) hK
  refine ⟨min 1 r, lt_min zero_lt_one hr, min_le_left _ _, ?_⟩
  intro e he hη
  obtain ⟨he', her⟩ := lt_min_iff.mp hη
  have herr := (lt_div_iff hK).mp her
  obtain ⟨lo, hi⟩ := strategy_bounds M S T hT (cost_le_cap M T) hp hp' hc he he'
  have hb := (prices_positive hp hp' hc he).2
  refine ⟨lt_of_lt_of_le (by linarith) lo, hi, ?_⟩
  exact sub_le_sub_left (physical_le M hp hp' he he' ha.le hb.le
    (strategy_exact M S T (bestEvent M S) hT _ _)) _

/-- Every strict stopped violation already gives a finite positive gap. -/
theorem finite_violation (hT : T.Complete M) (hp : 0 < p) (hp' : p < 1) (hc : 0 < c)
    (hs : stopCost M S p < c * distance M S) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ 0 < gap M p c e := by
  obtain ⟨η, hη, hη', h⟩ := near_score M S T hT hp hp' hc (sub_pos.mpr hs)
  have he := half_pos hη
  have he' := half_lt_self hη
  obtain ⟨lo, _, hi⟩ := h _ he he'
  exact ⟨η / 2, he, he'.trans_le hη', lo.trans_le hi⟩

/-- The program saving is within δ of D. For the optimal gap b − P
only the lower bound is claimed here. No simulator theorem is assumed. -/
theorem approach_value (hT : T.Complete M) (hp : 0 < p) (hp' : p < 1) (hc : 0 < c)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Tree I V, ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ e : ℝ, 0 < e → e < η →
      |saving M S T p c e - stoppedValue M p c| < δ ∧
      stoppedValue M p c - δ < gap M p c e := by
  obtain ⟨S, hs⟩ := above_threshold M (sub_lt_self (stoppedValue M p c) hδ)
  obtain ⟨η, hη, hη', h⟩ := near_score M S T hT hp hp' hc hs
  refine ⟨S, η, hη, hη', ?_⟩
  intro e he he'
  obtain ⟨lo, hi, hgap⟩ := h e he he'
  have hu := hi.trans (score_le_value M S hp hp' hc)
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, lo.trans_le hgap⟩


/-! Why the stopped supremum really is a maximum for finitely many probes.

We can allow repetitions. A nonnegative score bounds the mean cost by c.
Each input/probe pair of positive weight thus has a bounded integer count.
Zero-weight terms vanish. TV, meanwhile, is achieved by one of the finitely
many Boolean functions of the input induced by the record event. -/

/-- Finite nonnegative tariffs with integral multiplicities have only
finitely many totals below a ceiling, even with some zero tariffs. -/
theorem finite_bills {α : Type} [Fintype α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c : ℝ) : ∃ s : Finset ℝ, ∀ n : α → ℕ,
      (∑ i, w i * (n i : ℝ)) ≤ c → (∑ i, w i * (n i : ℝ)) ∈ s := by
  let N (i : α) := ⌊c / w i⌋₊
  let total (v : (i : α) → Fin (N i + 1)) := ∑ i, w i * ((v i).val : ℝ)
  refine ⟨univ.image total, ?_⟩
  intro n hn
  let v (i : α) : Fin (N i + 1) :=
    ⟨min (n i) (N i), Nat.lt_succ_of_le (min_le_right _ _)⟩
  apply mem_image.mpr
  refine ⟨v, mem_univ _, ?_⟩
  apply sum_congr rfl
  intro i _
  rcases (hw i).eq_or_lt with h | h
  · simp [← h]
  · have hle : w i * (n i : ℝ) ≤ c :=
      (single_le_sum (f := fun j => w j * (n j : ℝ))
        (fun j _ => mul_nonneg (hw j) (Nat.cast_nonneg _)) (mem_univ i)).trans hn
    have hcount : n i ≤ N i :=
      Nat.le_floor ((le_div_iff h).mpr (by rwa [mul_comm]))
    dsimp only [v]
    rw [min_eq_left hcount]

section FiniteProbes

variable [Fintype I]

def Tree.count (u : U) (j : I) : Tree I V → ℕ
  | .leaf _ => 0
  | .query i k => (if j = i then 1 else 0) + Tree.count u j (k (M.reply i u))

theorem Tree.cost_sum (u : U) :
    S.cost M u = ∑ j, M.price j * (S.count M u j : ℝ) := by
  induction S with
  | leaf => simp [Tree.cost, Tree.count]
  | query i k ih =>
    simp only [Tree.cost, Tree.count, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
    rw [sum_ite_eq', if_pos (mem_univ i), ih]

def tariff (p : ℝ) (z : U × I) : ℝ :=
  mix p ((M.law false).mass z.1) ((M.law true).mass z.1) * M.price z.2

theorem stopCost_sum (p : ℝ) :
    stopCost M S p = ∑ z : U × I, tariff M p z * (S.count M z.1 z.2 : ℝ) := by
  rw [Fintype.sum_prod_type]
  unfold stopCost mix Law.mean
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [Tree.cost_sum M S u]
  simp only [tariff, mix, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem finite_scores (hp : 0 < p) (hp' : p < 1) (hc : 0 < c) :
    ∃ s : Finset ℝ, ∀ S : Tree I V, 0 ≤ score M S p c → score M S p c ∈ s := by
  have ht (z) : 0 ≤ tariff M p z := by
    have hn := mix_mono hp.le hp'.le ((M.law false).nonneg z.1) ((M.law true).nonneg z.1)
    rw [mix_const] at hn
    exact mul_nonneg hn (M.positive z.2).le
  obtain ⟨bills, hb⟩ := finite_bills (tariff M p) ht c
  let val (z : (U → Bool) × ℝ) :=
    c * ((M.law false).mean (fun u => mark (z.1 u)) -
      (M.law true).mean (fun u => mark (z.1 u))) - z.2
  refine ⟨(univ ×ˢ bills).image val, ?_⟩
  intro S hS
  have hcost : stopCost M S p ≤ c :=
    (sub_nonneg.mp hS).trans (mul_le_of_le_one_right hc.le (tv_le_one _ _ _))
  have hmem : stopCost M S p ∈ bills := by
    rw [stopCost_sum] at hcost ⊢
    exact hb (fun z => S.count M z.1 z.2) hcost
  apply mem_image.mpr
  refine ⟨(fun u => bestEvent M S (S.record M u), stopCost M S p),
    mem_product.mpr ⟨mem_univ _, hmem⟩, ?_⟩
  unfold score distance
  rw [← witness_gap]
  rfl

theorem empty_score (p c : ℝ) : score M (.leaf false) p c = 0 := by
  unfold score distance stopCost
  rw [← witness_gap]
  simp only [prob, Tree.record, Tree.cost, Law.mean_const, sub_self, mul_zero,
    mix_const]

/-- No global depth bound or cache normal form is required for attainment. -/
theorem stopped_attained (hp : 0 < p) (hp' : p < 1) (hc : 0 < c) :
    ∃ S : Tree I V, score M S p c = stoppedValue M p c := by
  obtain ⟨s, hs⟩ := finite_scores M hp hp' hc
  let feasible := s.filter (fun z => z ∈ Set.range fun S => score M S p c)
  have hmem (S) (h : 0 ≤ score M S p c) : score M S p c ∈ feasible :=
    mem_filter.mpr ⟨hs S h, Set.mem_range_self S⟩
  have hz : (0 : ℝ) ∈ feasible := by
    simpa only [empty_score] using hmem (.leaf false) (empty_score M p c).ge
  obtain ⟨z, h, hmax⟩ := exists_max_image feasible id ⟨0, hz⟩
  obtain ⟨S, rfl⟩ := (mem_filter.mp h).2
  refine ⟨S, le_antisymm (score_le_value M S hp hp' hc) ?_⟩
  apply csSup_le (Set.range_nonempty_iff_nonempty.mpr ⟨S⟩)
  rintro _ ⟨t, rfl⟩
  rcases le_total 0 (score M t p c) with ht | ht
  · exact hmax _ (hmem t ht)
  · exact ht.trans (hmax _ hz)

/-! The same bounded-total argument gives actual attainment of P,
including when the competitor is allowed a finite private tape. -/

def unitPrice (a b : ℝ) : I ⊕ Bool → ℝ
  | .inl j => M.price j
  | .inr false => a
  | .inr true => b

def Plan.count (u : U) (A B : Bool) : Plan I V → I ⊕ Bool → ℕ
  | .out _, _ => 0
  | .run t k, q => Sum.elim (fun j => Tree.count M u j t) (fun _ => 0) q +
      Plan.count u A B (k (t.record M u) (t.answer M u)) q
  | .readA k, q => (if q = .inr false then 1 else 0) + Plan.count u A B (k A) q
  | .readB k, q => (if q = .inr true then 1 else 0) + Plan.count u A B (k B) q

theorem Plan.cost_sum (a b : ℝ) (u : U) (A B : Bool) (w : Plan I V) :
    (w.execute M a b u A B).2 = ∑ q, unitPrice M a b q * (w.count M u A B q : ℝ) := by
  induction w with
  | out => simp [Plan.execute, Plan.count]
  | run t k ih =>
    simp only [Plan.execute, Plan.charge, Plan.count, Nat.cast_add, mul_add,
      sum_add_distrib, ih, add_left_inj]
    rw [Fintype.sum_sum_type, Tree.cost_sum M t u]
    simp [unitPrice]
  | readA k ih =>
    simp [Plan.execute, Plan.charge, Plan.count, Nat.cast_ite, mul_add, mul_ite,
      sum_add_distrib, ih, unitPrice]
  | readB k ih =>
    simp [Plan.execute, Plan.charge, Plan.count, Nat.cast_ite, mul_add, mul_ite,
      sum_add_distrib, ih, unitPrice]

abbrev ChargeIndex (U I : Type) := U × Bool × Bool × (I ⊕ Bool)

def weightedPrice (p e a b : ℝ) (z : ChargeIndex U I) : ℝ :=
  mix p ((M.law false).mass z.1) ((M.law true).mass z.1) *
    (bern e z.2.1 * bern e z.2.2.1) * unitPrice M a b z.2.2.2

theorem expected_sum (p e a b : ℝ) (w : Plan I V) :
    expected M p e a b w = ∑ z : ChargeIndex U I,
      weightedPrice M p e a b z * (w.count M z.1 z.2.1 z.2.2.1 z.2.2.2 : ℝ) := by
  simp only [expected, given, Law.mean, mix, iid_product, Plan.cost_sum,
    ChargeIndex, Fintype.sum_prod_type, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro B _
  apply sum_congr rfl
  intro q _
  unfold weightedPrice mix
  dsimp only
  ring

theorem physical_attained (hT : T.Complete M) (hp : 0 < p) (hp' : p < 1)
    (he : 0 < e) (he' : e < 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ w : Plan I V, w.Exact M a b ∧ expected M p e a b w = physical M p e a b := by
  have hprice (q) : 0 ≤ unitPrice M a b q := by
    match q with
    | .inl j => exact (M.positive j).le
    | .inr false => exact ha
    | .inr true => exact hb
  have hw (z) : 0 ≤ weightedPrice M p e a b z := by
    have hn := mix_mono hp.le hp'.le ((M.law false).nonneg z.1) ((M.law true).nonneg z.1)
    rw [mix_const] at hn
    exact mul_nonneg (mul_nonneg hn (iid_full he he' _ _).le) (hprice _)
  let w₀ : Plan I V := strategy (.leaf false) T (fun _ => false)
  have h₀ : w₀.Exact M a b := strategy_exact M _ _ _ hT a b
  let cost := expected M p e a b
  obtain ⟨bills, hmem⟩ := finite_bills _ hw (cost w₀)
  let s := bills.filter fun z => ∃ w, Plan.Exact M a b w ∧ cost w = z
  have feasible (w) (h : Plan.Exact M a b w) (hle : cost w ≤ cost w₀) : cost w ∈ s := by
    refine mem_filter.mpr ⟨?_, w, h, rfl⟩
    dsimp only [cost] at hle ⊢
    rw [expected_sum M p e a b w] at hle ⊢
    exact hmem (fun z => w.count M z.1 z.2.1 z.2.2.1 z.2.2.2) hle
  have hstart := feasible w₀ h₀ le_rfl
  obtain ⟨z, hz, hmin⟩ := exists_min_image s id ⟨_, hstart⟩
  obtain ⟨w, h, rfl⟩ := (mem_filter.mp hz).2
  have minimal (v) (hv : Plan.Exact M a b v) : cost w ≤ cost v := by
    rcases le_total (cost v) (cost w₀) with hv₀ | hv₀
    · exact hmin _ (feasible v hv hv₀)
    · exact le_trans (hmin _ hstart) hv₀
  refine ⟨w, h, le_antisymm ?_ (physical_le M hp hp' he he' ha hb h)⟩
  have hs : (feasibleBills M p e a b).Nonempty :=
    ⟨_, Lottery.single w, Lottery.single_exact M h, rfl⟩
  apply le_csInf hs
  rintro _ ⟨l, hl, rfl⟩
  calc
    _ = l.weights.mean (fun _ => cost w) := (l.weights.mean_const _).symm
    _ ≤ l.bill M p e a b := by
      apply sum_le_sum
      intro i _
      rcases (l.weights.nonneg i).eq_or_lt with hi | hi
      · simp only [← hi, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left
          (minimal (l.play i) (Lottery.exact_of_positive M hl i hi)) hi.le

end FiniteProbes


/-! A check against claiming equality at finite prices. This concerns
only the displayed policy that restarts T and pays for every probe. -/

theorem supported (μ : Law U) : ∃ u, 0 < μ.mass u := by
  by_contra! h
  have hz : ∑ u, μ.mass u ≤ 0 := sum_nonpos fun u _ => h u
  rw [μ.total] at hz
  exact zero_lt_one.not_le hz

theorem completion_positive (hT : T.Complete M) (u : U) : 0 < T.cost M u := by
  cases T with
  | leaf y =>
    obtain ⟨v, hv⟩ := supported (M.law (!y))
    have hy : y = !y := (hT v).trans (M.fiber _ v hv.ne')
    cases y <;> contradiction
  | query i k =>
    exact add_pos_of_pos_of_nonneg (M.positive i) ((k _).cost_nonneg M u)

theorem overhead_positive (hT : T.Complete M) (hp : 0 < p) (hp' : p < 1)
    (he : 0 < e) {a : ℝ} (ha : 0 < a) : 0 < overhead M S T E p e a := by
  have pos (u) (hit) : 0 < extra e a (T.cost M u) hit := by
    have ht := mul_pos he (completion_positive M T hT u)
    cases hit
    · exact mul_pos he (add_pos ha ht)
    · exact ht
  have h (x) : 0 < conditionalExtra M S T E e a x := by
    obtain ⟨u, hu⟩ := supported (M.law x)
    exact sum_pos' (fun v _ => mul_nonneg ((M.law x).nonneg v) (pos v _).le)
      ⟨u, mem_univ _, mul_pos hu (pos u _)⟩
  exact add_pos (mul_pos (sub_pos.mpr hp') (h false)) (mul_pos hp (h true))

/-- Even changing the event cannot attain the score at a positive e
with this restart policy. Other physical programs may be better. -/
theorem strict_shortfall (hT : T.Complete M) (hp : 0 < p) (hp' : p < 1)
    (hc : 0 < c) (he : 0 < e) :
    priceB p c e - expected M p e (priceA p c) (priceB p c e) (strategy S T E) <
      score M S p c := by
  have h := mul_le_mul_of_nonneg_left
    (event_le_tv (M.law false) (M.law true) (S.record M) E) hc.le
  have hpos := overhead_positive M S T E hT hp hp' he (prices_positive hp hp' hc he).1
  rw [bill_identity M S T E hT hp hp' he]
  unfold score distance
  linarith

/-- With finitely many probes we may fix the maximizing tree even
before the tolerance is chosen. The strict upper bound is on its saving. -/
theorem fixed_tree_approach [Fintype I] (hT : T.Complete M)
    (hp : 0 < p) (hp' : p < 1) (hc : 0 < c) :
    ∃ S : Tree I V, score M S p c = stoppedValue M p c ∧
      ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ e : ℝ, 0 < e → e < η →
        stoppedValue M p c - δ < saving M S T p c e ∧
        saving M S T p c e < stoppedValue M p c ∧
        saving M S T p c e ≤ gap M p c e := by
  obtain ⟨S, hS⟩ := stopped_attained M hp hp' hc
  refine ⟨S, hS, ?_⟩
  intro δ hδ
  rw [← hS]
  obtain ⟨η, hη, hη', h⟩ := near_score M S T hT hp hp' hc (sub_lt_self _ hδ)
  refine ⟨η, hη, hη', ?_⟩
  intro e he her
  obtain ⟨lo, _, hi⟩ := h e he her
  exact ⟨lo, strict_shortfall M S T (bestEvent M S) hT hp hp' hc he, hi⟩

#print axioms Tree.record_determines
#print axioms witness_gap
#print axioms event_le_tv
#print axioms strategy_exact
#print axioms iid_bill
#print axioms saving_identity
#print axioms strategy_bounds
#print axioms Lottery.exact_of_positive
#print axioms eq_two_left
#print axioms finite_violation
#print axioms approach_value
#print axioms stopped_attained
#print axioms physical_attained
#print axioms strict_shortfall
#print axioms fixed_tree_approach

end TwoPhysical

end
