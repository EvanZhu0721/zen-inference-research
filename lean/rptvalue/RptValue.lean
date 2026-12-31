import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charging a stopped list of whole pairs

The four distinct types are indexed by the first word and by whether the
second word differs. All prices and probabilities are real.
-/

noncomputable section
open Finset
namespace RptValue

inductive Item
  | D (i : Bool)
  | M (i : Bool)
  deriving DecidableEq, Fintype

open Item

def four (f : Item → ℝ) : ℝ := f (D false) + f (M false) + f (D true) + f (M true)

def avg (q f : Item → ℝ) : ℝ := four fun j => q j * f j

theorem price_four {m : ℝ} {q f : Item → ℝ} (hq : ∀ j, q j ≤ m)
    (hf : ∀ j, 0 ≤ f j) : avg q f ≤ m * four f := by
  unfold avg four
  simp only [mul_add]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (hq _) (hf _)) (mul_le_mul_of_nonneg_right (hq _) (hf _)))
    (mul_le_mul_of_nonneg_right (hq _) (hf _))) (mul_le_mul_of_nonneg_right (hq _) (hf _))

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem bit_bounds (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by
  cases b <;> simp [bit]

structure Cache where
  d₀ : Bool
  m₀ : Bool
  d₁ : Bool
  m₁ : Bool
  deriving Fintype

namespace Cache

def has (s : Cache) : Item → Bool
  | D false => s.d₀
  | M false => s.m₀
  | D true => s.d₁
  | M true => s.m₁

def put (s : Cache) : Item → Cache
  | D false => {s with d₀ := true}
  | M false => {s with m₀ := true}
  | D true => {s with d₁ := true}
  | M true => {s with m₁ := true}

def empty : Cache := ⟨false, false, false, false⟩
def live (s : Cache) : Prop := (s.d₀ || s.m₀ || s.d₁ || s.m₁) = true
def pair (s : Cache) : Bool := (s.d₀ && s.m₀) || (s.d₁ && s.m₁)
def nD (s : Cache) : ℝ := bit s.d₀ + bit s.d₁
def nM (s : Cache) : ℝ := bit s.m₀ + bit s.m₁

def opened (s : Cache) (t : ℝ) : ℝ := (1 - t) * s.nD + t * s.nM
def folded (s : Cache) (r : ℝ) : ℝ := 1 - r + bit s.pair
def V (s : Cache) (r : ℝ) : ℝ := max (s.folded r) (s.opened r)
def inc (s : Cache) (r : ℝ) (j : Item) : ℝ := (s.put j).V r - s.V r

theorem put_live (s : Cache) (j : Item) : (s.put j).live := by
  cases j with
  | D i | M i => cases i <;> simp [live, put]

theorem singleton {r : ℝ} (hr : r ≤ 1/2) (j : Item) : (empty.put j).V r = 1 - r := by
  have h : r ≤ 1 - r := by linarith
  cases j with
  | D i | M i =>
    cases i <;> simp [empty, put, V, folded, opened, pair, nD, nM, bit, max_eq_left h]

theorem singleton_iff (r : ℝ) : (∀ j, (empty.put j).V r = 1 - r) ↔ r ≤ 1/2 := by
  refine ⟨fun h => ?_, fun hr => singleton hr⟩
  have hm := h (M false)
  simp [empty, put, V, folded, opened, pair, nD, nM, bit] at hm
  linarith

theorem inc_nonneg {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (s : Cache) (j : Item) : 0 ≤ s.inc r j := by
  rw [inc, sub_nonneg]
  apply max_le_max
  · apply add_le_add_left
    rcases s with ⟨a,b,c,d⟩
    cases j with
    | D i | M i =>
      cases i <;> cases a <;> cases b <;> cases c <;> cases d <;>
        simp [put, pair, bit]
  · have hD : s.nD ≤ (s.put j).nD := by
      cases j with
      | D i | M i =>
        cases i <;> simp [put, nD, show bit true = 1 by rfl, (bit_bounds _).2]
    have hM : s.nM ≤ (s.put j).nM := by
      cases j with
      | D i | M i =>
        cases i <;> simp [put, nM, show bit true = 1 by rfl, (bit_bounds _).2]
    exact add_le_add (mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hr'))
      (mul_le_mul_of_nonneg_left hM hr)

/-- Exact right-hand sides in the case analysis of (3). The empty row
uses the same algebraic extension, without charging a first draw. -/
def row (s : Cache) (r : ℝ) : ℝ :=
  match s.d₀, s.m₀, s.d₁, s.m₁ with
  | false, false, false, false => 0
  | true, false, false, false | false, false, true, false => 2
  | false, true, false, false | false, false, false, true => 1 + r + max 0 (3*r - 1)
  | true, false, true, false => 2*r
  | false, true, false, true => 2*(2 - r - max (1-r) (2*r))
  | true, true, false, false | false, false, true, true => 0
  | true, false, false, true | false, true, true, false => 2*(1-r)
  | true, true, true, true => 0
  | _, _, _, _ => r

theorem increment_table {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) (s : Cache) :
    four (s.inc r) = s.row r := by
  have h₀ : 0 ≤ 1-r := by linarith
  have h₁ : r ≤ 1-r := by linarith
  have h₂ : 1-r ≤ (1-r)*2 := by linarith
  have h₃ : 1-r ≤ 1 := by linarith
  have h₄ : 1 ≤ 1-r+1 := by linarith
  have h₅ : (1-r)*2+r ≤ 1-r+1 := by linarith
  have h₆ : 1-r+r*2 ≤ 1-r+1 := by linarith
  have h₇ : 1-r+1 ≤ (1-r)*2+r*2 := by linarith
  have ht : max 0 (3*r-1) = max (1-r) (r*2) - (1-r) := by
    by_cases h : 1-r ≤ r*2
    · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ 3*r-1)]
      ring
    · rw [max_eq_left (le_of_not_ge h), max_eq_left (by linarith : 3*r-1 ≤ 0)]
      ring
  rcases s with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [four, inc, V, put, folded, opened, pair, nD, nM, bit, row, one_add_one_eq_two,
      max_eq_left h₀, max_eq_left h₁, max_eq_right h₂, max_eq_right h₃, max_eq_left h₄,
      max_eq_left h₅, max_eq_left h₆, max_eq_right h₇, ht, show 2*r = r*2 by ring] <;> ring

theorem increment_sum {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) (s : Cache) :
    four (s.inc r) ≤ 2 := by
  rw [increment_table hr hr']
  have hm : max 0 (3*r-1) ≤ 1-r := max_le (by linarith) (by linarith)
  have hl : 1-r ≤ max (1-r) (2*r) := le_max_left _ _
  rcases s with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp only [row] <;> linarith

end Cache

/-! ## Expectations on completed traces

A trace can include both counterfactual cards. Only their marginals and
the explicitly stated freshness properties enter the argument. A finite
or countably supported distribution suffices even with private real coins
once the finite observable transcripts have been retained.
-/

structure Law (Ω : Type) where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : HasSum mass 1

variable {Ω T : Type}

namespace Law

variable (p : Law Ω)

def E (f : Ω → ℝ) : ℝ := ∑' x, p.mass x * f x
def FiniteMean (f : Ω → ℝ) : Prop := Summable fun x => p.mass x * f x

theorem const_fin (a : ℝ) : p.FiniteMean (fun _ => a) :=
  p.total.summable.mul_right a

theorem const_E (a : ℝ) : p.E (fun _ => a) = a := by
  rw [E, tsum_mul_right, p.total.tsum_eq, one_mul]

variable {p} {f g : Ω → ℝ}

theorem FiniteMean.add (hf : p.FiniteMean f) (hg : p.FiniteMean g) :
    p.FiniteMean (fun x => f x + g x) := by
  simp only [FiniteMean, mul_add]
  exact Summable.add hf hg

theorem FiniteMean.scale (hf : p.FiniteMean f) (a : ℝ) :
    p.FiniteMean (fun x => a * f x) := by
  simp only [FiniteMean, mul_left_comm _ a]
  exact Summable.mul_left a hf

theorem FiniteMean.dom (hg : p.FiniteMean g) (h₀ : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) :
    p.FiniteMean f :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg (p.nonneg x) (h₀ x))
    (fun x => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)) hg

theorem E_add (hf : p.FiniteMean f) (hg : p.FiniteMean g) :
    p.E (fun x => f x + g x) = p.E f + p.E g := by
  simp only [E, mul_add]
  exact tsum_add hf hg

theorem E_scale (p : Law Ω) (a : ℝ) (f : Ω → ℝ) :
    p.E (fun x => a * f x) = a * p.E f := by
  simp only [E, mul_left_comm _ a]
  exact tsum_mul_left

theorem E_le (hf : p.FiniteMean f) (hg : p.FiniteMean g) (h : ∀ x, f x ≤ g x) :
    p.E f ≤ p.E g :=
  tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)) hf hg

theorem E_congr (p : Law Ω) (h : ∀ x, f x = g x) : p.E f = p.E g := by
  rw [funext h]

end Law

open Law

/-- Entries beyond the last request are arbitrary padding. -/
structure Tape where
  len : ℕ
  atIndex : ℕ → Item

def cost (w : Ω → Tape) (x : Ω) : ℝ := (w x).len

def bill (w : Ω → Tape) (g : Ω → ℕ → ℝ) (x : Ω) : ℝ :=
  ∑ n ∈ range (w x).len, g x n

def step (w : Ω → Tape) (g : Ω → ℕ → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  if n < (w x).len then g x n else 0

theorem bill_dom (p : Law Ω) (w : Ω → Tape) (g : Ω → ℕ → ℝ)
    (h : p.FiniteMean (cost w)) {K : ℝ} (hg : ∀ x n, 0 ≤ g x n ∧ g x n ≤ K) :
    p.FiniteMean (bill w g) := by
  refine (h.scale K).dom (fun x => sum_nonneg fun n _ => (hg x n).1) (fun x => ?_)
  calc
    _ ≤ ∑ _n ∈ range (w x).len, K := sum_le_sum fun n _ => (hg x n).2
    _ = _ := by simp [cost, mul_comm]

/-- Exchange over requests is proved for unbounded stopping times. -/
theorem bill_series (p : Law Ω) (w : Ω → Tape) (g : Ω → ℕ → ℝ)
    (hg : ∀ x n, 0 ≤ g x n) (h : p.FiniteMean (bill w g)) :
    p.E (bill w g) = ∑' n, p.E (step w g n) := by
  let F := fun x n => p.mass x * step w g n x
  have row (x : Ω) : (∑' n, F x n) = p.mass x * bill w g x := by
    rw [tsum_eq_sum (s := range (w x).len) (by
      intro n hn
      simp [F, step, show ¬n < (w x).len from mt mem_range.mpr hn]), bill, mul_sum]
    exact sum_congr rfl fun n hn => by simp [F, step, mem_range.mp hn]
  have full : Summable (Function.uncurry F) := by
    apply (summable_prod_of_nonneg (fun y => mul_nonneg (p.nonneg y.1)
      (show 0 ≤ step w g y.2 y.1 by unfold step; split; exact hg _ _; exact le_rfl))).mpr
    constructor
    · intro x
      apply summable_of_ne_finset_zero (s := range (w x).len)
      intro n hn
      simp [Function.uncurry, F, step, show ¬n < (w x).len from mt mem_range.mpr hn]
    · change Summable (fun x => ∑' n, F x n)
      simp only [row]
      exact h
  have swap := (tsum_comm full).symm
  simp only [row] at swap
  exact swap

/-- At each request, conditional on its occurrence and the predictable
tag, the item has the same law q. Equality against all functions of the
finite tag and item is the discrete conditional-law identity. -/
def Fresh (p : Law Ω) (q : Item → ℝ) (w : Ω → Tape) (tag : Ω → ℕ → T) : Prop :=
  ∀ (n : ℕ) (f : T → Item → ℝ),
    p.E (step w (fun x i => f (tag x i) ((w x).atIndex i)) n) =
    p.E (step w (fun x i => avg q (f (tag x i))) n)

/-- Any adaptive stopping rule, including a zero-length stage. -/
theorem stopped_price {p : Law Ω} {q : Item → ℝ} {w : Ω → Tape} {tag : Ω → ℕ → T}
    (hfresh : Fresh p q w tag) (hlen : p.FiniteMean (cost w))
    (f : T → Item → ℝ) {K k : ℝ} (hf : ∀ t j, 0 ≤ f t j ∧ f t j ≤ K)
    (ha : ∀ t, 0 ≤ avg q (f t) ∧ avg q (f t) ≤ k) :
    p.E (bill w (fun x i => f (tag x i) ((w x).atIndex i))) ≤ k * p.E (cost w) := by
  let g := fun (x : Ω) i => avg q (f (tag x i))
  have hb := bill_dom p w g hlen (fun x i => ha (tag x i))
  rw [bill_series p w _ (fun _ _ => (hf _ _).1)
    (bill_dom p w _ hlen (fun _ _ => hf _ _))]
  simp_rw [hfresh _ f]
  rw [← bill_series p w g (fun _ _ => (ha _).1) hb, ← p.E_scale k]
  refine E_le hb (hlen.scale k) (fun x => ?_)
  calc
    _ ≤ ∑ _n ∈ range (w x).len, k := sum_le_sum fun n _ => (ha _).2
    _ = _ := by simp [cost, mul_comm]

theorem avg_nonneg {q f : Item → ℝ} (hq : ∀ j, 0 ≤ q j) (hf : ∀ j, 0 ≤ f j) :
    0 ≤ avg q f :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg (hq _) (hf _))
    (mul_nonneg (hq _) (hf _))) (mul_nonneg (hq _) (hf _))) (mul_nonneg (hq _) (hf _))

theorem Cache.opened_bounds (s : Cache) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ s.opened t ∧ s.opened t ≤ 2 := by
  have hd : 0 ≤ s.nD ∧ s.nD ≤ 2 := by
    unfold nD
    constructor <;> linarith [(bit_bounds s.d₀).1, (bit_bounds s.d₀).2,
      (bit_bounds s.d₁).1, (bit_bounds s.d₁).2]
  have hm : 0 ≤ s.nM ∧ s.nM ≤ 2 := by
    unfold nM
    constructor <;> linarith [(bit_bounds s.m₀).1, (bit_bounds s.m₀).2,
      (bit_bounds s.m₁).1, (bit_bounds s.m₁).2]
  have hu := sub_nonneg.mpr ht'
  exact ⟨add_nonneg (mul_nonneg hu hd.1) (mul_nonneg ht hm.1),
    (add_le_add (mul_le_mul_of_nonneg_left hd.2 hu)
      (mul_le_mul_of_nonneg_left hm.2 ht)).trans (by linarith)⟩

theorem Cache.V_bounds (s : Cache) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ s.V r ∧ s.V r ≤ 2 := by
  have h := s.opened_bounds hr hr'
  refine ⟨h.1.trans (le_max_right _ _), max_le ?_ h.2⟩
  unfold folded
  linarith [(bit_bounds s.pair).2]

/-- The first item is available at unit cost. The common tape contains
only the *additional* requests before the cut. -/
def seen (first : Item) (w : Tape) : ℕ → Cache
  | 0 => Cache.empty.put first
  | n+1 => (seen first w n).put (w.atIndex n)

def stock (first : Ω → Item) (w : Ω → Tape) (x : Ω) : Cache :=
  seen (first x) (w x) (w x).len

theorem stock_live (first : Ω → Item) (w : Ω → Tape) (x : Ω) : (stock first w x).live := by
  unfold stock
  cases (w x).len <;> rw [seen] <;> exact Cache.put_live _ _

theorem telescope {r : ℝ} (hr' : r ≤ 1/2) (a : Item) (w : Tape) (N : ℕ) :
    (seen a w N).V r = (1-r) + ∑ n ∈ range N, (seen a w n).inc r (w.atIndex n) := by
  induction N with
  | zero => simp [seen, Cache.singleton hr']
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, Cache.inc, seen]
    ring

theorem early_price {p : Law Ω} {q : Item → ℝ} {m r : ℝ}
    (hq : ∀ j, 0 ≤ q j) (hm : ∀ j, q j ≤ m) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    {first : Ω → Item} {w : Ω → Tape} (hlen : p.FiniteMean (cost w))
    (hfresh : Fresh p q w (fun x => seen (first x) (w x))) :
    p.E (fun x => (stock first w x).V r) ≤ 1-r + 2*m*p.E (cost w) := by
  have hr₁ : r ≤ 1 := by linarith
  have hm₀ := (hq (D false)).trans (hm _)
  have hf (s : Cache) (j : Item) : 0 ≤ s.inc r j ∧ s.inc r j ≤ 2 := by
    refine ⟨s.inc_nonneg hr hr₁ j, ?_⟩
    unfold Cache.inc
    linarith [(s.V_bounds hr hr₁).1, ((s.put j).V_bounds hr hr₁).2]
  have ha (s : Cache) : 0 ≤ avg q (s.inc r) ∧ avg q (s.inc r) ≤ 2*m := by
    refine ⟨avg_nonneg hq (fun j => (hf s j).1), ?_⟩
    apply (price_four hm (fun j => (hf s j).1)).trans
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (s.increment_sum hr hr') hm₀
  have bound := stopped_price hfresh hlen (fun s => s.inc r) hf ha
  let g := fun x n => (seen (first x) (w x) n).inc r ((w x).atIndex n)
  have he (x : Ω) : (stock first w x).V r = (1-r) + bill w g x :=
    telescope hr' _ _ _
  rw [p.E_congr he, E_add (p.const_fin _) (bill_dom p w g hlen (fun _ _ => hf _ _)),
    p.const_E]
  exact add_le_add_left bound _

/-! ## Pathwise delivery and the two late tapes -/

variable {Z : Type}

/-- Both branches retain the fresh report. A folded cut also records
the common first word. -/
inductive Cut (Z : Type)
  | R (z : Z)
  | U (i : Bool) (z : Z)
  deriving Fintype

open Cut

def output (i mixed : Bool) : Item := if mixed then M i else D i
def need (i b : Bool) : Item := if b = i then D i else M i

def eligible (s : Cache) (w : Tape) (j : Item) : Prop :=
  s.has j = true ∨ ∃ n < w.len, w.atIndex n = j

def Cut.report : Cut Z → Z
  | R z | U _ z => z

def Cut.word (b : Bool) : Cut Z → Bool
  | R _ => b
  | U i _ => i

def delivered (c : Cut Z) (a : Bool → Bool) (b : Bool) : Item :=
  output (c.word b) (a b)

/-- Which card needs the double is fixed by the report, before later
draws. For the switches in the paper the test is zero. -/
def side (u : ℝ) (b : Bool) : Bool := if u ≤ 1/2 then b else !b

def score (u : ℝ) (b j : Bool) : ℝ := if b = j then u else 0

def fee (t : Z → ℝ) (b : Bool) : Cut Z → Item → ℝ
  | R z, D j => score (1 - t z) b j
  | R z, M j => score (t z) b j
  | U i z, j => if j = need i (side (t z) b) then 1 else 0

theorem fee_bounds {t : Z → ℝ} (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1)
    (b : Bool) (c : Cut Z) (j : Item) : 0 ≤ fee t b c j ∧ fee t b c j ≤ 1 := by
  cases c with
  | U i z => simp only [fee]; split <;> simp
  | R z =>
    cases j <;> simp only [fee, score] <;> split <;>
      constructor <;> linarith [(ht z).1, (ht z).2]

theorem fee_four (t : Z → ℝ) (b : Bool) (c : Cut Z) : four (fee t b c) = 1 := by
  cases c with
  | R z => cases b <;> simp [four, fee, score]
  | U i z => cases i <;> cases h : side (t z) b <;> simp [four, fee, need, h]

def late (t : Z → ℝ) (w : Bool → Tape) (c : Cut Z) (b : Bool) : ℝ :=
  ∑ n ∈ range (w b).len, fee t b c ((w b).atIndex n)

theorem late_nonneg {t : Z → ℝ} (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1)
    (w : Bool → Tape) (c : Cut Z) (b : Bool) : 0 ≤ late t w c b :=
  sum_nonneg fun _ _ => (fee_bounds ht _ _ _).1

theorem late_hit {t : Z → ℝ} (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1)
    {w : Bool → Tape} (c : Cut Z) {b : Bool} {j : Item}
    (h : ∃ n < (w b).len, (w b).atIndex n = j) : fee t b c j ≤ late t w c b := by
  obtain ⟨n, hn, rfl⟩ := h
  exact single_le_sum (f := fun k => fee t b c ((w b).atIndex k))
    (fun _ _ => (fee_bounds ht _ _ _).1) (mem_range.mpr hn)

def saved (s : Cache) (u : ℝ) (b : Bool) : ℝ :=
  (1-u) * bit (s.has (D b)) + u * bit (s.has (M b))

def prize (u : ℝ) (mix : Bool) : ℝ := if mix then u else 1-u

theorem cover_one_R {t : Z → ℝ} (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1)
    {s : Cache} {w : Bool → Tape} (z : Z) {b a : Bool}
    (h : eligible s (w b) (output b a)) :
    prize (t z) a ≤ saved s (t z) b + late t w (R z) b := by
  have hd := mul_nonneg (sub_nonneg.mpr (ht z).2) (bit_bounds (s.has (D b))).1
  have hm := mul_nonneg (ht z).1 (bit_bounds (s.has (M b))).1
  have hl := late_nonneg ht w (R z) b
  rcases h with hc | hh
  · apply le_add_of_le_of_nonneg _ hl
    cases a
    · simp [output] at hc
      simpa [saved, prize, hc, show bit true = 1 by rfl] using
        (le_add_of_nonneg_right hm : 1 - t z ≤ 1 - t z + _)
    · simp [output] at hc
      simpa [saved, prize, hc, show bit true = 1 by rfl] using
        (le_add_of_nonneg_left hd : t z ≤ _ + t z)
  · apply le_add_of_nonneg_of_le (add_nonneg hd hm)
    have hit := late_hit (w := w) (b := b) ht (R z) hh
    cases a <;> simpa [output, fee, score, prize] using hit

theorem cover_R {t : Z → ℝ} (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1)
    {s : Cache} {w : Bool → Tape} {a : Bool → Bool} (z : Z)
    (h : ∀ b, eligible s (w b) (output b (a b))) :
    prize (t z) (a false) + prize (t z) (a true) ≤
      s.opened (t z) + late t w (R z) false + late t w (R z) true := by
  have e : s.opened (t z) = saved s (t z) false + saved s (t z) true := by
    simp only [Cache.opened, Cache.nD, Cache.nM, saved, Cache.has]
    ring
  rw [e]
  linarith only [cover_one_R (w := w) ht z (h false), cover_one_R (w := w) ht z (h true)]

theorem cover_U {t : Z → ℝ} (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1)
    {s : Cache} {w : Bool → Tape} (r : ℝ) (i : Bool) (z : Z) {sw : Bool}
    (h : sw = true → ∀ b, eligible s (w b) (need i (side (t z) b))) :
    1-r + bit sw ≤ s.folded r + late t w (U i z) false + late t w (U i z) true := by
  have h₀ := late_nonneg ht w (U i z) false
  have h₁ := late_nonneg ht w (U i z) true
  have hp := (bit_bounds s.pair).1
  unfold Cache.folded
  by_cases hs : sw = true
  · rw [hs, show bit true = 1 by rfl]
    have dichotomy (b : Bool) : s.has (need i (side (t z) b)) = true ∨ 1 ≤ late t w (U i z) b := by
      rcases h hs b with he | he
      · exact Or.inl he
      · right
        simpa [fee] using late_hit (w := w) (b := b) ht (U i z) he
    rcases dichotomy false with hf | hf
    · rcases dichotomy true with hg | hg
      · have hp' : s.pair = true := by
          by_cases hdir : t z ≤ 1/2 <;> cases i <;>
            simp only [side, if_pos, if_neg, hdir] at hf hg <;>
            simp [need, Cache.has] at hf hg <;> simp [Cache.pair, hf, hg]
        rw [hp', show bit true = 1 by rfl]
        linarith
      · linarith
    · linarith
  · rw [show bit sw = 0 by simp [bit, hs]]
    linarith

def credit (r : ℝ) (t : Z → ℝ) (s : Cache) : Cut Z → ℝ
  | R z => s.opened (t z)
  | U _ _ => s.folded r

/-- The signed number of mixed outputs on the two cards. Each card
contributes +1 for its favoured prefix and -1 for the other prefix. -/
def contrast (a : Bool → Bool) : Cut Z → ℝ
  | R _ => bit (a false) + bit (a true)
  | U i _ => bit (a i) - bit (a (!i))

def base (r : ℝ) (t : Z → ℝ) : Cut Z → ℝ
  | R z => 2 * (1 - t z)
  | U _ _ => 1-r

def reward (r : ℝ) (t : Z → ℝ) (a : Bool → Bool) (c : Cut Z) : ℝ :=
  base r t c + (2*t c.report-1) * contrast a c

theorem reward_R (r : ℝ) (t : Z → ℝ) (a : Bool → Bool) (z : Z) :
    reward r t a (R z) = prize (t z) (a false) + prize (t z) (a true) := by
  cases hf : a false <;> cases hg : a true <;>
    simp [reward, base, contrast, Cut.report, bit, prize, hf, hg] <;> ring

theorem reward_switch (r : ℝ) {t : Z → ℝ} {a : Bool → Bool} {i : Bool} {z : Z}
    (ht : t z = 0) (hh : a i = false) (hl : a (!i) = true) :
    reward r t a (U i z) = 1-r + 1 := by
  simp [reward, base, contrast, Cut.report, bit, ht, hh, hl]

theorem positive_switch {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (a : Bool → Bool) (i : Bool)
    (h : 0 < (2*u-1) * (bit (a i) - bit (a (!i)))) :
    (2*u-1) * (bit (a i) - bit (a (!i))) ≤ 1 ∧
      ∀ b, output i (a b) = need i (side u b) := by
  have options (b : Bool) : b = i ∨ b = !i := by cases i <;> cases b <;> simp
  cases hi : a i <;> cases hj : a (!i) <;> simp [bit, hi, hj] at h
  · have hu' : u ≤ 1/2 := by linarith
    refine ⟨by simp [bit]; linarith [hu.1], fun b => ?_⟩
    simp only [side, hu', if_pos, if_neg]
    rcases options b with rfl | rfl <;> simp [output, need, hi, hj]
  · have hu' : ¬u ≤ 1/2 := by linarith
    refine ⟨by simp [bit]; linarith [hu.2], fun b => ?_⟩
    simp only [side, hu', if_pos, if_neg]
    rcases options b with rfl | rfl <;> simp [output, need, hi, hj]

theorem cover {t : Z → ℝ} (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1) (r : ℝ)
    {s : Cache} {w : Bool → Tape} {a : Bool → Bool} {c : Cut Z}
    (h : ∀ b, eligible s (w b) (delivered c a b)) :
    reward r t a c ≤ credit r t s c + late t w c false + late t w c true := by
  cases c with
  | R z => rw [reward_R]; exact cover_R ht z h
  | U i z =>
    simp only [reward, base, contrast, Cut.report, credit]
    by_cases hp : 0 < (2*t z-1) * (bit (a i) - bit (a (!i)))
    · obtain ⟨hb, he⟩ := positive_switch (ht z) a i hp
      apply (add_le_add_left hb (1-r)).trans
      apply cover_U (w := w) (sw := true) ht r i z
      intro _ b
      rw [← he]
      exact h b
    · apply (add_le_add_left (le_of_not_gt hp) (1-r)).trans
      exact cover_U (w := w) (sw := false) ht r i z (by simp)

/-! ## Integrating the pathwise certificate -/

theorem Law.fin_image (p : Law Ω) {I : Type} [Fintype I] (u : Ω → I) (f : I → ℝ) :
    p.FiniteMean (fun x => f (u x)) := by
  classical
  let δ (i : I) (x : Ω) : ℝ := if u x = i then 1 else 0
  have hi (i : I) : p.FiniteMean (δ i) := by
    apply (p.const_fin 1).dom <;> intro x <;> simp only [δ] <;> split <;> simp
  have hs := summable_sum (s := univ) (f := fun i x => p.mass x * (f i * δ i x))
    (fun i _ => (hi i).scale (f i))
  simpa [FiniteMean, δ] using hs

theorem Law.E_sub {p : Law Ω} {f g : Ω → ℝ} (hf : p.FiniteMean f) (hg : p.FiniteMean g) :
    p.E (fun x => f x - g x) = p.E f - p.E g := by
  simp only [E, mul_sub]
  exact tsum_sub hf hg

structure Play (Ω Z : Type) where
  first : Ω → Item
  early : Ω → Tape
  cut : Ω → Cut Z
  mix : Ω → Bool → Bool
  tails : Ω → Bool → Tape

namespace Play

variable (g : Play Ω Z)

def cache := stock g.first g.early
def tail (b : Bool) := fun x => g.tails x b
def count (p : Law Ω) (b : Bool) : ℝ := 1 + p.E (cost g.early) + p.E (cost (g.tail b))
def paid (t : Z → ℝ) (b : Bool) (x : Ω) := late t (g.tails x) (g.cut x) b

end Play

/-- No freshness of a draw given its eventual use is required. -/
structure Sampling (p : Law Ω) (g : Play Ω Z) (q : Item → ℝ) : Prop where
  pos : ∀ j, 0 ≤ q j
  total : four q = 1
  first : ∀ j, p.E (fun x => if g.first x = j then 1 else 0) = q j
  common_fin : p.FiniteMean (cost g.early)
  common : Fresh p q g.early (fun x => seen (g.first x) (g.early x))
  tail_fin : ∀ b, p.FiniteMean (cost (g.tail b))
  tail : ∀ b, Fresh p q (g.tail b) (fun x _ => g.cut x)
  use : ∀ x b, eligible (g.cache x) (g.tails x b) (delivered (g.cut x) (g.mix x) b)

variable {p : Law Ω} {g : Play Ω Z} {q : Item → ℝ} {r d m : ℝ}
  {A B t : Z → ℝ}

theorem late_price (hs : Sampling p g q) (hm : ∀ j, q j ≤ m)
    (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1) (b : Bool) :
    p.FiniteMean (g.paid t b) ∧ p.E (g.paid t b) ≤ m*p.E (cost (g.tail b)) := by
  have ha (c : Cut Z) : 0 ≤ avg q (fee t b c) ∧ avg q (fee t b c) ≤ m := by
    have h := fun j => (fee_bounds ht b c j).1
    exact ⟨avg_nonneg hs.pos h, (price_four hm h).trans (by rw [fee_four, mul_one])⟩
  exact ⟨bill_dom p (g.tail b)
    (fun x i => fee t b (g.cut x) ((g.tail b x).atIndex i)) (hs.tail_fin b)
    (fun _ _ => fee_bounds ht _ _ _),
    stopped_price (hs.tail b) (hs.tail_fin b) (fee t b) (fee_bounds ht b) ha⟩

variable [Fintype Z]

def dot (a b : Z → ℝ) : ℝ := ∑ z, a z * b z

/-- Resample the report only on R, leaving both the cache and all U
observations intact. -/
def redraw (B : Z → ℝ) (f : Cache → Cut Z → ℝ) (s : Cache) : Cut Z → ℝ
  | R _ => ∑ z, B z * f s (R z)
  | U i z => f s (U i z)

def FreshReport (p : Law Ω) (g : Play Ω Z) (B : Z → ℝ) : Prop :=
  ∀ f : Cache → Cut Z → ℝ, p.E (fun x => f (g.cache x) (g.cut x)) =
    p.E (fun x => redraw B f (g.cache x) (g.cut x))

theorem opened_mean (hB : ∑ z, B z = 1) (hr : dot B t = r) (s : Cache) :
    ∑ z, B z * s.opened (t z) = s.opened r := by
  simp only [Cache.opened, mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul,
    mul_sub, mul_one, sum_sub_distrib, hB, ← hr, dot]

theorem credit_price (hf : FreshReport p g B) (hB : ∑ z, B z = 1) (hr : dot B t = r) :
    p.E (fun x => credit r t (g.cache x) (g.cut x)) ≤
      p.E (fun x => (g.cache x).V r) := by
  rw [hf (credit r t)]
  apply E_le (p.fin_image (fun x => (g.cache x, g.cut x))
    (fun sc => redraw B (credit r t) sc.1 sc.2)) (p.fin_image g.cache (fun s => s.V r))
  intro x
  cases g.cut x with
  | R z =>
    change (∑ z, B z * (g.cache x).opened (t z)) ≤ _
    rw [opened_mean hB hr]
    exact le_max_right _ _
  | U i z => exact le_max_left _ _

theorem adaptive_bill (hs : Sampling p g q) (hm : ∀ j, q j ≤ m)
    (hf : FreshReport p g B) (hB : ∑ z, B z = 1)
    (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1) (hr : dot B t = r) (hr₀ : 0 ≤ r) (hr' : r ≤ 1/2) :
    p.E (fun x => reward r t (g.mix x) (g.cut x)) ≤
      1-r + m * (g.count p false + g.count p true - 2) := by
  have h₀ := late_price hs hm ht false
  have h₁ := late_price hs hm ht true
  have he : p.E (fun x => (g.cache x).V r) ≤ 1-r + 2*m*p.E (cost g.early) :=
    early_price hs.pos hm hr₀ hr' hs.common_fin hs.common
  have hc := credit_price hf hB hr
  have fin := p.fin_image (fun x => (g.cache x, g.cut x)) (fun sc => credit r t sc.1 sc.2)
  have hb := E_le (p.fin_image (fun x => (g.mix x, g.cut x))
    (fun ac => reward r t ac.1 ac.2)) ((fin.add h₀.1).add h₁.1)
    (fun x => cover (w := g.tails x) ht r (hs.use x))
  rw [E_add (fin.add h₀.1) h₁.1, E_add fin h₀.1] at hb
  unfold Play.count
  linarith only [hb, hc, he, h₀.2, h₁.2]

/-! ## From continuation probabilities to equation (2)

The signed certificate needs only the first-word split and the mixed
cells. In particular it never divides by the mass of a report.
-/

def lo (d : ℝ) : ℝ := (1-d)/2
def hi (d : ℝ) : ℝ := (1+d)/2

def earlyRead : Cut Z → ℝ
  | R _ => 1
  | U _ _ => 0

def mixed (g : Play Ω Z) (b i : Bool) (x : Ω) : ℝ :=
  if delivered (g.cut x) (g.mix x) b = M i then 1 else 0

variable [DecidableEq Z]

/-- On card b the cell for prefix i has first-word mass l A, plus
d B if b = i. Its mixed continuation probability is l or h. -/
def MixedTarget (p : Law Ω) (g : Play Ω Z) (d : ℝ) (A B : Z → ℝ) : Prop :=
  ∀ b i z, p.E (fun x => if (g.cut x).report = z then mixed g b i x else 0) =
    (if b = i then lo d else hi d) *
      (lo d * A z + (if b = i then d else 0) * B z)

theorem mixed_test (h : MixedTarget p g d A B) (b i : Bool) (u : Z → ℝ) :
    p.E (fun x => u (g.cut x).report * mixed g b i x) =
      (if b = i then lo d else hi d) *
        (lo d * dot A u + (if b = i then d else 0) * dot B u) := by
  let cell (z : Z) (x : Ω) := if (g.cut x).report = z then mixed g b i x else 0
  have fin (z : Z) : p.FiniteMean (cell z) :=
    p.fin_image (fun x => (g.cut x, g.mix x))
      (fun ca => if ca.1.report = z then
        (if delivered ca.1 ca.2 b = M i then 1 else 0) else 0)
  have split_cell (x : Ω) :
      u (g.cut x).report * mixed g b i x = ∑ z, u z * cell z x := by
    simp [cell]
  rw [p.E_congr split_cell, E]
  simp only [mul_sum]
  rw [tsum_sum (f := fun z x => p.mass x * (u z * cell z x))
    (fun z _ => (fin z).scale _)]
  simp only [dot, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  change p.E (fun x => u z * cell z x) = _
  rw [p.E_scale, show p.E (cell z) = _ from h b i z]
  ring

theorem signed_count (g : Play Ω Z) (x : Ω) :
    contrast (g.mix x) (g.cut x) =
      (mixed g false false x + mixed g true true x) -
      (mixed g true false x + mixed g false true x) := by
  unfold mixed
  cases g.cut x with
  | R z =>
    cases hf : g.mix x false <;> cases ht : g.mix x true <;>
      simp [contrast, delivered, Cut.word, output, bit, hf, ht]
  | U i z =>
    cases i <;> cases hf : g.mix x false <;> cases ht : g.mix x true <;>
      simp [contrast, delivered, Cut.word, output, bit, hf, ht]

theorem contrast_mean (h : MixedTarget p g d A B) (u : Z → ℝ) :
    p.E (fun x => u (g.cut x).report * contrast (g.mix x) (g.cut x)) =
      2 * lo d * d * (dot B u - dot A u) := by
  let f := fun b i x => u (g.cut x).report * mixed g b i x
  have fin (b i : Bool) : p.FiniteMean (f b i) :=
    p.fin_image (fun x => (g.cut x, g.mix x)) (fun ca => u ca.1.report *
      (if delivered ca.1 ca.2 b = M i then 1 else 0))
  simp only [signed_count, mul_sub, mul_add]
  rw [E_sub ((fin false false).add (fin true true)) ((fin true false).add (fin false true)),
    E_add (fin false false) (fin true true), E_add (fin true false) (fin false true)]
  simp [f, mixed_test h, lo, hi]
  ring

theorem base_mean (hf : FreshReport p g B) (hB : ∑ z, B z = 1)
    (hr : dot B t = r) (hR : p.E (fun x => earlyRead (g.cut x)) = d) :
    p.E (fun x => base r t (g.cut x)) = (1-r)*(1+d) := by
  have havg : (∑ z, B z * (2 * (1-t z))) = 2 * (1-r) := by
    simp_rw [show ∀ z, B z * (2 * (1-t z)) = 2 * (B z - B z * t z) by intro z; ring]
    rw [← mul_sum, sum_sub_distrib, hB, ← hr]
    rfl
  have he (x : Ω) : redraw B (fun _ => base r t) (g.cache x) (g.cut x) =
      (1-r) + (1-r) * earlyRead (g.cut x) := by
    cases g.cut x <;> simp [redraw, base, earlyRead, havg]
    ring
  rw [hf (fun _ => base r t), p.E_congr he, E_add (p.const_fin _)
    ((p.fin_image g.cut earlyRead).scale _), p.const_E, p.E_scale, hR]
  ring

theorem reward_mean (h : MixedTarget p g d A B) (hf : FreshReport p g B)
    (hA : ∑ z, A z = 1) (hB : ∑ z, B z = 1) (hr : dot B t = r)
    (hR : p.E (fun x => earlyRead (g.cut x)) = d) :
    p.E (fun x => reward r t (g.mix x) (g.cut x)) =
      (1-r)*(1+d) + 4 * lo d * d * (r - dot A t) := by
  let u := fun z => 2*t z-1
  have affine (P : Z → ℝ) (hP : ∑ z, P z = 1) : dot P u = 2 * dot P t - 1 := by
    simp only [dot, u]
    simp_rw [show ∀ z, P z * (2*t z-1) = 2*(P z*t z) - P z by intro z; ring]
    rw [sum_sub_distrib, ← mul_sum, hP]
  have fin := p.fin_image (fun x => (g.mix x, g.cut x))
    (fun ac => u ac.2.report * contrast ac.1 ac.2)
  unfold reward
  rw [E_add (p.fin_image g.cut (base r t)) fin, base_mean hf hB hr hR,
    contrast_mean h u, affine A hA, affine B hB, hr]
  ring

/-- The coefficient of a particular test. Taking a maximizing test
identifies this expression with the article's alpha. -/
def coefficient (A B t : Z → ℝ) := 2 + 2 * (dot B t - 2 * dot A t)

theorem dot_nonneg (hA : ∀ z, 0 ≤ A z) (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1) :
    0 ≤ dot A t := sum_nonneg fun z _ => mul_nonneg (hA z) (ht z).1

theorem equation4 {C : ℝ} (hs : Sampling p g q) (hm : ∀ j, q j ≤ m)
    (hC : ∀ b, g.count p b ≤ C) (hf : FreshReport p g B)
    (hA : ∑ z, A z = 1) (hB : ∑ z, B z = 1)
    (ha : ∀ z, 0 ≤ A z) (hb : ∀ z, 0 ≤ B z)
    (hd : 0 ≤ d) (hR : p.E (fun x => earlyRead (g.cut x)) = d)
    (h : MixedTarget p g d A B) (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1)
    (hr : dot B t ≤ 1/2) :
    d * (coefficient A B t - 2*d) ≤
      d * (coefficient A B t - 4*d*(dot B t - dot A t)) ∧
    d * (coefficient A B t - 4*d*(dot B t - dot A t)) ≤ 4*m*(C-1) := by
  constructor
  · apply mul_le_mul_of_nonneg_left _ hd
    have hc := mul_le_mul_of_nonneg_left
      (show dot B t - dot A t ≤ 1/2 by linarith [dot_nonneg ha ht]) hd
    linarith only [hc]
  · have bill' := adaptive_bill hs hm hf hB ht rfl (dot_nonneg hb ht) hr
    rw [reward_mean h hf hA hB rfl hR] at bill'
    have hm₀ := (hs.pos (D false)).trans (hm _)
    have hc := mul_le_mul_of_nonneg_left (add_le_add (hC false) (hC true)) hm₀
    unfold coefficient
    unfold lo at bill'
    linarith only [bill', hc]

/-! ## Removing the proposal law -/

def hit (j k : Item) : ℝ := if k = j then 1 else 0
def hits (j : Item) (w : Ω → Tape) := bill w (fun x n => hit j ((w x).atIndex n))

theorem hit_bounds (j k : Item) : 0 ≤ hit j k ∧ hit j k ≤ 1 := by
  unfold hit
  split <;> simp

theorem hit_price {w : Ω → Tape} {tag : Ω → ℕ → T} (hp : ∀ j, 0 ≤ q j)
    (hf : Fresh p q w tag) (hl : p.FiniteMean (cost w)) (j : Item) :
    p.FiniteMean (hits j w) ∧ p.E (hits j w) ≤ q j * p.E (cost w) := by
  have hu : avg q (hit j) = q j := by
    cases j with
    | D i | M i => cases i <;> simp [avg, four, hit]
  exact ⟨bill_dom p w _ hl (fun _ _ => hit_bounds j _),
    stopped_price hf hl (fun _ => hit j) (fun _ => hit_bounds j)
      (fun _ => hu.symm ▸ (show 0 ≤ q j ∧ q j ≤ q j from ⟨hp j, le_rfl⟩))⟩

theorem seen_hit (a : Item) (w : Tape) (j : Item) (n : ℕ)
    (h : (seen a w n).has j = true) :
    1 ≤ hit j a + ∑ k ∈ range n, hit j (w.atIndex k) := by
  have ins (s : Cache) (k : Item) :
      (s.put k).has j = true → k = j ∨ s.has j = true := by
    cases j with
    | D i | M i =>
      cases k with
      | D b | M b => cases i <;> cases b <;> simp [Cache.put, Cache.has]
  induction n with
  | zero =>
    rcases ins Cache.empty a h with he | he
    · simp [hit, he]
    · cases j with
      | D i | M i => cases i <;> simp [Cache.empty, Cache.has] at he
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc]
    rcases ins (seen a w n) (w.atIndex n) h with he | he
    · apply le_add_of_nonneg_of_le (add_nonneg (hit_bounds _ _).1
        (sum_nonneg fun _ _ => (hit_bounds _ _).1))
      simp [hit, he]
    · exact le_add_of_le_of_nonneg (ih he) (hit_bounds _ _).1

def used (g : Play Ω Z) (b : Bool) (j : Item) (x : Ω) :=
  hit j (delivered (g.cut x) (g.mix x) b)

theorem used_le (hs : Sampling p g q) (b : Bool) (j : Item) :
    p.E (used g b j) ≤ q j * g.count p b := by
  obtain ⟨he, he'⟩ := hit_price hs.pos hs.common hs.common_fin j
  obtain ⟨hl, hl'⟩ := hit_price hs.pos (hs.tail b) (hs.tail_fin b) j
  have ha := p.fin_image g.first (hit j)
  have hu : p.FiniteMean (used g b j) := p.fin_image
    (fun x => (g.cut x, g.mix x)) (fun ca => hit j (delivered ca.1 ca.2 b))
  have h (x : Ω) : used g b j x ≤ hit j (g.first x) + hits j g.early x + hits j (g.tail b) x := by
    have h₀ : 0 ≤ hit j (g.first x) + hits j g.early x := by
      unfold hits bill
      exact add_nonneg (hit_bounds _ _).1 (sum_nonneg fun _ _ => (hit_bounds _ _).1)
    have h₁ : 0 ≤ hits j (g.tail b) x := by
      unfold hits bill
      exact sum_nonneg fun _ _ => (hit_bounds _ _).1
    unfold used hit
    split
    · next e =>
        have hel := hs.use x b
        rw [e] at hel
        rcases hel with hc | ⟨k, hk, heq⟩
        · exact le_add_of_le_of_nonneg (seen_hit _ _ _ _ hc) h₁
        · apply le_add_of_nonneg_of_le h₀
          have hh := single_le_sum (f := fun n => hit j ((g.tails x b).atIndex n))
            (fun _ _ => (hit_bounds _ _).1) (mem_range.mpr hk)
          change hit j ((g.tails x b).atIndex k) ≤ _ at hh
          rw [heq, show hit j j = 1 by simp [hit]] at hh
          exact hh
    · exact add_nonneg h₀ h₁
  have hb := E_le hu ((ha.add he).add hl) h
  have hfirst : p.E (fun x => hit j (g.first x)) = q j := hs.first j
  rw [E_add (ha.add he) hl, E_add ha he, hfirst] at hb
  unfold Play.count
  linarith only [hb, he', hl']

def favoured (b : Bool) (c : Cut Z) : ℝ := if c.word b = b then 1 else 0

def FirstTarget (p : Law Ω) (g : Play Ω Z) (d : ℝ) : Prop :=
  ∀ b, p.E (fun x => favoured b (g.cut x)) = hi d

theorem early_mass (h : FirstTarget p g d) : p.E (fun x => earlyRead (g.cut x)) = d := by
  have he (x : Ω) : favoured false (g.cut x) + favoured true (g.cut x) =
      1 + earlyRead (g.cut x) := by
    cases g.cut x with
    | R z => simp [favoured, Cut.word, earlyRead]
    | U i z => cases i <;> simp [favoured, Cut.word, earlyRead]
  have hm := p.E_congr he
  rw [E_add (p.fin_image g.cut _) (p.fin_image g.cut _),
    E_add (p.const_fin _) (p.fin_image g.cut _), p.const_E, h false, h true] at hm
  unfold hi at hm
  linarith

theorem proposal_floor {C : ℝ} (hs : Sampling p g q) (hC : ∀ b, g.count p b ≤ C)
    (hA : ∑ z, A z = 1) (hB : ∑ z, B z = 1) (hd : 0 ≤ d)
    (hw : FirstTarget p g d) (h : MixedTarget p g d A B) (j : Item) :
    lo d * hi d ≤ q j * C := by
  have hm (b : Bool) : p.E (used g b (M b)) = lo d * hi d := by
    have H := mixed_test h b b (fun _ => 1)
    simp only [dot, mul_one, one_mul, if_true, hA, hB] at H
    change p.E (mixed g b b) = _
    rw [H]
    unfold lo hi
    ring
  have hu (b : Bool) (k : Item) : p.E (used g b k) ≤ q k * C :=
    (used_le hs b k).trans (mul_le_mul_of_nonneg_left (hC b) (hs.pos k))
  cases j with
  | M b => exact (hm b).symm.le.trans (hu b _)
  | D b =>
    have split_word (x : Ω) :
        favoured b (g.cut x) = used g b (D b) x + used g b (M b) x := by
      unfold used hit delivered favoured
      cases g.mix x b <;> simp [output]
    have fin (k : Item) : p.FiniteMean (used g b k) :=
      p.fin_image (fun x => (g.cut x, g.mix x)) (fun ca => hit k (delivered ca.1 ca.2 b))
    have H := p.E_congr split_word
    rw [hw b, E_add (fin _) (fin _), hm] at H
    apply le_trans _ (hu b _)
    unfold lo hi at *
    linarith only [H, hd, sq_nonneg d]

theorem proposal_cap {C : ℝ} (hq : four q = 1) (hp : ∀ j, 0 ≤ q j)
    (hfloor : ∀ j, lo d * hi d ≤ q j * C) (hd : 0 ≤ d) (hc : C ≤ 1+4*d)
    (j : Item) : q j ≤ (1+12*d)/4 := by
  have hu : q j ≤ 1 := by
    unfold four at hq
    cases j with
    | D i | M i =>
      cases i <;> linarith only [hq, hp (D false), hp (D true), hp (M false), hp (M true)]
  have hrest : 3 * (lo d * hi d) ≤ (1-q j)*C := by
    have ht := congrArg (fun a => a*C) hq
    simp only [four, add_mul, one_mul] at ht
    cases j with
    | D i | M i =>
      cases i <;> linarith only [ht, hfloor (D false), hfloor (D true),
        hfloor (M false), hfloor (M true)]
  have H := hrest.trans (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hu))
  unfold lo hi at H
  apply le_of_mul_le_mul_right _ (show 0 < 1+4*d by linarith)
  linarith only [H, sq_nonneg d]

/-- Lower side of (1), for every feasible test and every protocol in
the normalized cut model. No symmetry of the proposal law is used. -/
theorem lower_bound {C : ℝ} (hs : Sampling p g q) (hC : ∀ b, g.count p b ≤ C)
    (hf : FreshReport p g B) (hA : ∑ z, A z = 1) (hB : ∑ z, B z = 1)
    (ha : ∀ z, 0 ≤ A z) (hb : ∀ z, 0 ≤ B z)
    (hd : 0 ≤ d) (hw : FirstTarget p g d) (h : MixedTarget p g d A B)
    (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1) (hr : dot B t ≤ 1/2) :
    1 + d*(coefficient A B t-2*d)/(1+12*d) ≤ C := by
  have hpos : 0 < 1+12*d := by linarith
  suffices H : d*(coefficient A B t-2*d) ≤ (C-1)*(1+12*d) by
    linarith only [(div_le_iff hpos).mpr H]
  by_cases hc : C ≤ 1+4*d
  · have hm := proposal_cap hs.total hs.pos (proposal_floor hs hC hA hB hd hw h) hd hc
    have he := equation4 hs hm hC hf hA hB ha hb hd (early_mass hw) h ht hr
    linarith only [he.1.trans he.2]
  · have ha' : coefficient A B t ≤ 3 := by
      unfold coefficient
      linarith [dot_nonneg ha ht]
    have h₁ := mul_le_mul_of_nonneg_left ha' hd
    have h₂ := mul_le_mul_of_nonneg_right (le_of_not_ge hc) hpos.le
    linarith only [h₁, h₂, hd, sq_nonneg d]

/-! ## Two local failures under marginal laws alone -/

namespace Stress

def mate : Item → Item
  | D i => M i
  | M i => D i

def uniform (_ : Item) : ℝ := 1/4

/-- Couple a uniform first item with its same-prefix mate. Both marginals
are uniform, yet the second request increases V by one, above 2m. -/
theorem coupled_draws (hr' : r ≤ 1/2) :
    four uniform = 1 ∧
    (∀ k, avg uniform (hit k) = 1/4 ∧ avg uniform (fun j => hit k (mate j)) = 1/4) ∧
    2*(1/4 : ℝ) < avg uniform (fun j => (Cache.empty.put j).inc r (mate j)) := by
  have h (j : Item) : (Cache.empty.put j).inc r (mate j) = 1 := by
    rw [Cache.inc, Cache.singleton hr']
    have hu : 1 ≤ 1-r+1 := by linarith
    cases j with
    | D i | M i =>
      cases i <;> simp [Cache.V, Cache.folded, Cache.opened, Cache.nD, Cache.nM, Cache.pair,
        Cache.put, Cache.empty, mate, bit, max_eq_left hu]
  refine ⟨by unfold four uniform; norm_num, ?_, ?_⟩
  · intro k
    cases k with
    | D i | M i => cases i <;> simp [avg, four, uniform, hit, mate]
  · simp only [avg, four, uniform, h]
    norm_num

/-- A report has test mean r but reveals which two-type cache occurred.
Both cards can deliver the rewarded item from the cache on every play. -/
theorem coupled_report (hr : 0 < r) (hr' : r ≤ 1/2) :
    let dd : Cache := ⟨true, false, true, false⟩
    let mm : Cache := ⟨false, true, false, true⟩
    (1-r)*0 + r*1 = r ∧
    (1-r)*dd.V r + r*mm.V r < (1-r)*dd.opened 0 + r*mm.opened 1 := by
  dsimp only
  refine ⟨by ring, ?_⟩
  have hdd : 1-r ≤ (1-r)*2 := by linarith
  have hmm : max (1-r) (r*2) ≤ 1 := max_le (by linarith) (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hmm hr.le
  have h₂ := mul_nonneg hr.le (show 0 ≤ 1-r by linarith)
  simp [Cache.V, Cache.folded, Cache.opened, Cache.nD, Cache.nM, Cache.pair,
    bit, one_add_one_eq_two, max_eq_right hdd]
  linarith only [h₁, h₂, hr]

end Stress

#print axioms Cache.singleton_iff
#print axioms Cache.inc_nonneg
#print axioms Cache.increment_table
#print axioms Cache.increment_sum
#print axioms stock_live
#print axioms stopped_price
#print axioms early_price
#print axioms late_price
#print axioms cover_R
#print axioms cover_U
#print axioms reward_R
#print axioms reward_switch
#print axioms positive_switch
#print axioms cover
#print axioms credit_price
#print axioms adaptive_bill
#print axioms reward_mean
#print axioms equation4
#print axioms used_le
#print axioms proposal_floor
#print axioms proposal_cap
#print axioms lower_bound
#print axioms Stress.coupled_draws
#print axioms Stress.coupled_report

end RptValue
