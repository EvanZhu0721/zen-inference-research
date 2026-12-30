import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Finite probability proof for §3 of monograph/derivations/erasure.md.
All laws are evaluated at a fixed input. In a delivery flag, true means
the correct value is available and false means erasure. A sign uses true
for +1. The only way two runs are multiplied below is by independent draws.
-/

noncomputable section
namespace UniformErasure
open Finset

/-- A probability table, including the mass of every rejected outcome. -/
structure Law (α : Type) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

abbrev Coin := Law Bool

namespace Law
variable {α β : Type} [Fintype α] [Fintype β]

def mix (w : Law α) (branch : α → Law β) : Law β where
  mass y := ∑ x, w.mass x * (branch x).mass y
  nonneg y := sum_nonneg fun x _ => mul_nonneg (w.nonneg _) ((branch x).nonneg _)
  total := by
    rw [sum_comm]
    simp only [← mul_sum, Law.total, mul_one]

def independent (p : Law α) (q : Law β) : Law (α × β) where
  mass x := p.mass x.1 * q.mass x.2
  nonneg x := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Law.total, mul_one]

def push (p : Law α) [DecidableEq β] (f : α → β) : Law β where
  mass y := ∑ x, if f x = y then p.mass x else 0
  nonneg y := sum_nonneg fun x _ => by split <;> [exact p.nonneg _; exact le_rfl]
  total := by
    rw [sum_comm]
    simp [p.total]

def uniform (α : Type) [Fintype α] [Nonempty α] : Law α where
  mass _ := 1 / (Fintype.card α : ℝ)
  nonneg _ := by positivity
  total := by
    have h : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
    simp [h.ne']

theorem bounds (p : Law α) (x : α) : 0 ≤ p.mass x ∧ p.mass x ≤ 1 :=
  ⟨p.nonneg x, p.total ▸ single_le_sum (fun y _ => p.nonneg y) (mem_univ x)⟩

end Law

def bernoulli (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) : Coin where
  mass b := if b then p else 1 - p
  nonneg b := by cases b <;> simp [hp.1, hp.2]
  total := by simp [Fintype.sum_bool]

def fair : Coin := bernoulli (1/2) (by norm_num)
def certain : Coin := bernoulli 1 (by norm_num)

theorem complement (p : Coin) : p.mass false = 1 - p.mass true := by
  have h := p.total
  rw [Fintype.sum_bool] at h
  linarith

/-- The probability of both successes is derived from the joint table. -/
def both (p q : Coin) : Coin := (p.independent q).push fun x => x.1 && x.2

@[simp] theorem both_true (p q : Coin) :
    (both p q).mass true = p.mass true * q.mass true := by
  simp [both, Law.push, Law.independent, Fintype.sum_prod_type, Fintype.sum_bool]

def signMul (p q : Coin) : Coin := (p.independent q).push fun x => x.1 == x.2

def mean (p : Coin) : ℝ := p.mass true - p.mass false

theorem mean_mul (p q : Coin) : mean (signMul p q) = mean p * mean q := by
  simp [mean, signMul, Law.push, Law.independent, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

theorem mean_mix {ι : Type} [Fintype ι] (w : Law ι) (f : ι → Coin) :
    mean (w.mix f) = ∑ i, w.mass i * mean (f i) := by
  simp only [mean, Law.mix, mul_sub, sum_sub_distrib]

def biasedSign (m : ℝ) (h : -1 ≤ m ∧ m ≤ 1) : Coin :=
  bernoulli ((1 + m)/2) (by constructor <;> linarith [h.1, h.2])

@[simp] theorem mean_biased (m : ℝ) (h : -1 ≤ m ∧ m ≤ 1) :
    mean (biasedSign m h) = m := by
  simp [mean, biasedSign, bernoulli]
  ring

/-- A four-way selector, ordered TT, TF, FT, FF. -/
def four {α : Type} (a b c d : α) (i : Bool × Bool) : α :=
  if i.1 then (if i.2 then a else b) else (if i.2 then c else d)

def weights (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hs : a + b + c + d = 1) : Law (Bool × Bool) where
  mass := four a b c d
  nonneg := by
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp [four, ha, hb, hc, hd]
  total := by
    simp [Fintype.sum_prod_type, Fintype.sum_bool, four]
    linarith

-- Folding independent trials also handles an empty family.
def runs {ι : Type} (op : Coin → Coin → Coin) (s : Finset ι) (p : ι → Coin) : Coin :=
  s.toList.foldr (fun i acc => op (p i) acc) certain

theorem runs_prod {ι : Type} (op : Coin → Coin → Coin) (v : Coin → ℝ)
    (h : ∀ p q, v (op p q) = v p * v q) (e : v certain = 1)
    (s : Finset ι) (p : ι → Coin) : v (runs op s p) = ∏ i ∈ s, v (p i) := by
  classical
  have aux (l : List ι) (hl : l.Nodup) :
      v (l.foldr (fun i acc => op (p i) acc) certain) = ∏ i ∈ l.toFinset, v (p i) := by
    induction l with
    | nil => simpa using e
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
      simp [h, ih hl, hi]
  simpa [runs] using aux s.toList s.nodup_toList

theorem runs_true {ι : Type} (s : Finset ι) (p : ι → Coin) :
    (runs both s p).mass true = ∏ i ∈ s, (p i).mass true :=
  runs_prod both (fun c => c.mass true) both_true rfl s p

theorem runs_mean {ι : Type} (s : Finset ι) (p : ι → Coin) :
    mean (runs signMul s p) = ∏ i ∈ s, mean (p i) :=
  runs_prod signMul mean mean_mul (by norm_num [mean, certain, bernoulli]) s p

/-! ## From gate signs to prefix retention -/

def theta (u : ℕ) : ℝ := 2 * (1/2 : ℝ) ^ (2^u : ℕ)

theorem theta_bounds (u : ℕ) : 0 < theta u ∧ theta u ≤ 1 := by
  unfold theta
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1)
    (Nat.one_le_pow u 2 (by decide))
  constructor
  · positivity
  · linarith

theorem theta_succ (u : ℕ) : theta (u+1) = theta u ^ 2 / 2 := by
  unfold theta
  rw [pow_succ, pow_mul]
  ring

def spin (b : Bool) : ℝ := if b then -1 else 1

def observed (b : Bool) : Coin :=
  biasedSign (spin b) (by cases b <;> norm_num [spin])

def nae (x y z : Bool) : Bool := !((x == y) && (y == z))

theorem nae_spin (x y z : Bool) :
    spin (nae x y z) = (spin x * spin y + spin x * spin z + spin y * spin z - 1)/2 := by
  cases x <;> cases y <;> cases z <;> norm_num [nae, spin]

def gateSign (u : ℕ) (p q r : Coin) : Coin :=
  let w := weights (1/4) (1/4) (1/4) (1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let negative := biasedSign (-(theta u ^ 2)) (by
    obtain ⟨h,k⟩ := theta_bounds u
    constructor <;> nlinarith)
  w.mix (four (signMul p q) (signMul p r) (signMul q r) negative)

theorem gate_mean {u : ℕ} {p q r : Coin} {x y z : Bool}
    (hp : mean p = theta u * spin x) (hq : mean q = theta u * spin y)
    (hr : mean r = theta u * spin z) :
    mean (gateSign u p q r) = theta (u+1) * spin (nae x y z) := by
  unfold gateSign
  simp [mean_mix, weights, Fintype.sum_prod_type, Fintype.sum_bool, four, mean_mul,
    hp, hq, hr, theta_succ, nae_spin]
  ring

/-- A leaf stores the bit read at a cut. Internal nodes are NAE gates. -/
inductive Tree : ℕ → Type
  | leaf : Bool → Tree 0
  | node {u} : Tree u → Tree u → Tree u → Tree (u+1)

def Tree.bit {u : ℕ} : Tree u → Bool
  | .leaf b => b
  | .node l m r => nae l.bit m.bit r.bit

def Tree.draw {u : ℕ} : Tree u → Coin
  | .leaf b => observed b
  | @Tree.node v l m r => gateSign v l.draw m.draw r.draw

theorem Tree.draw_mean {u : ℕ} (t : Tree u) :
    mean t.draw = theta u * spin t.bit := by
  induction t with
  | leaf b => simp [Tree.draw, Tree.bit, observed, theta]
  | node l m r hl hm hr => exact gate_mean hl hm hr

theorem toggle_mean {u : ℕ} (t : Tree u) (b : Bool) :
    mean (signMul t.draw (observed b)) = theta u * spin (xor t.bit b) := by
  rw [mean_mul, t.draw_mean]
  simp only [observed, mean_biased]
  cases t.bit <;> cases b <;> simp [spin]

def matchBit (u : ℕ) (p : Coin) (y : Bool) : Coin :=
  fair.mix fun b => if b then signMul p (observed y)
    else biasedSign (theta u) ⟨by linarith [(theta_bounds u).1], (theta_bounds u).2⟩

theorem matchBit_mean {u : ℕ} {p : Coin} {x : Bool}
    (h : mean p = theta u * spin x) (y : Bool) :
    mean (matchBit u p y) = if y = x then theta u else 0 := by
  simp [matchBit, mean_mix, Fintype.sum_bool, fair, bernoulli, mean_mul, h, observed]
  cases x <;> cases y <;> simp [spin] <;> ring

section Word
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def matchWord (u : ι → ℕ) (p : ι → Coin) (y : ι → Bool) : Coin :=
  runs signMul univ fun i => matchBit (u i) (p i) (y i)

theorem matchWord_mean (u : ι → ℕ) (p : ι → Coin) (x : ι → Bool)
    (h : ∀ i, mean (p i) = theta (u i) * spin (x i)) (y : ι → Bool) :
    mean (matchWord u p y) = if y = x then ∏ i, theta (u i) else 0 := by
  rw [matchWord, runs_mean]
  by_cases hy : y = x
  · subst y
    simp [matchBit_mean (h _)]
  · rw [if_neg hy]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra! bad
      exact hy (funext bad)
    exact prod_eq_zero (mem_univ i) (by rw [matchBit_mean (h i), if_neg hi])

end Word

section Prefix
variable {Y : Type} [Fintype Y] [Nonempty Y]

def scale (Y : Type) [Fintype Y] (Θ : ℝ) : ℝ := Θ / (2 * Fintype.card Y)

def reciprocalSign (x : ℝ) (hx : 1/2 ≤ x) : Coin :=
  biasedSign (1/(2*x)) (by
    have h : 0 < 2*x := by linarith
    constructor
    · exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (div_nonneg zero_le_one h.le)
    · exact (div_le_one h).2 (by linarith))

/-- The reciprocal is evaluated on the guessed word, before the sign product. -/
def correction (X : Y → Coin) (hx : ∀ y, 1/2 ≤ (X y).mass true) (e : Y → Coin) : Coin :=
  (Law.uniform Y).mix fun y => signMul (e y) (reciprocalSign _ (hx y))

theorem correction_mean [DecidableEq Y] (X : Y → Coin)
    (hx : ∀ y, 1/2 ≤ (X y).mass true) (e : Y → Coin) (x : Y) (Θ : ℝ)
    (he : ∀ y, mean (e y) = if y = x then Θ else 0) :
    mean (correction X hx e) = scale Y Θ / (X x).mass true := by
  rw [correction, mean_mix, sum_eq_single x]
  · simp only [Law.uniform, mean_mul, he, if_true, reciprocalSign, mean_biased, scale]
    ring
  · intro y _ hy
    rw [mean_mul, he, if_neg hy, zero_mul, mul_zero]
  · simp

def signed (b : Bool) (x : ℝ) : ℝ := if b then x else -x

def keep (b : Bool) (s : Coin) : Coin := s.push (fun a => a == b)

theorem keep_rate (b : Bool) (s : Coin) :
    (keep b s).mass true = (1 + signed b (mean s))/2 := by
  cases b <;> simp [keep, Law.push, Fintype.sum_bool, signed, mean, complement] <;> ring

def prefixFlag (X : Y → Coin) (hx : ∀ y, 1/2 ≤ (X y).mass true)
    (e : Y → Coin) (x : Y) (b : Bool) : Coin :=
  both (X x) (keep b (correction X hx e))

/-- Equation (4), with the rejection mass retained in the table. -/
theorem prefix_rate [DecidableEq Y] (X : Y → Coin)
    (hx : ∀ y, 1/2 ≤ (X y).mass true) (e : Y → Coin) (x : Y) (Θ : ℝ)
    (he : ∀ y, mean (e y) = if y = x then Θ else 0) (b : Bool) :
    (prefixFlag X hx e x b).mass true = ((X x).mass true + signed b (scale Y Θ))/2 := by
  have h : 0 < (X x).mass true := by linarith [hx x]
  rw [prefixFlag, both_true, keep_rate, correction_mean X hx e x Θ he]
  cases b <;> simp only [signed, Bool.false_eq_true, if_false, if_true] <;> field_simp <;> ring

theorem prefix_bounds [DecidableEq Y] (X : Y → Coin)
    (hx : ∀ y, 1/2 ≤ (X y).mass true) (e : Y → Coin) (x : Y) (Θ : ℝ)
    (he : ∀ y, mean (e y) = if y = x then Θ else 0) (b : Bool) :
    0 ≤ ((X x).mass true + signed b (scale Y Θ))/2 ∧
    ((X x).mass true + signed b (scale Y Θ))/2 ≤ (X x).mass true := by
  rw [← prefix_rate X hx e x Θ he b]
  refine ⟨Law.nonneg _ _, ?_⟩
  rw [prefixFlag, both_true]
  exact mul_le_of_le_one_right ((X x).nonneg _) (Law.bounds _ _).2

end Prefix

/-! ## Suffix delivery -/

/-- Use a scaled failure test only when its numerator is within the budget. -/
def scaledFail (p : Coin) {c : ℝ} (hc : 0 < c) (h : p.mass false ≤ c) : Coin :=
  bernoulli (p.mass false / c)
    ⟨div_nonneg (p.nonneg _) hc.le, (div_le_one hc).2 h⟩

theorem scaled_bounds (p : Coin) {c : ℝ} (hc : 0 < c) (h : p.mass false ≤ c) :
    0 ≤ p.mass false / c ∧ p.mass false / c ≤ 1 :=
  (scaledFail p hc h).bounds true

theorem keep_false (p : Coin) : (keep false p).mass true = 1 - p.mass true := by
  simp [keep, Law.push, Fintype.sum_bool, complement]

def suffixWeights : Law (Bool × Bool) :=
  weights (2/5) (1/5) (1/5) (1/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The left input to each conjunction is the run that supplies the data. -/
def branches (U O N : Coin) {c : ℝ} (hc : 0 < c)
    (hU : U.mass false ≤ 1/2) (hO : O.mass false ≤ c) (hN : N.mass false ≤ c) :
    Bool × Bool → Coin :=
  four (both U (keep false O))
       (both O (keep false (scaledFail U (by norm_num : (0:ℝ) < 1/2) hU)))
       (both O (keep false (scaledFail N hc hN)))
       (both N (scaledFail O hc hO))

theorem branch_rates (U O N : Coin) {c : ℝ} (hc : 0 < c)
    (hU : U.mass false ≤ 1/2) (hO : O.mass false ≤ c) (hN : N.mass false ≤ c)
    (i : Bool × Bool) :
    (branches U O N hc hU hO hN i).mass true =
      four (U.mass true * (1 - O.mass true))
           (O.mass true * (1 - 2 * U.mass false))
           (O.mass true * (1 - N.mass false/c))
           (N.mass true * (O.mass false/c)) i := by
  rcases i with ⟨i,j⟩
  cases i <;> cases j <;>
    simp only [branches, four, keep_false, both_true, scaledFail, bernoulli,
      Bool.false_eq_true, if_false, if_true]
  ring

theorem four_rate (U O N : Coin) {c : ℝ} (hc : 0 < c)
    (hU : U.mass false ≤ 1/2) (hO : O.mass false ≤ c) (hN : N.mass false ≤ c) :
    (suffixWeights.mix (branches U O N hc hU hO hN)).mass true =
      (2*c*U.mass true + (N.mass true - O.mass true))/(5*c) := by
  simp only [Law.mix, Fintype.sum_prod_type, Fintype.sum_bool, branch_rates,
    suffixWeights, weights, four, complement, Bool.false_eq_true, if_false, if_true]
  field_simp
  ring

def suffixFlag (U O N : Coin) {c : ℝ} (hc : 0 < c)
    (hU : U.mass false ≤ 1/2) (hO : O.mass false ≤ c) (hN : N.mass false ≤ c)
    (b : Bool) : Coin :=
  suffixWeights.mix (if b then branches U O N hc hU hO hN else branches U N O hc hU hN hO)

/-- Equation (5) includes both orders of the old and new trials. -/
theorem suffix_rate (U O N : Coin) {c : ℝ} (hc : 0 < c)
    (hU : U.mass false ≤ 1/2) (hO : O.mass false ≤ c) (hN : N.mass false ≤ c)
    (b : Bool) :
    (suffixFlag U O N hc hU hO hN b).mass true =
      (2*c*U.mass true + signed b (N.mass true - O.mass true))/(5*c) := by
  cases b <;> simp [suffixFlag, signed, four_rate, neg_sub]

theorem suffix_bounds (U O N : Coin) {c : ℝ} (hc : 0 < c)
    (hU : U.mass false ≤ 1/2) (hO : O.mass false ≤ c) (hN : N.mass false ≤ c)
    (b : Bool) :
    0 ≤ (2*c*U.mass true + signed b (N.mass true - O.mass true))/(5*c) ∧
    (2*c*U.mass true + signed b (N.mass true - O.mass true))/(5*c) ≤ 1 := by
  rw [← suffix_rate U O N hc hU hO hN b]
  exact Law.bounds _ _

/-! ## One common sign and two conditionally independent runs -/

def paired (p q : Bool → Coin) : Coin := fair.mix fun b => both (p b) (q b)

def factor (c lam : ℝ) : ℝ := 2*c/lam

theorem paired_rate (p q : Bool → Coin) (X U lam c Δ : ℝ)
    (hp : ∀ b, (p b).mass true = (X + signed b lam)/2)
    (hq : ∀ b, (q b).mass true = (2*c*U + signed b Δ)/(5*c)) :
    (paired p q).mass true = (2*c*X*U + lam*Δ)/(10*c) := by
  simp [paired, Law.mix, Fintype.sum_bool, fair, bernoulli, hp, hq, signed]
  ring

theorem paired_weighted (p q : Bool → Coin) (X U lam c Δ : ℝ)
    (hc : 0 < c) (hl : 0 < lam)
    (hp : ∀ b, (p b).mass true = (X + signed b lam)/2)
    (hq : ∀ b, (q b).mass true = (2*c*U + signed b Δ)/(5*c)) :
    5 * factor c lam * (paired p q).mass true = factor c lam * (X*U) + Δ := by
  rw [paired_rate p q X U lam c Δ hp hq, factor]
  field_simp
  ring

/-- A falsification check. Two fresh signs lose precisely the correction term. -/
theorem separate_signs_gap (p q : Bool → Coin) (X U lam c Δ : ℝ)
    (hp : ∀ b, (p b).mass true = (X + signed b lam)/2)
    (hq : ∀ b, (q b).mass true = (2*c*U + signed b Δ)/(5*c)) :
    (paired p q).mass true - (both (fair.mix p) (fair.mix q)).mass true = lam*Δ/(10*c) := by
  rw [paired_rate p q X U lam c Δ hp hq]
  simp [Law.mix, Fintype.sum_bool, fair, bernoulli, hp, hq, signed]
  ring

/-! ## Normalization and telescoping over arbitrary cuts -/

theorem telescope (B : ℕ → ℝ) {a L : ℕ} (h : a ≤ L) :
    ∑ t ∈ Ico a L, (B (t+1) - B t) = B L - B a := by
  rw [sum_Ico_eq_sum_range]
  simpa [Nat.add_assoc, Nat.add_sub_of_le h] using
    sum_range_sub (fun i => B (a+i)) (L-a)

def totalWeight (w : ℕ → ℝ) (a L : ℕ) : ℝ := ∑ t ∈ Ico a L, w t

section Normalization
variable {a L : ℕ} {w : ℕ → ℝ}

theorem total_nonneg (hw : ∀ t ∈ Ico a L, 0 ≤ w t) : 0 ≤ totalWeight w a L :=
  sum_nonneg hw

theorem denom_pos (hw : ∀ t ∈ Ico a L, 0 ≤ w t) : 0 < 1 + 4 * totalWeight w a L := by
  linarith [total_nonneg hw]

/-- None selects the baseline. Every other atom names a cut. -/
def selector (hw : ∀ t ∈ Ico a L, 0 ≤ w t) (hs : totalWeight w a L ≤ 1) :
    Law (Option ↥(Ico a L)) where
  mass i := (match i with
    | none => 1 - totalWeight w a L
    | some t => 5 * w t.val) / (1 + 4 * totalWeight w a L)
  nonneg i := by
    apply div_nonneg _ (denom_pos hw).le
    cases i with
    | none => exact sub_nonneg.mpr hs
    | some t => exact mul_nonneg (by norm_num) (hw t.val t.property)
  total := by
    rw [← sum_div, div_eq_iff (denom_pos hw).ne', Fintype.sum_option]
    simp only [← mul_sum, sum_coe_sort, totalWeight]
    ring

def combined (hw : ∀ t ∈ Ico a L, 0 ≤ w t) (hs : totalWeight w a L ≤ 1)
    (base : Coin) (step : ↥(Ico a L) → Coin) : Coin :=
  (selector hw hs).mix fun i => match i with
    | none => base
    | some t => step t

/-- The endpoint is arbitrary. No monotonicity of B is used. -/
theorem combined_rate (h : a ≤ L) (hw : ∀ t ∈ Ico a L, 0 ≤ w t)
    (hs : totalWeight w a L ≤ 1) (base : Coin) (step : ↥(Ico a L) → Coin)
    (B : ℕ → ℝ) (hb : base.mass true = B a)
    (he : ∀ t : ↥(Ico a L), 5 * w t.val * (step t).mass true =
      w t.val * B a + (B (t.val+1) - B t.val)) :
    (combined hw hs base step).mass true = B L / (1 + 4 * totalWeight w a L) := by
  simp only [combined, Law.mix, selector, Fintype.sum_option, div_mul_eq_mul_div,
    hb, he, ← sum_div, ← add_div, sum_add_distrib, ← sum_mul, sum_coe_sort]
  rw [sum_coe_sort (Ico a L) (fun t => B (t+1) - B t), telescope B h]
  unfold totalWeight
  ring

end Normalization

/-- A Bernoulli law is fixed by its success mass because it is normalized. -/
theorem bernoulli_eq (p : Coin) (r : ℝ) (h : p.mass true = r) :
    ∃ hr : 0 ≤ r ∧ r ≤ 1, p = bernoulli r hr := by
  subst r
  refine ⟨p.bounds true, ?_⟩
  have he : p.mass = (bernoulli (p.mass true) (p.bounds true)).mass := by
    funext b
    cases b
    · exact complement p
    · rfl
  cases p
  congr

/-! ## The prescribed group sizes give a feasible selector -/

def K (t : ℕ) : ℕ := 4^t
def budget (t : ℕ) : ℝ := (1/2 : ℝ) ^ (10 * K t)

/-- Each coordinate belongs to one group in the prefix. -/
abbrev Index (a t : ℕ) := Σ j : ↥(Ico a (t+1)), Fin (K j.val)
abbrev Word (a t : ℕ) := Index a t → Bool
def depth {a t : ℕ} (i : Index a t) : ℕ := t - i.1.val

def amplitude (a t : ℕ) : ℝ :=
  scale (Word a t) (∏ i : Index a t, theta (depth i))

def coefficient (a t : ℕ) : ℝ := factor (budget t) (amplitude a t)

theorem index_sum (a t : ℕ) :
    ∑ i : Index a t, 2 ^ depth i = ∑ j ∈ Ico a (t+1), 2^(t-j) * K j := by
  unfold Index
  rw [← univ_sigma_univ, sum_sigma]
  simp only [depth, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← sum_coe_sort (Ico a (t+1)) (fun j => 2^(t-j) * K j)]
  exact sum_congr rfl fun _ _ => Nat.mul_comm _ _

theorem amplitude_eq (a t : ℕ) :
    amplitude a t = (1/2 : ℝ) ^ (1 + ∑ j ∈ Ico a (t+1), 2^(t-j) * K j) := by
  rw [← index_sum, amplitude, scale, pow_add, pow_one]
  simp only [Word, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    theta, prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum]
  field_simp
  ring

theorem exponent_bound (a t : ℕ) :
    1 + ∑ j ∈ Ico a (t+1), 2^(t-j) * K j ≤ 3 * K t := by
  have aux : ∑ j ∈ range (t+1), 2^(t-j) * K j ≤ 2 * K t := by
    induction t with
    | zero => norm_num [K]
    | succ t ih =>
      rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      have h : ∑ j ∈ range (t+1), 2^(t+1-j) * K j =
          2 * ∑ j ∈ range (t+1), 2^(t-j) * K j := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        rw [show t+1-j = t-j+1 by omega, pow_succ]
        ring
      rw [h, show K (t+1) = K t * 4 from pow_succ _ _]
      omega
  have hs : Ico a (t+1) ⊆ range (t+1) := fun _ h => mem_range.mpr (mem_Ico.mp h).2
  have h := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans aux
  have hk : 1 ≤ K t := Nat.one_le_pow t 4 (by decide)
  omega

theorem amplitude_lower (a t : ℕ) : (1/2 : ℝ)^(3 * K t) ≤ amplitude a t := by
  rw [amplitude_eq]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (exponent_bound a t)

theorem amplitude_pos (a t : ℕ) : 0 < amplitude a t :=
  lt_of_lt_of_le (by positivity) (amplitude_lower a t)

theorem budget_pos (t : ℕ) : 0 < budget t := by unfold budget; positivity

theorem coefficient_pos (a t : ℕ) : 0 < coefficient a t :=
  div_pos (mul_pos (by norm_num) (budget_pos t)) (amplitude_pos a t)

theorem coefficient_bound (a t : ℕ) :
    coefficient a t ≤ 2 * (1/128 : ℝ) ^ K t := by
  have h := div_le_div_of_nonneg_left (mul_pos (by norm_num : (0:ℝ) < 2) (budget_pos t)).le
    (by positivity) (amplitude_lower a t)
  refine le_trans h (le_of_eq ?_)
  rw [budget, show 10 * K t = 7 * K t + 3 * K t by omega, pow_add, pow_mul _ 7]
  rw [show (1/2 : ℝ)^7 = 1/128 by norm_num, ← mul_assoc, mul_div_cancel_right₀]
  positivity

def tailBound (t : ℕ) : ℝ := (256/127 : ℝ) * (1/128 : ℝ) ^ K t

theorem weight_bound (a L : ℕ) (h : a ≤ L) :
    totalWeight (coefficient a) a L ≤ tailBound a := by
  have step (t : ℕ) : coefficient a t ≤ -(tailBound (t+1) - tailBound t) := by
    have hk : 1 ≤ K t := Nat.one_le_pow t 4 (by decide)
    have hK : K t + 1 ≤ K (t+1) := by
      rw [show K (t+1) = K t * 4 from pow_succ _ _]
      omega
    have hd := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/128) (by norm_num) hK
    rw [pow_succ] at hd
    unfold tailBound
    linarith [coefficient_bound a t]
  refine le_trans (sum_le_sum (s := Ico a L) (fun i _ => step i)) ?_
  rw [sum_neg_distrib, telescope _ h]
  have hL : 0 ≤ tailBound L := by unfold tailBound; positivity
  linarith

theorem weight_lt_one (a L : ℕ) (h : a ≤ L) :
    totalWeight (coefficient a) a L < 1 := by
  refine lt_of_le_of_lt (weight_bound a L h) ?_
  have hk : 1 ≤ K a := Nat.one_le_pow a 4 (by decide)
  have hd := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/128) (by norm_num) hk
  unfold tailBound
  linarith

theorem budget_half (t : ℕ) : budget t ≤ 1/2 := by
  have hk : 1 ≤ K t := Nat.one_le_pow t 4 (by decide)
  simpa [budget] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (show 1 ≤ 10 * K t by omega)

theorem budget_mono (t : ℕ) : budget (t+1) ≤ budget t := by
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ t))

/-! ## From per-group trials to the scaled tests -/

theorem failure_sum {ι : Type} (s : Finset ι) (p : ι → Coin) :
    (runs both s p).mass false ≤ ∑ i ∈ s, (p i).mass false := by
  classical
  rw [complement, runs_true]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, complement (p i)]
    have h := prod_le_one (s := s) (f := fun j => (p j).mass true)
      (fun j _ => (p j).nonneg true) (fun j _ => ((p j).bounds true).2)
    nlinarith [((p i).bounds true).2]

abbrev Group (j : ℕ) := Fin (K j) → Bool
abbrev Labels := (j : ℕ) → Group j
abbrev Trials := (i j : ℕ) → Group j → Coin

/-- Inputs supplied by the stage construction. The bound covers every
possible word, including counterfactual prefixes. -/
structure Stages (a L : ℕ) where
  trial : Trials
  diagonal : ∀ i ∈ Ico a (L+1), ∀ y, (trial i i y).mass true = 1
  failure : ∀ i ∈ Ico a (L+1), ∀ x : Labels,
    ∑ j ∈ Ico i (L+1), (trial i j (x j)).mass false ≤ budget i

def project (x : Labels) (a t : ℕ) : Word a t := fun i => x i.1.val i.2

def extend {a t : ℕ} (y : Word a t) : Labels :=
  fun j k => if h : j ∈ Ico a (t+1) then y ⟨⟨j,h⟩,k⟩ else false

theorem project_extend {a t : ℕ} (y : Word a t) : project (extend y) a t = y := by
  funext i
  simp [project, extend, i.1.property]

namespace Stages
variable {a L : ℕ} (T : Stages a L)

def run (x : Labels) (i l r : ℕ) : Coin :=
  runs both (Ico l r) fun j => T.trial i j (x j)

def X (t : ℕ) (y : Word a t) : Coin :=
  runs both (univ : Finset ↥(Ico a (t+1))) fun j =>
    T.trial a j.val (fun k => y ⟨j,k⟩)

def B (x : Labels) (i : ℕ) : ℝ := (T.run x i i (L+1)).mass true

theorem X_true (x : Labels) (t : ℕ) :
    (T.X t (project x a t)).mass true = (T.run x a a (t+1)).mass true := by
  rw [X, run, runs_true, runs_true]
  exact prod_coe_sort (Ico a (t+1)) (fun j => (T.trial a j (x j)).mass true)

theorem run_fail (x : Labels) {i l r : ℕ}
    (hi : i ∈ Ico a (L+1)) (hl : i ≤ l) (hr : r ≤ L+1) :
    (T.run x i l r).mass false ≤ budget i := by
  refine le_trans (failure_sum _ _) (le_trans ?_ (T.failure i hi x))
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hl hr)
    (fun _ _ _ => Law.nonneg _ _)

theorem X_half {t : ℕ} (ht : t ∈ Ico a L) (y : Word a t) :
    1/2 ≤ (T.X t y).mass true := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp ht
  have h := (T.run_fail (extend y) (mem_Ico.mpr ⟨le_rfl, by omega⟩)
    le_rfl (show t+1 ≤ L+1 by omega)).trans (budget_half a)
  rw [complement, ← T.X_true, project_extend] at h
  linarith

theorem B_split (x : Labels) {t : ℕ} (ht : t ∈ Ico a L) :
    (T.X t (project x a t)).mass true * (T.run x a (t+1) (L+1)).mass true = T.B x a := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp ht
  rw [T.X_true, B]
  simp only [run, runs_true]
  exact prod_Ico_consecutive _ (by omega) (by omega)

theorem drop_diagonal (x : Labels) {i : ℕ} (hi : i ∈ Ico a (L+1)) :
    T.B x i = (T.run x i (i+1) (L+1)).mass true := by
  simp only [B, run, runs_true]
  rw [prod_eq_prod_Ico_succ_bot (mem_Ico.mp hi).2, T.diagonal i hi, one_mul]

theorem endpoint (x : Labels) (h : a ≤ L) : T.B x L = 1 := by
  rw [T.drop_diagonal x (mem_Ico.mpr ⟨h, Nat.lt_succ_self _⟩)]
  simp [run, runs_true]

end Stages

/-! ## Assembling the experiment on a fixed input -/

/-- The interface uses one signed estimate per actual label. No estimate
of a word, a prefix retention probability or a correction is supplied. -/
structure Source (x : Labels) (a t : ℕ) where
  draw : Index a t → Coin
  valid : ∀ i, mean (draw i) = theta (depth i) * spin (project x a t i)

namespace Source
variable {x : Labels} {a t : ℕ}

/-- Instantiate the interface by padded NAE trees with observed toggles. -/
def ofTrees (trees : (i : Index a t) → Tree (depth i)) (toggles : Index a t → Bool)
    (h : ∀ i, xor (trees i).bit (toggles i) = project x a t i) : Source x a t where
  draw i := signMul (trees i).draw (observed (toggles i))
  valid i := by rw [toggle_mean, h]

theorem word_mean (s : Source x a t) (y : Word a t) :
    mean (matchWord depth s.draw y) =
      if y = project x a t then ∏ i : Index a t, theta (depth i) else 0 :=
  matchWord_mean depth s.draw (project x a t) s.valid y

end Source

abbrev Cut (a L : ℕ) := ↥(Ico a L)
abbrev Sources (x : Labels) (a L : ℕ) := (t : Cut a L) → Source x a t.val

namespace Stages
variable {a L : ℕ} (T : Stages a L) (x : Labels)

def front (t : Cut a L) (s : Source x a t.val) : Bool → Coin :=
  prefixFlag (T.X t.val) (T.X_half t.property) (matchWord depth s.draw) (project x a t.val)

theorem front_rate (t : Cut a L) (s : Source x a t.val) (b : Bool) :
    (T.front x t s b).mass true =
      ((T.X t.val (project x a t.val)).mass true + signed b (amplitude a t.val))/2 :=
  prefix_rate _ _ _ _ _ s.word_mean b

def U (t : ℕ) : Coin := T.run x a (t+1) (L+1)
def O (t : ℕ) : Coin := T.run x t (t+1) (L+1)
def N (t : ℕ) : Coin := T.run x (t+1) (t+1) (L+1)

theorem U_bound (t : Cut a L) : (T.U x t.val).mass false ≤ 1/2 := by
  obtain ⟨h,k⟩ := mem_Ico.mp t.property
  exact (T.run_fail x (mem_Ico.mpr ⟨le_rfl, by omega⟩) (by omega) le_rfl).trans
    (budget_half a)

theorem O_bound (t : Cut a L) : (T.O x t.val).mass false ≤ budget t.val := by
  obtain ⟨h,k⟩ := mem_Ico.mp t.property
  exact T.run_fail x (mem_Ico.mpr ⟨h, by omega⟩) (Nat.le_succ _) le_rfl

theorem N_bound (t : Cut a L) : (T.N x t.val).mass false ≤ budget t.val := by
  obtain ⟨h,k⟩ := mem_Ico.mp t.property
  exact (T.run_fail x (mem_Ico.mpr ⟨by omega, by omega⟩) le_rfl le_rfl).trans
    (budget_mono t.val)

def back (t : Cut a L) : Bool → Coin :=
  suffixFlag (T.U x t.val) (T.O x t.val) (T.N x t.val) (budget_pos t.val)
    (T.U_bound x t) (T.O_bound x t) (T.N_bound x t)

theorem back_rate (t : Cut a L) (b : Bool) :
    (T.back x t b).mass true =
      (2*budget t.val*(T.U x t.val).mass true +
        signed b (T.B x (t.val+1) - T.B x t.val))/(5*budget t.val) := by
  obtain ⟨h,k⟩ := mem_Ico.mp t.property
  rw [back, suffix_rate, T.drop_diagonal x (mem_Ico.mpr ⟨h, by omega⟩)]
  rfl

def step (s : Sources x a L) (t : Cut a L) : Coin :=
  paired (T.front x t (s t)) (T.back x t)

theorem step_weighted (s : Sources x a L) (t : Cut a L) :
    5 * coefficient a t.val * (T.step x s t).mass true =
      coefficient a t.val * T.B x a + (T.B x (t.val+1) - T.B x t.val) := by
  have h := paired_weighted _ _ _ _ _ _ _ (budget_pos t.val) (amplitude_pos a t.val)
    (T.front_rate x t (s t)) (T.back_rate x t)
  rw [U, T.B_split x t.property] at h
  exact h

def sample (h : a ≤ L) (s : Sources x a L) : Coin :=
  combined (w := coefficient a) (a := a) (L := L)
    (fun t _ => (coefficient_pos a t).le) (weight_lt_one a L h).le
    (T.run x a a (L+1)) (T.step x s)

/-- Equation (6). The right side has no trial probabilities or labels. -/
theorem uniform_rate (h : a ≤ L) (s : Sources x a L) :
    (T.sample x h s).mass true = 1/(1 + 4 * totalWeight (coefficient a) a L) := by
  unfold sample
  rw [combined_rate h _ _ _ _ (T.B x) rfl (T.step_weighted x s), T.endpoint x h]

theorem uniform_bernoulli (h : a ≤ L) (s : Sources x a L) :
    let r := 1/(1 + 4 * totalWeight (coefficient a) a L)
    ∃ hr : 0 ≤ r ∧ r ≤ 1, T.sample x h s = bernoulli r hr :=
  bernoulli_eq _ _ (T.uniform_rate x h s)

theorem empty_cuts (T' : Stages a a) (s : Sources x a a) :
    (T'.sample x le_rfl s).mass true = 1 := by
  simp [uniform_rate, totalWeight]

/-- A version whose only sign inputs are trees and the label identities. -/
theorem from_trees (h : a ≤ L)
    (tree : (t : Cut a L) → (i : Index a t.val) → Tree (depth i))
    (toggle : (t : Cut a L) → Index a t.val → Bool)
    (ht : ∀ t i, xor (tree t i).bit (toggle t i) = project x a t.val i) :
    let s : Sources x a L := fun t => Source.ofTrees (tree t) (toggle t) (ht t)
    let r := 1/(1 + 4 * totalWeight (coefficient a) a L)
    ∃ hr : 0 ≤ r ∧ r ≤ 1, T.sample x h s = bernoulli r hr :=
  T.uniform_bernoulli x h _

/-! ## An incorrect variant, with the same legal marginals and weights -/

def separateStep (s : Sources x a L) (t : Cut a L) : Coin :=
  both (fair.mix (T.front x t (s t))) (fair.mix (T.back x t))

def separateSample (h : a ≤ L) (s : Sources x a L) : Coin :=
  combined (w := coefficient a) (a := a) (L := L)
    (fun t _ => (coefficient_pos a t).le) (weight_lt_one a L h).le
    (T.run x a a (L+1)) (T.separateStep x s)

/-- The independent sign choices preserve the input-dependent baseline factor. -/
theorem separate_rate (h : a ≤ L) (s : Sources x a L) :
    (T.separateSample x h s).mass true =
      T.B x a / (1 + 4 * totalWeight (coefficient a) a L) := by
  refine combined_rate h _ _ _ _ (fun _ => T.B x a) rfl ?_
  intro t
  have gap := separate_signs_gap _ _ _ _ _ _ _ (T.front_rate x t (s t)) (T.back_rate x t)
  have cancel : 5 * coefficient a t.val *
      ((T.step x s t).mass true - (T.separateStep x s t).mass true) =
      T.B x (t.val+1) - T.B x t.val := by
    rw [step, separateStep, gap, coefficient, factor]
    have hc := budget_pos t.val
    have hl := amplitude_pos a t.val
    field_simp
    ring
  rw [mul_sub, T.step_weighted x s t] at cancel
  linarith

theorem separate_correct_iff (h : a ≤ L) (s : Sources x a L) :
    (T.separateSample x h s).mass true = (T.sample x h s).mass true ↔ T.B x a = 1 := by
  rw [T.separate_rate x h s, T.uniform_rate x h s]
  exact div_left_inj' (denom_pos (w := coefficient a) (a := a) (L := L)
    (fun i _ => (coefficient_pos a i).le)).ne'

end Stages

/-! ## A single cut with an arbitrarily small positive failure probability -/

namespace OneCut
variable {ε : ℝ} (he : 0 < ε) (hb : ε ≤ budget 0)

def stages : Stages 0 1 where
  trial i j _ := if i = 0 ∧ j = 1 then
    bernoulli (1-ε) ⟨by linarith [budget_half 0], by linarith⟩ else certain
  diagonal i _ _ := by
    have h : ¬(i = 0 ∧ i = 1) := by omega
    simp [h, certain, bernoulli]
  failure i hi _ := by
    obtain ⟨_, hi⟩ := mem_Ico.mp hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa [Nat.Ico_zero_eq_range, sum_range_succ, certain, bernoulli] using hb
    · simpa [certain, bernoulli] using (budget_pos 1).le

def signs (x : Labels) : Sources x 0 1 := fun t =>
  { draw := fun i => observed (project x 0 t.val i)
    valid := by
      intro i
      have ht : t.val = 0 := by
        have h := (mem_Ico.mp t.property).2
        omega
      simp [observed, depth, ht, theta] }

theorem witness (x : Labels) :
    let T := stages he hb
    let s := signs x
    (T.sample x (by decide) s).mass true = 32/33 ∧
    (T.separateSample x (by decide) s).mass true < 32/33 := by
  have hw : totalWeight (coefficient 0) 0 1 = 1/128 := by
    norm_num [totalWeight, coefficient, factor, budget, amplitude_eq, K,
      Nat.Ico_zero_eq_range, sum_range_succ]
  have hh : (stages he hb).B x 0 = 1-ε := by
    simp [Stages.B, Stages.run, runs_true, Nat.Ico_zero_eq_range, prod_range_succ,
      stages, certain, bernoulli]
  dsimp only
  rw [Stages.uniform_rate, Stages.separate_rate, hw, hh]
  constructor
  · norm_num
  · apply (div_lt_iff (by norm_num : (0:ℝ) < 1 + 4 * (1/128))).2
    linarith

end OneCut

-- Dependency audit. The last three declarations check the independent-sign variant.
#print axioms prefix_bounds
#print axioms suffix_bounds
#print axioms paired_weighted
#print axioms combined_rate
#print axioms amplitude_lower
#print axioms weight_bound
#print axioms Stages.step_weighted
#print axioms Stages.uniform_rate
#print axioms Stages.uniform_bernoulli
#print axioms Stages.from_trees
#print axioms Stages.empty_cuts
#print axioms Stages.separate_rate
#print axioms Stages.separate_correct_iff
#print axioms OneCut.witness
end UniformErasure
