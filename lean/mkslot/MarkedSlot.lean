import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The marked slot

All expectations below are finite. Index types need no order. A deterministic
tree can query arbitrary outside bits between any two local probes.
-/

noncomputable section
namespace MarkedSlot
open Finset

/-- Expected probes when the last possible header is inferred. Used at m ≥ 1. -/
def price (m : ℕ) : ℝ := 2 + ((m : ℝ) + 1) / 2 - 1 / m

@[simp] theorem price_one : price 1 = 2 := by norm_num [price]

theorem price_eight : price 8 = 51 / 8 := by norm_num [price]

theorem price_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    price m ≤ price n := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  have k : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have d : 1 / (n : ℝ) ≤ 1 / m := (div_le_div_iff (h.trans_le k) h).mpr (by simpa)
  unfold price
  linarith

/-- One optimal header followed by the appropriate continuation. -/
theorem header_balance {m : ℕ} (h : 2 ≤ m) :
    (m : ℝ) * price m = 3 + ((m : ℝ) - 1) * (1 + price (m - 1)) := by
  have h' : (2 : ℝ) ≤ m := by exact_mod_cast h
  have a : (m : ℝ) ≠ 0 := by linarith
  have b : (m : ℝ) - 1 ≠ 0 := by linarith
  unfold price
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  field_simp
  ring

theorem header_price {m : ℕ} (h : 2 ≤ m) :
    price m = 1 + 2 / (m : ℝ) + ((m : ℝ) - 1) / m * price (m - 1) := by
  have h' : (2 : ℝ) ≤ m := by exact_mod_cast h
  have a : (m : ℝ) ≠ 0 := by linarith
  field_simp
  nlinarith [header_balance h]

/-- The precise excess for trying a pair instead of a header. -/
theorem pair_excess {m : ℕ} (h : 2 ≤ m) :
    2 + ((m : ℝ) - 1) / m * price (m - 1) - price m = 1 - 2 / (m : ℝ) := by
  rw [header_price h]
  ring

theorem pair_price {m : ℕ} (h : 2 ≤ m) :
    price m ≤ 2 + ((m : ℝ) - 1) / m * price (m - 1) := by
  have h' : (2 : ℝ) ≤ m := by exact_mod_cast h
  have r : 2 / (m : ℝ) ≤ 1 := (div_le_iff (by linarith : (0 : ℝ) < m)).mpr (by linarith)
  linarith [pair_excess h]

/-- A pair guess ties the header precisely at the two-candidate state. -/
theorem pair_tie_iff {m : ℕ} (h : 2 ≤ m) :
    2 + ((m : ℝ) - 1) / m * price (m - 1) = price m ↔ m = 2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [← sub_eq_zero, pair_excess h, sub_eq_zero, eq_div_iff hm.ne', one_mul]
  exact_mod_cast (Iff.rfl : m = 2 ↔ m = 2)

/-- Unnormalized residual budget, including the empty miss branch. -/
def budget (p : ℝ) (m : ℕ) := (m : ℝ) * (price m - p)

private theorem header_step (p : ℝ) {m : ℕ} (h : 1 ≤ m) :
    budget p m ≤ 3 - p + ((m : ℝ) - 1) * 1 + budget p (m - 1) := by
  by_cases he : m = 1
  · subst m
    norm_num [budget]
  unfold budget
  rw [Nat.cast_sub h, Nat.cast_one]
  linarith [header_balance (show 2 ≤ m by omega)]

private theorem pair_step (p : ℝ) {m : ℕ} (h : 1 ≤ m) :
    budget p m ≤ 2 - p + ((m : ℝ) - 1) * 2 + budget p (m - 1) := by
  by_cases he : m = 1
  · subst m
    norm_num [budget]
  have h' : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  linarith [header_step p h]

/-! ## Trees, physical cost and the logical query -/

variable {I K Y : Type} [DecidableEq I]

abbrev Tape (I : Type) := I → Bool → Bool

def parity (w : Tape I) (j : I) := xor (w j false) (w j true)

/-- I indexes slots, K indexes other bits, Y can record a whole transcript. -/
inductive Tree (I K Y : Type) where
  | stop (y : Y)
  | header (i : I) (k : Bool → Tree I K Y)
  | probe (i : I) (b : Bool) (k : Bool → Tree I K Y)
  | outside (a : K) (k : Bool → Tree I K Y)

namespace Tree

variable (z : K → Bool) (j : I) (w : Tape I)

/-- Actual output on the word with its unique marker at j. -/
def read : Tree I K Y → Y
  | .stop y => y
  | .header i k => (k (decide (i = j))).read
  | .probe i b k => (k (w i b)).read
  | .outside a k => (k (z a)).read

/-- Number of local probes. Repeated probes are charged in full. -/
def cost : Tree I K Y → ℝ
  | .stop _ => 0
  | .header i k => 1 + (k (decide (i = j))).cost
  | .probe i b k => 1 + (k (w i b)).cost
  | .outside a k => (k (z a)).cost

theorem cost_nonneg (t : Tree I K Y) : 0 ≤ t.cost z j w := by
  induction t with
  | stop => exact le_rfl
  | header i k ih => exact add_nonneg zero_le_one (ih _)
  | probe i b k ih => exact add_nonneg zero_le_one (ih _)
  | outside a _ ih => exact ih _

/-- u remembers a previously queried side of the marked pair, if any.
The event occurs at the first probe of its opposite side. -/
def needs : Tree I K Y → Option Bool → Bool
  | .stop _, _ => false
  | .header i k, u => (k (decide (i = j))).needs u
  | .probe i b k, u =>
      if i = j then
        if u = some (!b) then true else (k (w i b)).needs (some b)
      else (k (w i b)).needs u
  | .outside a k, u => (k (z a)).needs u

/-- First side queried at j. The default is irrelevant if j is untouched. -/
def first : Tree I K Y → Bool
  | .stop _ => false
  | .header i k => (k (decide (i = j))).first
  | .probe i b k => if i = j then b else (k (w i b)).first
  | .outside a k => (k (z a)).first

theorem first_congr (t : Tree I K Y) {v : Tape I}
    (h : ∀ i, i ≠ j → ∀ b, w i b = v i b) :
    t.first z j w = t.first z j v := by
  induction t with
  | stop => rfl
  | header i _ ih => exact ih _
  | outside a _ ih => exact ih _
  | probe i b k ih =>
    by_cases he : i = j
    · simp [first, he]
    simp [first, he, h i he, ih]

end Tree

/-- Force parity x while preserving side b of row j. -/
def force (j : I) (x b : Bool) (w : Tape I) : Tape I :=
  fun i c => if i = j ∧ c ≠ b then xor (w j b) x else w i c

@[simp] theorem force_same (j : I) (x b : Bool) (w : Tape I) :
    force j x b w j b = w j b := by simp [force]

theorem force_other {j i : I} (h : i ≠ j) (x b c : Bool) (w : Tape I) :
    force j x b w i c = w i c := by simp [force, h]

@[simp] theorem force_parity (j : I) (x b : Bool) (w : Tape I) :
    parity (force j x b w) j = x := by
  cases b <;> cases x <;> simp [parity, force]

/-- The oriented word can be defined in advance because the choice of first
side is independent of both marked data bits. -/
def view (t : Tree I K Y) (z : K → Bool) (j : I) (w : Tape I) (x : Bool)
    (u : Option Bool) : Tape I :=
  force j x (u.getD (t.first z j w)) w

variable (z : K → Bool) (j : I) (w : Tape I) (x : Bool)

private theorem keep_side (u : Option Bool) (b : Bool) (h : u ≠ some (!b)) :
    u.getD b = b := by
  cases u with
  | none => rfl
  | some a => cases a <;> cases b <;> simp_all

/-- Run on raw bits up to the second distinct marked probe. The decision to
request x is independent of x. On abandonment even the full answer and cost
can be obtained without x. -/
theorem lazy_query (t : Tree I K Y) (u : Option Bool) :
    t.needs z j (view t z j w x u) u = t.needs z j w u ∧
    (t.needs z j w u = false →
      t.read z j (view t z j w x u) = t.read z j w ∧
      t.cost z j (view t z j w x u) = t.cost z j w) := by
  induction t generalizing u with
  | stop => simp [Tree.needs, Tree.read, Tree.cost]
  | outside a _ ih => exact ih (z a) u
  | header i _ ih =>
    obtain ⟨e, r⟩ := ih (decide (i = j)) u
    exact ⟨e, fun h => ⟨(r h).1, congrArg (1 + ·) (r h).2⟩⟩
  | probe i b k ih =>
    by_cases h : i = j
    · subst i
      by_cases d : u = some (!b)
      · simp [Tree.needs, d]
      simpa [Tree.needs, Tree.read, Tree.cost, d, view, Tree.first, keep_side u b d]
        using ih (w j b) (some b)
    simpa [Tree.needs, Tree.read, Tree.cost, h, view, Tree.first, force_other h]
      using ih (w i b) u

/-! ## Law of the simulated word -/

/-- Exchange which fair bit supplies the marked pair. -/
private def exchange (w : Tape I) : Tape I :=
  fun i b => if i = j then xor (w i (!b)) x else w i b

private theorem exchange_twice :
    exchange j x (exchange j x w) = w := by
  funext i b
  by_cases h : i = j <;> simp [exchange, h]

private theorem exchange_force :
    force j x false (exchange j x w) = force j x true w := by
  funext i b
  by_cases h : i = j
  · subst i
    cases b <;> simp [exchange, force]
  simp [force, exchange, h]

private def relabel (t : Tree I K Y) (w : Tape I) :=
  if t.first z j w then exchange j x w else w

private theorem relabel_twice (t : Tree I K Y) :
    relabel z j x t (relabel z j x t w) = w := by
  have f := t.first_congr z j w (v := exchange j x w)
    (by intro i h b; simp [exchange, h])
  cases e : t.first z j w <;> simp [relabel, ← f, e, exchange_twice]

private def reindex (t : Tree I K Y) : Tape I ≃ Tape I where
  toFun := relabel z j x t
  invFun := relabel z j x t
  left_inv := fun v => relabel_twice z j v x t
  right_inv := fun v => relabel_twice z j v x t

/-- Equality for *every* observable on encoded words. The reference experiment
always retains side false and fixes the other side, independent of the tree. -/
theorem view_law [Fintype I] (t : Tree I K Y) (f : Tape I → ℝ) :
    (∑ v : Tape I, f (view t z j v x none)) =
    ∑ v : Tape I, f (force j x false v) := by
  rw [← Equiv.sum_comp (reindex z j x t) (fun v => f (force j x false v))]
  apply sum_congr rfl
  intro v _
  change f _ = f (force j x false (relabel z j x t v))
  cases e : t.first z j v <;> simp [view, relabel, e, exchange_force]

/-! ## Amortization along arbitrary adaptive branches -/

variable (p : ℝ)

/-- Remaining physical spend minus the reward for requesting the logical bit.
The word used to measure spend is a genuine fixed encoding. -/
def net (t : Tree I K Y) (u : Option Bool) :=
  t.cost z j (view t z j w x u) - p * (if t.needs z j w u then 1 else 0)

private theorem net_probe_other {i : I} (h : i ≠ j) (b : Bool)
    (k : Bool → Tree I K Y) (u : Option Bool) :
    net z j w x p (.probe i b k) u = 1 + net z j w x p (k (w i b)) u := by
  simp [net, Tree.cost, view, Tree.first, Tree.needs, h, force_other h, add_sub_assoc]

private theorem net_probe_keep (b : Bool) (k : Bool → Tree I K Y) (u : Option Bool)
    (h : u ≠ some (!b)) :
    net z j w x p (.probe j b k) u = 1 + net z j w x p (k (w j b)) (some b) := by
  simp [net, Tree.cost, view, Tree.first, Tree.needs, h, keep_side u b h, add_sub_assoc]

private theorem net_probe_finish (b : Bool) (k : Bool → Tree I K Y) :
    1 - p ≤ net z j w x p (.probe j b k) (some (!b)) := by
  simp only [net, Tree.cost, Tree.needs, if_true, mul_one]
  exact sub_le_sub_right (le_add_of_nonneg_right (Tree.cost_nonneg ..)) _

private theorem net_header (i : I) (k : Bool → Tree I K Y) (u : Option Bool) :
    net z j w x p (.header i k) u = 1 + net z j w x p (k (decide (i = j))) u := by
  simp [net, Tree.cost, view, Tree.first, Tree.needs, add_sub_assoc]

variable [Fintype I]

/-- One unit is available per unfinished pair. Repeated probes never add credit. -/
def bank (u : I → Option Bool) : ℝ := ∑ i, if u i = none then (0 : ℝ) else 1

theorem bank_nonneg (u : I → Option Bool) : 0 ≤ bank u := by
  apply sum_nonneg
  intro i _
  split <;> norm_num

private theorem bank_update (u : I → Option Bool) (i : I) (v : Option Bool) :
    bank (Function.update u i v) + (if u i = none then 0 else 1) =
      bank u + (if v = none then 0 else 1) := by
  unfold bank
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ
    (fun j => if u j = none then (0 : ℝ) else 1) (mem_univ i)]
  have e : (∑ j ∈ univ.erase i, if Function.update u i v j = none then (0 : ℝ) else 1) =
      ∑ j ∈ univ.erase i, if u j = none then (0 : ℝ) else 1 := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_noteq (mem_erase.mp hj).1]
  rw [e, Function.update_same]
  ring

/-- The same split accounts for both a header and a completed candidate pair.
a is a lower bound at the chosen mark, b is the charge on each miss. -/
private theorem split_mark {s : Finset I} {i : I} (hi : i ∈ s)
    (f g : I → ℝ) (a b : ℝ)
    (step : budget p s.card ≤ a + (s.card - (1 : ℝ)) * b + budget p (s.card - 1))
    (hit : a ≤ f i) (miss : ∀ j ∈ s.erase i, b + g j ≤ f j)
    (tail : budget p (s.erase i).card ≤ ∑ j ∈ s.erase i, g j) :
    budget p s.card ≤ ∑ j ∈ s, f j := by
  have hs := card_pos.mpr (show s.Nonempty from ⟨i, hi⟩)
  rw [← add_sum_erase _ _ hi]
  refine le_trans step ?_
  apply le_trans _ (add_le_add hit (sum_le_sum miss))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem hi,
    Nat.cast_sub hs, Nat.cast_one]
  rw [card_erase_of_mem hi] at tail
  linarith

/-- Pointwise in the raw tape, the outside oracle, and the logical bit. Sum only
over the surviving marks. No assumption that the tree eventually asks for x. -/
theorem stopping (hp : price (Fintype.card I) ≤ p) (t : Tree I K Y)
    (s : Finset I) (u : I → Option Bool) :
    budget p s.card ≤ ∑ j ∈ s, (net z j w x p t (u j) + bank u) := by
  induction t generalizing s u with
  | stop y =>
    by_cases h : s.Nonempty
    · have e := (price_mono (card_pos.mpr h) (card_le_univ s)).trans hp
      apply le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr e))
      apply sum_nonneg
      intro j _
      simpa [net, Tree.cost, Tree.needs] using bank_nonneg u
    simp [not_nonempty_iff_eq_empty.mp h, budget]
  | outside a _ ih => exact ih (z a) s u
  | header i k ih =>
    by_cases hi : i ∈ s
    · refine split_mark p hi _ _ (3 - p) 1 (header_step p (card_pos.mpr ⟨i, hi⟩))
        ?_ ?_ (ih false (s.erase i) u)
      · have yes := ih true {i} u
        simp [budget] at yes
        rw [net_header, decide_eq_true rfl]
        linarith
      intro j hj
      have e := (mem_erase.mp hj).1.symm
      rw [net_header, decide_eq_false e, add_assoc]
    refine le_trans (ih false s u) (sum_le_sum ?_)
    intro j hj
    have e : i ≠ j := fun hij => hi (hij ▸ hj)
    rw [net_header, decide_eq_false e]
    linarith
  | probe i b k ih =>
    by_cases hi : i ∈ s
    · by_cases hd : u i = some (!b)
      · -- Completion consumes the saved first probe, even on a miss.
        let v := Function.update u i none
        have eb : bank v + 1 = bank u := by
          simpa [v, hd] using bank_update u i none
        refine split_mark p hi _ _ (2 - p) 2 (pair_step p (card_pos.mpr ⟨i, hi⟩))
          ?_ ?_ (ih (w i b) (s.erase i) v)
        · rw [hd]
          linarith [net_probe_finish z i w x p b k, bank_nonneg v]
        intro j hj
        have e := (mem_erase.mp hj).1
        have ev : v j = u j := Function.update_noteq e _ _
        rw [ev, net_probe_other z j w x p (Ne.symm e)]
        linarith
      -- First probe or repeat. All candidates see the same raw answer.
      let v := Function.update u i (some b)
      have eb : bank v ≤ bank u + 1 := by
        have e := bank_update u i (some b)
        by_cases hn : u i = none
        · simpa [v, hn] using e.le
        simp [hn] at e
        change bank (Function.update u i (some b)) ≤ _
        linarith
      refine le_trans (ih (w i b) s v) (sum_le_sum ?_)
      intro j _
      by_cases e : j = i
      · subst j
        have ev : v i = some b := Function.update_same _ _ _
        rw [ev, net_probe_keep z i w x p b k (u i) hd]
        linarith
      have ev : v j = u j := Function.update_noteq e _ _
      rw [ev, net_probe_other z j w x p (Ne.symm e)]
      linarith
    -- A noncandidate side cannot affect which mark survives.
    refine le_trans (ih (w i b) s u) (sum_le_sum ?_)
    intro j hj
    have e : i ≠ j := fun hij => hi (hij ▸ hj)
    rw [net_probe_other z j w x p e]
    linarith

/-- This certificate requires no averaging over table entries. -/
theorem tape_bound (t : Tree I K Y) :
    0 ≤ ∑ j : I, net z j w x (price (Fintype.card I)) t none := by
  simpa [budget, bank] using
    stopping z w x _ le_rfl t univ (fun _ => none)

/-! ## Expectations -/

/-- Reference law. Choose a uniform mark and an independent uniform bit table.
At the mark retain the left bit and force the right bit. -/
def experiment (I : Type) [DecidableEq I] [Fintype I] (x : Bool)
    (f : I → Tape I → ℝ) :=
  (∑ j : I, ∑ v : Tape I, f j (force j x false v)) /
    ((Fintype.card I : ℝ) * (Fintype.card (Tape I) : ℝ))

def request (t : Tree I K Y) (z : K → Bool) (j : I) (w : Tape I) : ℝ :=
  if t.needs z j w none then 1 else 0

theorem experiment_mono {f g : I → Tape I → ℝ} (h : ∀ i v, f i v ≤ g i v) :
    experiment I x f ≤ experiment I x g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun _ _ => h i _) (by positivity)

theorem experiment_const [Nonempty I] (r : ℝ) :
    experiment I x (fun _ _ => r) = r := by
  have a : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [experiment, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- Expected cost of all local probes versus the probability of *ever*
needing the logical bit. The reference input law is independent of t. -/
theorem simulation (t : Tree I K Y) :
    price (Fintype.card I) * experiment I x (request t z) ≤
      experiment I x (t.cost z) := by
  let a := price (Fintype.card I)
  have h : 0 ≤ ∑ j : I, ∑ v : Tape I, net z j v x a t none := by
    rw [sum_comm]
    exact sum_nonneg fun v _ => tape_bound z v x t
  have e : (∑ j : I, ∑ v : Tape I, net z j v x a t none) =
      ∑ j : I, ∑ v : Tape I, (t.cost z j (force j x false v) -
        a * request t z j (force j x false v)) := by
    apply sum_congr rfl
    intro i _
    rw [← view_law z i x t (fun v => t.cost z i v - a * request t z i v)]
    apply sum_congr rfl
    intro v _
    rw [request, (lazy_query z i v x t none).1]
    rfl
  rw [e] at h
  simp only [sum_sub_distrib, ← mul_sum] at h
  unfold experiment
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (sub_nonneg.mp h) (by positivity)

/-- A finite random choice. Zero-mass outcomes can be omitted from support. -/
structure Lottery (A : Type) where
  Ω : Type
  support : Finset Ω
  weight : Ω → ℝ
  positive : ∀ o ∈ support, 0 < weight o
  total : ∑ o ∈ support, weight o = 1
  draw : Ω → A

namespace Lottery
variable {A B : Type} (d : Lottery A)

def mean (f : A → ℝ) : ℝ := ∑ o ∈ d.support, d.weight o * f (d.draw o)

@[simp] theorem mean_const (r : ℝ) : d.mean (fun _ => r) = r := by
  rw [mean, ← sum_mul, d.total, one_mul]

theorem mean_add (r : ℝ) (f : A → ℝ) :
    d.mean (fun a => r + f a) = r + d.mean f := by
  simp only [mean, mul_add, sum_add_distrib, ← sum_mul, d.total, one_mul]

theorem commute (f : A → I → Tape I → ℝ) :
    experiment I x (fun i v => d.mean (fun a => f a i v)) =
      d.mean (fun a => experiment I x (f a)) := by
  unfold experiment mean
  simp only [← mul_div_assoc, ← sum_div, mul_sum]
  congr 1
  rw [sum_comm (s := d.support)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

/-- Both the outside oracle and the probing strategy may depend on the
same random seed. The local mark and data table are independent of it. -/
theorem mixed_simulation (oracle : A → K → Bool) (policy : A → Tree I K Y) :
    price (Fintype.card I) * experiment I x
        (fun i v => d.mean (fun a => request (policy a) (oracle a) i v)) ≤
      experiment I x (fun i v => d.mean (fun a => (policy a).cost (oracle a) i v)) := by
  rw [commute x d (fun a => request (policy a) (oracle a)),
      commute x d (fun a => (policy a).cost (oracle a))]
  rw [mean, mul_sum, mean]
  apply sum_le_sum
  intro o ho
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (simulation _ _ _) (d.positive o ho).le

def pure (a : A) : Lottery A where
  Ω := Unit
  support := {()}
  weight := fun _ => 1
  positive := fun _ _ => zero_lt_one
  total := by simp
  draw := fun _ => a

@[simp] theorem pure_mean (a : A) (f : A → ℝ) : (pure a).mean f = f a := by
  simp [mean, pure]

/-- Draw a uniform member of s, then use its own finite lottery.
The post-processing function may inspect both outcomes. -/
def uniform {s : Finset I} (hs : s.Nonempty) (d : (i : ↥s) → Lottery A)
    (f : ↥s → A → B) : Lottery B where
  Ω := (i : ↥s) × (d i).Ω
  support := s.attach.sigma (fun i => (d i).support)
  weight := fun o => (d o.1).weight o.2 / s.card
  positive := by
    intro o ho
    have h : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
    exact div_pos ((d o.1).positive o.2 (mem_sigma.mp ho).2) h
  total := by
    have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
    rw [sum_sigma]
    simp only [← sum_div, total, sum_const, card_attach, nsmul_eq_mul, mul_one, div_self h]
  draw := fun o => f o.1 ((d o.1).draw o.2)

theorem uniform_mean {s : Finset I} (hs : s.Nonempty) (d : (i : ↥s) → Lottery A)
    (f : ↥s → A → B) (g : B → ℝ) :
    (uniform hs d f).mean g =
      (∑ i ∈ s.attach, (d i).mean (fun a => g (f i a))) / s.card := by
  simp only [mean, uniform, sum_sigma, div_mul_eq_mul_div, ← sum_div]

end Lottery

/-! ## Zero-error reading requires the logical query -/

/-- If the second member were never read, two opposite parities could follow
exactly the same path. The quantifier ranges over all physical data tables. -/
theorem exact_needs (t : Tree I K Bool) (h : ∀ v, t.read z j v = parity v j) :
    t.needs z j w none = true := by
  by_contra e
  have no : t.needs z j w none = false := by cases he : t.needs z j w none <;> simp_all
  have both (b : Bool) : b = t.read z j w := by
    have r := ((lazy_query z j w b t none).2 no).1
    rw [h, view, force_parity] at r
    exact r
  exact Bool.false_ne_true ((both false).trans (both true).symm)

def error (z : K → Bool) (j : I) (v : Tape I) (t : Tree I K Bool) : ℝ :=
  if t.read z j v = parity v j then 0 else 1

/-- Zero error on every word with marker in s. -/
def Exact (d : Lottery (Tree I K Bool)) (z : K → Bool) (s : Finset I) : Prop :=
  ∀ i ∈ s, ∀ v, d.mean (error z i v) = 0

theorem exact_on_support (d : Lottery (Tree I K Bool)) {s : Finset I}
    (h : Exact d z s) (hj : j ∈ s) (o : d.Ω) (ho : o ∈ d.support) (v : Tape I) :
    (d.draw o).read z j v = parity v j := by
  have e := h j hj v
  unfold Lottery.mean at e
  have hn (a) (ha : a ∈ d.support) : 0 ≤ d.weight a * error z j v (d.draw a) := by
    apply mul_nonneg (d.positive a ha).le
    unfold error
    split <;> norm_num
  have r := (sum_eq_zero_iff_of_nonneg hn).mp e o ho
  by_contra bad
  simp [error, bad, (d.positive o ho).ne'] at r

theorem exact_request (d : Lottery (Tree I K Bool)) (h : Exact d z univ) :
    d.mean (fun t => request t z j w) = 1 := by
  rw [Lottery.mean, ← d.total]
  apply sum_congr rfl
  intro o ho
  have q := exact_needs z j w (d.draw o) (exact_on_support z j d h (mem_univ j) o ho)
  simp [request, q]

/-- Lower bound even averaged at either *fixed* logical value, provided
correctness holds at both values. -/
theorem exact_lower [Nonempty I] (d : Lottery (Tree I K Bool)) (h : Exact d z univ) :
    price (Fintype.card I) ≤
      experiment I x (fun i v => d.mean (fun t => t.cost z i v)) := by
  have e := Lottery.mixed_simulation x d (fun _ => z) id
  simpa only [id, exact_request z _ _ d h, experiment_const, mul_one] using e

/-! ## A matching strategy on each word -/

def readPair (i : I) : Tree I K Bool :=
  .probe i false (fun b => .probe i true (fun c => .stop (xor b c)))

def tryHeader (i : I) (tail : Tree I K Bool) : Tree I K Bool :=
  .header i (fun yes => if yes then readPair i else tail)

@[simp] theorem readPair_read : (readPair j).read z j w = parity w j := rfl

@[simp] theorem readPair_cost (i : I) : (readPair i).cost z j w = 2 := by
  norm_num [readPair, Tree.cost]

private theorem trial_error (d : Lottery (Tree I K Bool)) {s : Finset I}
    (hj : j ∈ s) (i : I) (h : Exact d z (s.erase i)) :
    d.mean (fun t => error z j w (tryHeader i t)) = 0 := by
  by_cases e : i = j
  · subst i
    simp [error, tryHeader, Tree.read, readPair, parity]
  simpa [error, tryHeader, Tree.read, e] using h j (mem_erase.mpr ⟨Ne.symm e, hj⟩) w

private theorem trial_cost (d : Lottery (Tree I K Bool)) {s : Finset I}
    (hj : j ∈ s) (i : I) (hi : i ∈ s)
    (h : j ∈ s.erase i → d.mean (fun t => t.cost z j w) = price (s.erase i).card) :
    d.mean (fun t => (tryHeader i t).cost z j w) =
      if i = j then 3 else 1 + price (s.card - 1) := by
  by_cases e : i = j
  · subst i
    simp [tryHeader, Tree.cost]
    norm_num
  have r := h (mem_erase.mpr ⟨Ne.symm e, hj⟩)
  simp [tryHeader, Tree.cost, e, Lottery.mean_add, r, card_erase_of_mem hi]

private theorem average_trial {s : Finset I} (hj : j ∈ s) (hm : 2 ≤ s.card) :
    (∑ i ∈ s, if i = j then (3 : ℝ) else 1 + price (s.card - 1)) / s.card =
      price s.card := by
  have hs := card_pos.mpr (show s.Nonempty from ⟨j, hj⟩)
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast hs
  rw [div_eq_iff hp.ne', mul_comm (price s.card), header_balance hm, ← add_sum_erase _ _ hj]
  have e : (∑ i ∈ s.erase j, if i = j then (3 : ℝ) else 1 + price (s.card - 1)) =
      ∑ _i ∈ s.erase j, (1 + price (s.card - 1)) := by
    apply sum_congr rfl
    intro i hi
    exact if_neg (mem_erase.mp hi).1
  rw [if_pos rfl, e, sum_const, nsmul_eq_mul, card_erase_of_mem hj, Nat.cast_sub hs,
      Nat.cast_one]

/-- The shortest and longest path lengths are attained on each word. -/
def PathRange (d : Lottery (Tree I K Bool)) (z : K → Bool) (j : I) (v : Tape I)
    (m : ℕ) : Prop :=
  let low : ℝ := if m = 1 then 2 else 3
  let high : ℝ := m + 1
  let cost := fun o => (d.draw o).cost z j v
  (∀ o ∈ d.support, low ≤ cost o ∧ cost o ≤ high) ∧
    (∃ o ∈ d.support, cost o = low) ∧ (∃ o ∈ d.support, cost o = high)

private theorem paths_pair : PathRange (Lottery.pure (readPair j)) z j w 1 := by
  dsimp only [PathRange, Lottery.pure]
  norm_num

private theorem paths_step {s : Finset I} (hs : s.Nonempty) (hm : 2 ≤ s.card)
    (hj : j ∈ s) (d : (i : ↥s) → Lottery (Tree I K Bool))
    (h : ∀ i : ↥s, j ∈ s.erase i.val → PathRange (d i) z j w (s.erase i.val).card) :
    PathRange (Lottery.uniform hs d (fun i => tryHeader i.val)) z j w s.card := by
  have hn : s.card ≠ 1 := by omega
  have hm' : (2 : ℝ) ≤ s.card := by exact_mod_cast hm
  have cast (i : ↥s) : ((s.erase i.val).card : ℝ) = (s.card : ℝ) - 1 := by
    rw [card_erase_of_mem i.property, Nat.cast_sub (card_pos.mpr hs), Nat.cast_one]
  have hit (i : ↥s) (e : i.val = j) (o : (d i).Ω) :
      (tryHeader i.val ((d i).draw o)).cost z j w = 3 := by
    simp [tryHeader, Tree.cost, e]
    norm_num
  have miss (i : ↥s) (e : i.val ≠ j) (o : (d i).Ω) :
      (tryHeader i.val ((d i).draw o)).cost z j w = 1 + ((d i).draw o).cost z j w := by
    simp [tryHeader, Tree.cost, e]
  dsimp only [PathRange, Lottery.uniform]
  rw [if_neg hn]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, o⟩ ho
    by_cases e : i.val = j
    · rw [hit i e]
      exact ⟨le_rfl, by linarith⟩
    obtain ⟨a, b⟩ := (h i (mem_erase.mpr ⟨Ne.symm e, hj⟩)).1 o (mem_sigma.mp ho).2
    rw [cast] at b
    rw [miss i e]
    exact ⟨by split at a <;> linarith, by linarith⟩
  · let i : ↥s := ⟨j, hj⟩
    have exists_seed : (d i).support.Nonempty := by
      by_contra h0
      have e := (d i).total
      rw [not_nonempty_iff_eq_empty.mp h0, sum_empty] at e
      exact zero_ne_one e
    obtain ⟨o, ho⟩ := exists_seed
    exact ⟨⟨i, o⟩, mem_sigma.mpr ⟨mem_attach _ _, ho⟩, hit i rfl o⟩
  · have ne : (s.erase j).Nonempty := card_pos.mp (by rw [card_erase_of_mem hj]; omega)
    obtain ⟨a, ha⟩ := ne
    obtain ⟨e, ha'⟩ := mem_erase.mp ha
    let i : ↥s := ⟨a, ha'⟩
    obtain ⟨o, ho, r⟩ := (h i (mem_erase.mpr ⟨Ne.symm e, hj⟩)).2.2
    refine ⟨⟨i, o⟩, mem_sigma.mpr ⟨mem_attach _ _, ho⟩, ?_⟩
    rw [miss i e]
    rw [cast i] at r
    dsimp only at r ⊢
    rw [r]
    ring

/-- Pick the next header uniformly without replacement and skip the last
header. A single lottery works for all words and all outside oracles. -/
theorem search (K : Type) (s : Finset I) (hs : s.Nonempty) :
    ∃ d : Lottery (Tree I K Bool), ∀ z : K → Bool,
      Exact d z s ∧ ∀ j ∈ s, ∀ w,
        d.mean (fun t => t.cost z j w) = price s.card ∧ PathRange d z j w s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp he
      refine ⟨Lottery.pure (readPair i), fun z => ⟨?_, ?_⟩⟩
      · intro j hj v
        obtain rfl := mem_singleton.mp hj
        simp [error]
      · intro j hj v
        obtain rfl := mem_singleton.mp hj
        exact ⟨by simp, by simpa only [card_singleton] using paths_pair z j v⟩
    have hm : 2 ≤ s.card := by have := card_pos.mpr hs; omega
    have tail (i : ↥s) := ih (s.erase i.val) (erase_ssubset i.property)
      (card_pos.mp (by rw [card_erase_of_mem i.property]; omega))
    choose d hd using tail
    refine ⟨Lottery.uniform hs d (fun i => tryHeader i.val), fun z => ⟨?_, ?_⟩⟩
    · intro j hj v
      rw [Lottery.uniform_mean]
      have e (i : ↥s) := trial_error z j v (d i) hj i.val (hd i z).1
      simp only [e, sum_const_zero, zero_div]
    intro j hj v
    refine ⟨?_, paths_step z j v hs hm hj d (fun i hi => ((hd i z).2 j hi v).2)⟩
    rw [Lottery.uniform_mean, ← average_trial j hj hm, ← sum_attach s]
    congr 1
    apply sum_congr rfl
    intro i _
    exact trial_cost z j v (d i) hj i.val i.property (fun hi => ((hd i z).2 j hi v).1)

/-- Feasible uniform caps on expected cost for zero-error reading. -/
def caps (I K : Type) [DecidableEq I] [Fintype I] : Set ℝ :=
  {r | ∃ d : Lottery (Tree I K Bool), ∀ z : K → Bool,
    Exact d z univ ∧ ∀ j w, d.mean (fun t => t.cost z j w) ≤ r}

theorem optimal (I K : Type) [DecidableEq I] [Fintype I] [Nonempty I] :
    IsLeast (caps I K) (price (Fintype.card I)) := by
  constructor
  · obtain ⟨d, hd⟩ := search K (univ : Finset I) univ_nonempty
    refine ⟨d, fun z => ⟨(hd z).1, fun i v => ?_⟩⟩
    simpa using ((hd z).2 i (mem_univ i) v).1.le
  · rintro r ⟨d, hd⟩
    let z : K → Bool := fun _ => false
    calc
      _ ≤ _ := exact_lower z false d (hd z).1
      _ ≤ experiment I false (fun _ _ => r) := experiment_mono false (hd z).2
      _ = r := experiment_const false r

theorem search_eight (K : Type) :
    ∃ d : Lottery (Tree (Fin 8) K Bool), ∀ z : K → Bool, Exact d z univ ∧
      ∀ i v, d.mean (fun t => t.cost z i v) = 51 / 8 ∧ PathRange d z i v 8 := by
  obtain ⟨d, hd⟩ := search K (univ : Finset (Fin 8)) univ_nonempty
  refine ⟨d, fun z => ⟨(hd z).1, fun i v => ?_⟩⟩
  simpa only [card_univ, Fintype.card_fin, price_eight] using (hd z).2 i (mem_univ i) v

theorem optimal_eight (K : Type) : IsLeast (caps (Fin 8) K) (51 / 8) := by
  simpa only [Fintype.card_fin, price_eight] using optimal (Fin 8) K

theorem simulation_eight (t : Tree (Fin 8) K Y) :
    51 / 8 * experiment (Fin 8) x (request t z) ≤ experiment (Fin 8) x (t.cost z) := by
  simpa only [Fintype.card_fin, price_eight] using simulation z x t

/-! ## A simulator with at most one call -/

/-- With the seed and the outside oracle fixed, this is an ordinary decision
tree on one unknown Boolean. -/
inductive OneQuery (Y : Type) where
  | done (y : Y)
  | ask (k : Bool → Y)

def OneQuery.output (x : Bool) : OneQuery Y → Y
  | .done y => y
  | .ask k => k x

def OneQuery.calls : OneQuery Y → ℝ
  | .done _ => 0
  | .ask _ => 1

/-- Preprocess the raw run only to the first two-sided marked probe.
If needed, the continuation can replay on the consistent word. -/
def compile (t : Tree I K Y) : OneQuery Y :=
  if t.needs z j w none then
    .ask (fun bit => t.read z j (view t z j w bit none))
  else .done (t.read z j w)

/-- Uniform local seed. Neither its law nor the program depends on x. -/
def seedMean (I : Type) [DecidableEq I] [Fintype I] (f : I → Tape I → ℝ) :=
  (∑ j : I, ∑ v : Tape I, f j v) /
    ((Fintype.card I : ℝ) * (Fintype.card (Tape I) : ℝ))

/-- Joint law of the answer and logical call count, tested against an
arbitrary payoff. In particular it preserves all leaf probabilities. -/
theorem compile_law (t : Tree I K Y) (f : Y → ℝ → ℝ) :
    seedMean I (fun i v => f ((compile z i v t).output x) (compile z i v t).calls) =
    experiment I x (fun i v => f (t.read z i v) (request t z i v)) := by
  unfold seedMean experiment
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← view_law z i x t (fun v => f (t.read z i v) (request t z i v))]
  apply sum_congr rfl
  intro v _
  obtain ⟨q, no⟩ := lazy_query z i v x t none
  cases e : t.needs z i v none
  · simp [compile, OneQuery.output, OneQuery.calls, request, q, e, (no e).1]
  simp [compile, OneQuery.output, OneQuery.calls, request, q, e]

theorem compile_price (t : Tree I K Y) :
    price (Fintype.card I) * seedMean I (fun i v => (compile z i v t).calls) ≤
      experiment I x (t.cost z) := by
  rw [compile_law z x t (fun _ calls => calls)]
  exact simulation z x t

/-- Independence is essential. With two slots, leaking the mark via a free
outside answer makes cost two sufficient on *every* word, below price three. -/
def leaked : Tree Bool Unit Bool := .outside () (fun i => readPair i)

theorem correlated_counterexample (j : Bool) (v : Tape Bool) :
    let side : Unit → Bool := fun _ => j
    leaked.read side j v = parity v j ∧
    price (Fintype.card Bool) * request leaked side j v > leaked.cost side j v := by
  dsimp only
  refine ⟨rfl, ?_⟩
  norm_num [leaked, readPair, Tree.cost, Tree.needs, request, price]

#print axioms compile_law
#print axioms compile_price
#print axioms correlated_counterexample
#print axioms header_price
#print axioms pair_excess
#print axioms pair_price
#print axioms pair_tie_iff
#print axioms price_eight
#print axioms lazy_query
#print axioms view_law
#print axioms stopping
#print axioms tape_bound
#print axioms simulation
#print axioms Lottery.mixed_simulation
#print axioms exact_needs
#print axioms exact_lower
#print axioms search
#print axioms optimal
#print axioms search_eight
#print axioms optimal_eight
#print axioms simulation_eight

end MarkedSlot
