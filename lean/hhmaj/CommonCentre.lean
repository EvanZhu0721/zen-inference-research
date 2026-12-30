import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# One sensitive word and a common query budget

All expectations below are finite sums over real masses. A block's `false` side is
the label of the chosen word in that coordinate. The algorithm sees only oracle
answers. We stop just before probe number w, including across repetitions.
-/

noncomputable section
open Finset Function
set_option autoImplicit false
namespace CommonCentre

def bit (b : Bool) : ℝ := if b then 1 else 0

lemma bit_nn (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]
lemma bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

structure Law (A : Type) [Fintype A] where
  p : A → ℝ
  nn : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

namespace Law
variable {A B : Type} [Fintype A] [Fintype B]

def mean (P : Law A) (f : A → ℝ) : ℝ := ∑ a, P.p a * f a

lemma mono (P : Law A) {f g : A → ℝ} (h : ∀ a, P.p a ≠ 0 → f a ≤ g a) :
    P.mean f ≤ P.mean g := by
  apply sum_le_sum
  intro a _
  by_cases z : P.p a = 0
  · simp [z]
  exact mul_le_mul_of_nonneg_left (h a z) (P.nn a)

@[simp] lemma const (P : Law A) (c : ℝ) : P.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, P.total, one_mul]

lemma ge (P : Law A) {f : A → ℝ} {c : ℝ} (h : ∀ a, P.p a ≠ 0 → c ≤ f a) :
    c ≤ P.mean f := (P.const c).symm.le.trans (P.mono h)

lemma le (P : Law A) {f : A → ℝ} {c : ℝ} (h : ∀ a, P.p a ≠ 0 → f a ≤ c) :
    P.mean f ≤ c := (P.mono h).trans (P.const c).le

lemma lt (P : Law A) {f : A → ℝ} {c : ℝ} (h : ∀ a, f a < c) : P.mean f < c := by
  have pos : ∃ a, P.p a ≠ 0 := by
    by_contra! hn
    have := P.total
    simp [hn] at this
  obtain ⟨a, ha⟩ := pos
  refine lt_of_lt_of_eq ?_ (P.const c)
  exact sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (h x).le (P.nn x))
    ⟨a, mem_univ _, mul_lt_mul_of_pos_left (h a) (lt_of_le_of_ne (P.nn a) (Ne.symm ha))⟩

lemma add (P : Law A) (f g : A → ℝ) :
    P.mean (fun a => f a + g a) = P.mean f + P.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

lemma sub (P : Law A) (f g : A → ℝ) :
    P.mean (fun a => f a - g a) = P.mean f - P.mean g := by
  simp only [mean, mul_sub, sum_sub_distrib]

lemma scale (P : Law A) (c : ℝ) (f : A → ℝ) :
    P.mean (fun a => c * f a) = c * P.mean f := by
  simp only [mean, mul_sum, mul_left_comm c]

lemma sums {J : Type} (P : Law A) (s : Finset J) (f : J → A → ℝ) :
    P.mean (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, P.mean (f j) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

lemma swap (P : Law A) (D : Law B) (f : A → B → ℝ) :
    P.mean (fun a => D.mean (f a)) = D.mean (fun b => P.mean (fun a => f a b)) := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

def prod (P : Law A) (D : Law B) : Law (A × B) where
  p z := P.p z.1 * D.p z.2
  nn z := mul_nonneg (P.nn _) (D.nn _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, P.total, D.total]

lemma mean_prod (P : Law A) (D : Law B) (f : A × B → ℝ) :
    (P.prod D).mean f = P.mean (fun a => D.mean (fun b => f (a,b))) := by
  simp only [mean, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

def push [DecidableEq B] (P : Law A) (g : A → B) : Law B where
  p b := P.mean fun a => if g a = b then 1 else 0
  nn b := P.ge fun _ _ => by split <;> simp
  total := by
    rw [← sums P univ (fun b a => if g a = b then 1 else 0)]
    simp

lemma mean_push [DecidableEq B] (P : Law A) (g : A → B) (f : B → ℝ) :
    (P.push g).mean f = P.mean (fun a => f (g a)) := by
  simp only [mean, push, sum_mul, mul_assoc]
  rw [sum_comm]
  simp

def overlap (P D : Law A) : ℝ := ∑ a, min (P.p a) (D.p a)
def tv (P D : Law A) : ℝ := (∑ a, |P.p a - D.p a|) / 2

lemma tv_eq (P D : Law A) : P.tv D = 1 - P.overlap D := by
  have e : ∀ x y : ℝ, |x - y| = x + y - 2 * min x y := by
    intro x y
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp only [tv, e, sum_sub_distrib, sum_add_distrib, ← mul_sum, P.total, D.total, overlap]
  ring

lemma test_le_tv (P D : Law A) (f : A → Bool) :
    P.mean (fun a => bit (f a)) - D.mean (fun a => bit (f a)) ≤ P.tv D := by
  rw [tv_eq, mean, mean, ← sum_sub_distrib, ← P.total, overlap, ← sum_sub_distrib]
  apply sum_le_sum
  intro a _
  cases f a
  · simp only [bit, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_self]
    exact sub_nonneg.mpr (min_le_left ..)
  · simp only [bit, ↓reduceIte, mul_one]
    exact sub_le_sub_left (min_le_right ..) _

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]

def joint (D : ∀ i, Law (X i)) : Law (∀ i, X i) where
  p x := ∏ i, (D i).p (x i)
  nn x := prod_nonneg fun i _ => (D i).nn _
  total := by rw [← Fintype.prod_sum (fun i x => (D i).p x)]; simp [Law.total]

/-- Swapping a coordinate with a fresh local draw preserves the product law.
This equality holds for every payoff, even one inspecting the whole input. -/
theorem refresh (D : ∀ i, Law (X i)) (i : I) (f : (∀ i, X i) → ℝ) :
    (joint D).mean (fun x => (D i).mean fun y => f (update x i y)) =
      (joint D).mean f := by
  let swapAt : ((∀ i, X i) × X i) → ((∀ i, X i) × X i) :=
    fun z => (update z.1 i z.2, z.1 i)
  have inv : Involutive swapAt := by
    rintro ⟨x, y⟩
    simp [swapAt]
  have mass : ∀ x y, (joint D).p x * (D i).p y =
      (joint D).p (update x i y) * (D i).p (x i) := by
    intro x y
    have eq : (∏ j ∈ univ.erase i, (D j).p (update x i y j)) =
        ∏ j ∈ univ.erase i, (D j).p (x j) := by
      exact prod_congr rfl fun j hj => by rw [update_noteq (mem_erase.mp hj).1]
    simp only [joint]
    rw [← mul_prod_erase univ (fun j => (D j).p (x j)) (mem_univ i),
      ← mul_prod_erase univ (fun j => (D j).p (update x i y j)) (mem_univ i),
      eq, update_same]
    ring
  let L := (joint D).prod (D i)
  have e : L.mean (fun z => f (update z.1 i z.2)) = L.mean (fun z => f z.1) := by
    apply Fintype.sum_equiv (show ((∀ i, X i) × X i) ≃ ((∀ i, X i) × X i) from
      ⟨swapAt, swapAt, inv, inv⟩)
    rintro ⟨x, y⟩
    exact congrArg (· * f (update x i y)) (mass x y)
  simpa only [L, mean_prod, const] using e

end Law

/-- A finite adaptive decision tree. The continuation is chosen by the answer. -/
inductive Tree (Q Y : Type) where
  | ret (v : Y)
  | ask (q : Q) (next : Bool → Tree Q Y)

namespace Tree
variable {Q Y Z : Type}

def run (a : Q → Bool) : Tree Q Y → Y
  | ret v => v
  | ask q next => (next (a q)).run a

def cost (a : Q → Bool) (fee : Q → ℕ) : Tree Q Y → ℕ
  | ret _ => 0
  | ask q next => fee q + (next (a q)).cost a fee

abbrev probes (a : Q → Bool) (t : Tree Q Y) := t.cost a (fun _ => 1)

def bind : Tree Q Y → (Y → Tree Q Z) → Tree Q Z
  | ret v, k => k v
  | ask q next, k => ask q fun b => (next b).bind k

def map (t : Tree Q Y) (f : Y → Z) : Tree Q Z := t.bind (fun y => ret (f y))

@[simp] lemma run_bind (a : Q → Bool) (t : Tree Q Y) (k : Y → Tree Q Z) :
    (t.bind k).run a = (k (t.run a)).run a := by
  induction t <;> simp [run, bind, *]

@[simp] lemma cost_bind (a : Q → Bool) (fee : Q → ℕ) (t : Tree Q Y) (k : Y → Tree Q Z) :
    (t.bind k).cost a fee = t.cost a fee + (k (t.run a)).cost a fee := by
  induction t <;> simp [run, cost, bind, *, add_assoc]

@[simp] lemma run_map (a : Q → Bool) (t : Tree Q Y) (f : Y → Z) :
    (t.map f).run a = f (t.run a) := by simp only [map, run_bind, run]

@[simp] lemma cost_map (a : Q → Bool) (fee : Q → ℕ) (t : Tree Q Y) (f : Y → Z) :
    (t.map f).cost a fee = t.cost a fee := by simp [map, cost]

/-- Distinguish even leaves returning the same value. -/
def Leaf : Tree Q Y → Type
  | ret _ => Unit
  | ask _ next => (next false).Leaf ⊕ (next true).Leaf

instance leafFinite (t : Tree Q Y) : Fintype t.Leaf := by
  induction t with
  | ret => exact inferInstanceAs (Fintype Unit)
  | ask _ next ih =>
    letI := ih false
    letI := ih true
    exact inferInstanceAs (Fintype ((next false).Leaf ⊕ (next true).Leaf))

def trace : (t : Tree Q Y) → Tree Q t.Leaf
  | ret _ => ret ()
  | ask q next => ask q (fun b => match b with
    | false => (next false).trace.map Sum.inl
    | true => (next true).trace.map Sum.inr)

def decode : (t : Tree Q Y) → t.Leaf → Y
  | ret y, _ => y
  | ask _ next, l => Sum.elim (next false).decode (next true).decode l

@[simp] lemma cost_trace (a : Q → Bool) (fee : Q → ℕ) (t : Tree Q Y) :
    t.trace.cost a fee = t.cost a fee := by
  induction t with
  | ret => rfl
  | ask q next ih =>
    simp only [trace, cost]
    cases a q <;> simp [ih]

@[simp] lemma decode_run (a : Q → Bool) (t : Tree Q Y) :
    t.decode (t.trace.run a) = t.run a := by
  induction t with
  | ret => rfl
  | ask q next ih =>
    simp only [trace, run]
    cases a q <;> simp [decode, ih]

end Tree

/-- The local minimax witness is an input law. The hardness premise only
quantifies over ordinary Boolean predictions on physical inputs. -/
structure Block (X Q : Type) [Fintype X] where
  read : X → Q → Bool
  side : X → Bool
  w : ℕ
  pos : 0 < w
  μ : Law X
  hard : ∀ t : Tree Q Bool, (∀ x, t.probes (read x) < w) →
    9/20 < μ.mean (fun x => if t.run (read x) = side x then 0 else 1)

namespace Block
variable {X Q Y : Type} [Fintype X] (B : Block X Q)

def part (b : Bool) (x : X) := if B.side x = b then B.μ.p x else 0
def prior (b : Bool) := ∑ x, B.part b x

lemma prior_gt (b : Bool) : 9/20 < B.prior b := by
  have h := B.hard (.ret (!b)) (fun _ => B.pos)
  suffices e : B.μ.mean (fun x => if (!b) = B.side x then 0 else 1) = B.prior b by
    rw [← e]; exact h
  apply sum_congr rfl
  intro x _
  cases b <;> cases hs : B.side x <;> simp [part, hs]

lemma prior_sum : B.prior false + B.prior true = 1 := by
  rw [prior, prior, ← sum_add_distrib, ← B.μ.total]
  exact sum_congr rfl fun x _ => by cases hs : B.side x <;> simp [part, hs]

lemma prior_lt (b : Bool) : B.prior b < 11/20 := by
  cases b <;> linarith only [B.prior_sum, B.prior_gt true, B.prior_gt false]

lemma prior_pos (b : Bool) : 0 < B.prior b := by linarith only [B.prior_gt b]

def given (b : Bool) : Law X where
  p x := B.part b x / B.prior b
  nn x := div_nonneg (by unfold part; split; exact B.μ.nn _; exact le_rfl) (B.prior_pos b).le
  total := by rw [← sum_div]; exact div_self (B.prior_pos b).ne'

lemma support (b : Bool) {x : X} (hx : (B.given b).p x ≠ 0) : B.side x = b := by
  by_contra h
  exact hx (by simp [given, part, h])

lemma weighted (b : Bool) (f : X → ℝ) :
    B.prior b * (B.given b).mean f = ∑ x, B.part b x * f x := by
  simp only [Law.mean, mul_sum, given, ← mul_assoc, mul_div_cancel₀ _ (B.prior_pos b).ne']

lemma split_error (f : X → Bool) :
    B.μ.mean (fun x => if f x = B.side x then 0 else 1) =
    B.prior false * (B.given false).mean (fun x => bit (f x)) +
    B.prior true * (B.given true).mean (fun x => bit (!(f x))) := by
  rw [weighted, weighted, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases hs : B.side x <;> cases hf : f x <;> simp [part, hs, hf, bit]

variable [Fintype Y] [DecidableEq Y]

def observed (t : Tree Q Y) (b : Bool) : Law Y :=
  (B.given b).push fun x => t.run (B.read x)

/-- For a fixed observation choose the more likely label under the ORIGINAL
law. The total error of this legal postprocessing is the sum of weighted minima. -/
theorem min_mass (t : Tree Q Y) (h : ∀ x, t.probes (B.read x) < B.w) :
    9/20 < ∑ y, min (B.prior false * (B.observed t false).p y)
                     (B.prior true * (B.observed t true).p y) := by
  let u := fun y => B.prior false * (B.observed t false).p y
  let v := fun y => B.prior true * (B.observed t true).p y
  let predict := fun y => decide (u y ≤ v y)
  have hh := B.hard (t.map predict) (by simpa only [Tree.probes, Tree.cost_map] using h)
  rw [B.split_error] at hh
  simp only [Tree.run_map] at hh
  have e : 9/20 < B.prior false * (B.observed t false).mean (fun y => bit (predict y)) +
      B.prior true * (B.observed t true).mean (fun y => bit (!(predict y))) := by
    simpa only [observed, Law.mean_push] using hh
  simp only [Law.mean, mul_sum, ← sum_add_distrib, ← mul_assoc] at e
  refine lt_of_lt_of_eq e (sum_congr rfl ?_)
  intro y _
  change u y * bit (predict y) + v y * bit (!(predict y)) = min (u y) (v y)
  by_cases he : u y ≤ v y
  · simp [predict, bit, he, min_eq_left he]
  · simp [predict, bit, he, min_eq_right (le_of_not_ge he)]

theorem overlap_gt (t : Tree Q Y) (h : ∀ x, t.probes (B.read x) < B.w) :
    9/11 < (B.observed t false).overlap (B.observed t true) := by
  have hh := B.min_mass t h
  have ub : 9/20 < (11/20) * (B.observed t false).overlap (B.observed t true) := by
    rw [Law.overlap, mul_sum]
    refine hh.trans_le (sum_le_sum ?_)
    intro y _
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 11/20)]
    exact min_le_min (mul_le_mul_of_nonneg_right (B.prior_lt false).le (Law.nn _ _))
      (mul_le_mul_of_nonneg_right (B.prior_lt true).le (Law.nn _ _))
  linarith only [ub]

theorem observation_tv (t : Tree Q Y) (h : ∀ x, t.probes (B.read x) < B.w) :
    (B.observed t false).tv (B.observed t true) < 2/11 := by
  rw [Law.tv_eq]; linarith only [B.overlap_gt t h]

/-- In particular the complete transcript, including all adaptive answers,
satisfies the bound. Equal outputs have not been merged. -/
theorem leaf_tv (t : Tree Q Y) (h : ∀ x, t.probes (B.read x) < B.w) :
    letI := Classical.typeDecidableEq t.Leaf
    (B.observed t.trace false).tv (B.observed t.trace true) < 2/11 := by
  classical
  exact B.observation_tv t.trace (by simpa only [Tree.probes, Tree.cost_trace] using h)

end Block

/-! ## Independent rounds on a fixed input -/

/-- Bernoulli upper tail by conditioning on the first trial. Both boundaries
(k = 0 and k > n) are included through natural subtraction. -/
def tail (p : ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => p * tail p n (k-1) + (1-p) * tail p n k

lemma tail_anti {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) (n : ℕ) : Antitone (tail p n) := by
  induction n with
  | zero =>
    intro i j h
    simp only [tail]
    split_ifs <;> norm_num
    omega
  | succ n ih =>
    intro i j h
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.sub_le_sub_right h _)) lo)
      (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr hi))

theorem tail_mono {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) (hq : q ≤ 1) (n k : ℕ) :
    tail p n k ≤ tail q n k := by
  induction n generalizing k with
  | zero => simp [tail]
  | succ n ih =>
    rw [tail, tail]
    calc
      _ ≤ q * tail p n (k-1) + (1-q) * tail p n k := by
        have ha := tail_anti hp (h.trans hq) n (Nat.sub_le k 1)
        linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha)]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ih _) (hp.trans h))
        (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hq))

/-- Integer numerator for the rational reference bias. -/
def ways : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => 11 * ways n (k-1) + 9 * ways n k

lemma scaled_tail (n k : ℕ) : (20:ℝ)^n * tail (11/20) n k = ways n k := by
  induction n generalizing k with
  | zero => simp [ways, tail]
  | succ n ih =>
    rw [tail, ways, pow_succ]
    push_cast
    rw [← ih, ← ih k]
    ring

theorem majority17_gap : 2 * tail (11/20) 17 9 - 1 > 2/11 + 17/128 := by
  have hn : ways 17 9 = 8684363889860860744070 := by decide
  have h := scaled_tail 17 9
  rw [hn] at h
  norm_num at h
  linarith only [h]

/-- A randomized algorithm is a law on seeds independent of the physical input. -/
structure Algorithm (Q Y : Type) where
  Seed : Type
  [finite : Fintype Seed]
  coins : Law Seed
  tree : Seed → Tree Q Y

attribute [instance] Algorithm.finite

namespace Algorithm
variable {Q Y : Type}

def success (A : Algorithm Q Bool) (a : Q → Bool) (b : Bool) : ℝ :=
  A.coins.mean fun r => bit (decide ((A.tree r).run a = b))

lemma success_bounds (A : Algorithm Q Bool) (a : Q → Bool) (b : Bool) :
    0 ≤ A.success a b ∧ A.success a b ≤ 1 :=
  ⟨A.coins.ge fun _ _ => bit_nn _, A.coins.le fun _ _ => bit_le _⟩

lemma success_flip (A : Algorithm Q Bool) (a : Q → Bool) (b : Bool) :
    A.success a (!b) = 1 - A.success a b := by
  unfold success
  rw [← A.coins.const 1, ← Law.sub]
  congr 1
  funext r
  cases b <;> cases (A.tree r).run a <;> simp [bit]

def empty : Algorithm Q ℕ where
  Seed := Unit
  coins := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  tree _ := .ret 0

def prepend (A : Algorithm Q Bool) (D : Algorithm Q ℕ) : Algorithm Q ℕ where
  Seed := A.Seed × D.Seed
  coins := A.coins.prod D.coins
  tree z := (A.tree z.1).bind fun b => (D.tree z.2).map fun k => b.toNat + k

def rounds (A : Algorithm Q Bool) : ℕ → Algorithm Q ℕ
  | 0 => empty
  | n+1 => prepend A (rounds A n)

def post (A : Algorithm Q Y) (f : Y → Bool) : Algorithm Q Bool where
  Seed := A.Seed
  coins := A.coins
  tree r := (A.tree r).map f

def amplify (A : Algorithm Q Bool) := (A.rounds 17).post fun k => decide (9 ≤ k)

def capped (A : Algorithm Q Y) (a : Q → Bool) (d : ℕ) :=
  ∀ r, (A.tree r).probes a ≤ d

lemma rounds_cap (A : Algorithm Q Bool) (a : Q → Bool) {d : ℕ} (h : A.capped a d)
    (n : ℕ) : (A.rounds n).capped a (n*d) := by
  induction n with
  | zero => intro _; exact Nat.zero_le _
  | succ n ih =>
    rintro ⟨r, s⟩
    simp only [rounds, prepend, Tree.probes, Tree.cost_bind, Tree.cost_map, Nat.succ_mul]
    rw [Nat.add_comm (n*d)]
    exact Nat.add_le_add (h r) (ih s)

theorem amplify_cap (A : Algorithm Q Bool) (a : Q → Bool) {d : ℕ} (h : A.capped a d) :
    A.amplify.capped a (17*d) := by
  intro r
  simp only [amplify, post, Tree.probes, Tree.cost_map]
  exact A.rounds_cap a h 17 r

lemma count_le (A : Algorithm Q Bool) (a : Q → Bool) (n : ℕ) :
    ∀ r, ((A.rounds n).tree r).run a ≤ n := by
  induction n with
  | zero => intro r; exact le_rfl
  | succ n ih =>
    rintro ⟨r, s⟩
    simp only [rounds, prepend, Tree.run_bind, Tree.run_map]
    have := ih s
    cases (A.tree r).run a <;> simp [Bool.toNat] <;> omega

def correct (b : Bool) (n t : ℕ) := if b then t else n-t

def atLeast (D : Algorithm Q ℕ) (a : Q → Bool) (b : Bool) (n k : ℕ) :=
  D.coins.mean fun s => bit (decide (k ≤ correct b n ((D.tree s).run a)))

lemma add_vote (b v : Bool) (n t k : ℕ) (h : t ≤ n) :
    bit (decide (k ≤ correct b (n+1) (v.toNat + t))) =
      bit (decide (v = b)) * bit (decide (k-1 ≤ correct b n t)) +
      (1 - bit (decide (v = b))) * bit (decide (k ≤ correct b n t)) := by
  cases b <;> cases v <;> simp [bit, correct, Bool.toNat] <;>
    split_ifs <;> first | rfl | omega

/-- Exact distributional identity. The physical input is fixed across draws. -/
theorem rounds_tail (A : Algorithm Q Bool) (a : Q → Bool) (b : Bool) (n k : ℕ) :
    (A.rounds n).atLeast a b n k = tail (A.success a b) n k := by
  induction n generalizing k with
  | zero =>
    simp [rounds, atLeast, empty, Tree.run, correct, bit, tail]
  | succ n ih =>
    rw [tail, ← ih, ← ih k]
    let D := A.rounds n
    let u := fun r => bit (decide ((A.tree r).run a = b))
    let g := fun j s => bit (decide (j ≤ correct b n ((D.tree s).run a)))
    change ((A.coins.prod D.coins).mean fun z =>
      bit (decide (k ≤ correct b (n+1)
        (((A.tree z.1).bind fun v => (D.tree z.2).map fun t => v.toNat+t).run a)))) =
      A.coins.mean u * D.coins.mean (g (k-1)) + (1-A.coins.mean u) * D.coins.mean (g k)
    rw [Law.mean_prod]
    simp only [Tree.run_bind, Tree.run_map]
    have e : ∀ r s,
        bit (decide (k ≤ correct b (n+1) (((A.tree r).run a).toNat + (D.tree s).run a))) =
          u r * g (k-1) s + (1-u r) * g k s :=
      fun _ s => add_vote _ _ _ _ _ (A.count_le a n s)
    simp only [e, Law.add, Law.scale]
    simp only [mul_comm (u _), mul_comm (1 - u _), Law.scale, Law.sub, Law.const]
    ring

theorem amplify_success (A : Algorithm Q Bool) (a : Q → Bool) (b : Bool)
    (h : 11/20 ≤ A.success a b) :
    tail (11/20) 17 9 ≤ A.amplify.success a b := by
  refine (tail_mono (by norm_num) h (A.success_bounds a b).2 17 9).trans_eq ?_
  rw [← A.rounds_tail, atLeast, success]
  change (A.rounds 17).coins.mean _ = (A.rounds 17).coins.mean _
  congr 1
  funext r
  simp only [amplify, post, Tree.run_map]
  cases b <;> simp [bit, correct]
  split_ifs <;> first | rfl | omega

end Algorithm

/-! ## Observers who also see the external randomness -/

namespace Law
variable {E : Type} [Fintype E] {Y : E → Type} [∀ e, Fintype (Y e)]

private lemma sum_dep (f : (Σ e, Y e) → ℝ) :
    ∑ z, f z = ∑ e, ∑ y, f ⟨e, y⟩ :=
  Finset.sum_sigma univ (fun _ => univ) f

def withSide (P : Law E) (D : ∀ e, Law (Y e)) : Law (Σ e, Y e) where
  p z := P.p z.1 * (D z.1).p z.2
  nn z := mul_nonneg (P.nn _) (Law.nn _ _)
  total := by simp [sum_dep, ← mul_sum, Law.total]

lemma mean_side (P : Law E) (D : ∀ e, Law (Y e)) (f : (Σ e, Y e) → ℝ) :
    (P.withSide D).mean f = P.mean (fun e => (D e).mean fun y => f ⟨e, y⟩) := by
  simp only [mean, withSide, sum_dep, mul_sum, mul_assoc]

theorem tv_side (P : Law E) (D H : ∀ e, Law (Y e)) :
    (P.withSide D).tv (P.withSide H) = P.mean (fun e => (D e).tv (H e)) := by
  simp only [tv, withSide, mean, sum_dep, ← mul_sub, abs_mul,
    abs_of_nonneg (P.nn _), mul_sum, sum_div, mul_div_assoc]

end Law

namespace Block
variable {X Q Y E : Type} [Fintype X] [Fintype E] (B : Block X Q)
  (P : Law E) (T : E → Tree Q Y)

/-- The joint observation includes the external seed and the actual leaf of
the corresponding tree. The leaf space may vary with the external seed. -/
def view (b : Bool) : Law (Σ e, (T e).Leaf) := by
  classical
  exact P.withSide (fun e => B.observed (T e).trace b)

theorem view_tv (h : ∀ e x, (T e).probes (B.read x) < B.w) :
    (B.view P T false).tv (B.view P T true) < 2/11 := by
  classical
  rw [view, view, Law.tv_side]
  exact P.lt fun e => B.leaf_tv (T e) (h e)

def average (b : Bool) (test : Y → Bool) :=
  P.mean fun e => (B.given b).mean fun x => bit (test ((T e).run (B.read x)))

lemma average_eq (b : Bool) (test : Y → Bool) :
    B.average P T b test =
    (B.view P T b).mean (fun z => bit (test ((T z.1).decode z.2))) := by
  classical
  simp only [average, view, Law.mean_side, observed, Law.mean_push, Tree.decode_run]

theorem test_gap (test : Y → Bool) (h : ∀ e x, (T e).probes (B.read x) < B.w) :
    B.average P T false test - B.average P T true test < 2/11 := by
  rw [B.average_eq P T false, B.average_eq P T true]
  exact (Law.test_le_tv _ _ (fun z => test ((T z.1).decode z.2))).trans_lt
    (B.view_tv P T h)

end Block

/-! ## Freeze all external inputs and stop before the next unaffordable query -/

namespace Product
variable {I : Type} [DecidableEq I] {X Q : I → Type} [∀ i, Fintype (X i)]
  (B : ∀ i, Block (X i) (Q i)) {Y : Type}

def answer (x : ∀ i, X i) (a : Σ i, Q i) : Bool := (B a.1).read (x a.1) a.2

def visits (i : I) (x : ∀ i, X i) (t : Tree (Σ i, Q i) Y) : ℕ :=
  t.cost (answer B x) fun a => if a.1 = i then 1 else 0

/-- A `none` leaf means the next probe would exceed the local budget.
All probes in other blocks follow their fixed answers at zero local cost. -/
def stop (i : I) (x : ∀ i, X i) : Tree (Σ i, Q i) Y → ℕ → Tree (Q i) (Option Y)
  | .ret y, _ => .ret (some y)
  | .ask ⟨j,q⟩ next, n =>
    if h : j = i then
      match n with
      | 0 => .ret none
      | k+1 => .ask (h ▸ q) (fun b => stop i x (next b) k)
    else stop i x (next ((B j).read (x j) q)) n

theorem stop_cap (i : I) (x : ∀ i, X i) (t : Tree (Σ i, Q i) Y) (n : ℕ)
    (a : Q i → Bool) : (stop B i x t n).probes a ≤ n := by
  induction t generalizing n with
  | ret => exact Nat.zero_le n
  | ask addr next ih =>
    obtain ⟨j, q⟩ := addr
    by_cases e : j = i
    · subst j
      cases n with
      | zero => simp [stop, Tree.probes, Tree.cost]
      | succ k =>
        simp only [stop, dif_pos rfl, Tree.probes, Tree.cost]
        have := ih (a q) k
        unfold Tree.probes at this
        omega
    · simp only [stop, dif_neg e]
      exact ih _ n

theorem stop_run (i : I) (x : ∀ i, X i) (t : Tree (Σ i, Q i) Y) (n : ℕ) (z : X i) :
    (stop B i x t n).run ((B i).read z) =
      if visits B i (update x i z) t ≤ n then some (t.run (answer B (update x i z)))
      else none := by
  induction t generalizing n with
  | ret => simp [stop, visits, Tree.cost, Tree.run]
  | ask addr next ih =>
    obtain ⟨j, q⟩ := addr
    by_cases e : j = i
    · subst j
      cases n with
      | zero =>
        simp [stop, visits, Tree.cost, Tree.run]
      | succ k =>
        simp only [stop, dif_pos rfl, Tree.run, ih, visits, Tree.cost,
          answer, update_same, if_true]
        rw [Nat.add_comm 1]
        simp only [Nat.add_le_add_iff_right]
    · simp only [stop, dif_neg e, ih, visits, Tree.cost, Tree.run,
        answer, update_noteq e, if_neg e, zero_add]

theorem stopped_tv {E : Type} [Fintype E] (i : I) (P : Law E)
    (x : E → ∀ j, X j) (t : E → Tree (Σ j, Q j) Y) :
    let T := fun e => stop B i (x e) (t e) ((B i).w - 1)
    ((B i).view P T false).tv ((B i).view P T true) < 2/11 := by
  apply Block.view_tv
  intro e z
  exact (stop_cap B i _ _ _ _).trans_lt (Nat.sub_lt (B i).pos (by decide))

variable [Fintype I]

theorem total_visits (x : ∀ i, X i) (t : Tree (Σ i, Q i) Y) :
    ∑ i, visits B i x t = t.probes (answer B x) := by
  induction t with
  | ret => simp [visits, Tree.probes, Tree.cost]
  | ask q next ih =>
    simp only [visits, Tree.probes, Tree.cost] at *
    rw [sum_add_distrib, ih]
    simp

/-! ## One common input law and a simultaneous family of charge events -/

def word (x : ∀ i, X i) : I → Bool := fun i => (B i).side (x i)
def origin : I → Bool := fun _ => false
def flipped (i : I) := update (origin (I := I)) i true

def centre := Law.joint fun i => (B i).given false

lemma centre_word {x : ∀ i, X i} (hx : (centre B).p x ≠ 0) :
    word B x = origin := by
  funext i
  apply (B i).support false
  intro hz
  exact hx (prod_eq_zero (mem_univ i) hz)

lemma switched_word {x : ∀ i, X i} (hx : (centre B).p x ≠ 0) (i : I)
    {y : X i} (hy : ((B i).given true).p y ≠ 0) :
    word B (update x i y) = flipped i := by
  funext j
  by_cases e : j = i
  · subst j
    simp only [word, flipped, update_same, (B i).support true hy]
  · simp only [word, flipped, update_noteq e]
    exact congrFun (centre_word B hx) j

variable (A : Algorithm (Σ i, Q i) Bool)

def accurate (G : (I → Bool) → Bool) (p : ℝ) :=
  ∀ x, p ≤ A.success (answer B x) (G (word B x))

def common := (centre B).prod A.coins

def hit (i : I) (z : (∀ j, X j) × A.Seed) : ℝ :=
  bit (decide ((B i).w ≤ visits B i z.1 (A.tree z.2)))

/-- The centre seed and the complete centre input have one fixed law.
Refreshing a local coordinate leaves even their joint expectations unchanged. -/
theorem refresh_common (i : I) (f : ((∀ i, X i) × A.Seed) → ℝ) :
    (common B A).mean (fun z => ((B i).given false).mean fun y =>
      f (update z.1 i y, z.2)) = (common B A).mean f := by
  rw [common, Law.mean_prod, Law.mean_prod]
  simp_rw [Law.swap A.coins ((B i).given false)]
  exact Law.refresh (fun j => (B j).given false) i fun x => A.coins.mean fun r => f (x,r)

def accept (b : Bool) : Option Bool → Bool
  | none => false
  | some y => decide (y = b)

def full (b : Bool) (z : (∀ j, X j) × A.Seed) :=
  bit (decide ((A.tree z.2).run (answer B z.1) = b))

def cut (i : I) (z : (∀ j, X j) × A.Seed) :=
  stop B i z.1 (A.tree z.2) ((B i).w - 1)

/-- The full centre test loses at most the hit indicator when truncated.
The truncated test cannot increase acceptance on the switched input. -/
lemma cut_sandwich (i : I) (b : Bool) (z : (∀ j, X j) × A.Seed) (y : X i) :
    let u := (update z.1 i y, z.2)
    let v := bit (accept b ((cut B A i z).run ((B i).read y)))
    full B A b u - hit B A i u ≤ v ∧ v ≤ full B A b u := by
  simp only [cut, stop_run, hit, full]
  have := (B i).pos
  split
  · rename_i h
    rw [decide_eq_false (by omega : ¬ (B i).w ≤ visits B i (update z.1 i y) (A.tree z.2))]
    simp [accept, bit]
  · rw [decide_eq_true (by omega : (B i).w ≤ visits B i (update z.1 i y) (A.tree z.2))]
    simp only [accept]
    exact ⟨sub_nonpos.mpr (bit_le _), bit_nn _⟩

variable {G : (I → Bool) → Bool} {p : ℝ}

lemma centre_accept (ha : accurate B A G p) (i : I) :
    p - (common B A).mean (hit B A i) ≤
      (B i).average (common B A) (cut B A i) false (accept (G origin)) := by
  have h : p ≤ (common B A).mean (full B A (G origin)) := by
    rw [common, Law.mean_prod]
    apply Law.ge
    intro x hx
    have hx' := ha x
    rw [centre_word B hx] at hx'
    exact hx'
  refine (sub_le_sub_right h _).trans ?_
  rw [← Law.sub, ← refresh_common B A i]
  exact Law.mono _ fun z _ => Law.mono _ fun y _ => (cut_sandwich B A i _ z y).1

lemma switch_accept (ha : accurate B A G p) (i : I) (hs : G (flipped i) ≠ G origin) :
    (B i).average (common B A) (cut B A i) true (accept (G origin)) ≤ 1-p := by
  have op : G (flipped i) = !(G origin) := by
    cases h₁ : G (flipped i) <;> cases h₂ : G origin <;> simp_all
  rw [Block.average, common, Law.mean_prod]
  apply Law.le
  intro x hx
  rw [Law.swap]
  apply Law.le
  intro y hy
  have h := ha (update x i y)
  rw [switched_word B hx i hy, op, Algorithm.success_flip] at h
  have u : A.success (answer B (update x i y)) (G origin) ≤ 1-p := by linarith only [h]
  exact le_trans (A.coins.mono fun r _ => (cut_sandwich B A i _ (x,r) y).2) u

/-- A one-sided test suffices. No coupling of separately chosen centres is used. -/
theorem query_event (ha : accurate B A G p) (i : I) (hs : G (flipped i) ≠ G origin) :
    2*p - 1 - 2/11 < (common B A).mean (hit B A i) := by
  have g := (B i).test_gap (common B A) (cut B A i) (accept (G origin))
    (fun _ _ => (stop_cap B i _ _ _ _).trans_lt (Nat.sub_lt (B i).pos (by decide)))
  linarith only [g, centre_accept B A ha i, switch_accept B A ha i hs]

theorem simultaneous (ha : accurate B A G (11/20)) (S : Finset I)
    (hs : ∀ i ∈ S, G (flipped i) ≠ G origin) :
    ∀ i ∈ S, 17/128 < (common B A.amplify).mean (hit B A.amplify i) := by
  have h : accurate B A.amplify G (tail (11/20) 17 9) :=
    fun x => A.amplify_success _ _ (ha x)
  intro i hi
  exact lt_trans (by linarith only [majority17_gap]) (query_event B A.amplify h i (hs i hi))

/-! ## Charge only probes actually made -/

def budget (d : ℕ) := ∀ x, A.capped (answer B x) d

theorem path_bill {d : ℕ} (hd : budget B A d) (S : Finset I)
    (z : (∀ i, X i) × A.Seed) :
    ∑ i ∈ S, ((B i).w : ℝ) * hit B A i z ≤ (d : ℝ) := by
  have h₁ : ∑ i ∈ S, visits B i z.1 (A.tree z.2) ≤ d := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)) ?_
    rw [total_visits]
    exact hd _ _
  refine le_trans (b := ∑ i ∈ S, (visits B i z.1 (A.tree z.2) : ℝ)) ?_ (by exact_mod_cast h₁)
  apply sum_le_sum
  intro i _
  by_cases e : (B i).w ≤ visits B i z.1 (A.tree z.2)
  · simp [hit, bit, e]
  · simp [hit, bit, e]

theorem expected_bill {d : ℕ} (hd : budget B A d) (S : Finset I) :
    ∑ i ∈ S, ((B i).w : ℝ) * (common B A).mean (hit B A i) ≤ d := by
  simp_rw [← Law.scale]
  rw [← Law.sums (common B A) S (fun i z => ((B i).w : ℝ) * hit B A i z)]
  exact Law.le _ fun z _ => path_bill B A hd S z

/-- Equation (5), for every finite seed algorithm and every sensitive subset.
All blocks refer to the same word, even when the sensitive subset is proper. -/
theorem one_gate {d : ℕ} (hd : budget B A d) (ha : accurate B A G (11/20))
    (S : Finset I) (hs : ∀ i ∈ S, G (flipped i) ≠ G origin) :
    (∑ i ∈ S, (B i).w) ≤ 128*d := by
  have bound : budget B A.amplify (17*d) := fun x => A.amplify_cap _ (hd x)
  have low : (17/128 : ℝ) * (∑ i ∈ S, ((B i).w : ℝ)) ≤ ((17*d : ℕ) : ℝ) := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (expected_bill B A.amplify bound S)
    intro i hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (simultaneous B A ha S hs i hi).le (Nat.cast_nonneg _)
  push_cast at low
  have h : ∑ i ∈ S, ((B i).w : ℝ) ≤ 128 * (d : ℝ) := by linarith only [low]
  exact_mod_cast h

end Product

/-! ## Finite minimax, by eliminating one input constraint at a time

A row gives an excess error at every input. The feasible rows can be
arbitrary as long as they are closed under coin mixtures. The set of
deterministic rows that must be separated is finite. -/

namespace Separation
variable {X : Type} [Fintype X]

def mix (t : ℝ) (f g : X → ℝ) : X → ℝ := fun x => t * f x + (1-t) * g x

def closed (W : (X → ℝ) → Prop) :=
  ∀ {f g}, W f → W g → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → W (mix t f g)

def score (u f : X → ℝ) : ℝ := ∑ x, u x * f x

lemma score_mix (u f g : X → ℝ) (t : ℝ) :
    score u (mix t f g) = t * score u f + (1-t) * score u g := by
  simp only [score, mix, mul_add, sum_add_distrib, mul_sum, mul_left_comm t,
    mul_left_comm (1-t)]

/-- A finite open interval of admissible multipliers has a nonnegative member. -/
private lemma between_sets (L H : Finset ℝ) (hz : 0 ∈ L)
    (gap : ∀ l ∈ L, ∀ h ∈ H, l < h) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ l ∈ L, l < t) ∧ (∀ h ∈ H, t < h) := by
  let m := L.max' ⟨0,hz⟩
  have hm : m ∈ L := max'_mem _ _
  have ml : ∀ l ∈ L, l ≤ m := fun l hl => le_max' _ _ hl
  suffices ∃ t, m < t ∧ ∀ h ∈ H, t < h by
    obtain ⟨t, ht, ht'⟩ := this
    exact ⟨t, (ml 0 hz).trans ht.le, fun l hl => (ml l hl).trans_lt ht, ht'⟩
  by_cases h : H.Nonempty
  · obtain ⟨t, hm', ht⟩ := exists_between (gap m hm _ (min'_mem H h))
    exact ⟨t, hm', fun v hv => ht.trans_le (min'_le H v hv)⟩
  · exact ⟨m+1, by linarith, fun v hv => (h ⟨v,hv⟩).elim⟩

/-- For a negative and a positive row at x, use the unique mixture
at the threshold. Its positive score orders the two strict slope bounds. -/
def cross (x : X) (f g : X → ℝ) := mix (g x / (g x - f x)) f g

lemma cross_weight {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    0 ≤ b / (b-a) ∧ b / (b-a) ≤ 1 :=
  ⟨div_nonneg hb.le (by linarith), (div_le_one (by linarith : 0 < b-a)).mpr (by linarith)⟩

lemma cross_zero (x : X) {f g : X → ℝ} (hf : f x < 0) (hg : 0 < g x) :
    cross x f g x = 0 := by
  have h : g x - f x ≠ 0 := by linarith
  unfold cross mix
  apply mul_left_cancel₀ h
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h, ← mul_assoc, mul_sub, mul_div_cancel₀ _ h]
  ring

lemma slope_gap (x : X) (u f g : X → ℝ) (hf : f x < 0) (hg : 0 < g x)
    (h : 0 < score u (cross x f g)) :
    -score u g / g x < -score u f / f x := by
  rw [cross, score_mix] at h
  have pos : 0 < g x - f x := by linarith
  have e := mul_pos pos h
  have he : (g x - f x) * (g x / (g x - f x) * score u f +
      (1 - g x / (g x - f x)) * score u g) = g x * score u f - f x * score u g := by
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ pos.ne', ← mul_assoc, mul_sub,
      mul_div_cancel₀ _ pos.ne']
    ring
  rw [he] at e
  rw [div_lt_iff hg, div_mul_eq_mul_div, lt_div_iff_of_neg hf]
  linarith only [e]

/-- Restore the eliminated coordinate with one nonnegative multiplier. -/
private lemma restore (S : Finset (X → ℝ)) (x : X) (u : X → ℝ)
    (good : ∀ f ∈ S, f x ≤ 0 → 0 < score u f)
    (pairs : ∀ f ∈ S, ∀ g ∈ S, f x < 0 → 0 < g x → 0 < score u (cross x f g)) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ f ∈ S, 0 < score u f + t * f x := by
  classical
  let slope := fun f : X → ℝ => -score u f / f x
  let L := insert 0 ((S.filter fun f => 0 < f x).image slope)
  let H := (S.filter fun f => f x < 0).image slope
  have gap : ∀ l ∈ L, ∀ h ∈ H, l < h := by
    intro l hl h hh
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hh
    obtain ⟨hf,hneg⟩ := mem_filter.mp hf
    rcases mem_insert.mp hl with rfl | hl
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos (good f hf hneg.le)) hneg
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hl
    obtain ⟨hg,hpos⟩ := mem_filter.mp hg
    exact slope_gap x u f g hneg hpos (pairs f hf g hg hneg hpos)
  obtain ⟨t,ht,lower,upper⟩ := between_sets L H (mem_insert_self ..) gap
  refine ⟨t,ht,?_⟩
  intro f hf
  rcases lt_trichotomy (f x) 0 with h | h | h
  · have e := upper _ (mem_image_of_mem slope (mem_filter.mpr ⟨hf,h⟩))
    linarith only [(lt_div_iff_of_neg h).mp e]
  · simpa [h] using good f hf h.le
  · have e := lower (slope f) (mem_insert_of_mem (mem_image_of_mem slope (mem_filter.mpr ⟨hf,h⟩)))
    linarith only [(div_lt_iff h).mp e]

/-- No feasible row is nonpositive throughout s. Every finite family of
feasible rows then admits a common positive weighted evaluation. -/
theorem separate (s : Finset X) (W : (X → ℝ) → Prop) (hw : closed W)
    (no : ∀ f, W f → ¬ ∀ x ∈ s, f x ≤ 0)
    (S : Finset (X → ℝ)) (hs : ∀ f ∈ S, W f) :
    ∃ u : X → ℝ, (∀ x, 0 ≤ u x) ∧ ∀ f ∈ S, 0 < score u f := by
  classical
  induction s using Finset.induction_on generalizing W S with
  | empty =>
    exact ⟨fun _ => 0, fun _ => le_rfl, fun f hf => (no f (hs f hf) (by simp)).elim⟩
  | @insert x s _ ih =>
    let V := fun f : X → ℝ => W f ∧ f x ≤ 0
    have hv : closed V := by
      intro f g hf hg t ht ht'
      exact ⟨hw hf.1 hg.1 t ht ht', add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ht hf.2)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') hg.2)⟩
    have no' : ∀ f, V f → ¬ ∀ y ∈ s, f y ≤ 0 := by
      intro f hf h
      apply no f hf.1
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact hf.2
      · exact h y hy
    let U := (S.filter fun f => f x < 0) ×ˢ (S.filter fun g => 0 < g x)
    let R := (S.filter fun f => f x ≤ 0) ∪ U.image fun z => cross x z.1 z.2
    have hr : ∀ f ∈ R, V f := by
      intro f hf
      rcases mem_union.mp hf with h | h
      · exact ⟨hs _ (mem_filter.mp h).1, (mem_filter.mp h).2⟩
      obtain ⟨⟨j,k⟩, hu, rfl⟩ := mem_image.mp h
      obtain ⟨hj,hk⟩ := mem_product.mp hu
      obtain ⟨hj,jn⟩ := mem_filter.mp hj
      obtain ⟨hk,kp⟩ := mem_filter.mp hk
      exact ⟨hw (hs j hj) (hs k hk) _ (cross_weight jn kp).1 (cross_weight jn kp).2,
        (cross_zero x jn kp).le⟩
    obtain ⟨u, hu, good⟩ := ih V hv no' R hr
    obtain ⟨t,ht,he⟩ := restore S x u
      (fun f hf e => good f (mem_union_left _ (mem_filter.mpr ⟨hf,e⟩)))
      (fun f hf g hg hn hp => good _ (mem_union_right _ (mem_image.mpr
        ⟨(f,g), mem_product.mpr ⟨mem_filter.mpr ⟨hf,hn⟩, mem_filter.mpr ⟨hg,hp⟩⟩, rfl⟩)))
    refine ⟨fun y => u y + if y = x then t else 0,
      fun y => add_nonneg (hu y) (by split; exact ht; exact le_rfl), ?_⟩
    intro f hf
    simpa [score, add_mul, sum_add_distrib, ite_mul] using he f hf

/-- Normalization gives an actual finite input probability law. -/
theorem witness (W : (X → ℝ) → Prop) (hw : closed W)
    (no : ∀ f, W f → ¬ ∀ x, f x ≤ 0)
    (S : Finset (X → ℝ)) (hs : ∀ f ∈ S, W f) (hne : S.Nonempty) :
    ∃ P : Law X, ∀ f ∈ S, 0 < P.mean f := by
  obtain ⟨u,hu,pos⟩ := separate univ W hw (fun f hf h => no f hf fun x => h x (mem_univ x)) S hs
  have h : 0 < ∑ x, u x := by
    obtain ⟨f,hf⟩ := hne
    by_contra! hn
    have h0 := le_antisymm hn (sum_nonneg (fun x _ => hu x))
    have hz : ∀ x, u x = 0 := fun x =>
      (sum_eq_zero_iff_of_nonneg (fun x _ => hu x)).mp h0 x (mem_univ _)
    have := pos f hf
    simp [score, hz] at this
  refine ⟨⟨fun x => u x / ∑ y, u y, fun x => div_nonneg (hu x) h.le,
    by rw [← sum_div, div_self h.ne']⟩, ?_⟩
  intro f hf
  simpa only [score, Law.mean, div_mul_eq_mul_div, sum_div] using div_pos (pos f hf) h

end Separation

/-! ## From randomized query lower bounds to the hard input laws -/

namespace Algorithm
variable {Q : Type}

def pureTree (t : Tree Q Bool) : Algorithm Q Bool where
  Seed := Unit
  coins := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  tree _ := t

def lottery (A D : Algorithm Q Bool) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Algorithm Q Bool where
  Seed := A.Seed ⊕ D.Seed
  coins := {
    p := Sum.elim (fun r => t * A.coins.p r) (fun r => (1-t) * D.coins.p r)
    nn := by
      rintro (r|r)
      · exact mul_nonneg ht (A.coins.nn r)
      · exact mul_nonneg (sub_nonneg.mpr ht') (D.coins.nn r)
    total := by
      simp [Fintype.sum_sum_type, ← mul_sum, Law.total] }
  tree := Sum.elim A.tree D.tree

lemma lottery_success (A D : Algorithm Q Bool) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (a : Q → Bool) (b : Bool) :
    (A.lottery D t ht ht').success a b = t * A.success a b + (1-t) * D.success a b := by
  simp only [success, lottery, Law.mean, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mul_sum, mul_assoc]

end Algorithm

/-- A physical problem can have a promise domain. Addresses need not be finite. -/
structure Task where
  X : Type
  Q : Type
  [finite : Fintype X]
  read : X → Q → Bool
  label : X → Bool

attribute [instance] Task.finite

namespace Task
variable (F : Task)

def solves (A : Algorithm F.Q Bool) (d : ℕ) :=
  (∀ x, A.capped (F.read x) d) ∧ (∀ x, 11/20 ≤ A.success (F.read x) (F.label x))

/-- Every algorithm meeting the worst-input error target needs cap at least w. -/
def lower (w : ℕ) := ∀ (A : Algorithm F.Q Bool) (d : ℕ), F.solves A d → w ≤ d

def excess (w : ℕ) (f : F.X → ℝ) :=
  ∃ A : Algorithm F.Q Bool, (∀ x r, (A.tree r).probes (F.read x) < w) ∧
    ∀ x, f x = 11/20 - A.success (F.read x) (F.label x)

lemma excess_closed (w : ℕ) : Separation.closed (F.excess w) := by
  rintro f g ⟨A,hA,fa⟩ ⟨D,hD,gd⟩ t ht ht'
  refine ⟨A.lottery D t ht ht', ?_, ?_⟩
  · rintro x (r|r)
    · exact hA x r
    · exact hD x r
  · intro x
    rw [Algorithm.lottery_success, Separation.mix, fa, gd]
    ring

lemma impossible {w : ℕ} (hw : 0 < w) (hl : F.lower w) :
    ∀ f, F.excess w f → ¬ ∀ x, f x ≤ 0 := by
  rintro f ⟨A,cap,eq⟩ hf
  have h : w ≤ w-1 := by
    apply hl A
    refine ⟨fun x r => Nat.le_sub_one_of_lt (cap x r), fun x => ?_⟩
    exact sub_nonpos.mp ((eq x).symm.le.trans (hf x))
  omega

def row (v : F.X → Bool) (x : F.X) : ℝ :=
  (if v x = F.label x then 0 else 1) - 9/20

/-- Although the set of trees may be infinite, the prediction tables are finite. -/
theorem hard_law {w : ℕ} (hw : 0 < w) (hl : F.lower w) :
    ∃ P : Law F.X, ∀ t : Tree F.Q Bool, (∀ x, t.probes (F.read x) < w) →
      9/20 < P.mean (fun x => if t.run (F.read x) = F.label x then 0 else 1) := by
  classical
  let eligible := fun v : F.X → Bool => ∃ t : Tree F.Q Bool,
    (∀ x, t.probes (F.read x) < w) ∧ ∀ x, v x = t.run (F.read x)
  let S := (univ.filter eligible).image F.row
  have mem : ∀ t : Tree F.Q Bool, (∀ x, t.probes (F.read x) < w) →
      F.row (fun x => t.run (F.read x)) ∈ S :=
    fun t h => mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, t,h,fun _ => rfl⟩)
  have he : ∀ f ∈ S, F.excess w f := by
    intro f hf
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    obtain ⟨t,ht,eq⟩ := (mem_filter.mp hv).2
    refine ⟨Algorithm.pureTree t, fun x _ => ht x, ?_⟩
    intro x
    simp only [row, eq, Algorithm.success, Algorithm.pureTree, Law.const, bit, decide_eq_true_eq]
    split <;> norm_num
  obtain ⟨P,hP⟩ := Separation.witness _ (F.excess_closed w) (F.impossible hw hl)
    S he ⟨_,mem (.ret false) (fun _ => hw)⟩
  refine ⟨P, fun t ht => ?_⟩
  have h := hP _ (mem t ht)
  unfold row at h
  rw [Law.sub, Law.const] at h
  exact sub_pos.mp h

/-- Choose the hard input law proved above and reorient its label.
The side is false precisely at label b. -/
def block (b : Bool) {w : ℕ} (hw : 0 < w) (hl : F.lower w) : Block F.X F.Q where
  read := F.read
  side x := decide (F.label x ≠ b)
  w := w
  pos := hw
  μ := (F.hard_law hw hl).choose
  hard t ht := by
    let decode := fun y : Bool => if y then !b else b
    have h := (F.hard_law hw hl).choose_spec (t.map decode)
      (by simpa only [Tree.probes, Tree.cost_map] using ht)
    refine lt_of_lt_of_eq h ?_
    congr 1
    funext x
    rw [Tree.run_map]
    cases b <;> cases t.run (F.read x) <;> cases hy : F.label x <;> simp [decode, hy]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Each address carries the name of its child. Each physical input supplies
a separate physical instance for every child. -/
def compose (children : I → Task) (G : (I → Bool) → Bool) : Task where
  X := ∀ i, (children i).X
  Q := Σ i, (children i).Q
  read x a := (children a.1).read (x a.1) a.2
  label x := G fun i => (children i).label (x i)

def orient (c y : I → Bool) : I → Bool := fun i => if y i then !(c i) else c i

lemma orient_origin (c : I → Bool) : orient c Product.origin = c := by
  funext i; simp [orient, Product.origin]

lemma orient_flip (c : I → Bool) (i : I) :
    orient c (Product.flipped i) = update c i (!(c i)) := by
  funext j
  by_cases h : j = i
  · subst j; simp [orient, Product.flipped]
  · simp [orient, Product.flipped, update_noteq h, Product.origin]

/-- Equation (5) with the original labels, arbitrary centre and randomized
lower bounds. There is no hard-law, transcript, or event premise. -/
theorem query_prices (children : I → Task) (G : (I → Bool) → Bool)
    (c : I → Bool) (S : Finset I)
    (sensitive : ∀ i ∈ S, G (update c i (!(c i))) ≠ G c)
    (w : I → ℕ) (pos : ∀ i, 0 < w i) (prices : ∀ i, (children i).lower (w i))
    (A : Algorithm (compose children G).Q Bool) (d : ℕ)
    (hd : (compose children G).solves A d) : ∑ i ∈ S, w i ≤ 128*d := by
  let B := fun i => (children i).block (c i) (pos i) (prices i)
  let H := fun y => G (orient c y)
  have ha : Product.accurate B A H (11/20) := by
    intro x
    have he : orient c (Product.word B x) = fun i => (children i).label (x i) := by
      funext i
      change (if decide ((children i).label (x i) ≠ c i) then !(c i) else c i) =
        (children i).label (x i)
      cases hc : c i <;> cases hy : (children i).label (x i) <;> simp [hc,hy]
    dsimp only [H]
    rw [he]
    exact hd.2 x
  have hs : ∀ i ∈ S, H (Product.flipped i) ≠ H Product.origin := by
    intro i hi
    simpa only [H, orient_flip, orient_origin] using sensitive i hi
  exact Product.one_gate B A hd.1 ha S hs

/-- b = true gives AND. b = false gives OR. -/
def gate (b : Bool) (v : I → Bool) := if v = (fun _ => b) then b else !b

lemma gate_sensitive (b : Bool) (i : I) :
    gate b (update (fun _ : I => b) i (!b)) ≠ gate b (fun _ : I => b) := by
  have h : update (fun _ : I => b) i (!b) ≠ (fun _ => b) := by
    intro e
    have he := congrFun e i
    rw [update_same] at he
    cases b <;> contradiction
  simp [gate, h]

end Task

/-- `Formula F h s` constructs a read-once problem from disjoint physical
leaves of positive certified prices. h is a depth allowance. The sum s is
computed by the constructors, and no internal lower bound is supplied. -/
inductive Formula : Task → ℕ → ℕ → Prop where
  | leaf (F : Task) (h w : ℕ) (pos : 0 < w) (price : F.lower w) : Formula F h w
  | node {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (children : I → Task)
      (b : Bool) (h : ℕ) (s : I → ℕ) (sub : ∀ i, Formula (children i) h (s i)) :
      Formula (Task.compose children (Task.gate b)) (h+1) (∑ i, s i)

namespace Formula
variable {F : Task} {h s : ℕ}

theorem positive (f : Formula F h s) : 0 < s := by
  induction f with
  | leaf _ _ _ pos _ => exact pos
  | node _ _ _ _ _ ih =>
    exact sum_pos (fun i _ => ih i) univ_nonempty

/-- Round a lower bound UP to an integer price without requiring any
optimal algorithm or a separately supplied distribution at internal nodes. -/
private lemma round_up (pos : 0 < s)
    (bound : ∀ A d, F.solves A d → s ≤ 128^h * d) :
    ∃ w, 0 < w ∧ F.lower w ∧ s ≤ 128^h * w := by
  have h₁ : 1 ≤ (128:ℕ)^h := Nat.one_le_pow h 128 (by decide)
  have ex : ∃ d : ℕ, s ≤ 128^h * d :=
    ⟨s, by simpa using Nat.mul_le_mul_right s h₁⟩
  have hw := Nat.find_spec ex
  refine ⟨Nat.find ex, ?_, fun A d hd => Nat.find_min' ex (bound A d hd), hw⟩
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, Nat.mul_zero] at hw
  exact Nat.not_le.mpr pos hw

/-- The total leaf price cannot exceed 128^h times the worst-case cap. -/
theorem depth_bound (f : Formula F h s) :
    ∀ A d, F.solves A d → s ≤ 128^h * d := by
  induction f with
  | leaf _ k _ _ price =>
    intro A d hd
    apply (price A d hd).trans
    simpa using Nat.mul_le_mul_right d (Nat.one_le_pow k 128 (by decide))
  | node children b k sums sub ih =>
    intro A d hd
    choose w pos price bound using fun i => round_up (sub i).positive (ih i)
    have bill := Task.query_prices children (Task.gate b) (fun _ => b) univ
      (fun i _ => Task.gate_sensitive b i) w pos price A d hd
    calc
      ∑ i, sums i ≤ ∑ i, 128^k * w i := sum_le_sum fun i _ => bound i
      _ = 128^k * ∑ i, w i := (mul_sum ..).symm
      _ ≤ 128^k * (128*d) := Nat.mul_le_mul_left _ bill
      _ = 128^(k+1) * d := by rw [pow_succ, mul_assoc]

end Formula

/-! ## A single exact response gives a classifier at the same cap -/

namespace Law
variable {Y : Type} [Fintype Y]

def classify (P : Bool → Law Y) (y : Y) := decide ((P false).p y ≤ (P true).p y)

theorem classify_bound (P : Bool → Law Y) (b : Bool) :
    1 - (P false).overlap (P true) ≤
      (P b).mean (fun y => bit (decide (classify P y = b))) := by
  rw [← (P b).total, overlap, ← sum_sub_distrib]
  apply sum_le_sum
  intro y _
  by_cases h : (P false).p y ≤ (P true).p y
  · cases b <;> simp [classify, bit, h, min_eq_left h, Law.nn]
  · cases b <;> simp [classify, bit, h, min_eq_right (le_of_not_ge h), Law.nn]

end Law

namespace Task
variable {Y : Type} [Fintype Y] [DecidableEq Y] (F : Task)

def samples (P : Bool → Law Y) (A : Algorithm F.Q Y) (d : ℕ) :=
  (∀ x, A.capped (F.read x) d) ∧
  ∀ x, (A.coins.push fun r => (A.tree r).run (F.read x)) = P (F.label x)

theorem from_sample {P : Bool → Law Y} {A : Algorithm F.Q Y} {d : ℕ}
    (hd : F.samples P A d) (ho : (P false).overlap (P true) ≤ 9/20) :
    F.solves (A.post (Law.classify P)) d := by
  constructor
  · intro x r
    simp only [Algorithm.post, Tree.probes, Tree.cost_map]
    exact hd.1 x r
  intro x
  have h := Law.classify_bound P (F.label x)
  refine le_trans (by linarith only [ho] : (11:ℝ)/20 ≤ 1 - (P false).overlap (P true))
    (h.trans_eq ?_)
  have e := congrArg (fun D : Law Y =>
    D.mean fun y => bit (decide (Law.classify P y = F.label x))) (hd.2 x)
  simpa only [Law.mean_push, Algorithm.success, Algorithm.post, Tree.run_map] using e.symm

end Task

theorem Formula.sampling_bound {F : Task} {h s d : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (f : Formula F h s) {P : Bool → Law Y} {A : Algorithm F.Q Y}
    (hd : F.samples P A d) (ho : (P false).overlap (P true) ≤ 1/3) :
    s ≤ 128^h * d :=
  f.depth_bound _ _ (F.from_sample hd (by linarith only [ho]))

/-! ## Refutation of the version allowing a different centre per coordinate -/

namespace Address

def single : Task where
  X := Bool
  Q := Unit
  read x _ := x
  label x := x

lemma bit_price : single.lower 1 := by
  intro A d h
  by_contra! hn
  have e : A.success (single.read false) false = A.success (single.read true) false := by
    unfold Algorithm.success
    congr 1
    funext r
    have hr := h.1 false r
    cases he : A.tree r with
    | ret => rfl
    | ask q next =>
      rw [he] at hr
      simp only [Tree.probes, Tree.cost] at hr
      omega
  have h₀ : 11/20 ≤ A.success (single.read false) false := h.2 false
  have h₁ : 11/20 ≤ A.success (single.read true) (!false) := h.2 true
  rw [Algorithm.success_flip] at h₁
  linarith only [h₀,h₁,e]

variable {K : Type} [Fintype K] [DecidableEq K]

abbrev Index (K : Type) := K ⊕ (K → Bool)
abbrev Query (K : Type) := Σ _ : Index K, Unit

def select (v : Index K → Bool) : Bool := v (.inr fun k => v (.inl k))

def data (K : Type) [Fintype K] [DecidableEq K] : Finset (Index K) :=
  univ.image Sum.inr

lemma data_size : (data K).card = 2 ^ Fintype.card K := by
  rw [data, card_image_of_injective _ Sum.inr_injective, card_univ,
    Fintype.card_fun, Fintype.card_bool]

lemma individually (i : Index K) (hi : i ∈ data K) :
    ∃ c : Index K → Bool, select (update c i (!(c i))) ≠ select c := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  let c : Index K → Bool := Sum.elim a (fun _ => false)
  refine ⟨c,?_⟩
  have h : (fun k => update c (.inr a) (!(c (.inr a))) (.inl k)) = a := by
    funext k
    rw [update_noteq (by simp : (Sum.inl k : Index K) ≠ .inr a)]
    rfl
  unfold select
  rw [h, update_same]
  simp [c]

/-- Read a key bit by bit, then query the data coordinate it selects. -/
def gather : List K → Tree (Query K) (K → Bool)
  | [] => .ret fun _ => false
  | k :: ks => .ask ⟨.inl k, ()⟩ fun b => (gather ks).map fun v => update v k b

lemma gather_run (ks : List K) (a : Query K → Bool) (j : K) (h : j ∈ ks) :
    (gather ks).run a j = a ⟨.inl j, ()⟩ := by
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    simp only [gather, Tree.run, Tree.run_map]
    by_cases e : j = k
    · subst j; rw [update_same]
    · rw [update_noteq e]
      exact ih ((List.mem_cons.mp h).resolve_left e)

lemma gather_cost (ks : List K) (a : Query K → Bool) :
    (gather ks).probes a = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [gather, Tree.probes, Tree.cost, Tree.cost_map, List.length_cons] at *
    omega

def lookup (K : Type) [Fintype K] [DecidableEq K] : Algorithm (Query K) Bool :=
  .pureTree ((gather univ.toList).bind fun v => .ask ⟨.inr v, ()⟩ Tree.ret)

lemma lookup_solves :
    (Task.compose (fun _ : Index K => single) select).solves (lookup K) (Fintype.card K + 1) := by
  constructor
  · intro x r
    simp only [lookup, Algorithm.pureTree, Tree.probes, Tree.cost_bind, Tree.cost]
    have h := gather_cost (K := K) univ.toList
      ((Task.compose (fun _ : Index K => single) select).read x)
    rw [length_toList, card_univ] at h
    exact Nat.add_le_add_right h.le 1
  · intro x
    let a : Query K → Bool := fun q => x q.1
    have e : (gather univ.toList).run a = fun j => x (.inl j) := by
      funext j
      exact gather_run _ a j (by simp)
    change 11/20 ≤ (lookup K).success a (select x)
    simp only [Algorithm.success, lookup, Algorithm.pureTree, Law.const,
      Tree.run_bind, Tree.run, e]
    norm_num [a, select, bit]

/-- Eleven address bits select among 2048 individually sensitive data bits.
The weakened conclusion would require 2048 ≤ 128 * 12. -/
theorem separate_centres_fail (size : Fintype.card K = 11) :
    single.lower 1 ∧
    (∀ i ∈ data K, ∃ c : Index K → Bool, select (update c i (!(c i))) ≠ select c) ∧
    (Task.compose (fun _ : Index K => single) select).solves (lookup K) 12 ∧
    128 * 12 < ∑ _i ∈ data K, (1 : ℕ) := by
  refine ⟨bit_price, individually, ?_, ?_⟩
  · simpa only [size] using lookup_solves (K := K)
  · rw [sum_const, smul_eq_mul, mul_one, data_size, size]
    norm_num

end Address

#print axioms Law.refresh
#print axioms Block.min_mass
#print axioms Block.leaf_tv
#print axioms Block.view_tv
#print axioms Algorithm.rounds_tail
#print axioms majority17_gap
#print axioms Product.stopped_tv
#print axioms Product.simultaneous
#print axioms Product.one_gate

#print axioms Separation.witness
#print axioms Task.hard_law
#print axioms Task.query_prices
#print axioms Formula.depth_bound

#print axioms Formula.sampling_bound
#print axioms Address.separate_centres_fail

end CommonCentre
