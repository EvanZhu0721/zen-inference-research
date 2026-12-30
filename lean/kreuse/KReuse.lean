import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

/-!
# Reusing finite bit queries

A lottery selects an actual binary decision tree before the word is read.
The word stays fixed across runs. The cache compiler witnesses that the
cardinality of a path's support is an attainable number of physical queries.
-/

noncomputable section
namespace KReuse

variable {A B Y Z : Type}

/-- Leaves may carry arbitrary replies. A query selects its child by the
bit at the named address. Repeated logical queries are allowed. -/
inductive Tree (A Y : Type) where
  | leaf (y : Y)
  | ask (i : A) (k : Bool → Tree A Y)

namespace Tree

def out : Tree A Y → (A → Bool) → Y
  | leaf y, _ => y
  | ask i k, x => (k (x i)).out x

def steps : Tree A Y → (A → Bool) → ℕ
  | leaf _, _ => 0
  | ask i k, x => (k (x i)).steps x + 1

def bind : Tree A Y → (Y → Tree A Z) → Tree A Z
  | leaf y, f => f y
  | ask i k, f => ask i fun b => (k b).bind f

@[simp] theorem out_bind (t : Tree A Y) (f : Y → Tree A Z) (x : A → Bool) :
    (t.bind f).out x = (f (t.out x)).out x := by
  induction t with
  | leaf => rfl
  | ask i _ ih => exact ih (x i)

variable [DecidableEq A]

def seen : Tree A Y → (A → Bool) → Finset A
  | leaf _, _ => ∅
  | ask i k, x => insert i ((k (x i)).seen x)

@[simp] theorem seen_bind (t : Tree A Y) (f : Y → Tree A Z) (x : A → Bool) :
    (t.bind f).seen x = t.seen x ∪ (f (t.out x)).seen x := by
  induction t with
  | leaf => simp [bind, seen, out]
  | ask i k ih => simp only [bind, seen, out, ih, insert_union]

/-- A compiler. The partial assignment uses only the values of z on s. -/
def cache : Tree A Y → Finset A → (A → Bool) → Tree A Y
  | leaf y, _, _ => leaf y
  | ask i k, s, z =>
    if i ∈ s then (k (z i)).cache s z
    else ask i fun b => (k b).cache (insert i s) (Function.update z i b)

theorem cache_spec (t : Tree A Y) (s : Finset A) (z x : A → Bool)
    (hz : ∀ j ∈ s, z j = x j) :
    (t.cache s z).out x = t.out x ∧
    (t.cache s z).steps x + s.card = (s ∪ t.seen x).card := by
  induction t generalizing s z with
  | leaf => simp [cache, out, steps, seen]
  | ask i k ih =>
    by_cases hi : i ∈ s
    · simpa only [cache, if_pos hi, hz i hi, out, seen, union_insert,
        ← insert_union, insert_eq_of_mem hi] using ih (x i) s z hz
    · have h := ih (x i) (insert i s) (Function.update z i (x i)) (by
        intro j hj
        rcases mem_insert.mp hj with rfl | hjs
        · simp
        · have hji : j ≠ i := fun h => hi (h ▸ hjs)
          simp [Function.update, hji, hz j hjs])
      rw [card_insert_of_not_mem hi] at h
      simpa only [cache, if_neg hi, out, steps, seen, union_insert, insert_union,
        Nat.add_assoc, Nat.add_comm 1] using h

theorem cold_cache (t : Tree A Y) (x : A → Bool) :
    (t.cache ∅ (fun _ => false)).out x = t.out x ∧
    (t.cache ∅ (fun _ => false)).steps x = (t.seen x).card := by
  simpa using cache_spec t ∅ (fun _ => false) x (by simp)

/-- The full scan is a feasibility witness, independent of any optimality claim. -/
def scan (f : (A → Bool) → Y) : List A → (A → Bool) → Tree A Y
  | [], z => leaf (f z)
  | i :: l, z => ask i fun b => scan f l (Function.update z i b)

theorem out_scan (f : (A → Bool) → Y) (l : List A) (z x : A → Bool)
    (hz : ∀ j, j ∉ l → z j = x j) : (scan f l z).out x = f x := by
  induction l generalizing z with
  | nil =>
    have he : z = x := funext fun j => hz j (by simp)
    simp [scan, out, he]
  | cons i l ih =>
    simp only [scan, out]
    apply ih
    intro j hj
    by_cases hji : j = i
    · simp [hji, Function.update]
    · simp [Function.update, hji, hz j (by simp [hji, hj])]

end Tree


/-- Real weights on a finite seed space. Different seeds may pick the same object. -/
structure Lottery (Y : Type) where
  Ω : Type
  [finite : Fintype Ω]
  w : Ω → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  pick : Ω → Y

attribute [instance] Lottery.finite

namespace Lottery

variable (D : Lottery Y) (H : Lottery Z)

def E (f : Y → ℝ) : ℝ := ∑ i, D.w i * f (D.pick i)

@[simp] theorem E_const (c : ℝ) : D.E (fun _ => c) = c := by
  rw [E, ← sum_mul, D.total, one_mul]

theorem E_add (f g : Y → ℝ) :
    D.E (fun t => f t + g t) = D.E f + D.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem E_sub (f g : Y → ℝ) :
    D.E (fun t => f t - g t) = D.E f - D.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem E_sum [Fintype A] (f : Y → A → ℝ) :
    D.E (fun t => ∑ j, f t j) = ∑ j, D.E (fun t => f t j) := by
  simp only [E, mul_sum]
  exact sum_comm

theorem E_mono {f g : Y → ℝ} (h : ∀ t, f t ≤ g t) :
    D.E f ≤ D.E g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (D.nonneg i)

theorem E_congr {f g : Y → ℝ} (h : ∀ t, f t = g t) : D.E f = D.E g := by
  rw [funext h]

def prodWith (k : Y → Z → B) : Lottery B where
  Ω := D.Ω × H.Ω
  w := fun i => D.w i.1 * H.w i.2
  nonneg i := mul_nonneg (D.nonneg _) (H.nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp only [← mul_sum, H.total, mul_one, D.total]
  pick := fun i => k (D.pick i.1) (H.pick i.2)

theorem E_prodWith (k : Y → Z → B) (h : B → ℝ) :
    (D.prodWith H k).E h = D.E (fun t => H.E (fun u => h (k t u))) := by
  unfold E prodWith
  simp only [Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem E_factor (k : Y → Z → B) (h : B → ℝ) (f : Y → ℝ) (g : Z → ℝ)
    (he : ∀ t u, h (k t u) = f t * g u) :
    (D.prodWith H k).E h = D.E f * H.E g := by
  rw [E_prodWith]
  simp only [he, E, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- A fair choice. The two lotteries need not have the same seeds. -/
def fair (D H : Lottery Y) : Lottery Y where
  Ω := D.Ω ⊕ H.Ω
  w := Sum.elim (fun i => D.w i / 2) (fun i => H.w i / 2)
  nonneg := by
    rintro (i | i)
    · exact div_nonneg (D.nonneg i) (by norm_num)
    · exact div_nonneg (H.nonneg i) (by norm_num)
  total := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← sum_div, D.total, H.total]
    norm_num
  pick := Sum.elim D.pick H.pick

theorem E_fair (D H : Lottery Y) (f : Y → ℝ) :
    (D.fair H).E f = (D.E f + H.E f) / 2 := by
  unfold E fair
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, div_mul_eq_mul_div, ← sum_div, add_div]

end Lottery

open scoped Classical

def bit (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem bit_of_true {p : Prop} (hp : p) : bit p = 1 := by simp [bit, hp]
@[simp] theorem bit_of_false {p : Prop} (hp : ¬p) : bit p = 0 := by simp [bit, hp]

theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases hp : p <;> simp [hp, bit]

theorem bit_or (p q : Prop) : bit (p ∨ q) = bit p + bit q - bit p * bit q := by
  by_cases hp : p <;> simp [hp, bit]

@[simp] theorem sum_bit [Fintype Y] (y : Y) : (∑ z, bit (y = z)) = 1 := by
  simp [bit]

theorem sum_mem [Fintype A] [DecidableEq A] (s : Finset A) :
    (∑ j, bit (j ∈ s)) = (s.card : ℝ) := by
  calc
    _ = ∑ j : A, if j ∈ s then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases h : j ∈ s <;> simp [h]
    _ = _ := by simp [sum_boole, filter_mem_eq_inter]


/-! ## Independent trees and their address union -/

abbrev Reader (A Y : Type) := Lottery (Tree A Y)

namespace Reader

variable (R : Reader A Y) (S : Reader A Z) (x : A → Bool)

def law (y : Y) : ℝ := R.E fun t => bit (t.out x = y)

/-- Fresh tapes, with memory shared only through the cache. -/
def pairTree (t : Tree A Y) (u : Tree A Z) : Tree A (Y × Z) :=
  t.bind fun y => u.bind fun z => .leaf (y, z)

def pair : Reader A (Y × Z) := R.prodWith S pairTree

@[simp] theorem out_pair (t : Tree A Y) (u : Tree A Z) :
    (pairTree t u).out x = (t.out x, u.out x) := by
  simp [pairTree, Tree.out]

theorem law_pair (y : Y) (z : Z) :
    (R.pair S).law x (y,z) = R.law x y * S.law x z := by
  unfold pair law
  apply Lottery.E_factor
  intro t u
  simp only [out_pair, Prod.mk.injEq, bit_and]

variable [DecidableEq A]

def bill : ℝ := R.E fun t => (t.seen x).card
def hit (i : A) : ℝ := R.E fun t => bit (i ∈ t.seen x)

@[simp] theorem seen_pair (t : Tree A Y) (u : Tree A Z) :
    (pairTree t u).seen x = t.seen x ∪ u.seen x := by
  simp [pairTree, Tree.seen]

/-- Expected intersection at one address. -/
theorem joint_hit (i : A) :
    (R.prodWith S Prod.mk).E
        (fun p => bit (i ∈ p.1.seen x) * bit (i ∈ p.2.seen x)) =
      R.hit x i * S.hit x i := by
  exact Lottery.E_factor _ _ _ _ _ _ (fun _ _ => rfl)

theorem hit_pair (i : A) :
    (R.pair S).hit x i = R.hit x i + S.hit x i - R.hit x i * S.hit x i := by
  let D := R.prodWith S Prod.mk
  let f := fun p : Tree A Y × Tree A Z => bit (i ∈ p.1.seen x)
  let g := fun p : Tree A Y × Tree A Z => bit (i ∈ p.2.seen x)
  have hf : D.E f = R.hit x i := by
    simp only [D, f, hit, Lottery.E_prodWith, Lottery.E_const]
  have hg : D.E g = S.hit x i := by
    simp only [D, g, hit, Lottery.E_prodWith, Lottery.E_const]
  calc
    _ = D.E (fun p => f p + g p - f p * g p) := by
      simp only [D, f, g, pair, hit, Lottery.E_prodWith, seen_pair, mem_union, bit_or]
    _ = _ := by rw [Lottery.E_sub, Lottery.E_add, hf, hg, joint_hit]

theorem bill_nonneg : 0 ≤ R.bill x := by
  rw [bill, ← R.E_const 0]
  exact R.E_mono fun t => Nat.cast_nonneg _

variable [Fintype A]

theorem bill_eq_sum : R.bill x = ∑ i, R.hit x i := by
  unfold bill hit
  simp only [← sum_mem, Lottery.E_sum]

theorem bill_le_card : R.bill x ≤ Fintype.card A := by
  rw [bill, ← R.E_const (Fintype.card A : ℝ)]
  exact R.E_mono fun t => Nat.cast_le.mpr (card_le_univ _)

theorem bill_pair :
    (R.pair S).bill x = ∑ i, (R.hit x i + S.hit x i - R.hit x i * S.hit x i) := by
  simp only [bill_eq_sum, hit_pair]

theorem bill_twice : (R.pair R).bill x = ∑ i, (2 * R.hit x i - R.hit x i ^ 2) := by
  simp only [bill_pair, two_mul, sq]

end Reader


/-- Finite Cauchy with the constant vector. -/
theorem repeat_lower [Fintype A] [Nonempty A] (r : A → ℝ) :
    (∑ i, r i) ^ 2 / (Fintype.card A : ℝ) ≤ ∑ i, r i ^ 2 := by
  have hn : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff hn).mpr
  simpa using sum_mul_sq_le_sq_mul_sq univ r (fun _ => 1)

/-- The union bound as a function of the one-run cost. -/
def twiceCap (n c : ℝ) := 2 * c - c ^ 2 / n

theorem twiceCap_mono {n c d : ℝ} (hn : 0 < n) (hcd : c ≤ d) (hd : d ≤ n) :
    twiceCap n c ≤ twiceCap n d := by
  have h := mul_nonneg (sub_nonneg.mpr hcd) (show 0 ≤ 2*n-d-c by linarith)
  unfold twiceCap
  field_simp
  apply (div_le_div_right hn).mpr
  nlinarith

namespace Reader

variable [DecidableEq A] [Fintype A] [Nonempty A] (R : Reader A Y) (x : A → Bool)

theorem twice_fixed :
    (R.pair R).bill x ≤ twiceCap (Fintype.card A) (R.bill x) := by
  rw [bill_twice, sum_sub_distrib, ← mul_sum, bill_eq_sum, twiceCap]
  exact sub_le_sub_left (repeat_lower (R.hit x)) _

theorem twice_worst {d : ℝ} (hc : R.bill x ≤ d) (hd : d ≤ Fintype.card A) :
    (R.pair R).bill x ≤ twiceCap (Fintype.card A) d :=
  (R.twice_fixed x).trans
    (twiceCap_mono (Nat.cast_pos.mpr Fintype.card_pos) hc hd)

end Reader


/-! ## Variation is a lower bound, including for adaptive readers. -/

theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by
  unfold bit
  split <;> norm_num

theorem Lottery.abs_E (D : Lottery Y) (f : Y → ℝ) :
    |D.E f| ≤ D.E (fun t => |f t|) := by
  unfold E
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  apply sum_congr rfl
  intro i _
  rw [abs_mul, abs_of_nonneg (D.nonneg i)]

theorem Lottery.E_scale (D : Lottery Y) (a : ℝ) (f : Y → ℝ) :
    D.E (fun t => a * f t) = a * D.E f := by
  simp only [E, mul_sum, mul_left_comm a]

theorem Tree.point_mass [Fintype Y] (u v : Y) :
    (∑ y, |bit (u = y) - bit (v = y)|) ≤ 2 * bit (u ≠ v) := by
  by_cases h : u = v
  · simp [h]
  calc
    _ ≤ ∑ y, (bit (u = y) + bit (v = y)) := by
      apply sum_le_sum
      intro y _
      exact (abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg (bit_nonneg _), abs_of_nonneg (bit_nonneg _)])
    _ ≤ _ := by rw [sum_add_distrib, sum_bit, sum_bit, bit_of_true h]; norm_num

/-- Couple two words using the same deterministic tree. This coupling is
for the lower bound only, separate from the two independent samples. -/
theorem Reader.disagreement [Fintype Y] (R : Reader A Y) (x z : A → Bool) :
    (∑ y, |R.law x y - R.law z y|) / 2 ≤ R.E (fun t => bit (t.out x ≠ t.out z)) := by
  apply (div_le_iff (by norm_num : (0 : ℝ) < 2)).mpr
  rw [mul_comm, ← Lottery.E_scale]
  calc
    _ ≤ ∑ y, R.E (fun t => |bit (t.out x = y) - bit (t.out z = y)|) := by
      apply sum_le_sum
      intro y _
      rw [law, law, ← Lottery.E_sub]
      exact R.abs_E _
    _ ≤ _ := by
      rw [← Lottery.E_sum]
      exact R.E_mono fun t => Tree.point_mass _ _

theorem Reader.variation_bound [DecidableEq A] [Fintype Y] (R : Reader A Y)
    (x z : A → Bool) :
    (∑ y, |R.law x y - R.law z y|) / 2 ≤ R.bill x := by
  apply (R.disagreement x z).trans
  apply Lottery.E_mono
  intro t
  cases t with
  | leaf => simp [Tree.out, Tree.seen]
  | ask i k =>
    have h : (1 : ℝ) ≤ (insert i ((k (x i)).seen x)).card := by
      exact_mod_cast card_pos.mpr (insert_nonempty _ _)
    rw [Tree.seen]
    apply le_trans _ h
    unfold bit
    split <;> norm_num

/-! ## Exact prices on a promise -/

/-- A promise with both labels represented. The label outside the promise
has no bearing on the constraints. -/
structure Problem (A : Type) where
  legal : (A → Bool) → Prop
  label : (A → Bool) → Bool
  both : ∀ s, ∃ x, legal x ∧ label x = s

abbrev Rows (Y : Type) := Bool → Y → ℝ

def Valid [Fintype Y] (X : Rows Y) : Prop :=
  (∀ s y, 0 ≤ X s y) ∧ ∀ s, ∑ y, X s y = 1

def variation [Fintype Y] (X : Rows Y) : ℝ :=
  (∑ y, |X true y - X false y|) / 2

def square (X : Rows Y) : Rows (Y × Y) :=
  fun s p => X s p.1 * X s p.2

theorem valid_square [Fintype Y] {X : Rows Y} (hv : Valid X) : Valid (square X) := by
  constructor
  · exact fun s p => mul_nonneg (hv.1 s p.1) (hv.1 s p.2)
  · intro s
    rw [Fintype.sum_prod_type]
    simp only [square, ← mul_sum, hv.2 s, mul_one]

namespace Problem

variable (P : Problem A)

theorem addr_inhabited : Nonempty A := by
  by_contra h
  obtain ⟨x, _, hx⟩ := P.both true
  obtain ⟨z, _, hz⟩ := P.both false
  have he : x = z := funext fun i => (h ⟨i⟩).elim
  rw [he, hz] at hx
  contradiction

def Exact (R : Reader A Y) (X : Rows Y) : Prop :=
  ∀ x, P.legal x → ∀ y, R.law x y = X (P.label x) y

theorem exact_pair {X : Rows Y} {R : Reader A Y} (he : P.Exact R X) :
    P.Exact (R.pair R) (square X) := by
  rintro x hx ⟨y, z⟩
  rw [Reader.law_pair, he x hx, he x hx]
  rfl

variable [DecidableEq A]

/-- A budget is feasible when one reader is exact and meets that expected
distinct-address budget on every legal word. -/
def budgets (X : Rows Y) : Set ℝ :=
  {d | ∃ R : Reader A Y, P.Exact R X ∧ ∀ x, P.legal x → R.bill x ≤ d}

def price (X : Rows Y) : ℝ := sInf (P.budgets X)

theorem bounded (X : Rows Y) : BddBelow (P.budgets X) := by
  refine ⟨0, ?_⟩
  rintro d ⟨R, _, hd⟩
  obtain ⟨x, hx, _⟩ := P.both true
  exact (R.bill_nonneg x).trans (hd x hx)

theorem price_le {X : Rows Y} {d : ℝ} (hd : d ∈ P.budgets X) :
    P.price X ≤ d := csInf_le (P.bounded X) hd

theorem variation_le [Fintype Y] {X : Rows Y} (hne : (P.budgets X).Nonempty) :
    variation X ≤ P.price X := by
  apply le_csInf hne
  rintro d ⟨R, he, hd⟩
  obtain ⟨x, hx, hxt⟩ := P.both true
  obtain ⟨z, hz, hzf⟩ := P.both false
  have h := R.variation_bound x z
  simp only [he x hx, he z hz, hxt, hzf] at h
  exact h.trans (hd x hx)


variable [Fintype A]

/-- A private lottery drawing the reply for one specified sign. -/
def rowDraw [Fintype Y] {X : Rows Y} (hv : Valid X) (s : Bool) : Lottery Y where
  Ω := Y
  w := X s
  nonneg := hv.1 s
  total := hv.2 s
  pick := id

theorem rowDraw_law [Fintype Y] {X : Rows Y} (hv : Valid X) (s : Bool) (y : Y) :
    (rowDraw hv s).E (fun z => bit (z = y)) = X s y := by
  simp [Lottery.E, rowDraw, bit, mul_ite]

/-- Draw both replies before scanning the word, then keep the one for its sign. -/
theorem feasible [Fintype Y] {X : Rows Y} (hv : Valid X) :
    (Fintype.card A : ℝ) ∈ P.budgets X := by
  let k := fun y z : Y =>
    Tree.scan (fun x => if P.label x then y else z) univ.toList (fun _ => false)
  let R : Reader A Y := (rowDraw hv true).prodWith (rowDraw hv false) k
  refine ⟨R, ?_, fun x _ => R.bill_le_card x⟩
  intro x _ y
  have hk (u v : Y) : (k u v).out x = if P.label x then u else v :=
    Tree.out_scan _ _ _ _ (by simp)
  cases hs : P.label x <;>
    simp only [Reader.law, R, Lottery.E_prodWith, hk, hs, Bool.false_eq_true,
      if_false, if_true, Lottery.E_const, rowDraw_law]

theorem card_budget {X : Rows Y} (hne : (P.budgets X).Nonempty) :
    (Fintype.card A : ℝ) ∈ P.budgets X := by
  obtain ⟨_, R, he, _⟩ := hne
  exact ⟨R, he, fun x _ => R.bill_le_card x⟩

/-- Clip to the address count, retaining an arbitrarily close feasible budget. -/
theorem close_budget {X : Rows Y} (hne : (P.budgets X).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ P.budgets X, d ≤ P.price X + ε ∧ d ≤ Fintype.card A := by
  obtain ⟨d, hd, hlt⟩ := exists_lt_of_csInf_lt hne
    (show sInf (P.budgets X) < P.price X + ε from lt_add_of_pos_right _ hε)
  by_cases h : d ≤ Fintype.card A
  · exact ⟨d, hd, hlt.le, h⟩
  · exact ⟨_, P.card_budget hne, le_trans (le_of_not_ge h) hlt.le, le_rfl⟩

theorem card_pos : 0 < (Fintype.card A : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr P.addr_inhabited)

theorem pair_budget {X : Rows Y} {d : ℝ} (hb : d ∈ P.budgets X)
    (hd : d ≤ Fintype.card A) :
    twiceCap (Fintype.card A) d ∈ P.budgets (square X) := by
  letI := P.addr_inhabited
  obtain ⟨R, he, h⟩ := hb
  exact ⟨R.pair R, P.exact_pair he, fun x hx => R.twice_worst x (h x hx) hd⟩

end Problem

theorem twiceCap_growth {n c d ε : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (hcd : c ≤ d) (hd : d ≤ c + ε) :
    twiceCap n d ≤ twiceCap n c + 2 * ε := by
  have hsq : c ^ 2 ≤ d ^ 2 := sq_le_sq' (by linarith) hcd
  unfold twiceCap
  linarith [(div_le_div_right hn).mpr hsq]

theorem remove_slack {p d : ℝ} (h : ∀ ε : ℝ, 0 < ε → p ≤ d + 2 * ε) :
    p ≤ d := by
  by_contra! hlt
  linarith [h ((p - d)/4) (by linarith)]

theorem variation_nonneg [Fintype Y] (X : Rows Y) : 0 ≤ variation X :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

namespace Problem

variable [DecidableEq A] [Fintype A] (P : Problem A)

/-- Equation (3). No optimizer, average over words or success event is assumed. -/
theorem reuse [Fintype Y] {X : Rows Y} (hv : Valid X) :
    P.price (square X) ≤ 2 * P.price X - P.price X ^ 2 / Fintype.card A ∧
    2 * P.price X - P.price X ^ 2 / Fintype.card A ≤
      2 * P.price X - variation X ^ 2 / Fintype.card A := by
  have hne : (P.budgets X).Nonempty := ⟨_, P.feasible hv⟩
  have hvp := P.variation_le hne
  have hp := (variation_nonneg X).trans hvp
  constructor
  · apply remove_slack
    intro ε hε
    obtain ⟨d, hb, he, hd⟩ := P.close_budget hne hε
    exact (P.price_le (P.pair_budget hb hd)).trans
      (twiceCap_growth P.card_pos hp (P.price_le hb) he)
  · exact sub_le_sub_left ((div_le_div_right P.card_pos).mpr
      (sq_le_sq' (by linarith [variation_nonneg X]) hvp)) _

theorem strict_reuse [Fintype Y] {X : Rows Y} (hv : Valid X) (hi : 0 < variation X) :
    P.price (square X) < 2 * P.price X := by
  obtain ⟨ha, hb⟩ := P.reuse hv
  exact (ha.trans hb).trans_lt (sub_lt_self _ (div_pos (pow_pos hi _) P.card_pos))

end Problem


/-! ## Conditional repurchase

The first Boolean reply is true for weak and false for strong. A record
contains the orientation and either none (strong) or some second reply
(weak, followed by that reply). No information is discarded.
-/

abbrev Record := Bool × Option Bool

def recordMass (row : Bool → ℝ) : Option Bool → ℝ
  | none => row false
  | some y => row true * row y

def oriented (X Z : Rows Bool) : Rows Record :=
  fun s r => recordMass (if r.1 then X s else Z s) r.2 / 2

namespace Reader

variable (R S : Reader A Bool) (x : A → Bool)

def retryTree (o : Bool) (t u : Tree A Bool) : Tree A Record :=
  t.bind fun b => if b then u.bind fun y => .leaf (o, some y) else .leaf (o, none)

def retry (o : Bool) : Reader A Record := R.prodWith R (retryTree o)

def orient : Reader A Record := (R.retry true).fair (S.retry false)

theorem out_retry (o : Bool) (t u : Tree A Bool) :
    (retryTree o t u).out x = (o, if t.out x then some (u.out x) else none) := by
  cases h : t.out x <;> simp [retryTree, h, Tree.out]

theorem law_retry (o a : Bool) (y : Option Bool) :
    (R.retry o).law x (a, y) = bit (o = a) * recordMass (R.law x) y := by
  by_cases hoa : o = a
  · rw [bit_of_true hoa, one_mul]
    cases y with
    | none =>
      simp only [retry, law, Lottery.E_prodWith, out_retry, Prod.mk.injEq, hoa,
        true_and, recordMass]
      apply Lottery.E_congr
      intro t
      cases h : t.out x <;> simp [h]
    | some y =>
      unfold retry law
      rw [recordMass]
      apply Lottery.E_factor
      intro t u
      rw [out_retry]
      cases h : t.out x <;> simp [h, hoa]
  · simp [retry, law, Lottery.E_prodWith, out_retry, hoa]

theorem law_orient (a : Bool) (y : Option Bool) :
    (R.orient S).law x (a, y) =
      recordMass (if a then R.law x else S.law x) y / 2 := by
  rw [orient, law, Lottery.E_fair]
  change ((R.retry true).law x (a,y) + (S.retry false).law x (a,y)) / 2 = _
  cases a <;> simp [law_retry]

variable [DecidableEq A]

theorem seen_retry (o : Bool) (t u : Tree A Bool) :
    (retryTree o t u).seen x =
      t.seen x ∪ (if t.out x then u.seen x else ∅) := by
  cases h : t.out x <;> simp [retryTree, h, Tree.seen]

/-- Expected distinct reads in the fresh run, gated only by the first reply.
No division by a potentially zero event probability is needed. -/
theorem fresh_bill (R : Reader A Bool) (S : Reader A Y) (x : A → Bool) :
    (R.prodWith S Prod.mk).E (fun p => bit (p.1.out x = true) * (p.2.seen x).card) =
      R.law x true * S.bill x :=
  Lottery.E_factor _ _ _ _ _ _ (fun _ _ => rfl)

/-- Charging all fresh reads ignores any extra saving on the retry path. -/
theorem bill_retry (o : Bool) :
    (R.retry o).bill x ≤ (1 + R.law x true) * R.bill x := by
  let D := R.prodWith R Prod.mk
  let cost := fun p : Tree A Bool × Tree A Bool => ((p.1.seen x).card : ℝ)
  have hc : D.E cost = R.bill x := by
    simp only [D, cost, bill, Lottery.E_prodWith, Lottery.E_const]
  calc
    _ = D.E (fun p => ((retryTree o p.1 p.2).seen x).card) := rfl
    _ ≤ D.E (fun p => cost p + bit (p.1.out x = true) * (p.2.seen x).card) := by
      apply Lottery.E_mono
      rintro ⟨t,u⟩
      cases h : t.out x with
      | false => simp [seen_retry, h, cost]
      | true =>
        simp only [seen_retry, h, if_true, cost, bit_of_true, one_mul]
        exact_mod_cast card_union_le (t.seen x) (u.seen x)
    _ = _ := by rw [Lottery.E_add, hc, fresh_bill, add_mul, one_mul]

/-- A retry transcript uses a subset of the unconditional pair's addresses.
This comparison remains valid even on seeds with zero probability. -/
theorem bill_retry_le_pair (o : Bool) :
    (R.retry o).bill x ≤ (R.pair R).bill x := by
  simp only [retry, pair, bill, Lottery.E_prodWith, seen_pair, seen_retry]
  apply Lottery.E_mono
  intro t
  apply Lottery.E_mono
  intro u
  apply Nat.cast_le.mpr
  apply card_le_card
  cases t.out x <;> simp
  exact subset_union_left

theorem bill_orient :
    (R.orient S).bill x = ((R.retry true).bill x + (S.retry false).bill x) / 2 :=
  Lottery.E_fair _ _ _

end Reader


/-- Cap when one orientation retries surely and the other with probability q. -/
def orientCap (n q d : ℝ) := (twiceCap n d + (1 + q) * d) / 2

theorem Reader.orient_worst [DecidableEq A] [Fintype A] [Nonempty A]
    (R S : Reader A Bool) (x : A → Bool) {d q : ℝ}
    (hr : R.bill x ≤ d) (hs : S.bill x ≤ d) (hd : d ≤ Fintype.card A)
    (hq : 0 ≤ q) (h : R.law x true = q ∨ S.law x true = q) :
    (R.orient S).bill x ≤ orientCap (Fintype.card A) q d := by
  have general (T : Reader A Bool) (o : Bool) (ht : T.bill x ≤ d) :=
    (T.bill_retry_le_pair x o).trans (T.twice_worst x ht hd)
  have specific (T : Reader A Bool) (o : Bool) (ht : T.bill x ≤ d)
      (he : T.law x true = q) : (T.retry o).bill x ≤ (1 + q) * d := by
    apply (T.bill_retry x o).trans
    rw [he]
    exact mul_le_mul_of_nonneg_left ht (by linarith)
  rw [bill_orient, orientCap]
  rcases h with h | h
  · linarith [specific R true hr h, general S false hs]
  · linarith [general R true hr, specific S false hs h]

namespace Problem

variable [DecidableEq A] [Fintype A] (P : Problem A)

theorem exact_orient {X Z : Rows Bool} {R S : Reader A Bool}
    (hr : P.Exact R X) (hs : P.Exact S Z) :
    P.Exact (R.orient S) (oriented X Z) := by
  rintro x hx ⟨a,y⟩
  rw [Reader.law_orient, funext (hr x hx), funext (hs x hx)]
  rfl

theorem orient_budget {X Z : Rows Bool} {d q : ℝ}
    (hx : d ∈ P.budgets X) (hz : d ∈ P.budgets Z) (hd : d ≤ Fintype.card A)
    (hq : 0 ≤ q) (h : ∀ s, X s true = q ∨ Z s true = q) :
    orientCap (Fintype.card A) q d ∈ P.budgets (oriented X Z) := by
  letI := P.addr_inhabited
  obtain ⟨R, hr, hR⟩ := hx
  obtain ⟨S, hs, hS⟩ := hz
  refine ⟨R.orient S, P.exact_orient hr hs, ?_⟩
  intro x hx
  apply R.orient_worst S x (hR x hx) (hS x hx) hd hq
  rw [hr x hx, hs x hx]
  exact h _

theorem raise_budget {X : Rows Y} {a d : ℝ} (ha : a ∈ P.budgets X) (h : a ≤ d) :
    d ∈ P.budgets X := by
  obtain ⟨R, he, hr⟩ := ha
  exact ⟨R, he, fun x hx => (hr x hx).trans h⟩

/-- For the bound it suffices that one weak probability equals q per label.
The other orientation can be charged as a certain retry. -/
theorem orient_price {X Z : Rows Bool} {q : ℝ}
    (hx : Valid X) (hz : Valid Z) (hp : P.price X = P.price Z)
    (hq : 0 ≤ q) (hu : q ≤ 1) (h : ∀ s, X s true = q ∨ Z s true = q) :
    P.price (oriented X Z) ≤ orientCap (Fintype.card A) q (P.price X) := by
  have nx : (P.budgets X).Nonempty := ⟨_, P.feasible hx⟩
  have nz : (P.budgets Z).Nonempty := ⟨_, P.feasible hz⟩
  have hp0 := (variation_nonneg X).trans (P.variation_le nx)
  apply remove_slack
  intro ε hε
  obtain ⟨a, ha, hae, han⟩ := P.close_budget nx hε
  obtain ⟨b, hb, hbe, hbn⟩ := P.close_budget nz hε
  rw [← hp] at hbe
  let d := max a b
  have hd : d ≤ Fintype.card A := max_le han hbn
  have de : d ≤ P.price X + ε := max_le hae hbe
  have dx : d ∈ P.budgets X := P.raise_budget ha (le_max_left _ _)
  have dz : d ∈ P.budgets Z := P.raise_budget hb (le_max_right _ _)
  apply (P.price_le (P.orient_budget dx dz hd hq h)).trans
  have ht := twiceCap_growth P.card_pos hp0 (P.price_le dx) de
  have hm := mul_le_mul_of_nonneg_left de (show 0 ≤ 1 + q by linarith)
  unfold orientCap
  nlinarith [mul_le_mul_of_nonneg_right hu hε.le]

end Problem


/-! ## The two orientations in §4 -/

namespace Witness

def weakProb (b : ℝ) : ℝ := (1 - b) / (1 + b)

/-- In orientation o the matching sign always replies weak. The other sign
replies weak with probability (1-b)/(1+b). -/
def probe (b : ℝ) (o : Bool) : Rows Bool :=
  fun s y =>
    let w := if s = o then 1 else weakProb b
    if y then w else 1 - w

def transcript (b : ℝ) : Rows Record := oriented (probe b true) (probe b false)

variable {b : ℝ}

theorem prob_range (hl : 0 < b) (hu : b < 1) :
    0 < weakProb b ∧ weakProb b < 1 := by
  have hd : 0 < 1 + b := by linarith
  exact ⟨div_pos (by linarith) hd, (div_lt_iff hd).mpr (by linarith)⟩

theorem valid_probe (hl : 0 < b) (hu : b < 1) (o : Bool) :
    Valid (probe b o) := by
  obtain ⟨hq, hq'⟩ := prob_range hl hu
  constructor
  · intro s y
    cases y <;> by_cases h : s = o <;> simp [probe, h] <;> linarith
  · intro s
    simp [Fintype.sum_bool, probe]

theorem weak_one_side (b : ℝ) (s : Bool) :
    probe b true s true = weakProb b ∨ probe b false s true = weakProb b := by
  cases s <;> simp [probe]

theorem cap_identity (hl : 0 < b) (n c : ℝ) :
    orientCap n (weakProb b) c = c * (1 + 1/(1+b)) - c^2 / (2*n) := by
  have hq : 1 + weakProb b = 2/(1+b) := by
    have hd : 1 + b ≠ 0 := by linarith
    unfold weakProb
    field_simp
    ring
  rw [orientCap, hq, twiceCap, mul_comm 2 n, ← div_div]
  ring

variable [DecidableEq A] [Fintype A] (P : Problem A)

/-- At a common one-purchase price c the saving is at least c²/(2n). -/
theorem conditional_reuse (hl : 0 < b) (hu : b < 1) {c : ℝ}
    (hprice : ∀ o, P.price (probe b o) = c) :
    P.price (transcript b) ≤ c * (1 + 1/(1+b)) - c^2 / (2 * Fintype.card A) := by
  obtain ⟨hq, hq'⟩ := prob_range hl hu
  have h := P.orient_price (valid_probe hl hu true) (valid_probe hl hu false)
    ((hprice true).trans (hprice false).symm) hq.le hq'.le (weak_one_side b)
  rw [hprice true, cap_identity hl] at h
  exact h

end Witness


/-! ## The tariff at the second boundary

We use the fair mass and posterior from the text, including for the six
labelled records. Zero-mass letters contribute zero.
-/

def phi (b a t : ℝ) := |t| + a * max (|t| - b) 0

def fee (b a u v : ℝ) := (u+v)/2 * phi b a ((u-v)/(u+v))

def tariff [Fintype Y] (b a : ℝ) (X : Rows Y) :=
  ∑ y, fee b a (X true y) (X false y)

theorem fee_symm (b a u v : ℝ) : fee b a u v = fee b a v u := by
  unfold fee phi
  rw [add_comm v u, ← neg_sub u v, neg_div, abs_neg]

theorem fee_half (b a u v : ℝ) : fee b a (u/2) (v/2) = fee b a u v / 2 := by
  unfold fee
  rw [← add_div, ← sub_div, div_div_div_cancel_right _ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem fee_formula (b a : ℝ) {u v : ℝ} (h : 0 < u + v) :
    fee b a u v = (|u-v| + a * max (|u-v| - b*(u+v)) 0)/2 := by
  have hd : (u+v) * |(u-v)/(u+v)| = |u-v| := by
    rw [abs_div, abs_of_pos h, mul_div_cancel₀ _ h.ne']
  have hm : (u+v) * max (|(u-v)/(u+v)| - b) 0 = max (|u-v| - b*(u+v)) 0 := by
    rw [mul_max_of_nonneg _ _ h.le, mul_sub, hd, mul_zero, mul_comm _ b]
  unfold fee phi
  rw [← hm, ← hd]
  ring

theorem recordMass_valid {X : Rows Bool} (hv : Valid X) (s : Bool) :
    (∀ y, 0 ≤ recordMass (X s) y) ∧ (∑ y, recordMass (X s) y) = 1 := by
  constructor
  · rintro (_ | y)
    · exact hv.1 s _
    · exact mul_nonneg (hv.1 s _) (hv.1 s _)
  · rw [Fintype.sum_option, recordMass]
    simp only [recordMass, ← mul_sum, hv.2 s, mul_one]
    rw [add_comm]
    simpa only [Fintype.sum_bool] using hv.2 s

theorem valid_oriented {X Z : Rows Bool} (hx : Valid X) (hz : Valid Z) :
    Valid (oriented X Z) := by
  constructor
  · rintro s ⟨a, y⟩
    apply div_nonneg _ (by norm_num)
    cases a
    · exact (recordMass_valid hz s).1 y
    · exact (recordMass_valid hx s).1 y
  · intro s
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [oriented, if_true, Bool.false_eq_true, if_false, ← sum_div,
      (recordMass_valid hx s).2, (recordMass_valid hz s).2]
    norm_num

namespace Witness

variable {b : ℝ}

/-- Decompose the fair orientation into its three possible records, using
reflection for the opposite orientation. -/
theorem transcript_fees (b a : ℝ) :
    tariff b a (transcript b) = fee b a (1-weakProb b) 0 +
      fee b a 1 (weakProb b ^ 2) + fee b a (weakProb b * (1-weakProb b)) 0 := by
  rw [tariff, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_option, Fintype.sum_bool, transcript, oriented,
    Bool.false_eq_true, if_false, if_true, probe, Bool.true_eq_false, recordMass,
    sub_self, one_mul, fee_half, sq]
  rw [fee_symm b a 0 (1-weakProb b), fee_symm b a 0 (weakProb b * (1-weakProb b)),
    fee_symm b a (weakProb b * weakProb b) 1]
  ring

theorem probe_fees (b a : ℝ) (o : Bool) :
    tariff b a (probe b o) = fee b a 1 (weakProb b) + fee b a (1-weakProb b) 0 := by
  cases o <;> simp [tariff, Fintype.sum_bool, probe]
  · rw [fee_symm b a (weakProb b) 1]
  · rw [fee_symm b a 0 (1-weakProb b)]


theorem weak_identity (hl : 0 < b) :
    1 - weakProb b = b * (1 + weakProb b) := by
  have hd : 1 + b ≠ 0 := by linarith
  unfold weakProb
  field_simp
  ring

theorem strong_fee (hu : b < 1) (a : ℝ) {u : ℝ} (h : 0 < u) :
    fee b a u 0 = (u + a*(u - b*u))/2 := by
  rw [fee_formula b a (by simpa using h), add_zero, sub_zero, abs_of_pos h,
    max_eq_left (by nlinarith)]

/-- A weak-only path has row pair (1,v), with v at most the one-weak value. -/
theorem weak_fee (hl : 0 < b) (hu : b < 1) (a : ℝ)
    {v : ℝ} (hv : 0 ≤ v) (hq : v ≤ weakProb b) :
    fee b a 1 v = (1-v + a * (1-v - b*(1+v)))/2 := by
  have hv1 := hq.trans (prob_range hl hu).2.le
  have hpos : 0 ≤ 1-v - b*(1+v) := by
    nlinarith [weak_identity hl, mul_le_mul_of_nonneg_left hq hl.le]
  rw [fee_formula b a (by linarith), abs_of_nonneg (by linarith : 0 ≤ 1-v),
    max_eq_left hpos]

theorem probe_charge (hl : 0 < b) (hu : b < 1) (a : ℝ) (o : Bool) :
    tariff b a (probe b o) = (1 - weakProb b) * (1 + a*(1-b)/2) := by
  obtain ⟨hq, hq'⟩ := prob_range hl hu
  rw [probe_fees, strong_fee hu a (sub_pos.mpr hq'), weak_fee hl hu a hq.le le_rfl,
    sub_eq_zero.mpr (weak_identity hl)]
  ring

theorem transcript_charge (hl : 0 < b) (hu : b < 1) (a : ℝ) :
    tariff b a (transcript b) =
      1 - weakProb b ^ 2 + a*(1 - weakProb b ^ 2 - b) := by
  obtain ⟨hq, hq'⟩ := prob_range hl hu
  have hsq : weakProb b ^ 2 ≤ weakProb b := by nlinarith
  have hp := sub_pos.mpr hq'
  rw [transcript_fees, strong_fee hu a hp, strong_fee hu a (mul_pos hq hp),
    weak_fee hl hu a (sq_nonneg _) hsq]
  ring

/-- Signed excess for arbitrary coefficient a, before imposing the boundary. -/
theorem transcript_excess (hl : 0 < b) (hu : b < 1) (a : ℝ) (o : Bool) :
    tariff b a (transcript b) - tariff b a (probe b o) * (1 + 1/(1+b)) =
      b*(a*(1-b) - 2*b)/(1+b)^2 := by
  rw [transcript_charge hl hu, probe_charge hl hu]
  have hd : 1 + b ≠ 0 := by linarith
  unfold weakProb
  field_simp
  ring

def boundary (b : ℝ) := 2*b/(1-b)

theorem tight (hl : 0 < b) (hu : b < 1) (o : Bool) :
    tariff b (boundary b) (transcript b) =
      tariff b (boundary b) (probe b o) * (1 + 1/(1+b)) := by
  apply sub_eq_zero.mp
  rw [transcript_excess hl hu, boundary, div_mul_cancel₀ _ (sub_pos.mpr hu).ne']
  simp

theorem single_price (hl : 0 < b) (hu : b < 1) (o : Bool) :
    tariff b (boundary b) (probe b o) = 2*b := by
  rw [probe_charge hl hu, boundary, div_mul_cancel₀ _ (sub_pos.mpr hu).ne']
  have hd : 1 + b ≠ 0 := by linarith
  unfold weakProb
  field_simp
  ring

/-- The three specified experiments rule out every positive scale at the
second boundary, even if the common probe price is only an infimum. -/
theorem no_scaled_prices [DecidableEq A] [Fintype A] (P : Problem A)
    (hl : 0 < b) (hu : b < 1) {S : ℝ} (hS : 0 < S) :
    ¬ ((∀ o, P.price (probe b o) = S * tariff b (boundary b) (probe b o)) ∧
       P.price (transcript b) = S * tariff b (boundary b) (transcript b)) := by
  rintro ⟨hp, ht⟩
  have h (o : Bool) : P.price (probe b o) = S * (2*b) := by
    rw [hp, single_price hl hu]
  have hd := conditional_reuse P hl hu h
  rw [ht, tight hl hu true, single_price hl hu, ← mul_assoc] at hd
  have hc : 0 < S * (2*b) := mul_pos hS (by linarith)
  exact (not_le.mpr (sub_lt_self _ (div_pos (pow_pos hc 2)
    (mul_pos (by norm_num : (0 : ℝ) < 2) P.card_pos)))) hd

end Witness


/-! ## Relation to step-counting readers

The full budget sets agree. This also compares both notions of price in
the absence of an attained optimum.
-/

theorem Tree.seen_le_steps [DecidableEq A] (t : Tree A Y) (x : A → Bool) :
    (t.seen x).card ≤ t.steps x := by
  induction t with
  | leaf => simp [seen, steps]
  | ask i k ih =>
    rw [seen, steps]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih (x i)))

namespace Reader

variable [DecidableEq A] (R : Reader A Y) (x : A → Bool)

def cached : Reader A Y where
  Ω := R.Ω
  w := R.w
  nonneg := R.nonneg
  total := R.total
  pick i := (R.pick i).cache ∅ (fun _ => false)

def steps : ℝ := R.E fun t => (t.steps x : ℝ)

theorem law_cached : R.cached.law x = R.law x := by
  funext y
  unfold cached law Lottery.E
  apply sum_congr rfl
  intro i _
  exact congrArg (fun z => R.w i * bit (z = y)) ((R.pick i).cold_cache x).1

theorem steps_cached : R.cached.steps x = R.bill x := by
  unfold cached steps bill Lottery.E
  apply sum_congr rfl
  intro i _
  exact congrArg (fun n : ℕ => R.w i * (n : ℝ)) ((R.pick i).cold_cache x).2

theorem bill_le_steps : R.bill x ≤ R.steps x :=
  R.E_mono fun t => Nat.cast_le.mpr (t.seen_le_steps x)

end Reader

theorem Problem.budgets_steps [DecidableEq A] (P : Problem A) (X : Rows Y) :
    P.budgets X =
      {d | ∃ R : Reader A Y, P.Exact R X ∧ ∀ x, P.legal x → R.steps x ≤ d} := by
  ext d
  constructor
  · rintro ⟨R, he, hr⟩
    refine ⟨R.cached, ?_, ?_⟩
    · intro x hx y
      rw [Reader.law_cached, he x hx]
    · intro x hx
      rw [Reader.steps_cached]
      exact hr x hx
  · rintro ⟨R, he, hr⟩
    exact ⟨R, he, fun x hx => (R.bill_le_steps x).trans (hr x hx)⟩

/-! ## Sharpness and a failed stronger discount

Consider the OR of an arbitrary nonempty finite set of bits. At the
all-zero word each address separately witnesses the full variation.
One optimal probe replies weak for free or reads the word. On the
nonmatching word a retry occurs exactly when the first run read nothing.
-/

theorem Tree.same_off [DecidableEq A] (t : Tree A Y) (x z : A → Bool) (i : A)
    (h : ∀ j, j ≠ i → x j = z j) (hu : i ∉ t.seen x) : t.out x = t.out z := by
  induction t with
  | leaf => rfl
  | ask j k ih =>
    simp only [seen, mem_insert, not_or] at hu
    rw [out, out, ← h j (Ne.symm hu.1)]
    exact ih _ hu.2

/-- At a legal zero-labelled word where every coordinate can individually
flip the label, each coordinate must be seen with probability at least TV. -/
theorem Problem.sensitive_lower [DecidableEq A] [Fintype A] [Fintype Y] (P : Problem A)
    {X : Rows Y} (hne : (P.budgets X).Nonempty)
    (x : A → Bool) (hx : P.legal x) (hx0 : P.label x = false)
    (hflip : ∀ i : A, ∃ z, P.legal z ∧ P.label z = true ∧ ∀ j, j ≠ i → x j = z j) :
    Fintype.card A * variation X ≤ P.price X := by
  apply le_csInf hne
  rintro d ⟨R, he, hd⟩
  apply le_trans _ (hd x hx)
  rw [Reader.bill_eq_sum]
  calc
    _ = ∑ _i : A, variation X := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      obtain ⟨z, hz, hz1, h⟩ := hflip i
      have hdis := R.disagreement z x
      simp only [he x hx, he z hz, hx0, hz1] at hdis
      apply hdis.trans
      apply Lottery.E_mono
      intro t
      by_cases hi : i ∈ t.seen x
      · rw [bit_of_true hi]
        unfold bit
        split <;> norm_num
      · simp [hi, t.same_off x z i h hi]

theorem Tree.seen_scan [DecidableEq A] (f : (A → Bool) → Y) (l : List A)
    (z x : A → Bool) : (scan f l z).seen x = l.toFinset := by
  induction l generalizing z with
  | nil => simp [scan, seen]
  | cons i l ih => simp [scan, seen, ih]

theorem tariff_zero [Fintype Y] (b : ℝ) {X : Rows Y} (hv : Valid X) :
    tariff b 0 X = variation X := by
  rw [tariff, variation, sum_div]
  apply sum_congr rfl
  intro y _
  have hu := hv.1 true y
  have hv' := hv.1 false y
  by_cases h : 0 < X true y + X false y
  · simp [fee_formula b 0 h]
  · have h₁ : X true y = 0 := by linarith
    have h₂ : X false y = 0 := by linarith
    simp [fee, h₁, h₂]

namespace Sharp

open Witness

variable (A : Type) [DecidableEq A] [Fintype A] [Nonempty A]

def anyBit : Problem A where
  legal := fun _ => True
  label x := decide (∃ i, x i = true)
  both s := by
    refine ⟨fun _ => s, trivial, ?_⟩
    cases s <;> simp

theorem lower [Fintype Y] {X : Rows Y} (hne : ((anyBit A).budgets X).Nonempty) :
    Fintype.card A * variation X ≤ (anyBit A).price X := by
  apply (anyBit A).sensitive_lower hne (fun _ => false) trivial (by simp [anyBit])
  intro i
  refine ⟨fun j => decide (j = i), trivial, ?_, ?_⟩
  · simp [anyBit]
  · intro j hj
    simp [hj]

variable {b : ℝ} (hl : 0 < b) (hu : b < 1)

def full (o : Bool) : Tree A Bool :=
  Tree.scan (fun x => (anyBit A).label x == o) univ.toList (fun _ => false)

theorem out_full (o : Bool) (x : A → Bool) :
    (full A o).out x = ((anyBit A).label x == o) :=
  Tree.out_scan _ _ _ _ (by simp)

theorem seen_full (o : Bool) (x : A → Bool) :
    (full A o).seen x = univ := by simp [full, Tree.seen_scan]

def sampler (o : Bool) : Reader A Bool where
  Ω := Bool
  w r := if r then weakProb b else 1 - weakProb b
  nonneg := by
    obtain ⟨hq,hq'⟩ := prob_range hl hu
    intro r
    cases r <;> simp <;> linarith
  total := by simp [Fintype.sum_bool]
  pick r := if r then .leaf true else full A o

theorem sampler_exact (o : Bool) :
    (anyBit A).Exact (sampler A hl hu o) (probe b o) := by
  intro x _ y
  cases h : (anyBit A).label x <;> cases o <;> cases y <;>
    simp [sampler, probe, Reader.law, Lottery.E, Fintype.sum_bool, Tree.out, out_full, h]

theorem sampler_bill (o : Bool) (x : A → Bool) :
    (sampler A hl hu o).bill x = Fintype.card A * (1 - weakProb b) := by
  simp [sampler, Reader.bill, Lottery.E, Fintype.sum_bool, Tree.seen, seen_full, mul_comm]

theorem sampler_optimal (o : Bool) :
    (anyBit A).price (probe b o) = Fintype.card A * (1 - weakProb b) := by
  have hv := valid_probe hl hu o
  have he := lower A ⟨_, (anyBit A).feasible hv⟩
  rw [← tariff_zero b hv, probe_charge hl hu] at he
  apply le_antisymm ((anyBit A).price_le ⟨_, sampler_exact A hl hu o, fun x _ =>
    (sampler_bill A hl hu o x).le⟩)
  simpa using he

/-- The conditional discount also has the sharp coefficient for every n. -/
theorem transcript_sharp :
    let c := (anyBit A).price (probe b true)
    (anyBit A).price (transcript b) =
      c * (1 + 1/(1+b)) - c^2 / (2 * Fintype.card A) := by
  dsimp only
  rw [sampler_optimal A hl hu]
  refine le_antisymm (conditional_reuse (anyBit A) hl hu (sampler_optimal A hl hu)) ?_
  have hv : Valid (transcript b) :=
    valid_oriented (valid_probe hl hu true) (valid_probe hl hu false)
  have he := lower A ⟨_, (anyBit A).feasible hv⟩
  rw [← tariff_zero b hv, transcript_charge hl hu] at he
  apply le_trans _ he
  apply le_of_eq
  rw [← cap_identity hl, orientCap, twiceCap]
  have hn := (anyBit A).card_pos.ne'
  field_simp
  ring

theorem retry_actual :
    ((sampler A hl hu true).retry true).bill (fun _ => false) =
      (1 + weakProb b) * (Fintype.card A * (1 - weakProb b)) := by
  have hz : (anyBit A).label (fun _ => false) = false := by simp [anyBit]
  simp [Reader.bill, Reader.retry, Lottery.prodWith, Lottery.E, Fintype.sum_prod_type,
    Fintype.sum_bool, Reader.seen_retry, sampler, Tree.seen, Tree.out, seen_full, out_full, hz]
  ring

/-- Even for an optimal sampler, subtracting q times the unconditional
coincidence term from the retry bill gives a false upper bound. -/
theorem no_prorating :
    let R := sampler A hl hu true
    let x := fun _ : A => false
    let q := R.law x true
    (1 + q) * R.bill x - q * (∑ i, (R.hit x i)^2) < (R.retry true).bill x := by
  dsimp only
  have hhit (i : A) : (sampler A hl hu true).hit (fun _ => false) i = 1 - weakProb b := by
    simp [sampler, Reader.hit, Lottery.E, Fintype.sum_bool, Tree.seen, seen_full]
  have hz : (anyBit A).label (fun _ => false) = false := by simp [anyBit]
  rw [retry_actual, sampler_bill, sampler_exact A hl hu true _ trivial, hz]
  simp only [hhit, sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨hq, hq'⟩ := prob_range hl hu
  exact sub_lt_self _ (mul_pos hq (mul_pos (anyBit A).card_pos (pow_pos (sub_pos.mpr hq') 2)))

theorem square_variation :
    variation (square (probe b true)) = 1 - weakProb b ^ 2 := by
  obtain ⟨hq, hq'⟩ := prob_range hl hu
  have hsq : 0 ≤ 1 - weakProb b * weakProb b := by nlinarith
  have hs : 0 ≤ 1 - weakProb b := by linarith
  simp [variation, Fintype.sum_prod_type, Fintype.sum_bool, square, probe,
    abs_of_nonneg hsq, abs_of_nonneg hs, abs_of_pos hq, abs_mul]
  ring

/-- Equality in (3) for arbitrary address counts and every interior b. -/
theorem square_sharp :
    (anyBit A).price (square (probe b true)) =
      2 * (anyBit A).price (probe b true) -
      (anyBit A).price (probe b true) ^ 2 / Fintype.card A := by
  have hv := valid_probe hl hu true
  refine le_antisymm ((anyBit A).reuse hv).1 ?_
  have he : ((anyBit A).budgets (square (probe b true))).Nonempty :=
    ⟨_, (anyBit A).pair_budget ((anyBit A).feasible hv) le_rfl⟩
  apply le_trans _ (lower A he)
  rw [sampler_optimal A hl hu, square_variation hl hu]
  apply le_of_eq
  have hn := (anyBit A).card_pos.ne'
  field_simp
  ring

end Sharp

/-! ## Kernel dependency audit -/

#print axioms Tree.cold_cache
#print axioms Problem.budgets_steps
#print axioms Reader.law_pair
#print axioms Reader.bill_twice
#print axioms repeat_lower
#print axioms Reader.twice_worst
#print axioms Problem.variation_le
#print axioms Problem.reuse
#print axioms Problem.strict_reuse
#print axioms Reader.fresh_bill
#print axioms Problem.exact_orient
#print axioms Problem.orient_price
#print axioms Witness.conditional_reuse
#print axioms Witness.transcript_excess
#print axioms Witness.no_scaled_prices
#print axioms Problem.sensitive_lower
#print axioms Sharp.square_sharp
#print axioms Sharp.transcript_sharp
#print axioms Sharp.no_prorating

end KReuse
end
