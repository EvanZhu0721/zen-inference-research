import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Charging interleaved queries to individual blocks

A query names a physical bit. A terminal is a position in the syntax tree.
Different leaves remain distinct even when they have the same output.
-/

noncomputable section
namespace M3Paid
open Finset

variable {I Q X : Type}

/-- Both branches exist at every probe, including on zero-probability inputs. -/
inductive Tree (Q : Type) where
  | stop
  | ask (q : Q) (no yes : Tree Q)

namespace Tree

def Leaf : Tree Q → Type
  | stop => Unit
  | ask _ l r => l.Leaf ⊕ r.Leaf

instance leaves : (T : Tree Q) → Fintype T.Leaf
  | stop => inferInstanceAs (Fintype Unit)
  | ask _ l r =>
      letI := leaves l
      letI := leaves r
      inferInstanceAs (Fintype (l.Leaf ⊕ r.Leaf))

theorem sum_ask (q : Q) (l r : Tree Q) (f : (ask q l r).Leaf → ℝ) :
    ∑ t, f t = (∑ t : l.Leaf, f (Sum.inl t)) + ∑ t : r.Leaf, f (Sum.inr t) :=
  Fintype.sum_sum_type f

def run (a : Q → Bool) : (T : Tree Q) → T.Leaf
  | stop => ()
  | ask q l r => if a q then Sum.inr (run a r) else Sum.inl (run a l)

/-- Test every question-answer pair on the path to a given leaf. -/
def accepts (p : Q → Bool → Bool) : (T : Tree Q) → T.Leaf → Bool
  | stop, _ => true
  | ask q l _, Sum.inl t => p q false && accepts p l t
  | ask q _ r, Sum.inr t => p q true && accepts p r t

theorem accepts_run (a : Q → Bool) (T : Tree Q) (t : T.Leaf) :
    T.accepts (fun q b => a q == b) t = true ↔ T.run a = t := by
  induction T with
  | stop => cases t; simp [accepts, run]
  | ask q l r il ir =>
    cases t <;> cases h : a q <;> simp [accepts, run, h, il, ir]
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · exact ⟨congrArg Sum.inr, Sum.inr.inj⟩

/-- Sum the fees on the path actually taken. -/
def work (a : Q → Bool) (fee : Q → ℝ) : Tree Q → ℝ
  | stop => 0
  | ask q l r => fee q + if a q then work a fee r else work a fee l

def probes (T : Tree Q) (a : Q → Bool) : ℝ := T.work a (fun _ => 1)

variable [DecidableEq I]

/-- Outside inputs specify **all** replies in the other blocks. -/
abbrev Other (j : I) := {i : I // i ≠ j}

def freeze (j : I) (z : Other j → X) (bit : X → Q → Bool) :
    Tree (I × Q) → Tree Q
  | stop => stop
  | ask (i, q) l r =>
      if h : i = j then ask q (freeze j z bit l) (freeze j z bit r)
      else if bit (z ⟨i, h⟩) q then freeze j z bit r else freeze j z bit l

def inside (j : I) (bit : X → Q → Bool) (x : X) (q : I × Q) (b : Bool) : Bool :=
  if q.1 = j then bit x q.2 == b else true

def outside (j : I) (z : Other j → X) (bit : X → Q → Bool) (q : I × Q) (b : Bool) :
    Bool :=
  if h : q.1 = j then true else bit (z ⟨q.1, h⟩) q.2 == b

def answers (bit : X → Q → Bool) (v : I → X) (q : I × Q) := bit (v q.1) q.2

/-- The local query count for each fixed physical vector, before averaging. -/
theorem probes_freeze (j : I) (bit : X → Q → Bool) (v : I → X) (T : Tree (I × Q)) :
    (T.freeze j (fun k => v k.val) bit).probes (bit (v j)) =
      T.work (answers bit v) (fun q => if q.1 = j then 1 else 0) := by
  unfold probes
  induction T with
  | stop => rfl
  | ask p l r il ir =>
    obtain ⟨i, q⟩ := p
    by_cases h : i = j
    · subst i
      simp [freeze, work, answers, il, ir]
    · cases hb : bit (v i) q <;> simp [freeze, h, hb, work, answers, il, ir]

/-- With the outside inputs fixed, equality of local transcripts is
equivalent to equality of parent transcripts, on the entire physical cube. -/
theorem run_freeze_iff (j : I) (bit : X → Q → Bool) (v v' : I → X)
    (hz : ∀ k : Other j, v k.val = v' k.val) (T : Tree (I × Q)) :
    (T.freeze j (fun k => v k.val) bit).run (bit (v j)) =
      (T.freeze j (fun k => v k.val) bit).run (bit (v' j)) ↔
    T.run (answers bit v) = T.run (answers bit v') := by
  induction T with
  | stop => rfl
  | ask p l r il ir =>
    obtain ⟨i, q⟩ := p
    by_cases h : i = j
    · subst i
      rw [freeze, dif_pos rfl]
      cases e : bit (v j) q <;> cases e' : bit (v' j) q <;>
        simp [run, answers, e, e']
      · exact ⟨fun h => congrArg Sum.inl (il.mp (Sum.inl.inj h)),
          fun h => congrArg Sum.inl (il.mpr (Sum.inl.inj h))⟩
      · exact ⟨fun h => congrArg Sum.inr (ir.mp (Sum.inr.inj h)),
          fun h => congrArg Sum.inr (ir.mpr (Sum.inr.inj h))⟩
    · have he : v i = v' i := hz ⟨i, h⟩
      rw [freeze, dif_neg h]
      cases hb : bit (v i) q
      · rw [if_neg (by simp)]
        simp [run, answers, ← he, hb, il]
        exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
      · rw [if_pos rfl]
        simp [run, answers, ← he, hb, ir]
        exact ⟨congrArg Sum.inr, Sum.inr.inj⟩

/-- Deterministic pruning preserves exactly the compatible leaves, counted once
each. The functional may examine the entire local event, even away from support. -/
theorem sum_freeze (j : I) (z : Other j → X) (bit : X → Q → Bool)
    (T : Tree (I × Q)) (g : (X → Bool) → ℝ) :
    (∑ u : (T.freeze j z bit).Leaf,
      g (fun x => accepts (fun q b => bit x q == b) _ u)) =
    ∑ t : T.Leaf, if T.accepts (outside j z bit) t then
      g (fun x => T.accepts (inside j bit x) t) else 0 := by
  induction T generalizing g with
  | stop =>
    change (∑ _ : Unit, g (fun _ => true)) = ∑ _ : Unit, g (fun _ => true)
    rfl
  | ask p l r il ir =>
    obtain ⟨i, q⟩ := p
    by_cases h : i = j
    · subst i
      rw [freeze, dif_pos rfl]
      simp only [sum_ask, accepts, outside, inside, ↓reduceDIte, ↓reduceIte,
        Bool.true_and]
      exact congrArg₂ (· + ·)
        (il (fun p => g (fun x => (bit x q == false) && p x)))
        (ir (fun p => g (fun x => (bit x q == true) && p x)))
    · rw [freeze, dif_neg h]
      cases hb : bit (z ⟨i, h⟩) q
      · rw [if_neg (by simp)]
        simp [h, hb, sum_ask, accepts, outside, inside, il]
      · rw [if_pos rfl]
        simp [h, hb, sum_ask, accepts, outside, inside, ir]

theorem sum_block_work [Fintype I] (T : Tree (I × Q)) (a : I × Q → Bool) :
    (∑ j : I, T.work a (fun q => if q.1 = j then 1 else 0)) = T.probes a := by
  unfold probes
  induction T with
  | stop => simp [work]
  | ask p l r il ir =>
    cases h : a p <;> simp [work, h, sum_add_distrib, il, ir]

/-- A path satisfies a conjunction of tests iff it satisfies each test. -/
theorem accepts_all {K : Type} (p : Q → Bool → Bool) (ps : K → Q → Bool → Bool)
    (h : ∀ q b, p q b = true ↔ ∀ k, ps k q b = true) (T : Tree Q) (t : T.Leaf) :
    T.accepts p t = true ↔ ∀ k, T.accepts (ps k) t = true := by
  induction T with
  | stop => simp [accepts]
  | ask q l r il ir =>
    cases t <;> simp only [accepts, Bool.and_eq_true, h, il, ir, forall_and]

theorem outside_iff (j : I) (z : Other j → X) (bit : X → Q → Bool)
    (T : Tree (I × Q)) (t : T.Leaf) :
    T.accepts (outside j z bit) t = true ↔
      ∀ k : Other j, T.accepts (inside k.val bit (z k)) t = true := by
  apply accepts_all _ (fun k : Other j => inside k.val bit (z k))
  rintro ⟨i, q⟩ b
  by_cases h : i = j
  · subst i
    refine ⟨fun _ k => ?_, fun _ => by simp [outside]⟩
    simp [inside, Ne.symm k.property]
  · constructor
    · rintro hx ⟨k, hk⟩
      by_cases e : i = k
      · subst k
        simpa [inside, outside, h] using hx
      · simp [inside, e]
    · intro hx
      simpa [outside, inside, h] using hx ⟨i, h⟩

theorem run_iff_inside (v : I → X) (bit : X → Q → Bool) (T : Tree (I × Q))
    (t : T.Leaf) :
    T.run (answers bit v) = t ↔ ∀ j : I, T.accepts (inside j bit (v j)) t = true := by
  rw [← accepts_run]
  apply accepts_all _ (fun j => inside j bit (v j))
  rintro ⟨i, q⟩ b
  constructor
  · intro h j
    by_cases e : i = j
    · subst j
      simpa [answers, inside] using h
    · simp [inside, e]
  · intro h
    simpa [answers, inside] using h i

end Tree

open Tree

/-- Finite sums are unnormalized. This permits impossible transcripts and
separates algebraic identities from hypotheses needed for inequalities. -/
def mass [Fintype X] (w : X → ℝ) (p : X → Bool) : ℝ :=
  ∑ x, if p x then w x else 0

def product [Fintype I] (w : I → X → ℝ) (v : I → X) : ℝ := ∏ i, w i (v i)

variable [Fintype X]

def cost (w : X → ℝ) (bit : X → Q → Bool) (T : Tree Q) : ℝ :=
  ∑ x, w x * T.probes (bit x)

def terminal (w : X → ℝ) (bit : X → Q → Bool) (T : Tree Q) (t : T.Leaf) : ℝ :=
  mass w (fun x => T.accepts (fun q b => bit x q == b) t)

open scoped Classical in
theorem terminal_eq (w : X → ℝ) (bit : X → Q → Bool) (T : Tree Q) (t : T.Leaf) :
    terminal w bit T t = ∑ x, if T.run (bit x) = t then w x else 0 := by
  simp [terminal, mass, accepts_run]

variable [Fintype I] [DecidableEq I]

/-- Rectangle probabilities for arbitrary finite blocks, with no divisions. -/
theorem mass_product (w : I → X → ℝ) (P : (I → X) → Bool) (p : I → X → Bool)
    (h : ∀ v, P v = true ↔ ∀ i, p i (v i) = true) :
    mass (product w) P = ∏ i, mass (w i) (p i) := by
  unfold mass product
  rw [Fintype.prod_sum (κ := fun _ : I => X) (fun i x => if p i x then w i x else 0)]
  apply sum_congr rfl
  intro v _
  by_cases hv : P v = true
  · rw [if_pos hv]
    exact prod_congr rfl (fun i _ => (if_pos ((h v).mp hv i)).symm)
  · rw [if_neg hv]
    obtain ⟨i, hi⟩ := not_forall.mp (mt (h v).mpr hv)
    symm
    apply prod_eq_zero (mem_univ i)
    exact if_neg hi

def localMass (w : X → ℝ) (bit : X → Q → Bool) (T : Tree (I × Q))
    (t : T.Leaf) (j : I) : ℝ :=
  mass w (fun x => T.accepts (inside j bit x) t)

theorem terminal_product (w : I → X → ℝ) (bit : X → Q → Bool) (T : Tree (I × Q))
    (t : T.Leaf) :
    terminal (product w) (answers bit) T t = ∏ j, localMass (w j) bit T t j := by
  apply mass_product w _ (fun j x => T.accepts (inside j bit x) t)
  intro v
  exact (accepts_run _ _ _).trans (run_iff_inside v bit T t)

def siblings (w : I → X → ℝ) (j : I) (k : Other j) := w k.val

theorem outside_mass (w : I → X → ℝ) (bit : X → Q → Bool) (T : Tree (I × Q))
    (t : T.Leaf) (j : I) :
    mass (product (siblings w j)) (fun z => T.accepts (outside j z bit) t) =
      ∏ k : Other j, localMass (w k.val) bit T t k.val := by
  apply mass_product (siblings w j) _ (fun k x => T.accepts (inside k.val bit x) t)
  exact fun z => outside_iff j z bit T t

theorem split_weight (w : I → X → ℝ) (v : I → X) (j : I) :
    product w v = w j (v j) * product (siblings w j) (fun k => v k.val) := by
  unfold product siblings
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i = j)]
  apply congrArg (fun a : ℝ => a * product (siblings w j) (fun k => v k.val))
  letI : Fintype {i : I // i = j} := Subtype.fintype (fun i => i = j)
  exact Fintype.prod_eq_single (f := fun k : {i : I // i = j} => w k.val (v k.val))
    ⟨j, rfl⟩ (fun k hk => (hk (Subtype.ext k.property)).elim)

/-- Split the physical product by a bijection, before invoking a child bound. -/
theorem cost_one_block (w : I → X → ℝ) (bit : X → Q → Bool) (T : Tree (I × Q))
    (j : I) :
    (∑ v, product w v * T.work (answers bit v) (fun q => if q.1 = j then 1 else 0)) =
      ∑ z, product (siblings w j) z * cost (w j) bit (T.freeze j z bit) := by
  let g := fun u : X × (Other j → X) =>
    product (siblings w j) u.2 * (w j u.1 * (T.freeze j u.2 bit).probes (bit u.1))
  calc
    _ = ∑ u, g u := by
      apply Fintype.sum_equiv (Equiv.funSplitAt j X)
      intro v
      change _ = product (siblings w j) (fun k => v k.val) *
        (w j (v j) * (T.freeze j (fun k => v k.val) bit).probes (bit (v j)))
      rw [probes_freeze, split_weight w v j, mul_comm (w j (v j)), mul_assoc]
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [cost, mul_sum, g]

theorem cost_split (w : I → X → ℝ) (bit : X → Q → Bool) (T : Tree (I × Q)) :
    cost (product w) (answers bit) T =
      ∑ j, ∑ z, product (siblings w j) z * cost (w j) bit (T.freeze j z bit) := by
  simp_rw [← cost_one_block w bit T]
  rw [sum_comm]
  simp only [cost, ← mul_sum, sum_block_work]

/-- The score is applied once to each pair of terminal masses. -/
def score (F : ℝ → ℝ → ℝ) (w u : X → ℝ) (bit : X → Q → Bool) (T : Tree Q) : ℝ :=
  ∑ t : T.Leaf, F (terminal w bit T t) (terminal u bit T t)

/-- The inductive premise on one child, for *all* deterministic partial trees. -/
def Paid (scale : ℝ) (F : ℝ → ℝ → ℝ) (w u : X → ℝ) (bit : X → Q → Bool) : Prop :=
  ∀ S : Tree Q, scale * score F w u bit S ≤ cost w bit S

def charge (F : ℝ → ℝ → ℝ) (w u : I → X → ℝ) (bit : X → Q → Bool)
    (T : Tree (I × Q)) (t : T.Leaf) (j : I) : ℝ :=
  F (localMass (w j) bit T t j) (localMass (u j) bit T t j) *
    ∏ k : Other j, localMass (w k.val) bit T t k.val

/-- The same outside vector is used on both sides. Neither normalization
nor a support condition on the opposite-side measure is required. -/
theorem score_one_block (F : ℝ → ℝ → ℝ) (w u : I → X → ℝ) (bit : X → Q → Bool)
    (T : Tree (I × Q)) (j : I) :
    (∑ z, product (siblings w j) z * score F (w j) (u j) bit (T.freeze j z bit)) =
      ∑ t : T.Leaf, charge F w u bit T t j := by
  let g := fun p => F (mass (w j) p) (mass (u j) p)
  calc
    _ = ∑ z, product (siblings w j) z *
        ∑ t : T.Leaf, if T.accepts (outside j z bit) t then
          g (fun x => T.accepts (inside j bit x) t) else 0 := by
      apply sum_congr rfl
      intro z _
      exact congrArg (product (siblings w j) z * ·) (sum_freeze j z bit T g)
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [charge, ← outside_mass w bit T t j, mul_comm, mass, sum_mul]
      apply sum_congr rfl
      intro z _
      cases h : T.accepts (outside j z bit) t <;> simp [h, g, localMass]

/-- Pay for one block by applying the premise separately at every physical
choice of the siblings. Only the actual siblings' weights need a sign. -/
theorem paid_one_block (scale : ℝ) (F : ℝ → ℝ → ℝ) (w u : I → X → ℝ)
    (bit : X → Q → Bool) (T : Tree (I × Q)) (j : I)
    (hw : ∀ k : Other j, ∀ x, 0 ≤ w k.val x)
    (ih : Paid scale F (w j) (u j) bit) :
    scale * (∑ t : T.Leaf, charge F w u bit T t j) ≤
      ∑ z, product (siblings w j) z * cost (w j) bit (T.freeze j z bit) := by
  rw [← score_one_block, mul_sum]
  apply sum_le_sum
  intro z _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ih (T.freeze j z bit))
    (prod_nonneg (fun k _ => hw k (z k)))

/-- Product transfer for any finite number of arbitrarily interleaved blocks.
No shape restriction on the score function, e.g. convexity, is used. -/
theorem paid_product (scale : ℝ) (F : ℝ → ℝ → ℝ) (w u : I → X → ℝ)
    (bit : X → Q → Bool) (T : Tree (I × Q)) (hw : ∀ j x, 0 ≤ w j x)
    (ih : ∀ j, Paid scale F (w j) (u j) bit) :
    scale * (∑ t : T.Leaf, ∑ j, charge F w u bit T t j) ≤
      cost (product w) (answers bit) T := by
  rw [cost_split, sum_comm, mul_sum]
  exact sum_le_sum (fun j _ =>
    paid_one_block scale F w u bit T j (fun k => hw k.val) (ih j))

namespace Ternary

abbrev J := Fin 3

/-- Conditional on the parent value b, r is the unique minority position. -/
def side (b : Bool) (r j : J) : Bool := if j = r then !b else b

def mean (f : J → ℝ) : ℝ := (1 / 3 : ℝ) * ∑ r, f r

def H (a b : ℝ) : ℝ :=
  3 / 5 * max (b - a) 0 + 2 / 5 * max (a - 4 / 3 * b) 0

/-- Block weights for one minority placement, before mixing over placements. -/
def given (μ : Bool → X → ℝ) (b : Bool) (r j : J) := μ (side b r j)

def parent (μ : Bool → X → ℝ) (b : Bool) (v : J → X) : ℝ :=
  mean (fun r => product (given μ b r) v)

def likelihood (μ : Bool → X → ℝ) (bit : X → Q → Bool)
    (T : Tree (J × Q)) (t : T.Leaf) (j : J) (b : Bool) :=
  localMass (μ b) bit T t j

def M (b : Bool) (l : J → Bool → ℝ) : ℝ :=
  mean (fun r => ∏ j, l j (side b r j))

/-- For b = false the sum is over 100, 010 and 001. The two outside
factors refer to the actual side, including in the comparison term. -/
def Bside (b : Bool) (l : J → Bool → ℝ) : ℝ :=
  mean (fun r => ∑ j, H (l j (side b r j)) (l j (!side b r j)) *
    ∏ k : Other j, l k.val (side b r k.val))

def B := Bside false

theorem mean_sum {A : Type} [Fintype A] (f : A → J → ℝ) :
    (∑ x, mean (f x)) = mean (fun r => ∑ x, f x r) := by
  unfold mean
  rw [← mul_sum, sum_comm]

theorem cost_parent (μ : Bool → X → ℝ) (b : Bool) (bit : X → Q → Bool)
    (T : Tree (J × Q)) :
    cost (parent μ b) (answers bit) T =
      mean (fun r => cost (product (given μ b r)) (answers bit) T) := by
  unfold cost parent mean
  simp only [mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]

theorem terminal_parent (μ : Bool → X → ℝ) (b : Bool) (bit : X → Q → Bool)
    (T : Tree (J × Q)) (t : T.Leaf) :
    terminal (parent μ b) (answers bit) T t = M b (likelihood μ bit T t) := by
  calc
    _ = mean (fun r => terminal (product (given μ b r)) (answers bit) T t) := by
      unfold terminal mass
      rw [← mean_sum (fun v r => if T.accepts (fun q a => answers bit v q == a) t
        then product (given μ b r) v else 0)]
      apply sum_congr rfl
      intro v _
      split <;> simp [parent, mean]
    _ = _ := by simp only [terminal_product, M, likelihood, given]

/-- Both sides transfer directly, without appealing to a symmetry argument. -/
theorem paid_parent (μ : Bool → X → ℝ) (bit : X → Q → Bool) (scale : ℝ)
    (hμ : ∀ b x, 0 ≤ μ b x)
    (ih : ∀ a : Bool, Paid scale H (μ a) (μ (!a)) bit)
    (b : Bool) (T : Tree (J × Q)) :
    scale * (∑ t : T.Leaf, Bside b (likelihood μ bit T t)) ≤
      cost (parent μ b) (answers bit) T := by
  rw [cost_parent]
  unfold Bside
  rw [mean_sum (fun t r => ∑ j,
    H (likelihood μ bit T t j (side b r j)) (likelihood μ bit T t j (!side b r j)) *
      ∏ k : Other j, likelihood μ bit T t k.val (side b r k.val))]
  unfold mean
  rw [mul_left_comm, mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro r _
  exact paid_product scale H (given μ b r) (fun j => μ (!side b r j)) bit T
    (fun j => hμ _) (fun j => ih _)

/-- The interleaving inequality immediately after (2) for parent side zero.
Here h is the height of the children. -/
theorem paid_zero (μ : Bool → X → ℝ) (bit : X → Q → Bool) (h : ℕ)
    (hμ : ∀ b x, 0 ≤ μ b x)
    (ih : ∀ a : Bool, Paid ((131 / 50 : ℝ) ^ h) H (μ a) (μ (!a)) bit)
    (T : Tree (J × Q)) :
    (131 / 50 : ℝ) ^ h * (∑ t : T.Leaf, B (likelihood μ bit T t)) ≤
      cost (parent μ false) (answers bit) T :=
  paid_parent μ bit _ hμ ih false T

/-! ## Physical recursive instance -/

def point (a x : Bool) : ℝ := if x = a then 1 else 0

/-- Height zero has one bit. At each next level addresses acquire one
ternary index and the physical input contains three independent slots. -/
def Address : ℕ → Type
  | 0 => Unit
  | h + 1 => J × Address h

def Input : ℕ → Type
  | 0 => Bool
  | h + 1 => J → Input h

instance inputs : (h : ℕ) → Fintype (Input h)
  | 0 => inferInstanceAs (Fintype Bool)
  | h + 1 =>
      letI := inputs h
      inferInstanceAs (Fintype (J → Input h))

def probe : (h : ℕ) → Input h → Address h → Bool
  | 0 => fun x _ => x
  | h + 1 => answers (probe h)

def pack : (h : ℕ) → (Address h → Bool) → Input h
  | 0 => fun f => f ()
  | h + 1 => fun f j => pack h (fun q => f (j, q))

theorem probe_pack (h : ℕ) (f : Address h → Bool) : probe h (pack h f) = f := by
  induction h with
  | zero =>
    funext q
    cases q
    rfl
  | succ h ih =>
    funext p
    obtain ⟨j, q⟩ := p
    exact congrFun (ih (fun a => f (j, a))) q

theorem pack_probe (h : ℕ) (x : Input h) : pack h (probe h x) = x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    funext j
    exact ih (x j)

def law : (h : ℕ) → Bool → Input h → ℝ
  | 0 => point
  | h + 1 => parent (law h)

theorem law_nonneg (h : ℕ) (b : Bool) (x : Input h) : 0 ≤ law h b x := by
  induction h generalizing b with
  | zero =>
    change 0 ≤ point b x
    unfold point
    split <;> norm_num
  | succ h ih =>
    change 0 ≤ parent (law h) b x
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (sum_nonneg (fun r _ => prod_nonneg (fun j _ => ih _ (x j))))

theorem law_total (h : ℕ) (b : Bool) : ∑ x, law h b x = 1 := by
  induction h generalizing b with
  | zero =>
    change ∑ x, point b x = 1
    simp [point]
  | succ h ih =>
    change ∑ x, parent (law h) b x = 1
    have hw (r : J) : ∑ x, product (given (law h) b r) x = 1 := by
      rw [show (∑ x, product (given (law h) b r) x) =
        ∏ j, ∑ a, given (law h) b r j a from
          (Fintype.prod_sum (κ := fun _ : J => Input h) (given (law h) b r)).symm]
      simp [given, ih]
    unfold parent
    rw [mean_sum (fun x r => product (given (law h) b r) x)]
    norm_num [mean, hw, J]

/-- Actual gate evaluation, independent of the construction of the weights. -/
def majority (a : J → Bool) : Bool :=
  if a 0 then a 1 || a 2 else a 1 && a 2

def value : (h : ℕ) → Input h → Bool
  | 0 => fun x => x
  | h + 1 => fun x => majority (fun j => value h (x j))

theorem majority_side : ∀ (b : Bool) (r : J), majority (side b r) = b := by decide

/-- The generated input is supported on the intended side at every height. -/
theorem law_support (h : ℕ) (b : Bool) (x : Input h) (hx : law h b x ≠ 0) :
    value h x = b := by
  induction h generalizing b with
  | zero =>
    change point b x ≠ 0 at hx
    change x = b
    by_contra hn
    exact hx (if_neg hn)
  | succ h ih =>
    obtain ⟨r, hr⟩ : ∃ r, product (given (law h) b r) x ≠ 0 := by
      by_contra he
      apply hx
      change parent (law h) b x = 0
      unfold parent mean
      apply mul_eq_zero_of_right
      exact sum_eq_zero (fun r _ => by_contra (fun hn => he ⟨r, hn⟩))
    have e : (fun j => value h (x j)) = side b r := by
      funext j
      apply ih
      intro hn
      apply hr
      apply prod_eq_zero (mem_univ j)
      exact hn
    exact (congrArg majority e).trans (majority_side b r)

theorem mass_point (a : Bool) (p : Bool → Bool) :
    mass (point a) p = if p a then 1 else 0 := by
  unfold mass point
  rw [sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

open scoped Classical in
theorem terminal_point (a : Bool) (bit : Bool → Q → Bool) (T : Tree Q) (t : T.Leaf) :
    terminal (point a) bit T t = if T.run (bit a) = t then 1 else 0 := by
  simp [terminal, mass_point, accepts_run]

open scoped Classical in
/-- Two point inputs earn one unit iff their full transcripts differ. -/
theorem score_point (a b : Bool) (bit : Bool → Q → Bool) (T : Tree Q) :
    score H (point a) (point b) bit T =
      if T.run (bit a) = T.run (bit b) then 0 else 1 := by
  unfold score
  simp_rw [terminal_point]
  by_cases h : T.run (bit a) = T.run (bit b)
  · rw [if_pos h]
    apply sum_eq_zero
    intro t _
    rw [h]
    split <;> norm_num [H, max_def]
  · rw [if_neg h]
    calc
      _ = ∑ t : T.Leaf, ((if T.run (bit a) = t then (2 : ℝ) / 5 else 0) +
              (if T.run (bit b) = t then (3 : ℝ) / 5 else 0)) := by
        apply sum_congr rfl
        intro t _
        by_cases ha : T.run (bit a) = t
        · have hb : T.run (bit b) ≠ t := fun e => h (ha.trans e.symm)
          norm_num [ha, hb, H, max_def]
        · by_cases hb : T.run (bit b) = t <;> norm_num [ha, hb, H, max_def]
      _ = 1 := by rw [sum_add_distrib]; norm_num

theorem probes_nonneg (a : Q → Bool) (T : Tree Q) : 0 ≤ T.probes a := by
  unfold probes
  induction T with
  | stop => exact le_rfl
  | ask q l r il ir =>
    rw [work]
    exact add_nonneg zero_le_one (by split <;> assumption)

theorem point_paid (a b : Bool) (bit : Bool → Q → Bool) :
    Paid 1 H (point a) (point b) bit := by
  intro T
  have hc : cost (point a) bit T = T.probes (bit a) := by
    simp [cost, point, ite_mul]
  rw [hc, one_mul, score_point]
  split
  · exact probes_nonneg _ _
  · rename_i h
    cases T with
    | stop => exact (h rfl).elim
    | ask q l r =>
      rw [probes, work]
      apply le_add_of_nonneg_right
      split
      · exact probes_nonneg _ _
      · exact probes_nonneg _ _

/-- A concrete instance of (2) at child height h. -/
def Invariant (h : ℕ) : Prop :=
  ∀ a : Bool, Paid ((131 / 50 : ℝ) ^ h) H (law h a) (law h (!a)) (probe h)

theorem invariant_zero : Invariant 0 := by
  intro a
  rw [pow_zero]
  exact point_paid a (!a) (probe 0)

theorem interleaving (h : ℕ) (ih : Invariant h) (T : Tree (J × Address h)) :
    (131 / 50 : ℝ) ^ h * (∑ t : T.Leaf, B (likelihood (law h) (probe h) T t)) ≤
      cost (law (h+1) false) (probe (h+1)) T :=
  paid_zero (law h) (probe h) h (law_nonneg h) ih T

/-- Unconditional first application, with the child premise discharged. -/
theorem first_transfer (T : Tree (J × Unit)) :
    (∑ t : T.Leaf, B (likelihood point (fun x _ => x) T t)) ≤
      cost (law 1 false) (probe 1) T := by
  have h := interleaving 0 invariant_zero T
  rw [pow_zero, one_mul] at h
  exact h

/-! ## A zero-mass leaf can still incur a charge -/

namespace Example

/-- Stop on the first one, or after seeing three zeros. -/
def firstOne : Tree (J × Unit) :=
  ask (0, ()) (ask (1, ()) (ask (2, ()) stop stop) stop) stop

def zeros : firstOne.Leaf := Sum.inl (Sum.inl (Sum.inl ()))

def zeroRow (_ : J) (b : Bool) : ℝ := if b then 0 else 1

theorem zeros_likelihood :
    likelihood point (fun x _ => x) firstOne zeros = zeroRow := by
  funext j b
  unfold likelihood localMass
  rw [mass_point]
  have casesJ : ∀ i : J, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases casesJ j with rfl | rfl | rfl <;> cases b <;> rfl

theorem zeros_M (b : Bool) : M b zeroRow = 0 := by
  unfold M mean
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro r _
  obtain ⟨j, hj⟩ : ∃ j, side b r j = true := by
    cases b
    · exact ⟨r, by simp [side]⟩
    · by_cases h : (0 : J) = r
      · subst r
        exact ⟨1, by decide⟩
      · exact ⟨0, by simp [side, h]⟩
  apply prod_eq_zero (mem_univ j)
  simp [zeroRow, hj]

theorem zeros_B : B zeroRow = 3 / 5 := by
  have placement (r : J) :
      (∑ j, H (zeroRow j (side false r j)) (zeroRow j (!side false r j)) *
        ∏ k : Other j, zeroRow k.val (side false r k.val)) = 3 / 5 := by
    rw [sum_eq_single r]
    · have outsideOne : (∏ k : Other r, zeroRow k.val (side false r k.val)) = 1 :=
        prod_eq_one (fun k _ => by simp [zeroRow, side, k.property])
      rw [outsideOne]
      norm_num [H, zeroRow, side, max_def]
    · intro j _ hj
      apply mul_eq_zero_of_right
      apply prod_eq_zero (mem_univ (⟨r, Ne.symm hj⟩ : Other j))
      simp [zeroRow, side]
    · simp
  unfold B Bside mean
  simp_rw [placement]
  norm_num [J]

/-- Neither parent law reaches this terminal. Nevertheless the opposite
local input contributes at each of the three minority placements. -/
theorem null_leaf_charge :
    (∀ b, terminal (law 1 b) (probe 1) firstOne zeros = 0) ∧
    B (likelihood (law 0) (probe 0) firstOne zeros) = 3 / 5 := by
  constructor
  · intro b
    change terminal (parent point b) (answers (fun x _ => x)) firstOne zeros = 0
    rw [terminal_parent, zeros_likelihood, zeros_M]
  · change B (likelihood point (fun x _ => x) firstOne zeros) = 3 / 5
    rw [zeros_likelihood, zeros_B]

end Example

end Ternary
end M3Paid

#print axioms M3Paid.Tree.run_freeze_iff
#print axioms M3Paid.Tree.sum_freeze
#print axioms M3Paid.cost_split
#print axioms M3Paid.score_one_block
#print axioms M3Paid.paid_product
#print axioms M3Paid.Ternary.terminal_parent
#print axioms M3Paid.Ternary.paid_zero
#print axioms M3Paid.Ternary.law_total
#print axioms M3Paid.Ternary.law_support
#print axioms M3Paid.Ternary.invariant_zero
#print axioms M3Paid.Ternary.interleaving
#print axioms M3Paid.Ternary.first_transfer
#print axioms M3Paid.Ternary.Example.null_leaf_charge
