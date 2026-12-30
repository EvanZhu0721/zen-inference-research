import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The minority child at height one

The input, the tie-breaking choice of a minority child, and an independent
randomized query tree are three distinct sources of randomness.
-/

noncomputable section
open Finset

namespace MinorityChild

/-- An internal node reads one bit. Its two subtrees follow answers 0 and 1. -/
inductive Tree (I : Type)
  | leaf (b : Bool)
  | ask (i : I) (lo hi : Tree I)

variable {I : Type} [DecidableEq I]

/-- Track distinct coordinates, even on trees with repeated tests. -/
def Tree.run : Tree I → (I → Bool) → Bool × Finset I
  | .leaf b, _ => (b, ∅)
  | .ask i lo hi, x =>
    let r := if x i then hi.run x else lo.run x
    (r.1, insert i r.2)

def Tree.Exact (t : Tree I) (f : (I → Bool) → Bool) : Prop :=
  ∀ x, (t.run x).1 = f x

theorem Tree.run_congr (t : Tree I) (x y : I → Bool)
    (h : ∀ i ∈ (t.run x).2, x i = y i) : t.run x = t.run y := by
  induction t with
  | leaf b => rfl
  | ask i lo hi ih₀ ih₁ =>
    have he : x i = y i := h i (by simp [Tree.run])
    simp only [Tree.run, ← he] at h ⊢
    cases hx : x i <;> simp only [hx, Bool.false_eq_true, if_false, if_true] at h ⊢
    · rw [ih₀ (fun j hj => h j (mem_insert_of_mem hj))]
    · rw [ih₁ (fun j hj => h j (mem_insert_of_mem hj))]

/-- If two inputs require different answers, their runs cannot agree on
every coordinate read on the first input. -/
theorem Tree.must_read (t : Tree I) {x y : I → Bool} (i : I)
    (same : ∀ j, j ≠ i → x j = y j)
    (diff : (t.run x).1 ≠ (t.run y).1) : i ∈ (t.run x).2 := by
  by_contra h
  exact diff (congrArg Prod.fst (t.run_congr x y fun j hj =>
    same j fun e => h (e ▸ hj)))

/-! ## Randomized trees

Only finite additivity is used. This permits arbitrary support on trees,
and handles a different probability-zero error set for each input.
-/

structure Law (Ω : Type) where
  prob : Set Ω → ℝ
  nonneg : ∀ s, 0 ≤ prob s
  total : prob Set.univ = 1
  add : ∀ s t, Disjoint s t → prob (s ∪ t) = prob s + prob t

namespace Law

variable {Ω : Type} (μ : Law Ω)

def point (a : Ω) : Law Ω := by
  classical
  refine ⟨fun s => if a ∈ s then 1 else 0, ?_, ?_, ?_⟩
  · intro s
    by_cases h : a ∈ s <;> simp [h]
  · simp
  · intro s t h
    by_cases hs : a ∈ s
    · have ht : a ∉ t := fun ha => Set.disjoint_left.mp h hs ha
      simp [hs, ht]
    · simp [hs]

theorem point_prob (a : Ω) (s : Set Ω) [Decidable (a ∈ s)] :
    (point a).prob s = if a ∈ s then 1 else 0 := by
  by_cases h : a ∈ s <;> simp [point, h]

theorem empty : μ.prob ∅ = 0 := by
  have h := μ.add ∅ ∅ (by simp)
  simpa using h.symm

theorem mono {s t : Set Ω} (h : s ⊆ t) : μ.prob s ≤ μ.prob t := by
  calc
    _ ≤ μ.prob s + μ.prob (t \ s) := le_add_of_nonneg_right (μ.nonneg _)
    _ = μ.prob t := by rw [← μ.add _ _ Set.disjoint_sdiff_right, Set.union_diff_cancel h]

theorem union_le (s t : Set Ω) : μ.prob (s ∪ t) ≤ μ.prob s + μ.prob t := by
  rw [← Set.union_diff_self, μ.add _ _ Set.disjoint_sdiff_right]
  exact add_le_add_left (μ.mono Set.diff_subset) _

/-- Push probabilities through any finite set of possible observations. -/
theorem prob_mem {A : Type} [DecidableEq A] (f : Ω → A) (s : Finset A) :
    μ.prob {a | f a ∈ s} = ∑ b ∈ s, μ.prob {a | f a = b} := by
  induction s using Finset.induction_on with
  | empty => simp [μ.empty]
  | @insert b s hb ih =>
    have disj : Disjoint {a | f a = b} {a | f a ∈ s} := by
      refine Set.disjoint_left.mpr fun a (ha : f a = b) (hs : f a ∈ s) => ?_
      exact hb (ha ▸ hs)
    rw [show {a | f a ∈ insert b s} = {a | f a = b} ∪ {a | f a ∈ s} by
          ext a; simp, μ.add _ _ disj, ih, sum_insert hb]

theorem hit_partition [Fintype I] (f : Ω → Finset I) (i : I) :
    μ.prob {a | i ∈ f a} =
      ∑ s : Finset I, μ.prob {a | f a = s} * (if i ∈ s then 1 else 0) := by
  simpa [sum_filter, mul_ite] using μ.prob_mem f (univ.filter fun s => i ∈ s)

/-- Sum of inclusion probabilities equals mean size after deleting j. -/
theorem expected_card_erase [Fintype I] (f : Ω → Finset I) (j : I) :
    ∑ i ∈ univ.erase j, μ.prob {a | i ∈ f a} =
      ∑ s : Finset I, μ.prob {a | f a = s} * (s.erase j).card := by
  simp_rw [μ.hit_partition f]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have h : (univ.erase j).filter (fun i => i ∈ s) = s.erase j := by
    ext i
    simp
  rw [← mul_sum, sum_boole, h]

end Law

def errorSet (f : (I → Bool) → Bool) (x : I → Bool) : Set (Tree I) :=
  {t | (t.run x).1 ≠ f x}

def ZeroError (μ : Law (Tree I)) (f : (I → Bool) → Bool) : Prop :=
  ∀ x, μ.prob (errorSet f x) = 0

theorem Tree.Exact.zeroError {t : Tree I} {f : (I → Bool) → Bool}
    (ht : t.Exact f) : ZeroError (Law.point t) f := by
  classical
  intro x
  rw [Law.point_prob]
  simp [errorSet, ht x]

def hit (μ : Law (Tree I)) (x : I → Bool) (i : I) : ℝ :=
  μ.prob {t | i ∈ (t.run x).2}

/-- A sensitive coordinate is queried with probability one. Only the
error guarantees at the two endpoints of the edge are needed. -/
theorem sensitive_hit {μ : Law (Tree I)} {f : (I → Bool) → Bool}
    (hμ : ZeroError μ f) {x y : I → Bool} (i : I)
    (same : ∀ j, j ≠ i → x j = y j) (diff : f x ≠ f y) : hit μ x i = 1 := by
  let Q : Set (Tree I) := {t | i ∈ (t.run x).2}
  have cover : Qᶜ ⊆ errorSet f x ∪ errorSet f y := by
    intro t ht
    by_contra hn
    simp only [errorSet, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
    exact ht (t.must_read i same (by rw [hn.1, hn.2]; exact diff))
  have hle := (μ.mono cover).trans (μ.union_le _ _)
  rw [hμ x, hμ y, add_zero] at hle
  have hzero := le_antisymm hle (μ.nonneg _)
  have h := μ.add Q Qᶜ disjoint_compl_right
  rw [Set.union_compl_self, μ.total, hzero, add_zero] at h
  exact h.symm

/-! ## The height-one gate and the two deterministic witnesses -/

inductive Child
  | first | second | third | fourth
  deriving DecidableEq, Fintype

open Child Tree

abbrev Row := Bool × Bool × Bool × Bool

def bits (x : Row) : Child → Bool
  | first => x.1
  | second => x.2.1
  | third => x.2.2.1
  | fourth => x.2.2.2

def row (x : Child → Bool) : Row := (x first, x second, x third, x fourth)

theorem bits_row (x : Child → Bool) : bits (row x) = x := by
  funext i
  cases i <;> rfl

theorem row_bits (x : Row) : row (bits x) = x := rfl

/-- Majority of the five votes, with the first bit voting twice. -/
def maj (x : Row) : Bool :=
  decide (3 ≤ 2 * x.1.toNat + x.2.1.toNat + x.2.2.1.toNat + x.2.2.2.toNat)

/-- On two misses there is still a live branch for the fourth bit. -/
def B : Tree Child :=
  ask first
    (ask second (leaf false)
      (ask third (leaf false) (ask fourth (leaf false) (leaf true))))
    (ask second
      (ask third (ask fourth (leaf false) (leaf true)) (leaf true))
      (leaf true))

/-- The second witness always asks 1, 3, 4, extending the two ambiguous
prefixes by a query to 2. -/
def T : Tree Child :=
  ask first
    (ask third (ask fourth (leaf false) (leaf false))
      (ask fourth (leaf false) (ask second (leaf false) (leaf true))))
    (ask third (ask fourth (ask second (leaf false) (leaf true)) (leaf true))
      (ask fourth (leaf true) (leaf true)))

theorem exact_rows (x : Row) :
    (B.run (bits x)).1 = maj x ∧ (T.run (bits x)).1 = maj x := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def gate (x : Child → Bool) : Bool := maj (row x)

theorem B_exact : B.Exact gate := by
  intro x
  simpa only [bits_row] using (exact_rows (row x)).1

theorem T_exact : T.Exact gate := by
  intro x
  simpa only [bits_row] using (exact_rows (row x)).2

/-- Every exact tree needs the fourth coordinate on both ambiguous
prefixes. This also checks B's stopping rule on the full cube. -/
theorem fourth_necessary (t : Tree Child) (ht : t.Exact gate) (a d : Bool) :
    fourth ∈ (t.run (bits (a, !a, !a, d))).2 := by
  apply t.must_read (y := bits (a, !a, !a, !d))
  · intro j hj
    cases j <;> first | rfl | exact (hj rfl).elim
  · rw [ht, ht]
    cases a <;> cases d <;> decide

theorem B_fourth_iff (x : Row) :
    fourth ∈ (B.run (bits x)).2 ↔ x.2.1 ≠ x.1 ∧ x.2.2.1 ≠ x.1 := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem T_second_iff (x : Row) :
    second ∈ (T.run (bits x)).2 ↔ x.2.2.1 ≠ x.1 ∧ x.2.2.2 ≠ x.1 := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ## Equation (14) and the uniform choice among minority children -/

def flip (x : Row) : Row := (!x.1, !x.2.1, !x.2.2.1, !x.2.2.2)

/-- Numerators with denominator 30 in the law conditional on output 0. -/
def zeroUnits : Row → ℕ
  | (true, false, false, false) => 12
  | (false, false, true, true)
  | (false, true, false, true)
  | (false, true, true, false) => 5
  | (false, false, false, true)
  | (false, false, true, false)
  | (false, true, false, false) => 1
  | _ => 0

def units (b : Bool) (x : Row) : ℕ := zeroUnits (if b then flip x else x)

def weight (x : Row) : ℕ := units false x + units true x

def minority (x : Row) : Finset Child := univ.filter fun j => bits x j ≠ maj x

/-- Integer counts out of 120. The later proof of joint_scaled checks
division exactly, including all zero-mass rows. -/
def tickets (x : Row) (j : Child) : ℕ :=
  if j ∈ minority x then 2 * weight x / (minority x).card else 0

theorem units_sum (b : Bool) : ∑ x, units b x = 30 := by cases b <;> decide

theorem tickets_column (j : Child) : ∑ x, tickets x j = if j = first then 48 else 24 := by
  cases j <;> decide

def bill (t : Tree Child) : ℕ :=
  ∑ x, ∑ j, tickets x j * (((t.run (bits x)).2).erase j).card

theorem B_bill : bill B = 318 := by decide
theorem T_bill : bill T = 332 := by decide

def conditional14 (b : Bool) (x : Row) : ℝ := (units b x : ℝ) / 30

def mass14 (x : Row) : ℝ := (conditional14 false x + conditional14 true x) / 2

/-- At a unanimous row the set is empty. The row has zero probability. -/
def joint (x : Row) (j : Child) : ℝ :=
  if j ∈ minority x then mass14 x / (minority x).card else 0

def agreements (x : Row) : ℕ :=
  (x.2.1 == x.1).toNat + (x.2.2.1 == x.1).toNat + (x.2.2.2 == x.1).toNat

def agreementUnits : ℕ → ℕ
  | 0 => 12
  | 1 => 5
  | 2 => 1
  | _ => 0

theorem units_by_output (b : Bool) (x : Row) :
    units b x = if maj x = b then agreementUnits (agreements x) else 0 := by
  rcases x with ⟨a, u, v, w⟩
  cases b <;> cases a <;> cases u <;> cases v <;> cases w <;> decide

theorem weight_agreements (x : Row) : weight x = agreementUnits (agreements x) := by
  simp only [weight, units_by_output]
  cases maj x <;> simp

theorem conditional14_total (b : Bool) : ∑ x, conditional14 b x = 1 := by
  unfold conditional14
  rw [← sum_div, ← Nat.cast_sum, units_sum]
  norm_num

theorem mass14_total : ∑ x, mass14 x = 1 := by
  unfold mass14
  rw [← sum_div, sum_add_distrib, conditional14_total, conditional14_total]
  norm_num

theorem mass14_scaled (x : Row) : mass14 x = (weight x : ℝ) / 60 := by
  simp only [mass14, conditional14, weight, Nat.cast_add]
  ring

theorem mass14_nonneg (x : Row) : 0 ≤ mass14 x := by
  rw [mass14_scaled]
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

/-- The fair output mixture really has the two prescribed conditional laws. -/
theorem output_slice (b : Bool) (x : Row) :
    (if maj x = b then mass14 x else 0) = conditional14 b x / 2 := by
  simp only [mass14, conditional14, units_by_output]
  cases b <;> cases maj x <;> norm_num

theorem output_fair (b : Bool) : ∑ x, (if maj x = b then mass14 x else 0) = 1 / 2 := by
  simp_rw [output_slice]
  rw [← sum_div, conditional14_total]

/-- Direct cross-check of the distribution of the number of agreements. -/
def classMass (k : ℕ) : ℝ := ∑ x ∈ univ.filter (fun x => agreements x = k), mass14 x

theorem agreement_profile :
    classMass 0 = 2 / 5 ∧ classMass 1 = 1 / 2 ∧
    classMass 2 = 1 / 10 ∧ classMass 3 = 0 := by
  let count (k : ℕ) := ∑ x ∈ univ.filter (fun x => agreements x = k), weight x
  have scale (k : ℕ) : classMass k = (count k : ℝ) / 60 := by
    simp only [classMass, count, mass14_scaled, Nat.cast_sum, sum_div]
  have totals : count 0 = 24 ∧ count 1 = 30 ∧ count 2 = 6 ∧ count 3 = 0 := by
    dsimp only [count]
    decide
  obtain ⟨h₀, h₁, h₂, h₃⟩ := totals
  norm_num [scale, h₀, h₁, h₂, h₃]

theorem tickets_exact (x : Row) (j : Child) :
    tickets x j * (minority x).card = if j ∈ minority x then 2 * weight x else 0 := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases j <;> decide

theorem tickets_row (x : Row) : ∑ j, tickets x j = 2 * weight x := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem joint_scaled (x : Row) (j : Child) : joint x j = (tickets x j : ℝ) / 120 := by
  unfold joint
  by_cases h : j ∈ minority x
  · rw [if_pos h, mass14_scaled]
    have hn : ((minority x).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_pos.mpr ⟨j, h⟩).ne'
    have ht := tickets_exact x j
    rw [if_pos h] at ht
    have hr : (tickets x j : ℝ) * (minority x).card = 2 * (weight x : ℝ) := by
      exact_mod_cast ht
    rw [div_eq_div_iff hn (by norm_num), hr]
    ring
  · simp [h, tickets]

theorem joint_nonneg (x : Row) (j : Child) : 0 ≤ joint x j := by
  rw [joint_scaled]
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem joint_row (x : Row) : ∑ j, joint x j = mass14 x := by
  simp_rw [joint_scaled]
  rw [← sum_div, ← Nat.cast_sum, tickets_row, mass14_scaled]
  push_cast
  ring

theorem joint_total : ∑ x, ∑ j, joint x j = 1 := by
  simp_rw [joint_row]
  exact mass14_total

def coefficient (j : Child) : ℝ := if j = first then 2 / 5 else 1 / 5

theorem joint_column (j : Child) : ∑ x, joint x j = coefficient j := by
  simp_rw [joint_scaled]
  rw [← sum_div, ← Nat.cast_sum, tickets_column]
  by_cases h : j = first <;> norm_num [coefficient, h]

theorem joint_column_pos (j : Child) : 0 < ∑ x, joint x j := by
  rw [joint_column]
  by_cases h : j = first <;> norm_num [coefficient, h]

/-! ## From conditional probabilities to counts

Here p x j is joint mass and q x i is the probability of reading i on x,
with the tree drawn independently of the input and of the minority choice.
At a fixed x the tree cannot observe j. No independence of i being read
and j being the minority is assumed.
-/

section Conditional

variable {X : Type} [Fintype X] [Fintype I]

def conditionalRead (p : X → I → ℝ) (q : X → I → ℝ) (i j : I) : ℝ :=
  (∑ x, p x j * q x i) / (∑ x, p x j)

/-- Weighting each conditional by its actual marginal removes the denominator.
The positivity hypotheses keep all the displayed conditionals defined. -/
theorem weighted_off_diagonal (p q : X → I → ℝ) (w : I → ℝ)
    (marg : ∀ j, ∑ x, p x j = w j) (pos : ∀ j, 0 < ∑ x, p x j) :
    (∑ j, w j * ∑ i ∈ univ.erase j, conditionalRead p q i j) =
      ∑ x, ∑ j, p x j * ∑ i ∈ univ.erase j, q x i := by
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← marg j, mul_sum]
  simp only [conditionalRead, mul_div_cancel₀ _ (pos j).ne']
  rw [sum_comm]
  simp only [mul_sum]

/-- The probability of an entire query set enters through its distribution
under μ. This identity holds for randomized strategies on arbitrary finite
input and coordinate spaces, including strategies with repeated queries. -/
theorem conditional_count {Ω : Type} (μ : Law Ω) (reads : Ω → X → Finset I)
    (p : X → I → ℝ) (w : I → ℝ)
    (marg : ∀ j, ∑ x, p x j = w j) (pos : ∀ j, 0 < ∑ x, p x j) :
    (∑ j, w j * ∑ i ∈ univ.erase j,
      conditionalRead p (fun x i => μ.prob {a | i ∈ reads a x}) i j) =
      ∑ x, ∑ j, p x j *
        ∑ s : Finset I, μ.prob {a | reads a x = s} * (s.erase j).card := by
  rw [weighted_off_diagonal p _ w marg pos]
  refine sum_congr rfl fun x _ => sum_congr rfl fun j _ => ?_
  rw [μ.expected_card_erase (fun a => reads a x) j]

end Conditional

abbrev Strategy := Law (Tree Child)

abbrev Outcome := Row × Child × Tree Child

/-- First draw (x, M) under the hard law, then draw the tree independently.
The tree itself receives only bit answers through Tree.run. -/
def experiment (μ : Strategy) : Law Outcome where
  prob s := ∑ x, ∑ j, joint x j * μ.prob {t | (x, j, t) ∈ s}
  nonneg _ := sum_nonneg fun x _ => sum_nonneg fun j _ =>
    mul_nonneg (joint_nonneg x j) (μ.nonneg _)
  total := by simpa [μ.total] using joint_total
  add s t h := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hd : Disjoint {u | (x, j, u) ∈ s} {u | (x, j, u) ∈ t} :=
      Set.disjoint_left.mpr fun _ hs ht => Set.disjoint_left.mp h hs ht
    rw [← mul_add, ← μ.add _ _ hd]
    rfl

def chosen (j : Child) : Set Outcome := {z | z.2.1 = j}

def queried (i : Child) : Set Outcome := {z | i ∈ (z.2.2.run (bits z.1)).2}

theorem experiment_slice (μ : Strategy) (j : Child) (s : Set Outcome) :
    (experiment μ).prob (chosen j ∩ s) =
      ∑ x, joint x j * μ.prob {t | (x, j, t) ∈ s} := by
  simp only [experiment]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single j]
  · simp [chosen]
  · intro k _ hk
    simp [chosen, hk, μ.empty]
  · simp

theorem chosen_mass (μ : Strategy) (j : Child) :
    (experiment μ).prob (chosen j) = ∑ x, joint x j := by
  simpa [μ.total] using experiment_slice μ j Set.univ

theorem chosen_pos (μ : Strategy) (j : Child) :
    0 < (experiment μ).prob (chosen j) := by
  rw [chosen_mass]
  exact joint_column_pos j

/-- At height one, E_B(v_i,v_j) conditions on j and counts whether the
leaf i was queried. The root is always on the minority path. -/
def E (μ : Strategy) (i j : Child) : ℝ :=
  (experiment μ).prob (chosen j ∩ queried i) / (experiment μ).prob (chosen j)

theorem E_ratio (μ : Strategy) (i j : Child) :
    E μ i j = conditionalRead joint (fun x i => hit μ (bits x) i) i j := by
  rw [E, experiment_slice, chosen_mass]
  rfl

/-- Equation (16) at h = ℓ = 1. The first child has a different coefficient. -/
def K16 (μ : Strategy) : ℝ :=
  (2 / 5) * (∑ i ∈ univ.erase first, E μ i first) +
  (1 / 5) * ∑ j ∈ univ.erase first, ∑ i ∈ univ.erase j, E μ i j

theorem K16_columns (μ : Strategy) :
    K16 μ = ∑ j, coefficient j * ∑ i ∈ univ.erase j, E μ i j := by
  rw [← add_sum_erase _ _ (mem_univ first)]
  unfold K16
  rw [mul_sum (univ.erase first) _ (1 / 5)]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j hj => ?_)
  rw [coefficient, if_neg (mem_erase.mp hj).1]

def visits (t : Tree Child) (x : Row) : Finset Child := (t.run (bits x)).2

theorem K16_count (μ : Strategy) :
    K16 μ = ∑ x, ∑ j, joint x j *
      ∑ s : Finset Child, μ.prob {t | visits t x = s} * (s.erase j).card := by
  rw [K16_columns]
  simp_rw [E_ratio]
  exact conditional_count μ visits joint coefficient joint_column joint_column_pos

theorem K16_point (t : Tree Child) :
    K16 (Law.point t) = ∑ x, ∑ j, joint x j * ((visits t x).erase j).card := by
  rw [K16_count]
  refine sum_congr rfl fun x _ => sum_congr rfl fun j _ => ?_
  have hp (s : Finset Child) :
      (Law.point t).prob {u | visits u x = s} = if visits t x = s then 1 else 0 :=
    Law.point_prob t _
  simp [hp, ite_mul]

theorem K16_bill (t : Tree Child) : K16 (Law.point t) = (bill t : ℝ) / 120 := by
  rw [K16_point]
  simp only [joint_scaled, bill, visits, Nat.cast_sum, Nat.cast_mul, sum_div, div_mul_eq_mul_div]

theorem B_value : K16 (Law.point B) = 53 / 20 := by
  rw [K16_bill, B_bill]
  norm_num

theorem T_value : K16 (Law.point T) = 83 / 30 := by
  rw [K16_bill, T_bill]
  norm_num

theorem K16_nonneg (μ : Strategy) : 0 ≤ K16 μ := by
  rw [K16_count]
  exact sum_nonneg fun x _ => sum_nonneg fun j _ =>
    mul_nonneg (joint_nonneg x j) (sum_nonneg fun s _ =>
      mul_nonneg (μ.nonneg _) (Nat.cast_nonneg _))

/-! ## The one-bit problem and the failed inequality -/

/-- At height zero the gate is the identity and the root is its sole leaf. -/
def identityBit (x : Unit → Bool) := x ()

abbrev BaseStrategy := Law (Tree Unit)

def J00 (μ : BaseStrategy) : ℝ :=
  (hit μ (fun _ => false) () + hit μ (fun _ => true) ()) / 2

theorem one_bit_must_read (t : Tree Unit) (ht : t.Exact identityBit) (x : Unit → Bool) :
    () ∈ (t.run x).2 := by
  apply t.must_read (y := fun _ => !(x ()))
  · exact fun j hj => (hj (Subsingleton.elim j ())).elim
  · rw [ht, ht]
    unfold identityBit
    cases x () <;> decide

theorem one_bit_hit (μ : BaseStrategy) (hμ : ZeroError μ identityBit) (x : Unit → Bool) :
    hit μ x () = 1 := by
  apply sensitive_hit hμ (y := fun _ => !(x ()))
  · exact fun j hj => (hj (Subsingleton.elim j ())).elim
  · unfold identityBit
    cases x () <;> decide

theorem J00_exact (μ : BaseStrategy) (hμ : ZeroError μ identityBit) : J00 μ = 1 := by
  unfold J00
  rw [one_bit_hit μ hμ, one_bit_hit μ hμ]
  norm_num

def readBit : Tree Unit := ask () (leaf false) (leaf true)

theorem readBit_exact : readBit.Exact identityBit := by
  intro x
  simp only [readBit, run, identityBit]
  cases x () <;> rfl

def baseCosts : Set ℝ := {v | ∃ μ : BaseStrategy, ZeroError μ identityBit ∧ J00 μ = v}

def gateCosts : Set ℝ := {v | ∃ μ : Strategy, ZeroError μ gate ∧ K16 μ = v}

theorem base_minimum : IsLeast baseCosts 1 := by
  have hr := readBit_exact.zeroError
  refine ⟨⟨Law.point readBit, hr, J00_exact _ hr⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (J00_exact μ hμ).ge

theorem B_attains : (53 / 20 : ℝ) ∈ gateCosts :=
  ⟨Law.point B, B_exact.zeroError, B_value⟩

theorem T_attains : (83 / 30 : ℝ) ∈ gateCosts :=
  ⟨Law.point T, T_exact.zeroError, T_value⟩

theorem base_inf : sInf baseCosts = 1 :=
  le_antisymm (csInf_le ⟨1, base_minimum.2⟩ base_minimum.1)
    (le_csInf ⟨1, base_minimum.1⟩ (fun _ h => base_minimum.2 h))

theorem gate_inf_upper : sInf gateCosts ≤ 53 / 20 := by
  refine csInf_le ⟨0, ?_⟩ B_attains
  rintro _ ⟨μ, _, rfl⟩
  exact K16_nonneg μ

theorem strict_gap : (53 / 20 : ℝ) < 3 := by norm_num

theorem compare_witnesses :
    K16 (Law.point B) < K16 (Law.point T) ∧ K16 (Law.point T) < 3 := by
  rw [B_value, T_value]
  norm_num

/-- This statement does not require an optimizer for K. -/
theorem minority_child_counterexample :
    sInf gateCosts ≤ 53 / 20 ∧ (53 / 20 : ℝ) < 3 * sInf baseCosts := by
  rw [base_inf, mul_one]
  exact ⟨gate_inf_upper, strict_gap⟩

/-- The same obstruction expressed with actual minima. -/
theorem no_minimum_inequality {k j : ℝ} (hk : IsLeast gateCosts k)
    (hj : IsLeast baseCosts j) : ¬ k ≥ 3 * j := by
  rw [hj.unique base_minimum, mul_one]
  exact not_le_of_gt (lt_of_le_of_lt (hk.2 B_attains) strict_gap)

/-- The one-bit identity forbids the cost required of the embedded tree
for witness B in the proposed equality (21). -/
theorem no_embedded_strategy :
    K16 (Law.point B) / 3 = 53 / 60 ∧
    ¬ ∃ μ : BaseStrategy, ZeroError μ identityBit ∧ J00 μ = K16 (Law.point B) / 3 := by
  rw [B_value]
  constructor
  · norm_num
  · rintro ⟨μ, hμ, he⟩
    rw [J00_exact _ hμ] at he
    norm_num at he

#print axioms MinorityChild.exact_rows
#print axioms MinorityChild.fourth_necessary
#print axioms MinorityChild.B_fourth_iff
#print axioms MinorityChild.T_second_iff
#print axioms MinorityChild.output_fair
#print axioms MinorityChild.agreement_profile
#print axioms MinorityChild.joint_row
#print axioms MinorityChild.joint_column
#print axioms MinorityChild.conditional_count
#print axioms MinorityChild.E_ratio
#print axioms MinorityChild.K16_count
#print axioms MinorityChild.K16_point
#print axioms MinorityChild.B_value
#print axioms MinorityChild.T_value
#print axioms MinorityChild.compare_witnesses
#print axioms MinorityChild.one_bit_must_read
#print axioms MinorityChild.J00_exact
#print axioms MinorityChild.B_attains
#print axioms MinorityChild.T_attains
#print axioms MinorityChild.minority_child_counterexample
#print axioms MinorityChild.no_minimum_inequality
#print axioms MinorityChild.no_embedded_strategy

end MinorityChild
