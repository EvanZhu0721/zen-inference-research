import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Partial query trees and integer Bellman certificates

A certificate bounds the price of every finite deterministic tree. The input
laws are arbitrary natural weights of equal positive total mass. Queries can
repeat. The cost is defined by the event of ever asking, the leaf law by
the pushforward along the complete answer transcript.
-/

open Finset
open scoped BigOperators

namespace PRBell

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Word (ι : Type) := ι → Bool
abbrev Region (ι : Type) := Finset (Word ι)
abbrev Cube (ι : Type) := ι → Option Bool

inductive Tree (ι : Type)
  | stop
  | ask (j : ι) (left right : Tree ι)

open Tree

/-- Distinct paths stay distinct, even if their output labels would agree. -/
def trace : Tree ι → Word ι → List Bool
  | stop, _ => []
  | ask j l r, x => x j :: (if x j then trace r x else trace l x)

def asked : Tree ι → Word ι → ι → Bool
  | stop, _, _ => false
  | ask j l r, x, i => if i = j then true else if x j then asked r x i else asked l x i

/-- Two inputs differing only at i have the same first-access event. -/
theorem asked_congr (D : Tree ι) (i : ι) {x y : Word ι}
    (h : ∀ j, j ≠ i → x j = y j) : asked D x i = asked D y i := by
  induction D with
  | stop => rfl
  | ask j l r hl hr =>
    by_cases e : i = j
    · simp [asked, e]
    · rw [asked, asked, h j (Ne.symm e)]
      cases y j <;> simp [hl, hr]

/-- Canonical representatives x have x i = false. -/
def mate (i : ι) (x : Word ι) : Word ι := Function.update x i true

theorem asked_mate (D : Tree ι) (i : ι) (x : Word ι) :
    asked D x i = asked D (mate i x) i :=
  asked_congr D i fun j h => by simp [mate, h]

/-- The representative for any assignment of the other bits exists uniquely. -/
theorem unique_base (i : ι) (y : Word ι) :
    ∃! x : Word ι, x i = false ∧ ∀ j, j ≠ i → x j = y j := by
  refine ⟨Function.update y i false, ⟨by simp, fun j h => by simp [h]⟩, ?_⟩
  intro x hx
  funext j
  by_cases e : j = i
  · subst j
    simpa using hx.1
  · simp [e, hx.2 j e]

def cut (S : Region ι) (i : ι) (b : Bool) : Region ι :=
  S.filter fun x => x i = b

def both (S : Region ι) (i : ι) (x : Word ι) : Prop :=
  x i = false ∧ x ∈ S ∧ mate i x ∈ S

instance (S : Region ι) (i : ι) (x : Word ι) : Decidable (both S i x) := by
  unfold both
  infer_instance

/-- Equation (7), at the integer scale, with one oriented edge per pair. -/
def toll (q : ι → Word ι → ℕ) (S : Region ι) (i : ι) : ℕ :=
  ∑ x, if both S i x then q i x else 0

/-- The global event definition, restricted to pairs wholly inside S. -/
def spent (q : ι → Word ι → ℕ) (D : Tree ι) (S : Region ι) : ℕ :=
  ∑ i, ∑ x, if both S i x ∧ asked D x i then q i x else 0

/-- An edge is separated now, or it follows exactly one answer branch.
This is a pointwise identity, independent of the prices and the laws. -/
theorem pair_split (D₀ D₁ : Tree ι) (S : Region ι) (j i : ι) (x : Word ι) (w : ℕ) :
    (if both S i x ∧ asked (ask j D₀ D₁) x i then w else 0) =
      (if i = j then (if both S i x then w else 0) else 0) +
      (if both (cut S j false) i x ∧ asked D₀ x i then w else 0) +
      (if both (cut S j true) i x ∧ asked D₁ x i then w else 0) := by
  by_cases e : i = j
  · subst j
    cases h : x i <;> simp [both, cut, mate, asked, h]
  · have h : mate i x j = x j := by simp [mate, Ne.symm e]
    cases a : x j <;> simp [asked, both, cut, e, h, a]

theorem spent_ask (q : ι → Word ι → ℕ) (j : ι) (l r : Tree ι) (S : Region ι) :
    spent q (ask j l r) S =
      toll q S j + spent q l (cut S j false) + spent q r (cut S j true) := by
  unfold spent
  simp_rw [pair_split, Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel, toll]

/-- The actual sequence of node charges, with no reference to "ever". -/
def paid (q : ι → Word ι → ℕ) : Tree ι → Region ι → ℕ
  | stop, _ => 0
  | ask j l r, S => toll q S j + paid q l (cut S j false) + paid q r (cut S j true)

theorem paid_eq_spent (q : ι → Word ι → ℕ) (D : Tree ι) (S : Region ι) :
    paid q D S = spent q D S := by
  induction D generalizing S with
  | stop => simp [paid, spent, asked]
  | ask j l r hl hr => rw [paid, spent_ask, hl, hr]

/-! ## Subcubes and legal actions -/

def root (ι : Type) : Cube ι := fun _ => none

def words (c : Cube ι) : Region ι :=
  univ.filter fun x => ∀ i, c i = none ∨ c i = some (x i)

def child (c : Cube ι) (i : ι) (b : Bool) : Cube ι :=
  Function.update c i (some b)

@[simp] theorem words_root : words (root ι) = univ := by
  ext x
  simp [words, root]

theorem free_pair {c : Cube ι} {i : ι} (hi : c i = none) (x : Word ι) :
    mate i x ∈ words c ↔ x ∈ words c := by
  simp only [words, mem_filter, mem_univ, true_and]
  apply forall_congr'
  intro j
  by_cases e : j = i
  · subst j
    simp [hi]
  · simp [mate, e]

theorem toll_free (q : ι → Word ι → ℕ) {c : Cube ι} {i : ι} (hi : c i = none) :
    toll q (words c) i = ∑ x ∈ words c, if x i = false then q i x else 0 := by
  rw [toll, words, sum_filter]
  apply sum_congr rfl
  intro x _
  have h := free_pair hi x
  simp only [words, mem_filter, mem_univ, true_and] at h
  simp only [both, mem_filter, mem_univ, true_and, h, and_self]
  cases x i <;> simp

theorem cut_free {c : Cube ι} {i : ι} (hi : c i = none) (b : Bool) :
    cut (words c) i b = words (child c i b) := by
  ext x
  simp only [cut, words, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, hx⟩ j
    by_cases e : j = i
    · subst j
      simp [child, hx]
    · simpa [child, e] using h j
  · intro h
    constructor
    · intro j
      by_cases e : j = i
      · exact Or.inl (e.symm ▸ hi)
      · simpa [child, e] using h j
    · simpa [child, eq_comm] using h i

theorem fixed_bit {c : Cube ι} {i : ι} {a : Bool} (hi : c i = some a)
    {x : Word ι} (hx : x ∈ words c) : x i = a := by
  have h := (mem_filter.mp hx).2 i
  simpa [hi, eq_comm] using h

theorem cut_fixed {c : Cube ι} {i : ι} {a : Bool} (hi : c i = some a) (b : Bool) :
    cut (words c) i b = if a = b then words c else ∅ := by
  ext x
  by_cases hx : x ∈ words c
  · split <;> rename_i h <;> simp [cut, hx, fixed_bit hi hx, h]
  · split <;> simp [cut, hx]

theorem toll_fixed (q : ι → Word ι → ℕ) {c : Cube ι} {i : ι} {a : Bool}
    (hi : c i = some a) : toll q (words c) i = 0 := by
  apply sum_eq_zero
  intro x _
  apply if_neg
  rintro ⟨hx, h, h'⟩
  have e := (fixed_bit hi h).trans (fixed_bit hi h').symm
  simp [hx, mate] at e

/-! ## Pushforward masses and unweighted overlap -/

def leaves : Tree ι → Finset (List Bool)
  | stop => {[]}
  | ask _ l r => (leaves l).image (List.cons false) ∪ (leaves r).image (List.cons true)

theorem trace_mem (D : Tree ι) (x : Word ι) : trace D x ∈ leaves D := by
  induction D with
  | stop => simp [trace, leaves]
  | ask j l r hl hr =>
    cases h : x j <;> simp [trace, leaves, h, hl, hr]

def mass (m : Word ι → ℕ) (S : Region ι) : ℕ := ∑ x ∈ S, m x

def leafMass (m : Word ι → ℕ) (D : Tree ι) (S : Region ι) (t : List Bool) : ℕ :=
  ∑ x ∈ S, if trace D x = t then m x else 0

theorem leafMass_total (m : Word ι → ℕ) (D : Tree ι) (S : Region ι) :
    ∑ t ∈ leaves D, leafMass m D S t = mass m S := by
  unfold leafMass mass
  rw [sum_comm]
  simp [trace_mem]

theorem leafMass_left (m : Word ι → ℕ) (j : ι) (l r : Tree ι)
    (S : Region ι) (t : List Bool) :
    leafMass m (ask j l r) S (false :: t) = leafMass m l (cut S j false) t := by
  unfold leafMass cut
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  cases h : x j <;> simp [trace, h]

theorem leafMass_right (m : Word ι → ℕ) (j : ι) (l r : Tree ι)
    (S : Region ι) (t : List Bool) :
    leafMass m (ask j l r) S (true :: t) = leafMass m r (cut S j true) t := by
  unfold leafMass cut
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  cases h : x j <;> simp [trace, h]

structure Laws (ι : Type) [Fintype ι] [DecidableEq ι] where
  m₀ : Word ι → ℕ
  m₁ : Word ι → ℕ
  Z : ℕ
  pos : 0 < Z
  total₀ : mass m₀ univ = Z
  total₁ : mass m₁ univ = Z

variable (P : Laws ι)

def common (S : Region ι) : ℕ := min (mass P.m₀ S) (mass P.m₁ S)

def overlap (D : Tree ι) (S : Region ι) : ℕ :=
  ∑ t ∈ leaves D, min (leafMass P.m₀ D S t) (leafMass P.m₁ D S t)

theorem overlap_stop (S : Region ι) : overlap P stop S = common P S := by
  simp [overlap, common, leaves, leafMass, mass, trace]

/-- Putting prior factors inside the minimum fails even for immediate stop. -/
theorem weighted_stop_lt (p : ℝ) :
    min ((1-p) * P.Z) (p * P.Z) < (overlap P stop univ : ℝ) := by
  rw [overlap_stop, common, P.total₀, P.total₁, min_self]
  have hz : (0 : ℝ) < P.Z := by exact_mod_cast P.pos
  rw [min_lt_iff]
  by_cases h : p * P.Z < (P.Z : ℝ)
  · exact Or.inr h
  · exact Or.inl (by linarith)

theorem overlap_ask (j : ι) (l r : Tree ι) (S : Region ι) :
    overlap P (ask j l r) S =
      overlap P l (cut S j false) + overlap P r (cut S j true) := by
  have h : Disjoint ((leaves l).image (List.cons false))
      ((leaves r).image (List.cons true)) := by
    simp [Finset.disjoint_left]
  rw [overlap, leaves, sum_union h, sum_image, sum_image]
  · simp only [leafMass_left, leafMass_right, overlap]
  · intro x _ y _ e
    simpa using e
  · intro x _ y _ e
    simpa using e

noncomputable section

def leafProb (m : Word ι → ℕ) (D : Tree ι) (t : List Bool) : ℝ :=
  (leafMass m D univ t : ℝ) / P.Z

theorem leafProb_total (m : Word ι → ℕ) (h : mass m univ = P.Z) (D : Tree ι) :
    ∑ t ∈ leaves D, leafProb P m D t = 1 := by
  have hz : (P.Z : ℝ) ≠ 0 := by exact_mod_cast P.pos.ne'
  simp only [leafProb, ← sum_div, ← Nat.cast_sum, leafMass_total, h, div_self hz]

/-- Half of the l¹ distance between the two conditional leaf laws. -/
def tv (D : Tree ι) : ℝ :=
  (∑ t ∈ leaves D, |leafProb P P.m₀ D t - leafProb P P.m₁ D t|) / 2

private theorem point_overlap (a b : ℕ) (z : ℝ) (hz : 0 < z) :
    z * |(a : ℝ) / z - b / z| + 2 * (min a b : ℕ) = (a : ℝ) + b := by
  rw [← sub_div, abs_div, abs_of_pos hz, mul_div_cancel₀ _ hz.ne', Nat.cast_min]
  rcases le_total (a : ℝ) b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem overlap_tv (D : Tree ι) :
    (overlap P D univ : ℝ) = P.Z * (1 - tv P D) := by
  have hz : (0 : ℝ) < P.Z := by exact_mod_cast P.pos
  have h := sum_congr (s₁ := leaves D) rfl (fun t _ =>
    point_overlap (leafMass P.m₀ D univ t) (leafMass P.m₁ D univ t) P.Z hz)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib,
    ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, leafMass_total, leafMass_total,
    P.total₀, P.total₁] at h
  unfold overlap tv leafProb
  linarith only [h]

end

/-! ## The integer certificate

Any subsolution is enough. No minimizer, division, or comparison of
optimal trees is required. Values need only be supplied on subcubes.
-/

structure Certificate (q : ι → Word ι → ℕ) (d : ℕ) (B : Cube ι → ℕ) : Prop where
  stop_le : ∀ c, B c ≤ d * common P (words c)
  ask_le : ∀ c j, c j = none →
    B c ≤ toll q (words c) j + B (child c j false) + B (child c j true)
  initial : d * P.Z ≤ B (root ι)

variable {P} {q : ι → Word ι → ℕ} {d : ℕ} {B : Cube ι → ℕ}

@[simp] theorem spent_empty (D : Tree ι) : spent q D ∅ = 0 := by
  simp [spent, both]

@[simp] theorem overlap_empty (D : Tree ι) : overlap P D ∅ = 0 := by
  simp [overlap, leafMass]

theorem Certificate.bound (h : Certificate P q d B) (D : Tree ι) (c : Cube ι) :
    B c ≤ spent q D (words c) + d * overlap P D (words c) := by
  induction D generalizing c with
  | stop => simpa [spent, asked, overlap_stop] using h.stop_le c
  | ask j l r hl hr =>
    rw [spent_ask, overlap_ask, Nat.mul_add]
    cases e : c j with
    | none =>
      rw [cut_free e, cut_free e]
      have hq := h.ask_le c j e
      have h₀ := hl (child c j false)
      have h₁ := hr (child c j true)
      omega
    | some a =>
      rw [toll_fixed q e, cut_fixed e, cut_fixed e]
      cases a
      · simpa using hl c
      · simpa using hr c

theorem Certificate.root_bound (h : Certificate P q d B) (D : Tree ι) :
    d * P.Z ≤ spent q D univ + d * overlap P D univ := by
  simpa only [words_root] using le_trans h.initial (h.bound D (root ι))

theorem Certificate.tv_bound (h : Certificate P q d B) (D : Tree ι) :
    (d : ℝ) * P.Z * tv P D ≤ spent q D univ := by
  have hr : (d : ℝ) * P.Z ≤ spent q D univ + (d : ℝ) * overlap P D univ := by
    exact_mod_cast h.root_bound D
  rw [overlap_tv] at hr
  linarith only [hr]

/-! ## Exact meaning of the minimum in (8)

The preceding soundness proof works for lower bounds. For comparison,
a true optimum exists even among trees with arbitrarily many repeats.
Its first action can always be taken to be stop or a fresh query.
-/

section Optimality

variable (P : Laws ι) (q : ι → Word ι → ℕ) (d : ℕ)

def objective (c : Cube ι) (D : Tree ι) : ℕ :=
  spent q D (words c) + d * overlap P D (words c)

def alternatives (V : Cube ι → ℕ) (c : Cube ι) : Set ℕ :=
  {n | n = d * common P (words c) ∨ ∃ i, c i = none ∧
    n = toll q (words c) i + V (child c i false) + V (child c i true)}

theorem objective_free {c : Cube ι} {i : ι} (hi : c i = none) (l r : Tree ι) :
    objective P q d c (ask i l r) = toll q (words c) i +
      objective P q d (child c i false) l + objective P q d (child c i true) r := by
  unfold objective
  rw [spent_ask, overlap_ask, cut_free hi, cut_free hi, Nat.mul_add]
  omega

theorem objective_fixed {c : Cube ι} {i : ι} {a : Bool} (hi : c i = some a)
    (l r : Tree ι) :
    objective P q d c (ask i l r) = objective P q d c (if a then r else l) := by
  unfold objective
  rw [spent_ask, overlap_ask, toll_fixed q hi, cut_fixed hi, cut_fixed hi]
  cases a <;> simp

set_option maxHeartbeats 600000 in
theorem bellman_minimum :
    ∃ V : Cube ι → ℕ, (∀ c, IsLeast (Set.range (objective P q d c)) (V c)) ∧
      (∀ c, IsLeast (alternatives P q d V c) (V c)) := by
  classical
  have ex (c : Cube ι) : ∃ n, n ∈ Set.range (objective P q d c) :=
    ⟨_, stop, rfl⟩
  let V := fun c => Nat.find (ex c)
  have att (c : Cube ι) : ∃ D, objective P q d c D = V c := Nat.find_spec (ex c)
  have lb (c : Cube ι) (D : Tree ι) : V c ≤ objective P q d c D :=
    Nat.find_min' (ex c) ⟨D, rfl⟩
  have step (c : Cube ι) : V c ∈ lowerBounds (alternatives P q d V c) := by
    rintro n (rfl | ⟨i, hi, rfl⟩)
    · simpa [objective, spent, asked, overlap_stop] using lb c stop
    · obtain ⟨l, hl⟩ := att (child c i false)
      obtain ⟨r, hr⟩ := att (child c i true)
      simpa only [objective_free P q d hi, hl, hr] using lb c (ask i l r)
  refine ⟨V, ?_, ?_⟩
  · intro c
    refine ⟨att c, ?_⟩
    rintro _ ⟨D, rfl⟩
    exact lb c D
  · intro c
    refine ⟨?_, step c⟩
    obtain ⟨D, hD⟩ := att c
    induction D with
    | stop =>
      exact Or.inl (by simpa [objective, spent, asked, overlap_stop] using hD.symm)
    | ask i l r hl hr =>
      cases hi : c i with
      | some a =>
        rw [objective_fixed P q d hi] at hD
        cases a
        · exact hl hD
        · exact hr hD
      | none =>
        refine Or.inr ⟨i, hi, le_antisymm (step c (Or.inr ⟨i, hi, rfl⟩)) ?_⟩
        refine le_trans ?_ hD.le
        rw [objective_free P q d hi]
        exact Nat.add_le_add (Nat.add_le_add_left (lb _ l) _) (lb _ r)

/-- At integer scale the local certificate is also necessary. -/
theorem certificate_iff :
    (∃ V, Certificate P q d V) ↔
      ∀ D, d * P.Z ≤ spent q D univ + d * overlap P D univ := by
  constructor
  · rintro ⟨V, hV⟩
    exact hV.root_bound
  · intro h
    obtain ⟨V, opt, step⟩ := bellman_minimum P q d
    refine ⟨V, fun c => (step c).2 (Or.inl rfl),
      fun c i hi => (step c).2 (Or.inr ⟨i, hi, rfl⟩), ?_⟩
    obtain ⟨D, hD⟩ := (opt (root ι)).1
    rw [← hD]
    simpa only [objective, words_root] using h D

end Optimality

/-! ## The real cost in equation (5) -/

noncomputable section

variable (P : Laws ι)

/-- Mixture of the two normalized conditional input laws. -/
def mix (p : ℝ) (x : Word ι) : ℝ :=
  (1 - p) * (P.m₀ x / (P.Z : ℝ)) + p * (P.m₁ x / (P.Z : ℝ))

def J (F : ℝ → ℝ) (a b : ℝ) : ℝ := (a + b) * F (b / (a + b))

@[simp] theorem J_zero (F : ℝ → ℝ) : J F 0 0 = 0 := by simp [J]

theorem J_scale (F : ℝ → ℝ) (a b c : ℝ) :
    J F (c * a) (c * b) = c * J F a b := by
  by_cases hc : c = 0
  · simp [hc]
  · unfold J
    rw [← mul_add, mul_div_mul_left _ _ hc, mul_assoc]

/-- Each term uses both fully specified inputs, even at an internal node. -/
def cost (F : ℝ → ℝ) (p : ℝ) (D : Tree ι) : ℝ :=
  ∑ i, ∑ x : Word ι, if x i = false ∧ asked D x i then
    J F (mix P p x) (mix P p (mate i x)) else 0

/-- Local arithmetic on single pairs suffices to calibrate the whole tree. -/
theorem spent_scale {F : ℝ → ℝ} {p A : ℝ}
    (hq : ∀ i x, x i = false → (q i x : ℝ) =
      A * P.Z * J F (mix P p x) (mix P p (mate i x))) (D : Tree ι) :
    (spent q D univ : ℝ) = A * P.Z * cost P F p D := by
  simp only [spent, cost, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  by_cases hx : x i = false
  · simp [both, hx, hq i x hx, mul_ite]
  · simp [both, hx]

end

/-- Universal soundness at a fixed prior. Only local stop and edge prices
are calibrated. No premise depends on the tree being tested. -/
theorem Certificate.sound (h : Certificate P q d B) {F : ℝ → ℝ} {p K A : ℝ}
    (hA : 0 < A)
    (hd : (d : ℝ) = A * K * F p)
    (hq : ∀ i x, x i = false → (q i x : ℝ) =
      A * P.Z * J F (mix P p x) (mix P p (mate i x))) (D : Tree ι) :
    K * F p * tv P D ≤ cost P F p D := by
  have hz : (0 : ℝ) < P.Z := by exact_mod_cast P.pos
  have h' := h.tv_bound D
  rw [spent_scale P hq, hd] at h'
  apply le_of_mul_le_mul_left _ (mul_pos hA hz)
  convert h' using 1
  ring

/-! ## Clearing denominators

The mixture uses t/N, the proposed rate k/R. The integer pair price w
represents s times J on *integer* arguments. In particular w (N-t) t
represents N s F(t/N), including at the endpoints.
-/

def counts (P : Laws ι) (N t : ℕ) (x : Word ι) : ℕ :=
  (N - t) * P.m₀ x + t * P.m₁ x

def edgeUnits (P : Laws ι) (w : ℕ → ℕ → ℕ) (N R t : ℕ) (i : ι) (x : Word ι) : ℕ :=
  R * w (counts P N t x) (counts P N t (mate i x))

theorem counts_eq (P : Laws ι) {N t : ℕ} (hn : 0 < N) (ht : t ≤ N) (x : Word ι) :
    (counts P N t x : ℝ) = (N : ℝ) * P.Z * mix P (t / (N : ℝ)) x := by
  have hz : (P.Z : ℝ) ≠ 0 := by exact_mod_cast P.pos.ne'
  have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [counts, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht, mix]
  field_simp

theorem integer_sound {w : ℕ → ℕ → ℕ} {N R t k : ℕ} {s : ℝ} {F : ℝ → ℝ}
    (hn : 0 < N) (hr : 0 < R) (ht : t ≤ N) (hs : 0 < s)
    (hw : ∀ a b : ℕ, (w a b : ℝ) = s * J F a b)
    (h : Certificate P (edgeUnits P w N R t) (k * w (N-t) t) B) (D : Tree ι) :
    (k / (R : ℝ)) * F (t / (N : ℝ)) * tv P D ≤ cost P F (t / (N : ℝ)) D := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hr' : (0 : ℝ) < R := by exact_mod_cast hr
  apply h.sound (mul_pos (mul_pos hn' hr') hs)
  · rw [Nat.cast_mul, hw, J, Nat.cast_sub ht, sub_add_cancel]
    have := hr'.ne'
    field_simp
    ring
  · intro i x _
    rw [edgeUnits, Nat.cast_mul, hw, counts_eq P hn ht, counts_eq P hn ht, J_scale]
    ring

/-! ## The price used in the six recursive checks -/

namespace Table

/-- The five branches of price in krslb/check.py. The numerators are the
table ordinates, and x is measured on a grid with denominator 40. -/
def price (a b : ℕ) : ℕ :=
  let n := a + b
  let x := 40 * min a b
  if x ≤ 2*n then 60*95821*n + (60/2)*(97661-95821)*x
  else if x ≤ 5*n then 60*97661*n + (60/3)*(98648-97661)*(x-2*n)
  else if x ≤ 10*n then 60*98648*n + (60/5)*(99688-98648)*(x-5*n)
  else if x ≤ 14*n then 60*99688*n + (60/4)*(99941-99688)*(x-10*n)
  else 60*99941*n + (60/6)*(100000-99941)*(x-14*n)

/-- A second description avoids branch tests and truncated subtraction. -/
theorem price_min (a b : ℕ) :
    price a b =
      let n := a + b
      let x := 40 * min a b
      min (5749260*n + 55200*x)
        (min (5820180*n + 19740*x)
        (min (5856480*n + 12480*x)
        (min (5943330*n + 3795*x) (5988200*n + 590*x)))) := by
  dsimp only [price]
  split_ifs <;> omega

noncomputable section

def envelope (n x : ℝ) : ℝ :=
  min (5749260*n + 55200*x)
    (min (5820180*n + 19740*x)
    (min (5856480*n + 12480*x)
    (min (5943330*n + 3795*x) (5988200*n + 590*x))))

def profile (p : ℝ) : ℝ := envelope 1 (40 * min (1-p) p) / 6000000

/-- The reflected piecewise linear interpolation in section 4. -/
def interpolation (p : ℝ) : ℝ :=
  let x := 40 * min (1-p) p
  (if x ≤ 2 then 95821 + (97661-95821)*x/2
   else if x ≤ 5 then 97661 + (98648-97661)*(x-2)/3
   else if x ≤ 10 then 98648 + (99688-98648)*(x-5)/5
   else if x ≤ 14 then 99688 + (99941-99688)*(x-10)/4
   else 99941 + (100000-99941)*(x-14)/6) / 100000

private theorem discard_line {a b c : ℝ} (h : b ≤ a) :
    min a (min b c) = min b c :=
  min_eq_right ((min_le_left _ _).trans h)

theorem profile_eq_interpolation : profile = interpolation := by
  funext p
  dsimp only [profile, interpolation, envelope]
  generalize 40 * min (1-p) p = x
  split_ifs with h₂ h₅ h₁₀ h₁₄
  · rw [min_eq_left (le_min (by linarith)
      (le_min (by linarith) (le_min (by linarith) (by linarith))))]
    ring
  · rw [discard_line (by linarith),
      min_eq_left (le_min (by linarith) (le_min (by linarith) (by linarith)))]
    ring
  · rw [discard_line (by linarith), discard_line (by linarith),
      min_eq_left (by apply le_min <;> linarith)]
    ring
  · rw [discard_line (by linarith), discard_line (by linarith),
      discard_line (by linarith), min_eq_left (by linarith)]
    ring
  · rw [discard_line (by linarith), discard_line (by linarith),
      discard_line (by linarith), min_eq_right (by linarith)]
    ring

theorem envelope_scale (n x c : ℝ) (hc : 0 ≤ c) :
    c * envelope n x = envelope (c*n) (c*x) := by
  simp only [envelope, mul_min_of_nonneg _ _ hc]
  ring_nf

theorem envelope_J {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    envelope (a+b) (40 * min a b) = 6000000 * J profile a b := by
  by_cases hz : a + b = 0
  · have he : a = 0 := by linarith
    have hf : b = 0 := by linarith
    simp [he, hf, envelope]
  have h := add_nonneg ha hb
  have he : (a+b) * min (1 - b/(a+b)) (b/(a+b)) = min a b := by
    rw [mul_min_of_nonneg _ _ h, mul_sub, mul_one, mul_div_cancel₀ _ hz, add_sub_cancel_right]
  unfold J profile
  rw [mul_left_comm (6000000 : ℝ), mul_div_cancel₀ _ (by norm_num : (6000000 : ℝ) ≠ 0),
    envelope_scale _ _ _ h, mul_one, mul_left_comm (a+b), he]

theorem price_correct (a b : ℕ) : (price a b : ℝ) = 6000000 * J profile a b := by
  rw [← envelope_J (Nat.cast_nonneg a) (Nat.cast_nonneg b), price_min]
  simp only [envelope, Nat.cast_min, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]

/-- A witness at one knot, in the same integer units as the audit. -/
def Checked (P : Laws ι) (k t : ℕ) : Prop :=
  ∃ B, Certificate P (edgeUnits P price 40 10000 t) (k * price (40-t) t) B

theorem knot_sound {k t : ℕ} (ht : t ≤ 40) (h : Checked P k t) (D : Tree ι) :
    (k / (10000 : ℝ)) * profile (t / (40 : ℝ)) * tv P D ≤
      cost P profile (t / (40 : ℝ)) D := by
  obtain ⟨B, hB⟩ := h
  simpa only [Nat.cast_ofNat] using integer_sound (by decide) (by decide)
    ht (by norm_num) price_correct hB D


/-! ## Interpolation for a fixed tree -/

def blend (r x y : ℝ) : ℝ := (1-r)*x + r*y

private theorem blend_mono {r x y X Y : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : x ≤ X) (hy : y ≤ Y) : blend r x y ≤ blend r X Y :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr'))
    (mul_le_mul_of_nonneg_left hy hr)

private theorem blend_min {r x y X Y a b : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : blend r x y ≤ a) (h' : blend r X Y ≤ b) :
    blend r (min x X) (min y Y) ≤ min a b :=
  le_min ((blend_mono hr hr' (min_le_left _ _) (min_le_left _ _)).trans h)
    ((blend_mono hr hr' (min_le_right _ _) (min_le_right _ _)).trans h')

private theorem line_blend {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (a b c d u v : ℝ) (hv : 0 ≤ v) :
    blend r (u*(a+b) + v*(40 * min a b)) (u*(c+d) + v*(40 * min c d)) ≤
    u*(blend r a c + blend r b d) + v*(40 * min (blend r a c) (blend r b d)) := by
  have h : blend r (min a b) (min c d) ≤ min (blend r a c) (blend r b d) :=
    blend_min hr hr' le_rfl le_rfl
  have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (by norm_num : (0 : ℝ) ≤ 40)) hv
  unfold blend at *
  linarith only [h']

theorem J_blend {r a b c d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    blend r (J profile a b) (J profile c d) ≤
      J profile (blend r a c) (blend r b d) := by
  have h₀ : 0 ≤ blend r a c := by simpa [blend] using blend_mono hr hr' ha hc
  have h₁ : 0 ≤ blend r b d := by simpa [blend] using blend_mono hr hr' hb hd
  have scale (x y : ℝ) : 6000000 * blend r x y = blend r (6000000*x) (6000000*y) := by
    unfold blend
    ring
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 6000000)
  rw [scale, ← envelope_J ha hb, ← envelope_J hc hd, ← envelope_J h₀ h₁]
  unfold envelope
  repeat' first | apply blend_min hr hr' | apply line_blend hr hr' | norm_num

private theorem mix_nonneg (P : Laws ι) {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) (x : Word ι) :
    0 ≤ mix P p x := by
  unfold mix
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr h') (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (mul_nonneg h (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

private theorem mix_blend (P : Laws ι) (r p s : ℝ) (x : Word ι) :
    mix P (blend r p s) x = blend r (mix P p x) (mix P s x) := by
  unfold mix blend
  ring

private theorem blend_sum {α : Type} (S : Finset α) (r : ℝ) (f g : α → ℝ) :
    blend r (∑ i ∈ S, f i) (∑ i ∈ S, g i) = ∑ i ∈ S, blend r (f i) (g i) := by
  simp only [blend, mul_sum, sum_add_distrib]

theorem cost_blend (P : Laws ι) (D : Tree ι) {r p s : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    blend r (cost P profile p D) (cost P profile s D) ≤
      cost P profile (blend r p s) D := by
  unfold cost
  rw [blend_sum]
  apply sum_le_sum
  intro i _
  rw [blend_sum]
  apply sum_le_sum
  intro x _
  split
  · rw [mix_blend, mix_blend]
    exact J_blend hr hr' (mix_nonneg P hp hp' _) (mix_nonneg P hp hp' _)
      (mix_nonneg P hs hs' _) (mix_nonneg P hs hs' _)
  · simp [blend]

/-- Each supporting line is exact at the two knots of its interval. -/
private def line (u v p : ℝ) := (u + v*(40*p)) / 6000000

private theorem between {k l h : ℕ} (D : Tree ι) {p : ℝ} (u v : ℝ)
    (h₀ : Checked P k l) (h₁ : Checked P k h) (hlt : l < h) (hh : h ≤ 40)
    (hleft : (l : ℝ)/40 ≤ p) (hright : p ≤ (h : ℝ)/40)
    (upper : profile p ≤ line u v p)
    (eq₀ : profile (l / (40 : ℝ)) = line u v (l / (40 : ℝ)))
    (eq₁ : profile (h / (40 : ℝ)) = line u v (h / (40 : ℝ))) :
    (k / (10000 : ℝ)) * profile p * tv P D ≤ cost P profile p D := by
  have hl : l ≤ 40 := hlt.le.trans hh
  have e₀ := knot_sound hl h₀ D
  have e₁ := knot_sound hh h₁ D
  rw [eq₀] at e₀
  rw [eq₁] at e₁
  let a := (l : ℝ)/40
  let b := (h : ℝ)/40
  let r := (p-a)/(b-a)
  have hgap : 0 < b-a := sub_pos.mpr (div_lt_div_of_pos_right
    (by exact_mod_cast hlt) (by norm_num))
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hleft) hgap.le
  have hr' : r ≤ 1 := (div_le_one hgap).mpr (sub_le_sub_right hright a)
  have he : blend r a b = p := by
    have hmul : r*(b-a) = p-a := div_mul_cancel₀ _ hgap.ne'
    unfold blend
    linarith only [hmul]
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hb : b ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 40)).mpr (by exact_mod_cast hh)
  have hab := (sub_pos.mp hgap).le
  have hmix := (blend_mono hr hr' e₀ e₁).trans
    (cost_blend P D hr hr' ha (hab.trans hb) (ha.trans hab) hb)
  rw [he] at hmix
  have htv : 0 ≤ tv P D := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have hk : 0 ≤ (k / (10000 : ℝ)) := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper hk) htv).trans ?_
  refine le_trans (le_of_eq ?_) hmix
  rw [← he]
  dsimp only [line, blend, a, b]
  ring

/-- The six finite obligations still requiring witness tables. -/
structure Six (P : Laws ι) (k : ℕ) : Prop where
  at0 : Checked P k 0
  at2 : Checked P k 2
  at5 : Checked P k 5
  at10 : Checked P k 10
  at14 : Checked P k 14
  at20 : Checked P k 20

theorem half_sound {k : ℕ} (h : Six P k) (D : Tree ι) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    (k / (10000 : ℝ)) * profile p * tv P D ≤ cost P profile p D := by
  have he : profile p = envelope 1 (40*p) / 6000000 := by
    rw [profile, min_eq_right (by linarith : p ≤ 1-p)]
  rcases le_total p (2/40) with a | a
  case' inl => apply between D 5749260 55200 h.at0 h.at2
  case' inr =>
    rcases le_total p (5/40) with b | b
    case' inl => apply between D 5820180 19740 h.at2 h.at5
    case' inr =>
      rcases le_total p (10/40) with c | c
      case' inl => apply between D 5856480 12480 h.at5 h.at10
      case' inr =>
        rcases le_total p (14/40) with d | d
        case' inl => apply between D 5943330 3795 h.at10 h.at14
        case' inr => apply between D 5988200 590 h.at14 h.at20
  all_goals first
    | decide
    | (rw [he, line]; apply div_le_div_of_nonneg_right _ (by norm_num)
       simp [envelope, min_le_iff])
    | (norm_num [profile, line, envelope, min_def] <;> linarith)

/-! ## Reflection of inputs, query paths and pairs -/

def flipWord (x : Word ι) : Word ι := fun i => !(x i)

@[simp] theorem flip_twice (x : Word ι) : flipWord (flipWord x) = x := by
  funext i
  simp [flipWord]

def flipEquiv (ι : Type) : Word ι ≃ Word ι :=
  ⟨flipWord, flipWord, flip_twice, flip_twice⟩

def Reflected (P : Laws ι) : Prop := ∀ x, P.m₀ (flipWord x) = P.m₁ x

theorem Reflected.other (h : Reflected P) (x : Word ι) : P.m₁ (flipWord x) = P.m₀ x := by
  simpa using (h (flipWord x)).symm

def mirror : Tree ι → Tree ι
  | stop => stop
  | ask j l r => ask j (mirror r) (mirror l)

def flipPath (t : List Bool) : List Bool := t.map Bool.not

@[simp] theorem flipPath_twice (t : List Bool) : flipPath (flipPath t) = t := by
  induction t with
  | nil => rfl
  | cons b t h => simpa [flipPath] using congrArg (List.cons b) h

theorem trace_mirror (D : Tree ι) (x : Word ι) :
    trace (mirror D) (flipWord x) = flipPath (trace D x) := by
  induction D with
  | stop => rfl
  | ask j l r hl hr =>
    have h : flipWord x j = !(x j) := rfl
    cases e : x j <;> simp [trace, mirror, h, e, hl, hr, flipPath]

theorem asked_mirror (D : Tree ι) (x : Word ι) (i : ι) :
    asked (mirror D) (flipWord x) i = asked D x i := by
  induction D with
  | stop => rfl
  | ask j l r hl hr =>
    have h : flipWord x j = !(x j) := rfl
    cases e : x j <;> simp [asked, mirror, h, e, hl, hr]

theorem leaves_mirror (D : Tree ι) :
    leaves (mirror D) = (leaves D).image flipPath := by
  induction D with
  | stop => simp [mirror, leaves, flipPath]
  | ask j l r hl hr =>
    simp only [mirror, leaves, hl, hr, image_union, image_image]
    rw [union_comm]
    rfl

theorem leafMass_mirror (D : Tree ι) (t : List Bool) (m : Word ι → ℕ) :
    leafMass m (mirror D) univ (flipPath t) =
      leafMass (fun x => m (flipWord x)) D univ t := by
  unfold leafMass
  rw [← Equiv.sum_comp (flipEquiv ι)]
  apply sum_congr rfl
  intro x _
  have inj : Function.Injective flipPath := Function.LeftInverse.injective flipPath_twice
  simp only [flipEquiv, Equiv.coe_fn_mk, trace_mirror, inj.eq_iff]

theorem tv_mirror (h : Reflected P) (D : Tree ι) : tv P (mirror D) = tv P D := by
  have h₀ : (fun x => P.m₀ (flipWord x)) = P.m₁ := funext h
  have h₁ : (fun x => P.m₁ (flipWord x)) = P.m₀ := funext h.other
  have inj : Function.Injective flipPath := Function.LeftInverse.injective flipPath_twice
  unfold tv leafProb
  rw [leaves_mirror, sum_image (fun _ _ _ _ e => inj e)]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [leafMass_mirror, leafMass_mirror, h₀, h₁, abs_sub_comm]

/-- Flip the other coordinates and preserve the canonical orientation. -/
def flipOthers (i : ι) (x : Word ι) : Word ι :=
  fun j => if j = i then x j else !(x j)

theorem flipOthers_twice (i : ι) (x : Word ι) :
    flipOthers i (flipOthers i x) = x := by
  funext j
  by_cases e : j = i <;> simp [flipOthers, e]

def othersEquiv (i : ι) : Word ι ≃ Word ι :=
  ⟨flipOthers i, flipOthers i, flipOthers_twice i, flipOthers_twice i⟩

theorem flipOthers_base {i : ι} {x : Word ι} (hx : x i = false) :
    flipOthers i x = flipWord (mate i x) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [flipOthers, flipWord, mate, hx]
  · simp [flipOthers, flipWord, mate, e]

theorem flipOthers_mate {i : ι} {x : Word ι} (hx : x i = false) :
    mate i (flipOthers i x) = flipWord x := by
  funext j
  by_cases e : j = i
  · subst j
    simp [flipOthers, flipWord, mate, hx]
  · simp [flipOthers, flipWord, mate, e]

theorem mix_flip (h : Reflected P) (p : ℝ) (x : Word ι) :
    mix P (1-p) (flipWord x) = mix P p x := by
  rw [mix, mix, h x, h.other x]
  ring

theorem profile_flip (p : ℝ) : profile (1-p) = profile p := by
  rw [profile, profile, sub_sub_cancel, min_comm]

theorem J_swap (a b : ℝ) : J profile b a = J profile a b := by
  by_cases hz : a + b = 0
  · simp [J, add_comm b a, hz]
  have he : a / (a+b) = 1 - b / (a+b) := by
    rw [← div_self hz, ← sub_div, add_sub_cancel_right]
  rw [J, J, add_comm b a, he, profile_flip]

theorem cost_mirror (h : Reflected P) (p : ℝ) (D : Tree ι) :
    cost P profile (1-p) (mirror D) = cost P profile p D := by
  unfold cost
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (othersEquiv i)]
  apply sum_congr rfl
  intro x _
  have same : (othersEquiv i) x = flipOthers i x := rfl
  have hi : flipOthers i x i = x i := by simp [flipOthers]
  rw [same, hi]
  by_cases hx : x i = false
  · rw [flipOthers_mate hx, flipOthers_base hx, asked_mirror, ← asked_mate,
      mix_flip h, mix_flip h, J_swap]
  · simp [hx]

/-- The recursion inequality for all priors, conditional only on the
input symmetry and the six local integer certificates. -/
theorem all_priors {k : ℕ} (symm : Reflected P) (checks : Six P k)
    (D : Tree ι) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (k / (10000 : ℝ)) * profile p * tv P D ≤ cost P profile p D := by
  rcases le_total p (1/2) with h | h
  · exact half_sound checks D hp h
  · have hm := half_sound checks (mirror D) (sub_nonneg.mpr hp') (by linarith)
    rwa [profile_flip, tv_mirror symm, cost_mirror symm] at hm

/-- Direct interface to the six uncontracted checks. Each obligation
uses the original table ordinate u and the original integer stop factor. -/
def knots : List (ℕ × ℕ) :=
  [(0,95821), (2,97661), (5,98648), (10,99688), (14,99941), (20,100000)]

theorem recursion (symm : Reflected P)
    (witnesses : ∀ t u, (t,u) ∈ knots → ∃ B,
      Certificate P (edgeUnits P price 40 10000 t) (40 * 102438 * (60 * u)) B)
    (D : Tree ι) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (10.2438 : ℝ) * interpolation p * tv P D ≤ cost P interpolation p D := by
  rw [← profile_eq_interpolation]
  have checks : Six P 102438 := by
    have atKnot (t u : ℕ) (h : (t,u) ∈ knots)
        (e : 102438 * price (40-t) t = 40 * 102438 * (60 * u)) : Checked P 102438 t := by
      unfold Checked
      rw [e]
      exact witnesses t u h
    exact ⟨atKnot 0 95821 (by decide) (by decide),
      atKnot 2 97661 (by decide) (by decide),
      atKnot 5 98648 (by decide) (by decide),
      atKnot 10 99688 (by decide) (by decide),
      atKnot 14 99941 (by decide) (by decide),
      atKnot 20 100000 (by decide) (by decide)⟩
  have e : (10.2438 : ℝ) = (102438 : ℕ) / (10000 : ℝ) := by norm_num
  rw [e]
  exact all_priors symm checks D hp hp'

end
end Table
end PRBell

#print axioms PRBell.asked_congr
#print axioms PRBell.unique_base
#print axioms PRBell.free_pair
#print axioms PRBell.pair_split
#print axioms PRBell.paid_eq_spent
#print axioms PRBell.leafProb_total
#print axioms PRBell.overlap_tv
#print axioms PRBell.weighted_stop_lt
#print axioms PRBell.Certificate.bound
#print axioms PRBell.bellman_minimum
#print axioms PRBell.certificate_iff
#print axioms PRBell.Certificate.sound
#print axioms PRBell.integer_sound
#print axioms PRBell.Table.profile_eq_interpolation
#print axioms PRBell.Table.price_correct
#print axioms PRBell.Table.knot_sound
#print axioms PRBell.Table.cost_blend
#print axioms PRBell.Table.all_priors
#print axioms PRBell.Table.recursion
