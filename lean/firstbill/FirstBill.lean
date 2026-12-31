import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice
import Mathlib.MeasureTheory.Measure.Typeclasses
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Paying for the first two distinct bit probes

A deterministic tree may query a coordinate repeatedly. Its observation on one
input records the output and a set of coordinates. Randomization is a common
distribution over the resulting tables on *all* inputs. Only tables realized by
trees are allowed. This keeps the sample space finite even without a depth cap.
-/

open Finset

namespace FirstBill

abbrev Input (I : Type) := I → Bool

inductive Tree (I : Type) where
  | leaf (out : Bool)
  | ask (i : I) (onFalse onTrue : Tree I)

variable {I : Type} [DecidableEq I]

/-- Each query inserts its index into a set, so a repeated query is free. -/
def Tree.run : Tree I → Input I → Bool × Finset I
  | .leaf b, _ => (b, ∅)
  | .ask i l r, x =>
      let u := if x i then r.run x else l.run x
      (u.1, insert i u.2)

/-- Agreement just on the visited positions suffices, even for adaptive queries. -/
theorem Tree.replay (t : Tree I) (x y : Input I)
    (h : ∀ i ∈ (t.run x).2, y i = x i) : t.run y = t.run x := by
  induction t with
  | leaf => rfl
  | ask i l r hl hr =>
      have hi := h i (by simp [Tree.run])
      cases hx : x i <;> simp only [Tree.run, hi, hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · rw [hl (fun j hj => h j (mem_insert_of_mem hj))]
      · rw [hr (fun j hj => h j (mem_insert_of_mem hj))]

/-- A possible complete table for one fixed private tape. -/
structure Profile (I : Type) [DecidableEq I] where
  run : Input I → Bool × Finset I
  realized : ∃ t : Tree I, t.run = run

def Tree.profile (t : Tree I) : Profile I := ⟨t.run, t, rfl⟩

namespace Profile

theorem replay (r : Profile I) (x y : Input I)
    (h : ∀ i ∈ (r.run x).2, y i = x i) : r.run y = r.run x := by
  obtain ⟨t, ht⟩ := r.realized
  rw [← ht] at h ⊢
  exact t.replay x y h

theorem empty_replay (r : Profile I) (x y : Input I) (h : (r.run x).2 = ∅) :
    r.run y = r.run x :=
  r.replay x y (by simp [h])

/-- The one-distinct-position event on x embeds in the same event on y.
In particular the answer is preserved and the image is disjoint from free stops. -/
theorem one_replay (r : Profile I) (x y : Input I) (i : I)
    (h : (r.run x).2 = {i}) (hi : y i = x i) : r.run y = r.run x := by
  apply r.replay
  simpa [h] using hi

def yes (r : Profile I) (x : Input I) : ℕ := (r.run x).1.toNat
def cost (r : Profile I) (x : Input I) : ℕ := (r.run x).2.card
def one (r : Profile I) (x : Input I) : ℕ := if r.cost x = 1 then 1 else 0
def free (r : Profile I) (x : Input I) : ℕ := if (r.run x).2 = ∅ then 1 else 0
def gift (r : Profile I) (x : Input I) : ℕ := if (r.run x).2 = ∅ then r.yes x else 0

theorem empty_iff (r : Profile I) (x y : Input I) :
    (r.run x).2 = ∅ ↔ (r.run y).2 = ∅ :=
  ⟨fun h => by rw [r.empty_replay x y h, h], fun h => by rw [r.empty_replay y x h, h]⟩

theorem free_eq (r : Profile I) (x y : Input I) : r.free x = r.free y := by
  simp only [free, r.empty_iff x y]

theorem gift_eq (r : Profile I) (x y : Input I) : r.gift x = r.gift y := by
  by_cases h : (r.run x).2 = ∅
  · simp only [gift, yes, r.empty_replay x y h]
  · simp [gift, h, mt (r.empty_iff x y).mpr h]

theorem gift_le_yes (r : Profile I) (x : Input I) : r.gift x ≤ r.yes x := by
  unfold gift
  split <;> simp

theorem gift_le_free (r : Profile I) (x : Input I) : r.gift x ≤ r.free x := by
  unfold gift free yes
  split <;> cases (r.run x).1 <;> decide

theorem free_add_yes (r : Profile I) (x : Input I) :
    r.free x + r.yes x ≤ 1 + r.gift x := by
  unfold gift free yes
  split <;> cases (r.run x).1 <;> decide

variable [Fintype I]

/-- Every path using one distinct position either answers no on x or
consumes a paid yes on the corresponding witness w i. -/
theorem one_cap (r : Profile I) (x : Input I) (w : I → Input I)
    (hw : ∀ i, w i i = x i) :
    r.one x + r.yes x ≤ 1 + ∑ i, (r.yes (w i) - r.gift (w i)) := by
  unfold one
  split
  · rename_i h1
    obtain ⟨i, hi⟩ := card_eq_one.mp h1
    have hr := r.one_replay x (w i) i hi (hw i)
    have hg : r.gift x = 0 := by simp [gift, hi]
    have he : r.yes (w i) - r.gift (w i) = r.yes x := by
      rw [r.gift_eq (w i) x, hg, Nat.sub_zero]
      simp only [yes, hr]
    have hs := single_le_sum (f := fun j => r.yes (w j) - r.gift (w j))
      (fun j _ => Nat.zero_le _) (mem_univ i)
    simp only [he] at hs
    omega
  · have hy : r.yes x ≤ 1 := by unfold yes; cases (r.run x).1 <;> decide
    omega

/-- For each coordinate i the witness w i need only agree with x at i.
On paid yes paths the first and second distinct probes cost two unless one
coordinate suffices. -/
theorem first_two (r : Profile I) (x : Input I) (w : I → Input I)
    (hw : ∀ i, w i i = x i) :
    2 * (r.yes x - r.gift x) ≤ r.cost x + ∑ i, (r.yes (w i) - r.gift (w i)) := by
  by_cases h0 : (r.run x).2 = ∅
  · simp [gift, h0]
  have hy : r.yes x ≤ 1 := by unfold yes; cases (r.run x).1 <;> decide
  by_cases h1 : r.cost x = 1
  · have hs := r.one_cap x w hw
    simp only [one, h1, ↓reduceIte] at hs
    omega
  · have hc : 2 ≤ r.cost x := (Nat.two_le_iff _).mpr
      ⟨fun h => h0 (card_eq_zero.mp h), h1⟩
    omega

end Profile

variable [Fintype I]

noncomputable instance : Fintype (Profile I) :=
  Fintype.ofInjective Profile.run (by
    rintro ⟨a, _⟩ ⟨b, _⟩ (h : a = b)
    cases h
    rfl)

/-- Masses of the table fibres of the private tape. There is no input argument. -/
structure Law (I : Type) [DecidableEq I] [Fintype I] where
  mass : Profile I → ℝ
  nonneg : ∀ r, 0 ≤ mass r
  total : ∑ r, mass r = 1

noncomputable section

namespace Law

def E (L : Law I) (f : Profile I → ℝ) : ℝ := ∑ r, L.mass r * f r

variable (L : Law I)

theorem E_const (c : ℝ) : L.E (fun _ => c) = c := by
  simp [E, ← sum_mul, L.total]

theorem E_add (f g : Profile I → ℝ) :
    L.E (fun r => f r + g r) = L.E f + L.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem E_sub (f g : Profile I → ℝ) :
    L.E (fun r => f r - g r) = L.E f - L.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem E_mul (c : ℝ) (f : Profile I → ℝ) :
    L.E (fun r => c * f r) = c * L.E f := by
  simp only [E, mul_sum, mul_left_comm c]

theorem E_sum (f : I → Profile I → ℝ) :
    L.E (fun r => ∑ i, f i r) = ∑ i, L.E (f i) := by
  simp only [E, mul_sum]
  exact sum_comm

theorem E_mono {f g : Profile I → ℝ} (h : ∀ r, f r ≤ g r) : L.E f ≤ L.E g :=
  sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (L.nonneg r)

def yes (x : Input I) := L.E fun r => (r.yes x : ℝ)
def cost (x : Input I) := L.E fun r => (r.cost x : ℝ)
def one (x : Input I) := L.E fun r => (r.one x : ℝ)
def free := L.E fun r => (r.free (fun _ => true) : ℝ)
def gift := L.E fun r => (r.gift (fun _ => true) : ℝ)

theorem free_at (x : Input I) : (L.E fun r => (r.free x : ℝ)) = L.free := by
  simp only [free, Profile.free_eq _ x (fun _ => true)]

theorem gift_at (x : Input I) : (L.E fun r => (r.gift x : ℝ)) = L.gift := by
  simp only [gift, Profile.gift_eq _ x (fun _ => true)]

theorem free_nonneg : 0 ≤ L.free :=
  sum_nonneg fun r _ => mul_nonneg (L.nonneg r) (Nat.cast_nonneg _)

theorem gift_le_yes (x : Input I) : L.gift ≤ L.yes x := by
  rw [← L.gift_at x]
  exact L.E_mono fun r => Nat.cast_le.mpr (r.gift_le_yes x)

/-- A single sure-yes row forces the entire mass of free stops to say yes. -/
theorem gift_eq_free (x : Input I) (hx : L.yes x = 1) : L.gift = L.free := by
  rw [← L.gift_at x, ← L.free_at x]
  apply le_antisymm (L.E_mono fun r => Nat.cast_le.mpr (r.gift_le_free x))
  have h : L.E (fun r => (r.free x : ℝ) + r.yes x) ≤
      L.E (fun r => 1 + (r.gift x : ℝ)) := by
    apply L.E_mono
    intro r
    exact_mod_cast r.free_add_yes x
  rw [L.E_add, L.E_add, L.E_const] at h
  unfold yes at hx
  linarith only [hx, h]

/-- With a sure-yes reference row the sum on the right bounds the entire
one-distinct-bit probability. The extra term allows for a general reference row. -/
theorem one_cap (x : Input I) (w : I → Input I) (hw : ∀ i, w i i = x i) :
    L.one x + L.yes x ≤ 1 + ∑ i, (L.yes (w i) - L.gift) := by
  have h : L.E (fun r => (r.one x : ℝ) + r.yes x) ≤
      L.E (fun r => 1 + ∑ i, ((r.yes (w i) : ℝ) - r.gift (w i))) := by
    apply L.E_mono
    intro r
    have ht := Nat.cast_le (α := ℝ) |>.mpr (r.one_cap x w hw)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_sub (r.gift_le_yes _)]
      using ht
  simpa only [L.E_add, L.E_const, L.E_sum, L.E_sub, L.gift_at, yes, one] using h

/-- First-two-probe bound for any finite number of bits and any target law.
It even applies if the reference row sometimes answers no. -/
theorem first_two (x : Input I) (w : I → Input I) (hw : ∀ i, w i i = x i) :
    2 * (L.yes x - L.gift) ≤ L.cost x + ∑ i, (L.yes (w i) - L.gift) := by
  have h : L.E (fun r => 2 * ((r.yes x : ℝ) - r.gift x)) ≤
      L.E (fun r => (r.cost x : ℝ) + ∑ i, ((r.yes (w i) : ℝ) - r.gift (w i))) := by
    apply L.E_mono
    intro r
    have ht := Nat.cast_le (α := ℝ) |>.mpr (r.first_two x w hw)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
      Nat.cast_sub (r.gift_le_yes _)] using ht
  simpa only [L.E_mul, L.E_sub, L.E_add, L.E_sum, L.gift_at, yes, cost] using h

/-- The maximum is outside the expectation. -/
def worst : ℝ := univ.sup' univ_nonempty L.cost

theorem cost_le_worst (x : Input I) : L.cost x ≤ L.worst :=
  le_sup' L.cost (mem_univ x)

theorem worst_le {b : ℝ} (h : ∀ x, L.cost x ≤ b) : L.worst ≤ b :=
  (sup'_le_iff _ _).mpr fun x _ => h x

end Law

/-! ## Passing from an arbitrary shared tape to the finite model -/

namespace Tape

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (t : Ω → Tree I)

/-- One event for each possible joint table of answers and visited sets. -/
def fibre (r : Profile I) : Set Ω := {ω | (t ω).profile = r}

variable (hm : ∀ r, MeasurableSet (fibre t r))

private theorem mass_sum (hm : ∀ r, MeasurableSet (fibre t r)) (s : Finset (Profile I)) :
    ∑ r ∈ s, (μ (fibre t r)).toReal =
      (μ {ω | (t ω).profile ∈ s}).toReal := by
  have hd : Set.PairwiseDisjoint (↑s : Set (Profile I)) (fibre t) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (ha.symm.trans hb)
  have hu : (⋃ r ∈ s, fibre t r) = {ω | (t ω).profile ∈ s} := by
    ext ω
    simp [fibre]
  rw [← hu, measure_biUnion_finset hd (fun r _ => hm r),
    ENNReal.toReal_sum (fun r _ => measure_ne_top μ _)]

def law (μ : Measure Ω) [IsProbabilityMeasure μ] (t : Ω → Tree I)
    (hm : ∀ r, MeasurableSet (fibre t r)) : Law I where
  mass r := (μ (fibre t r)).toReal
  nonneg r := ENNReal.toReal_nonneg
  total := by
    rw [mass_sum μ t hm]
    simp

/-- The pushforward preserves the probability of every event on profiles. -/
theorem event (P : Profile I → Prop) [DecidablePred P] :
    (law μ t hm).E (fun r => if P r then 1 else 0) =
      (μ {ω | P (t ω).profile}).toReal := by
  have h := mass_sum μ t hm (univ.filter P)
  simpa only [Law.E, law, mul_ite, mul_one, mul_zero, ← sum_filter,
    mem_filter, mem_univ, true_and] using h

theorem yes (x : Input I) :
    (law μ t hm).yes x = (μ {ω | ((t ω).run x).1 = true}).toReal := by
  apply Eq.trans _ (event μ t hm fun r => (r.run x).1 = true)
  unfold Law.yes
  congr 1
  funext r
  unfold Profile.yes
  cases (r.run x).1 <;> simp

theorem free (x : Input I) :
    (law μ t hm).free = (μ {ω | ((t ω).run x).2 = ∅}).toReal := by
  rw [← Law.free_at _ x]
  apply Eq.trans _ (event μ t hm fun r => (r.run x).2 = ∅)
  simp only [Profile.free, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Expectation of the number of distinct bits is the sum of inclusion
probabilities, regardless of the correlations among the queries. -/
theorem cost (x : Input I) :
    (law μ t hm).cost x = ∑ i : I, (μ {ω | i ∈ ((t ω).run x).2}).toReal := by
  have hc (r : Profile I) :
      (r.cost x : ℝ) = ∑ i : I, if i ∈ (r.run x).2 then (1 : ℝ) else 0 := by
    rw [sum_boole]
    simp [Profile.cost]
  simp only [Law.cost, hc, Law.E_sum]
  exact sum_congr rfl fun i _ => event μ t hm fun r => i ∈ (r.run x).2


/-- Use the discrete measurable space for the converse construction only. -/
local instance : MeasurableSpace (Profile I) := ⊤

/-- Every law is realized by a genuine finite lottery of finite trees.
The realization uses one representative per joint table. -/
theorem realize (L : Law I) :
    ∃ (ν : Measure (Profile I)) (_ : IsProbabilityMeasure ν)
      (u : Profile I → Tree I) (h : ∀ r, MeasurableSet (fibre u r)),
        law ν u h = L := by
  classical
  let u := fun r : Profile I => Classical.choose r.realized
  have hu (r : Profile I) : (u r).profile = r := by
    have h : (u r).run = r.run := Classical.choose_spec r.realized
    cases r
    exact Profile.mk.injEq .. |>.mpr h
  let ν : Measure (Profile I) :=
    Measure.sum fun r => ENNReal.ofReal (L.mass r) • Measure.dirac r
  have hp : IsProbabilityMeasure ν := by
    constructor
    dsimp only [ν]
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => L.nonneg r), L.total, ENNReal.ofReal_one]
  have hm' (r : Profile I) : MeasurableSet (fibre u r) := MeasurableSpace.measurableSet_top
  refine ⟨ν, hp, u, hm', ?_⟩
  suffices (law ν u hm').mass = L.mass by
    cases L
    exact Law.mk.injEq .. |>.mpr this
  funext r
  change (ν (fibre u r)).toReal = L.mass r
  dsimp only [ν]
  rw [Measure.sum_apply _ (hm' r), tsum_fintype]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (hm' r), smul_eq_mul,
    Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
  simp [fibre, hu, ENNReal.toReal_ofReal (L.nonneg r)]

end Tape

/-! ## Finite samplers and input-independent randomization -/

namespace Law

/-- Each list entry gets one ticket. Multiplicity matters. -/
def tally (ts : List (Tree I)) (f : Profile I → ℕ) : ℕ :=
  (ts.map fun t => f t.profile).sum

private def votes (ts : List (Tree I)) (r : Profile I) : ℕ := by
  classical
  exact tally ts fun q => if q = r then 1 else 0

private theorem votes_eval (ts : List (Tree I)) (f : Profile I → ℕ) :
    ∑ r, votes ts r * f r = tally ts f := by
  classical
  induction ts with
  | nil => simp [votes, tally]
  | cons t ts ih =>
      simp only [votes, tally] at *
      simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ih,
        ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

private theorem votes_total (ts : List (Tree I)) : ∑ r, votes ts r = ts.length := by
  have h : tally ts (fun _ => 1) = ts.length := by
    induction ts with
    | nil => rfl
    | cons t ts ih => simp [tally] at ih ⊢; omega
  simpa only [mul_one, h] using votes_eval ts (fun _ => 1)

def uniform (ts : List (Tree I)) (hne : ts.length ≠ 0) : Law I where
  mass r := votes ts r / (ts.length : ℝ)
  nonneg _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  total := by
    rw [← sum_div, ← Nat.cast_sum, votes_total, div_self]
    exact_mod_cast hne

theorem E_uniform (ts : List (Tree I)) (hne : ts.length ≠ 0) (f : Profile I → ℕ) :
    (uniform ts hne).E (fun r => (f r : ℝ)) = tally ts f / (ts.length : ℝ) := by
  simp only [E, uniform, div_mul_eq_mul_div, ← sum_div, ← Nat.cast_mul,
    ← Nat.cast_sum, votes_eval]

/-- With probability p run A, otherwise run B, on the same fixed input. -/
def mix (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (A B : Law I) : Law I where
  mass r := p * A.mass r + (1 - p) * B.mass r
  nonneg r := add_nonneg (mul_nonneg hp (A.nonneg r))
    (mul_nonneg (sub_nonneg.mpr hp') (B.nonneg r))
  total := by
    simp only [sum_add_distrib, ← mul_sum, A.total, B.total, mul_one]
    exact add_sub_cancel _ _

theorem E_mix (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (A B : Law I) (f : Profile I → ℝ) :
    (mix p hp hp' A B).E f = p * A.E f + (1 - p) * B.E f := by
  simp only [mix, E, add_mul, mul_assoc, sum_add_distrib, mul_sum]

end Law

/-! ## The eight rows and the lower bound -/

namespace Three

abbrev Bit := Fin 3
abbrev Word := Input Bit

def weight (x : Word) : ℕ := (x 0).toNat + (x 1).toNat + (x 2).toNat

def target (x : Word) : ℝ :=
  match weight x with
  | 0 | 1 => 1/5
  | 2 => 3/5
  | _ => 1

def Exact (L : Law Bit) : Prop := ∀ x, L.yes x = target x

def ones : Word := fun _ => true
def singleton (i : Bit) : Word := fun j => decide (j = i)

theorem target_singleton (i : Bit) : target (singleton i) = 1/5 := by
  fin_cases i <;> rfl

theorem free_yes (L : Law Bit) (h : Exact L) : L.gift = L.free :=
  L.gift_eq_free ones (h ones)

theorem free_range (L : Law Bit) (h : Exact L) : 0 ≤ L.free ∧ L.free ≤ 1/5 := by
  refine ⟨L.free_nonneg, ?_⟩
  have hu := L.gift_le_yes (singleton 0)
  rwa [free_yes L h, h, target_singleton] at hu

private theorem allowance (L : Law Bit) (h : Exact L) :
    ∑ i, (L.yes (singleton i) - L.gift) = 3 * (1/5 - L.free) := by
  rw [free_yes L h]
  unfold Exact at h
  simp only [h, target_singleton, sum_const, card_univ,
    show Fintype.card Bit = 3 from Fintype.card_fin 3, nsmul_eq_mul, Nat.cast_ofNat]

theorem one_cap (L : Law Bit) (h : Exact L) : L.one ones ≤ 3 * (1/5 - L.free) := by
  have hc := L.one_cap ones singleton (by simp [singleton, ones])
  rw [allowance L h, show L.yes ones = 1 from h ones] at hc
  linarith only [hc]

/-- No averaging over inputs. The all-ones row alone forces the bill. -/
theorem lower (L : Law Bit) (h : Exact L) : 7/5 + L.free ≤ L.cost ones := by
  have hc := L.first_two ones singleton (by simp [singleton, ones])
  rw [allowance L h, free_yes L h, show L.yes ones = 1 from h ones] at hc
  linarith only [hc]

/-- Direct lower bound for any shared random tape with measurable joint
table fibres. The right side counts each queried position at most once. -/
theorem tape_lower {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (t : Ω → Tree Bit)
    (hm : ∀ r, MeasurableSet (Tape.fibre t r))
    (h : ∀ x, (μ {ω | ((t ω).run x).1 = true}).toReal = target x) :
    7/5 + (μ {ω | ((t ω).run ones).2 = ∅}).toReal ≤
      ∑ i : Bit, (μ {ω | i ∈ ((t ω).run ones).2}).toReal := by
  have he : Exact (Tape.law μ t hm) := fun x => (Tape.yes μ t hm x).trans (h x)
  rw [← Tape.free μ t hm, ← Tape.cost μ t hm]
  exact lower _ he

/-! ## Two endpoint strategies -/

open Tree

def readBit (i : Bit) : Tree Bit := ask i (leaf false) (leaf true)

/-- Read a before b and short-circuit the conjunction. -/
def both (a b : Bit) : Tree Bit := ask a (leaf false) (readBit b)

/-- Read a then c, reporting whether they agree. -/
def equalBits (a c : Bit) : Tree Bit := ask a
  (ask c (leaf true) (leaf false)) (readBit c)

/-- The last ticket starts at b. Its false branch compares a and c. -/
def tickets (a b c : Bit) : List (Tree Bit) :=
  [readBit a, readBit a, readBit a, both a b, ask b (equalBits a c) (readBit a)]

/-- Pre-tossing the fair coin uses no probes. The first ticket says no
at a = 1, b = 0. The second reads c there. -/
def residualPair (a b c : Bit) : List (Tree Bit) :=
  [both a b, ask a (leaf false) (ask b (readBit c) (leaf true))]

def shuffle (f : Bit → Bit → Bit → List (Tree Bit)) : List (Tree Bit) :=
  f 0 1 2 ++ f 0 2 1 ++ f 1 0 2 ++ f 1 2 0 ++ f 2 0 1 ++ f 2 1 0

def noGift := Law.uniform (shuffle tickets) (by decide)
def residual := Law.uniform (shuffle residualPair) (by decide)
def alwaysYes : Law Bit := Law.uniform [leaf true] (by decide)
def fullGift := Law.mix (1/5) (by norm_num) (by norm_num) alwaysYes residual

def residualYes (x : Word) : ℝ :=
  match weight x with
  | 0 | 1 => 0
  | 2 => 1/2
  | _ => 1

def residualCost (x : Word) : ℝ :=
  match weight x with
  | 0 => 1
  | 1 => 3/2
  | 2 => 11/6
  | _ => 2

private def word (a b c : Bool) : Word :=
  fun i => if i = 0 then a else if i = 1 then b else c

private theorem all_words {P : Word → Prop} (h : ∀ a b c, P (word a b c)) (x : Word) :
    P x := by
  have hx : word (x 0) (x 1) (x 2) = x := by
    funext i
    fin_cases i <;> rfl
  exact hx ▸ h (x 0) (x 1) (x 2)

/-- Counts are computed by executing the actual trees, including set insertion. -/
theorem totals (x : Word) :
    (Law.tally (shuffle tickets) (fun r => r.yes x),
     Law.tally (shuffle tickets) (fun r => r.cost x),
     Law.tally (shuffle residualPair) (fun r => r.yes x),
     Law.tally (shuffle residualPair) (fun r => r.cost x)) =
      match weight x with
      | 0 => (6, 42, 0, 12)
      | 1 => (6, 42, 0, 18)
      | 2 => (18, 42, 6, 22)
      | _ => (30, 42, 12, 24) := by
  revert x
  apply all_words
  intro a b c
  cases a <;> cases b <;> cases c <;> rfl

theorem noGift_free : noGift.free = 0 := by
  unfold noGift Law.free
  rw [Law.E_uniform]
  change ((0 : ℕ) : ℝ) / (30 : ℕ) = 0
  norm_num

theorem residual_free : residual.free = 0 := by
  unfold residual Law.free
  rw [Law.E_uniform]
  change ((0 : ℕ) : ℝ) / (12 : ℕ) = 0
  norm_num

theorem alwaysYes_spec (x : Word) :
    alwaysYes.yes x = 1 ∧ alwaysYes.cost x = 0 ∧ alwaysYes.free = 1 := by
  unfold alwaysYes Law.yes Law.cost Law.free
  rw [Law.E_uniform, Law.E_uniform, Law.E_uniform]
  change ((1 : ℕ) : ℝ) / (1 : ℕ) = 1 ∧ ((0 : ℕ) : ℝ) / (1 : ℕ) = 0 ∧
    ((1 : ℕ) : ℝ) / (1 : ℕ) = 1
  norm_num

/-- Exact row means of the five-ticket strategy and of the paid branch. -/
theorem ticket_means (x : Word) :
    noGift.yes x = target x ∧ noGift.cost x = 7/5 ∧
    residual.yes x = residualYes x ∧ residual.cost x = residualCost x := by
  have ht := totals x
  unfold noGift residual Law.yes Law.cost
  rw [Law.E_uniform, Law.E_uniform, Law.E_uniform, Law.E_uniform]
  have htLen : (shuffle tickets).length = 30 := rfl
  have hrLen : (shuffle residualPair).length = 12 := rfl
  rw [htLen, hrLen]
  unfold target residualYes residualCost
  split at ht <;> simp only [Prod.mk.injEq] at ht <;>
    obtain ⟨a, b, c, d⟩ := ht <;> rw [a, b, c, d] <;> norm_num

theorem noGift_exact : Exact noGift := fun x => (ticket_means x).1

theorem noGift_cost (x : Word) : noGift.cost x = 7/5 := (ticket_means x).2.1

theorem residual_yes (x : Word) : residual.yes x = residualYes x := (ticket_means x).2.2.1

theorem residual_cost (x : Word) : residual.cost x = residualCost x := (ticket_means x).2.2.2

theorem fullGift_free : fullGift.free = 1/5 := by
  have hc := (alwaysYes_spec ones).2.2
  unfold fullGift Law.free
  rw [Law.E_mix]
  change 1/5 * alwaysYes.free + (1 - 1/5) * residual.free = _
  rw [hc, residual_free]
  norm_num

theorem fullGift_exact : Exact fullGift := by
  intro x
  unfold fullGift Law.yes
  rw [Law.E_mix]
  change 1/5 * alwaysYes.yes x + (1 - 1/5) * residual.yes x = _
  rw [(alwaysYes_spec x).1, residual_yes]
  unfold residualYes target
  split <;> norm_num

theorem fullGift_cost (x : Word) : fullGift.cost x = 4/5 * residualCost x := by
  unfold fullGift Law.cost
  rw [Law.E_mix]
  change 1/5 * alwaysYes.cost x + (1 - 1/5) * residual.cost x = _
  rw [(alwaysYes_spec x).2.1, residual_cost]
  norm_num

theorem fullGift_bound (x : Word) : fullGift.cost x ≤ 8/5 := by
  rw [fullGift_cost]
  unfold residualCost
  split <;> norm_num

/-! ## The whole frontier -/

section Construction

variable (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/5)

/-- Give away the full fifth with probability 5s, independently of the word. -/
def sampler (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/5) : Law Bit :=
  Law.mix (5*s) (by linarith) (by linarith) fullGift noGift

theorem sampler_exact : Exact (sampler s hs hs') := by
  intro x
  unfold sampler Law.yes
  rw [Law.E_mix]
  change 5*s * fullGift.yes x + (1 - 5*s) * noGift.yes x = _
  rw [fullGift_exact x, noGift_exact x]
  linarith only

theorem sampler_free : (sampler s hs hs').free = s := by
  unfold sampler Law.free
  rw [Law.E_mix]
  change 5*s * fullGift.free + (1 - 5*s) * noGift.free = _
  rw [fullGift_free, noGift_free]
  linarith only

/-- The same mixture has different slopes on different rows. -/
theorem sampler_cost (x : Word) :
    (sampler s hs hs').cost x =
      match weight x with
      | 0 => 7/5 - 3*s
      | 1 => 7/5 - s
      | 2 => 7/5 + s/3
      | _ => 7/5 + s := by
  unfold sampler Law.cost
  rw [Law.E_mix]
  change 5*s * fullGift.cost x + (1 - 5*s) * noGift.cost x = _
  rw [fullGift_cost, noGift_cost]
  unfold residualCost
  split <;> ring

/-- A counterexample to applying the minimax lower bound to every row.
The all-zero cost actually decreases as the free rate increases. -/
theorem zero_cost : (sampler s hs hs').cost (fun _ => false) = 7/5 - 3*s :=
  sampler_cost s hs hs' _

theorem zero_below (h : 0 < s) : (sampler s hs hs').cost (fun _ => false) < 7/5 + s := by
  rw [zero_cost]
  linarith only [h]

theorem sampler_bound (x : Word) : (sampler s hs hs').cost x ≤ 7/5 + s := by
  rw [sampler_cost]
  split
  · exact (sub_le_self _ (mul_nonneg (by norm_num) hs)).trans (le_add_of_nonneg_right hs)
  · exact (sub_le_self _ hs).trans (le_add_of_nonneg_right hs)
  · exact add_le_add_left (div_le_self hs (by norm_num)) _
  · exact le_rfl

theorem sampler_worst : (sampler s hs hs').worst = 7/5 + s := by
  apply le_antisymm (Law.worst_le _ (sampler_bound s hs hs'))
  have h := lower _ (sampler_exact s hs hs')
  rw [sampler_free] at h
  exact h.trans (Law.cost_le_worst _ ones)

end Construction

/-- A real bill belongs to this set exactly when it is a sampler's actual
maximum of eight expected distinct-bit counts at the specified free rate. -/
def bills (s : ℝ) : Set ℝ :=
  {b | ∃ L : Law Bit, Exact L ∧ L.free = s ∧ L.worst = b}

theorem feasible_iff (s : ℝ) : (bills s).Nonempty ↔ 0 ≤ s ∧ s ≤ 1/5 := by
  constructor
  · rintro ⟨_, L, h, rfl, _⟩
    exact free_range L h
  · rintro ⟨h, h'⟩
    exact ⟨_, sampler s h h', sampler_exact s h h', sampler_free s h h', rfl⟩

/-- Attained minimum, including both endpoints, for real s. -/
theorem minimum (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/5) : IsLeast (bills s) (7/5 + s) := by
  constructor
  · exact ⟨sampler s hs hs', sampler_exact s hs hs', sampler_free s hs hs',
      sampler_worst s hs hs'⟩
  · rintro _ ⟨L, h, rfl, rfl⟩
    exact (lower L h).trans (L.cost_le_worst ones)

end Three
end
end FirstBill

-- Show the exported hypotheses as well as the proof dependencies.
#check FirstBill.Three.feasible_iff
#check FirstBill.Three.minimum
#print axioms FirstBill.Tree.replay
#print axioms FirstBill.Profile.one_replay
#print axioms FirstBill.Law.first_two
#print axioms FirstBill.Tape.realize
#print axioms FirstBill.Three.one_cap
#print axioms FirstBill.Three.lower
#print axioms FirstBill.Three.tape_lower
#print axioms FirstBill.Three.totals
#print axioms FirstBill.Three.ticket_means
#print axioms FirstBill.Three.fullGift_exact
#print axioms FirstBill.Three.fullGift_cost
#print axioms FirstBill.Three.sampler_cost
#print axioms FirstBill.Three.zero_below
#print axioms FirstBill.Three.sampler_worst
#print axioms FirstBill.Three.feasible_iff
#print axioms FirstBill.Three.minimum
