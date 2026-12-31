import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.Typeclasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two prices for one channel

A fixed tape is an adaptive tree. Repeated queries are legal. We count a
coordinate only once. First prove a cancellation identity for arbitrary
trees, then impose the zero entries of a channel on a mixture of trees.
-/

namespace FavBits
noncomputable section

abbrev Pair := Bool × Bool

def opposite (x : Pair) : Pair := (!x.1, !x.2)

@[simp] theorem opposite_twice (x : Pair) : opposite (opposite x) = x := by
  simp [opposite]

/-- Sum over inputs, with the factor 1/4 left out. -/
def total (f : Pair → ℝ) : ℝ :=
  f (false, false) + f (false, true) + f (true, false) + f (true, true)

structure Trace where
  out : Pair
  sawI : Bool
  sawJ : Bool

inductive Tree where
  | leaf (y : Pair)
  | readI (next : Bool → Tree)
  | readJ (next : Bool → Tree)

def Tree.run : Tree → Pair → Trace
  | .leaf y, _ => ⟨y, false, false⟩
  | .readI k, x => { (k x.1).run x with sawI := true }
  | .readJ k, x => { (k x.2).run x with sawJ := true }

namespace Trace

def cost (r : Trace) : ℝ :=
  (if r.sawI then 1 else 0) + (if r.sawJ then 1 else 0)

def hit (r : Trace) (y : Pair) : ℝ := if r.out = y then 1 else 0

def onlyI (r : Trace) : ℝ := if r.sawI && !r.sawJ then 1 else 0
def onlyJ (r : Trace) : ℝ := if r.sawJ && !r.sawI then 1 else 0
def one (r : Trace) : ℝ := r.onlyI + r.onlyJ

theorem one_le (r : Trace) : r.one ≤ 1 := by
  cases r with
  | mk y i j => cases i <;> cases j <;> norm_num [one, onlyI, onlyJ]

theorem hit_nonneg (r : Trace) (y : Pair) : 0 ≤ r.hit y := by
  unfold hit
  split <;> norm_num

end Trace

namespace Tree

/-- Agreement on the coordinates visited on x suffices even for adaptive trees. -/
theorem replay (t : Tree) (x z : Pair)
    (hi : (t.run x).sawI = true → z.1 = x.1)
    (hj : (t.run x).sawJ = true → z.2 = x.2) : t.run z = t.run x := by
  induction t with
  | leaf => rfl
  | readI k ih =>
    have e := hi rfl
    simp only [run, e, ih x.1 (fun _ => e) hj]
  | readJ k ih =>
    have e := hj rfl
    simp only [run, e, ih x.2 hi (fun _ => e)]

/-- Compare single reads to early copies and early forbidden answers together. -/
def sign (x : Pair) (r : Trace) : ℝ :=
  1 - 2 * (r.hit x + r.hit (opposite x))

private theorem cancel (t : Tree) (x z : Pair) (w : Trace → ℝ)
    (flip : ∀ r, sign x r + sign z r = 0)
    (left : w (t.run x) ≠ 0 → t.run z = t.run x)
    (right : w (t.run z) ≠ 0 → t.run x = t.run z) :
    w (t.run x) * sign x (t.run x) + w (t.run z) * sign z (t.run z) = 0 := by
  by_cases h : t.run x = t.run z
  · rw [h, ← mul_add, flip, mul_zero]
  · rw [not_ne_iff.mp (mt left (Ne.symm h)), not_ne_iff.mp (mt right h)]
    simp

private theorem row (t : Tree) (i : Bool) :
    (t.run (i, false)).onlyI * sign (i, false) (t.run (i, false)) +
    (t.run (i, true)).onlyI * sign (i, true) (t.run (i, true)) = 0 := by
  apply cancel t (i, false) (i, true) Trace.onlyI
  · rintro ⟨⟨a,b⟩,u,v⟩
    cases i <;> cases a <;> cases b <;> norm_num [sign, Trace.hit, opposite]
  · intro h
    refine replay t _ _ (fun _ => rfl) ?_
    intro hj
    simp [Trace.onlyI, hj] at h
  · intro h
    refine replay t _ _ (fun _ => rfl) ?_
    intro hj
    simp [Trace.onlyI, hj] at h

private theorem column (t : Tree) (j : Bool) :
    (t.run (false, j)).onlyJ * sign (false, j) (t.run (false, j)) +
    (t.run (true, j)).onlyJ * sign (true, j) (t.run (true, j)) = 0 := by
  apply cancel t (false, j) (true, j) Trace.onlyJ
  · rintro ⟨⟨a,b⟩,u,v⟩
    cases j <;> cases a <;> cases b <;> norm_num [sign, Trace.hit, opposite]
  · intro h
    refine replay t _ _ ?_ (fun _ => rfl)
    intro hi
    simp [Trace.onlyJ, hi] at h
  · intro h
    refine replay t _ _ ?_ (fun _ => rfl)
    intro hi
    simp [Trace.onlyJ, hi] at h

theorem balance (t : Tree) :
    total (fun x => (t.run x).one * sign x (t.run x)) = 0 := by
  simp only [total, Trace.one, add_mul]
  linarith only [row t false, row t true, column t false, column t true]

end Tree

/-- A valid tape avoids the opposite corner on every input. -/
def Tree.Valid (t : Tree) : Prop := ∀ x, (t.run x).out ≠ opposite x

private theorem flip_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

/-- A valid tape copies at least one coordinate it visited. In particular
    a one-read answer must copy the observed bit. -/
theorem Tree.Valid.copied {t : Tree} (ht : t.Valid) (x : Pair) :
    ((t.run x).sawI = true ∧ (t.run x).out.1 = x.1) ∨
    ((t.run x).sawJ = true ∧ (t.run x).out.2 = x.2) := by
  by_contra h
  let z := opposite (t.run x).out
  have e := t.replay x z
    (fun hi => flip_of_ne (fun he => h (.inl ⟨hi,he⟩)))
    (fun hj => flip_of_ne (fun he => h (.inr ⟨hj,he⟩)))
  apply ht z
  rw [e]
  exact (opposite_twice _).symm

/-- No zero-read trace can occur on a valid tape. -/
theorem Tree.Valid.read {t : Tree} (ht : t.Valid) (x : Pair) :
    1 ≤ (t.run x).cost ∧ (t.run x).cost + (t.run x).one = 2 := by
  have visited := (ht.copied x).imp And.left And.left
  generalize t.run x = r at *
  rcases r with ⟨y,i,j⟩
  cases i <;> cases j <;>
    norm_num [Trace.cost, Trace.one, Trace.onlyI, Trace.onlyJ] at visited ⊢

def Tree.earlyCopy (t : Tree) (x : Pair) : ℝ :=
  (t.run x).one * (t.run x).hit x

/-- Exactly half the one-read inputs of a valid tape are copies. -/
theorem Tree.Valid.half {t : Tree} (ht : t.Valid) :
    total (fun x => (t.run x).one) = 2 * total t.earlyCopy := by
  have h := t.balance
  have zero : ∀ x, (t.run x).hit (opposite x) = 0 :=
    fun x => if_neg (ht x)
  simp only [Tree.sign, zero, add_zero, total] at h
  unfold total Tree.earlyCopy
  linarith only [h]

/-- A finite random tape drawn independently of the input. The type and
    its size can vary with the rule. We permit zero weights. -/
structure Rule where
  Tape : Type
  [finite : Fintype Tape]
  tree : Tape → Tree
  p : Tape → ℝ
  nonneg : ∀ a, 0 ≤ p a
  mass : ∑ a, p a = 1

attribute [instance] Rule.finite

namespace Rule

variable (R : Rule)

def E (f : Tree → ℝ) : ℝ := ∑ a, R.p a * f (R.tree a)

def law (x y : Pair) : ℝ := R.E (fun t => (t.run x).hit y)
def price (x : Pair) : ℝ := R.E (fun t => (t.run x).cost)
def early (x : Pair) : ℝ := R.E (fun t => (t.run x).one)
def earlyCopy (x : Pair) : ℝ := R.E (fun t => t.earlyCopy x)

def Avoids : Prop := ∀ x, R.law x (opposite x) = 0

theorem E_const (c : ℝ) : R.E (fun _ => c) = c := by
  rw [E, ← Finset.sum_mul, R.mass, one_mul]

theorem E_add (f g : Tree → ℝ) :
    R.E (fun t => f t + g t) = R.E f + R.E g := by
  simp only [E, mul_add, Finset.sum_add_distrib]

theorem E_scale (c : ℝ) (f : Tree → ℝ) :
    R.E (fun t => c * f t) = c * R.E f := by
  simp only [E, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem E_total (f : Tree → Pair → ℝ) :
    R.E (fun t => total (f t)) = total (fun x => R.E (fun t => f t x)) := by
  simp only [total, E_add]

variable {R}

/-- The zero entries force simultaneous validity on every positive tape.
    Exact sampling itself is only required after mixing. -/
theorem Avoids.valid (h : R.Avoids) (a : R.Tape) (ha : R.p a ≠ 0) :
    (R.tree a).Valid := by
  intro x he
  have bound : R.p a * ((R.tree a).run x).hit (opposite x) ≤ R.law x (opposite x) :=
    Finset.single_le_sum
      (f := fun b => R.p b * ((R.tree b).run x).hit (opposite x))
      (fun b _ => mul_nonneg (R.nonneg b) (Trace.hit_nonneg _ _)) (Finset.mem_univ a)
  rw [h x, Trace.hit, if_pos he, mul_one] at bound
  exact ha (le_antisymm bound (R.nonneg a))

theorem Avoids.mono (h : R.Avoids) {f g : Tree → ℝ}
    (hfg : ∀ t, t.Valid → f t ≤ g t) : R.E f ≤ R.E g := by
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : R.p a = 0
  · simp [ha]
  exact mul_le_mul_of_nonneg_left (hfg _ (h.valid a ha)) (R.nonneg a)

theorem Avoids.congr (h : R.Avoids) {f g : Tree → ℝ}
    (hfg : ∀ t, t.Valid → f t = g t) : R.E f = R.E g :=
  le_antisymm (h.mono fun t ht => (hfg t ht).le) (h.mono fun t ht => (hfg t ht).ge)

theorem Avoids.first (h : R.Avoids) (x : Pair) : 1 ≤ R.price x := by
  rw [← R.E_const 1, price]
  exact h.mono fun _ ht => (ht.read x).1

theorem Avoids.cost_split (h : R.Avoids) (x : Pair) : R.price x + R.early x = 2 := by
  rw [price, early, ← E_add, ← R.E_const 2]
  exact h.congr fun _ ht => (ht.read x).2

theorem Avoids.half (h : R.Avoids) :
    total R.early = 2 * total R.earlyCopy := by
  unfold early earlyCopy
  rw [← R.E_total (fun t x => (t.run x).one), ← R.E_total Tree.earlyCopy, ← E_scale]
  exact h.congr fun _ ht => ht.half

theorem Avoids.earlyCopy_le (h : R.Avoids) (x : Pair) :
    R.earlyCopy x ≤ R.law x x := by
  apply h.mono
  exact fun t _ => mul_le_of_le_one_left (Trace.hit_nonneg _ _) (Trace.one_le (t.run x))

end Rule

def average (f : Pair → ℝ) : ℝ := total f / 4

theorem average_le_some (f : Pair → ℝ) : ∃ x, average f ≤ f x := by
  by_contra! h
  unfold average total at h
  linarith only [h (false, false), h (false, true), h (true, false), h (true, true)]

namespace Rule.Avoids

variable {R : Rule}

/-- For any channel with a zero opposite diagonal, early exits are
    bounded by twice the copy probability under uniform inputs. -/
theorem early_le (h : R.Avoids) :
    average R.early ≤ 2 * average (fun x => R.law x x) := by
  unfold average
  rw [h.half]
  unfold total
  linarith only [h.earlyCopy_le (false, false), h.earlyCopy_le (false, true),
    h.earlyCopy_le (true, false), h.earlyCopy_le (true, true)]

theorem mean_split (h : R.Avoids) :
    average R.price + average R.early = 2 := by
  unfold average total
  linarith only [h.cost_split (false, false), h.cost_split (false, true),
    h.cost_split (true, false), h.cost_split (true, true)]

theorem lower (h : R.Avoids) :
    2 - 2 * average (fun x => R.law x x) ≤ average R.price := by
  linarith only [h.early_le, h.mean_split]

end Rule.Avoids

/-- A copy, a double flip, and the two remaining (single flip) answers. -/
def target (x y : Pair) : ℝ :=
  if y = x then 3 / 7 else if y = opposite x then 0 else 2 / 7

theorem target_row (x : Pair) :
    target x x = 3 / 7 ∧ target x (!x.1, x.2) = 2 / 7 ∧
    target x (x.1, !x.2) = 2 / 7 ∧ target x (opposite x) = 0 := by
  rcases x with ⟨i,j⟩
  cases i <;> cases j <;> norm_num [target, opposite]

def Rule.Exact (R : Rule) : Prop := ∀ x y, R.law x y = target x y

namespace Rule.Exact

variable {R : Rule}

theorem avoids (h : R.Exact) : R.Avoids :=
  fun x => (h x _).trans (target_row x).2.2.2

theorem copies (h : R.Exact) : average (fun x => R.law x x) = 3 / 7 := by
  unfold Rule.Exact at h
  norm_num [average, total, h, target]

theorem early_bound (h : R.Exact) : average R.early ≤ 6 / 7 := by
  linarith only [h.avoids.early_le, h.copies]

theorem mean_bound (h : R.Exact) : 8 / 7 ≤ average R.price := by
  linarith only [h.avoids.lower, h.copies]

/-- An input independent of the random tape. -/
theorem fixed_input (h : R.Exact) : ∃ x, 8 / 7 ≤ R.price x := by
  obtain ⟨x,hx⟩ := average_le_some R.price
  exact ⟨x, h.mean_bound.trans hx⟩

end Rule.Exact

open Tree in
/-- The ticket numbers in the text are one-based. -/
def ticket (t : Bool) (k : Fin 7) : Tree :=
  match k.val with
  | 0 => readI fun i => leaf (i, false)
  | 1 => readI fun i => leaf (i, true)
  | 2 => readJ fun j => leaf (t, j)
  | 3 | 4 => readJ fun j => leaf (!t, j)
  | 5 => readI fun i =>
    if i = t then leaf (i, false) else readJ fun j => leaf (!i, j)
  | _ => readI fun i =>
    if i = t then leaf (i, true) else readJ fun j => leaf (i, !j)

def favorite (t : Bool) : Rule where
  Tape := Fin 7
  tree := ticket t
  p := fun _ => 1 / 7
  nonneg := by intro; norm_num
  mass := by norm_num

def fair : Rule where
  Tape := Bool × Fin 7
  tree := fun a => ticket a.1 a.2
  p := fun _ => 1 / 14
  nonneg := by intro; norm_num
  mass := by norm_num [Fintype.card_prod]

theorem fair_E (f : Tree → ℝ) :
    fair.E f = ((favorite true).E f + (favorite false).E f) / 2 := by
  simp only [Rule.E, fair, favorite, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.mul_sum]
  ring

private theorem favorite_E (t : Bool) (f : Tree → ℝ) :
    (favorite t).E f =
    (f (ticket t 0) + (f (ticket t 1) + (f (ticket t 2) + (f (ticket t 3) +
      (f (ticket t 4) + (f (ticket t 5) + f (ticket t 6))))))) / 7 := by
  change (∑ k : Fin 7, (1 / 7 : ℝ) * f (ticket t k)) = _
  rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

theorem favorite_exact (t : Bool) : (favorite t).Exact := by
  rintro ⟨i,j⟩ ⟨a,b⟩
  rw [Rule.law, favorite_E]
  cases t <;> cases i <;> cases j <;> cases a <;> cases b <;>
    norm_num [ticket, Tree.run, Trace.hit, target, opposite]

theorem favorite_price (t : Bool) (x : Pair) :
    (favorite t).price x = if x.1 = t then 1 else 1 + 2 / 7 := by
  rcases x with ⟨i,j⟩
  rw [Rule.price, favorite_E]
  cases t <;> cases i <;>
    norm_num [ticket, Tree.run, Trace.cost]

theorem fair_exact : fair.Exact := by
  intro x y
  unfold Rule.law
  rw [fair_E]
  change ((favorite true).law x y + (favorite false).law x y) / 2 = _
  rw [favorite_exact true x y, favorite_exact false x y]
  ring

theorem fair_price (x : Pair) : fair.price x = 8 / 7 := by
  unfold Rule.price
  rw [fair_E]
  change ((favorite true).price x + (favorite false).price x) / 2 = _
  rw [favorite_price, favorite_price]
  cases x.1 <;> norm_num


/-! Both extrema in each expression are attained. -/

abbrev ExactRule := {R : Rule // R.Exact}

theorem pointwise_min (x : Pair) :
    IsLeast (Set.range fun R : ExactRule => R.val.price x) 1 := by
  constructor
  · refine ⟨⟨favorite x.1, favorite_exact x.1⟩, ?_⟩
    exact (favorite_price x.1 x).trans (if_pos rfl)
  · rintro _ ⟨R,rfl⟩
    exact R.property.avoids.first x

theorem max_pointwise :
    IsGreatest (Set.range fun x : Pair => ⨅ R : ExactRule, R.val.price x) 1 := by
  constructor
  · exact ⟨(false, false), (pointwise_min _).csInf_eq⟩
  · rintro _ ⟨x,rfl⟩
    exact (pointwise_min x).csInf_eq.le

theorem attained_max (f : Pair → ℝ) :
    IsGreatest (Set.range f) (⨆ x, f x) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have h : IsGreatest (Set.range f) (f x) := by
    refine ⟨⟨x,rfl⟩, ?_⟩
    rintro _ ⟨y,rfl⟩
    exact hx y (Finset.mem_univ y)
  change IsGreatest _ (sSup (Set.range f))
  rw [h.csSup_eq]
  exact h

theorem minimax_min :
    IsLeast (Set.range fun R : ExactRule => ⨆ x : Pair, R.val.price x) (8 / 7) := by
  constructor
  · refine ⟨⟨fair, fair_exact⟩, ?_⟩
    obtain ⟨x,hx⟩ := (attained_max fair.price).1
    exact hx.symm.trans (fair_price x)
  · rintro _ ⟨R,rfl⟩
    obtain ⟨x,hx⟩ := R.property.fixed_input
    exact hx.trans ((attained_max R.val.price).2 ⟨x,rfl⟩)

/-- Equation (4a.1). The very same subtype of globally exact rules
    occurs on both sides of the quantifier swap. -/
theorem prices :
    (⨆ x : Pair, ⨅ R : ExactRule, R.val.price x) = 1 ∧
    (⨅ R : ExactRule, ⨆ x : Pair, R.val.price x) = 8 / 7 :=
  ⟨max_pointwise.csSup_eq, minimax_min.csInf_eq⟩

/-- Stress test for the pointwise quantifier. If correctness is checked
    only on the priced row, it is possible to pay zero. -/
theorem local_counterexample (x : Pair) :
    ∃ R : Rule, (∀ y, R.law x y = target x y) ∧ (∀ z, R.price z = 0) ∧ ¬ R.Exact := by
  let R : Rule := { fair with tree := fun a => .leaf ((fair.tree a).run x).out }
  have zero (z : Pair) : R.price z = 0 := by
    change fair.E (fun _ => (0 : ℝ) + 0) = 0
    rw [Rule.E_const, add_zero]
  refine ⟨R, fun y => fair_exact x y, zero, ?_⟩
  intro h
  have bound := h.avoids.first x
  rw [zero] at bound
  norm_num at bound

/-! From arbitrary random tapes to finite mixtures.

The observable profile retains the joint table across the four inputs.
Compressing individual rows separately could change the minimax problem.
-/

section Tapes

open MeasureTheory
open scoped Classical

private instance : Finite Trace :=
  Finite.of_injective (fun r : Trace => (r.out, r.sawI, r.sawJ)) (by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩
    simp)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (draw : Ω → Tree)

/-- All events of the joint table have the same probability in one finite
    mixture, even if the law on trees has infinite support. -/
theorem compress (meas : ∀ v : Pair → Trace, MeasurableSet {ω | (draw ω).run = v}) :
    ∃ R : Rule, ∀ (A : (Pair → Trace) → Prop) [DecidablePred A],
      R.E (fun t => if A t.run then 1 else 0) = (μ {ω | A (draw ω).run}).toReal := by
  let P := Set.range Tree.run
  letI : Fintype P := Fintype.ofFinite _
  let q : Ω → P := fun ω => ⟨(draw ω).run, draw ω, rfl⟩
  let p : P → ℝ := fun a => (μ (q ⁻¹' {a})).toReal
  have fibers (a : P) : MeasurableSet (q ⁻¹' {a}) := by
    simpa only [Set.preimage, Set.mem_singleton_iff, Subtype.ext_iff, q] using meas a.val
  have sum (s : Finset P) : ∑ a ∈ s, p a = (μ (q ⁻¹' (s : Set P))).toReal := by
    rw [← sum_measure_preimage_singleton s (fun a _ => fibers a),
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  let reprTree : P → Tree := fun a => a.property.choose
  have repr_run (a : P) : (reprTree a).run = a.val := a.property.choose_spec
  let R : Rule := {
    Tape := P
    tree := reprTree
    p := p
    nonneg := fun _ => ENNReal.toReal_nonneg
    mass := by rw [sum]; simp }
  refine ⟨R, fun A inst => ?_⟩
  change (∑ a : P, p a * (if A (reprTree a).run then 1 else 0)) = _
  simp only [repr_run, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [sum]
  congr 2
  ext ω
  simp [q]

/-- The expectation of a sum of two read indicators. -/
def tapePrice (x : Pair) : ℝ :=
  (μ {ω | ((draw ω).run x).sawI = true}).toReal +
  (μ {ω | ((draw ω).run x).sawJ = true}).toReal

theorem tape_bounds
    (meas : ∀ v : Pair → Trace, MeasurableSet {ω | (draw ω).run = v})
    (correct : ∀ x y, (μ {ω | ((draw ω).run x).out = y}).toReal = target x y) :
    (∀ x, 1 ≤ tapePrice μ draw x) ∧ (∃ x, 8 / 7 ≤ tapePrice μ draw x) := by
  obtain ⟨R,hR⟩ := compress μ draw meas
  have exactR : R.Exact := by
    intro x y
    rw [← correct]
    exact hR (fun v => (v x).out = y)
  have cost : R.price = tapePrice μ draw := by
    funext x
    unfold Rule.price Trace.cost tapePrice
    rw [Rule.E_add]
    exact congrArg₂ (· + ·) (hR (fun v => (v x).sawI = true))
      (hR (fun v => (v x).sawJ = true))
  rw [← cost]
  exact ⟨exactR.avoids.first, exactR.fixed_input⟩

end Tapes

#print axioms compress
#print axioms tape_bounds
#print axioms Tree.replay
#print axioms Tree.balance
#print axioms Tree.Valid.copied
#print axioms Rule.Avoids.valid
#print axioms Rule.Avoids.half
#print axioms Rule.Avoids.lower
#print axioms Rule.Exact.early_bound
#print axioms Rule.Exact.fixed_input
#print axioms favorite_exact
#print axioms favorite_price
#print axioms fair_exact
#print axioms fair_price
#print axioms pointwise_min
#print axioms max_pointwise
#print axioms minimax_min
#print axioms prices
#print axioms local_counterexample

end
end FavBits
