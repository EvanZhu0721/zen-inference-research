import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A single dual reward for all finite output alphabets

We work with finite tables of leaves and path costs. Leaf labels may be
changed independently of the table. Erasure is the extra label `none`.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace MkReward

/-! ## A finite alternative theorem by elimination

A combination of inequalities with nonnegative multipliers and zero left
side must have nonnegative right side. The converse below constructs a
solution, eliminating one coordinate at a time. -/

namespace Elimination
variable {I J K : Type}

private def blend (a : I → ℝ) (p : I × I) (i : I) : ℝ :=
  if a p.1 = 0 then (if i = p.1 then 1 else 0)
  else if a p.1 < 0 ∧ 0 < a p.2 then
    (if i = p.1 then a p.2 else 0) - (if i = p.2 then a p.1 else 0)
  else 0

private theorem blend_nonneg (a : I → ℝ) (p : I × I) (i : I) :
    0 ≤ blend a p i := by
  unfold blend
  split_ifs <;> simp_all <;> linarith

variable [Fintype I]

private theorem blend_eval (a b : I → ℝ) (p : I × I) :
    ∑ i, blend a p i * b i =
    if a p.1 = 0 then b p.1
    else if a p.1 < 0 ∧ 0 < a p.2 then a p.2 * b p.1 - a p.1 * b p.2
    else 0 := by
  by_cases hz : a p.1 = 0
  · simp [blend, hz, ite_mul]
  by_cases hp : a p.1 < 0 ∧ 0 < a p.2
  · simp [blend, hz, hp, sub_mul, sum_sub_distrib, ite_mul]
  · simp [blend, hz, hp]

/-- The zero rows survive. Each lower bound is at most each upper bound. -/
private theorem interval (a b : I → ℝ) (h : ∀ p, 0 ≤ ∑ i, blend a p i * b i) :
    ∃ r : ℝ, ∀ i, a i * r ≤ b i := by
  have hzero (i : I) (hi : a i = 0) : 0 ≤ b i := by
    simpa [blend_eval, hi] using h (i, i)
  have hpair (i j : I) (hi : a i < 0) (hj : 0 < a j) : b i / a i ≤ b j / a j := by
    have hp := h (i, j)
    simp only [blend_eval, if_neg hi.ne, hi, hj, and_self, if_true] at hp
    rw [div_le_iff_of_neg hi, div_mul_eq_mul_div, div_le_iff hj]
    linarith
  let lo := univ.filter (fun i => a i < 0)
  let up := univ.filter (fun i => 0 < a i)
  by_cases hl : lo.Nonempty
  · obtain ⟨j, hj, hmax⟩ := exists_max_image lo (fun i => b i / a i) hl
    refine ⟨b j / a j, fun i => ?_⟩
    rw [mul_comm]
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · exact (div_le_iff_of_neg hi).mp (hmax i (mem_filter.mpr ⟨mem_univ i, hi⟩))
    · simpa [hi] using hzero i hi
    · exact (le_div_iff hi).mp (hpair j i (mem_filter.mp hj).2 hi)
  have nneg (i : I) : ¬ a i < 0 :=
    fun hi => hl ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  by_cases hu : up.Nonempty
  · obtain ⟨j, _, hmin⟩ := exists_min_image up (fun i => b i / a i) hu
    refine ⟨b j / a j, fun i => ?_⟩
    rw [mul_comm]
    rcases (le_of_not_gt (nneg i)).eq_or_lt with hi | hi
    · simpa [← hi] using hzero i hi.symm
    · exact (le_div_iff hi).mp (hmin i (mem_filter.mpr ⟨mem_univ i, hi⟩))
  refine ⟨0, fun i => ?_⟩
  have hi : a i = 0 := le_antisymm
    (le_of_not_gt fun h' => hu ⟨i, mem_filter.mpr ⟨mem_univ i, h'⟩⟩)
    (le_of_not_gt (nneg i))
  simpa using hzero i hi

private theorem regroup [Fintype K] (m : K → I → ℝ) (w : K → ℝ) (b : I → ℝ) :
    ∑ i, (∑ k, w k * m k i) * b i = ∑ k, w k * ∑ i, m k i * b i := by
  simp only [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Finite Farkas alternative, in the direction that produces prices. -/
theorem solve (s : Finset J) (a : I → J → ℝ) (b : I → ℝ)
    (h : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
      (∀ j ∈ s, ∑ i, w i * a i j = 0) → 0 ≤ ∑ i, w i * b i) :
    ∃ u : J → ℝ, ∀ i, ∑ j ∈ s, a i j * u j ≤ b i := by
  induction s using Finset.induction_on generalizing I with
  | empty =>
    refine ⟨fun _ => 0, fun i => ?_⟩
    have ht := h (fun k => if k = i then 1 else 0)
      (by intro k; simp only; split <;> simp) (by simp)
    simpa [ite_mul] using ht
  | @insert j s hj ih =>
    let m := blend (fun i => a i j)
    let A (p : I × I) (k : J) := ∑ i, m p i * a i k
    let B (p : I × I) := ∑ i, m p i * b i
    have kill (p : I × I) : A p j = 0 := by
      simp only [A, m]
      rw [blend_eval]
      split_ifs <;> first | assumption | ring
    have step (w : I × I → ℝ) (hw : ∀ p, 0 ≤ w p)
        (hz : ∀ k ∈ s, ∑ p, w p * A p k = 0) : 0 ≤ ∑ p, w p * B p := by
      simp only [B]
      rw [← regroup]
      apply h _ (fun i => sum_nonneg fun p _ => mul_nonneg (hw p) (blend_nonneg _ _ _))
      intro k hk
      rw [regroup]
      rcases mem_insert.mp hk with rfl | hs
      · change ∑ p, w p * A p k = 0
        simp [kill]
      · exact hz k hs
    obtain ⟨v, hv⟩ := ih A B step
    let r (i : I) := b i - ∑ k ∈ s, a i k * v k
    have rem (p : I × I) : 0 ≤ ∑ i, m p i * r i := by
      simp only [r, mul_sub, sum_sub_distrib, mul_sum, ← mul_assoc]
      rw [sum_comm (s := univ) (t := s)]
      have hp := hv p
      simp only [A, B, sum_mul] at hp
      exact sub_nonneg.mpr hp
    obtain ⟨t, ht⟩ := interval (fun i => a i j) r rem
    refine ⟨fun k => if k = j then t else v k, fun i => ?_⟩
    simp only [sum_insert hj, if_true]
    have same : ∑ k ∈ s, a i k * (if k = j then t else v k) = ∑ k ∈ s, a i k * v k :=
      sum_congr rfl fun k hk => by rw [if_neg (ne_of_mem_of_not_mem hk hj)]
    rw [same]
    exact le_sub_iff_add_le.mp (ht i)

end Elimination

/-! ## The finite tables and the two programs

A skeleton fixes the paths on all physical inputs. Costs can vary across
inputs. The table admits a zero-cost skeleton, for constant labels. -/

structure Block (X S L : Type) where
  leaf : S → X → L
  cost : S → X → ℝ
  nonneg : ∀ s x, 0 ≤ cost s x
  idle : ∃ s, ∀ x, cost s x = 0

abbrev Tree (S L A : Type) := S × (L → Option A)

variable {X S L A B : Type}

def hit (o : Option A) (y : A) : ℝ := if o = some y then 1 else 0

def pay (u : X → A → ℝ) (x : X) (o : Option A) : ℝ :=
  o.elim 0 (u x)

def rename (q : B → Option A) (t : Tree S L B) : Tree S L A :=
  (t.1, fun l => (t.2 l).bind q)

namespace Block
variable (D : Block X S L)

def out (t : Tree S L A) (x : X) := t.2 (D.leaf t.1 x)

theorem out_rename (q : B → Option A) (t : Tree S L B) (x : X) :
    D.out (rename q t) x = (D.out t x).bind q := rfl

variable [Fintype X]

/-- (B). No averaging of the rewards over a sign class. -/
structure Certificate (A : Type) where
  μ : X → ℝ
  u : X → A → ℝ
  nonneg : ∀ x, 0 ≤ μ x
  total : ∑ x, μ x = 1
  bound : ∀ t : Tree S L A,
    ∑ x, pay u x (D.out t x) ≤ ∑ x, μ x * D.cost t.1 x

variable {D}

def Certificate.pull (d : D.Certificate A) (q : B → Option A) : D.Certificate B where
  μ := d.μ
  u := fun x y => pay d.u x (q y)
  nonneg := d.nonneg
  total := d.total
  bound := by
    intro t
    refine le_trans ?_ (d.bound (rename q t))
    exact le_of_eq (sum_congr rfl fun x _ => by
      rw [out_rename]
      cases D.out t x <;> rfl)

/-- A no-query tree may use any one column on all physical inputs. -/
theorem Certificate.column_sum (d : D.Certificate A) (j : Option A) :
    ∑ x, pay d.u x j ≤ 0 := by
  obtain ⟨s, hs⟩ := D.idle
  simpa [out, hs] using d.bound (s, fun _ => j)

variable (D) [Fintype S] [Fintype L] [DecidableEq L] [Fintype A]

/-- Erasure LP. No total-weight constraint. -/
structure Feasible (P : X → A → ℝ) (w : Tree S L A → ℝ) (c : ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ w t
  cost_le : ∀ x, ∑ t, w t * D.cost t.1 x ≤ c
  exact_row : ∀ x y, ∑ t, w t * hit (D.out t x) y = P x y

def budgets (P : X → A → ℝ) : Set ℝ := {c | ∃ w, D.Feasible P w c}

def price (P : X → A → ℝ) : ℝ := sInf (D.budgets P)

variable {D} {P : X → A → ℝ} {w : Tree S L A → ℝ} {c : ℝ}

theorem Feasible.price_le [Nonempty X] (hw : D.Feasible P w c) : D.price P ≤ c := by
  refine csInf_le ?_ (show c ∈ D.budgets P from ⟨w, hw⟩)
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨0, ?_⟩
  rintro b ⟨v, hv⟩
  exact le_trans (sum_nonneg fun t _ => mul_nonneg (hv.nonneg t) (D.nonneg _ x))
    (hv.cost_le x)

def Certificate.value (d : D.Certificate A) (P : X → A → ℝ) : ℝ :=
  ∑ x, ∑ y, P x y * d.u x y

theorem pay_sum (u : X → A → ℝ) (x : X) (o : Option A) :
    ∑ y, hit o y * u x y = pay u x o := by
  cases o with
  | none => simp [pay, hit]
  | some y => simp [pay, hit, ite_mul]

/-- Weak duality from row equality, nonnegative tree weights and (B). -/
theorem Certificate.weak (d : D.Certificate A) (hw : D.Feasible P w c) :
    d.value P ≤ c := by
  calc
    d.value P = ∑ t, w t * ∑ x, pay d.u x (D.out t x) := by
      unfold value
      simp only [← hw.exact_row, sum_mul, mul_assoc, mul_sum]
      rw [sum_comm (f := fun t x => w t * pay d.u x (D.out t x))]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      simp only [← mul_sum, pay_sum]
    _ ≤ ∑ t, w t * ∑ x, d.μ x * D.cost t.1 x :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (d.bound t) (hw.nonneg t)
    _ = ∑ x, d.μ x * ∑ t, w t * D.cost t.1 x := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun t _ => mul_left_comm _ _ _
    _ ≤ ∑ x, d.μ x * c :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hw.cost_le x) (d.nonneg x)
    _ = c := by rw [← sum_mul, d.total, one_mul]

theorem Certificate.le_price (d : D.Certificate A) (hp : (D.budgets P).Nonempty) :
    d.value P ≤ D.price P := by
  refine le_csInf hp ?_
  rintro b ⟨v, hv⟩
  exact d.weak hv

end Block

/-! ## Attainment on the dual side

The unknowns in the inequality system are μ and u. Rows encode (B),
nonnegative μ, the two signs of its normalization, and a lower bound
on the objective. In a balanced combination the last multiplier scales
the target. A zero multiplier is handled separately. -/

namespace Duality
open Block

private abbrev Row (X S L A : Type) := Tree S L A ⊕ X ⊕ Bool ⊕ Unit
private abbrev Col (X A : Type) := X ⊕ X × A

private def coef (D : Block X S L) (P : X → A → ℝ) : Row X S L A → Col X A → ℝ
  | .inl t, .inl x => -D.cost t.1 x
  | .inl t, .inr (x, y) => hit (D.out t x) y
  | .inr (.inl k), .inl x => if k = x then -1 else 0
  | .inr (.inr (.inl b)), .inl _ => if b then 1 else -1
  | .inr (.inr (.inr _)), .inr (x, y) => -P x y
  | _, _ => 0

private def rhs (z : ℝ) : Row X S L A → ℝ
  | .inr (.inr (.inl b)) => if b then 1 else -1
  | .inr (.inr (.inr _)) => -z
  | _ => 0

variable [Fintype X] [Fintype S] [Fintype L] [DecidableEq L] [Fintype A]
variable {D : Block X S L} {P : X → A → ℝ} {z : ℝ}

private theorem balanced [Nonempty X]
    (lower : ∀ w c, D.Feasible P w c → z ≤ c)
    (v : Row X S L A → ℝ) (hv : ∀ i, 0 ≤ v i)
    (eqs : ∀ j ∈ univ, ∑ i, v i * coef D P i j = 0) :
    0 ≤ ∑ i, v i * rhs z i := by
  let w (t : Tree S L A) := v (.inl t)
  let c := v (.inr (.inr (.inl true))) - v (.inr (.inr (.inl false)))
  let r := v (.inr (.inr (.inr ())))
  have cost (x : X) : ∑ t, w t * D.cost t.1 x ≤ c := by
    have h := eqs (.inl x) (mem_univ _)
    simp [Fintype.sum_sum_type, Fintype.sum_bool, coef, mul_ite] at h
    have hk := hv (.inr (.inl x))
    simp only [w, c, Fintype.sum_prod_type]
    linarith
  have rows (x : X) (y : A) : ∑ t, w t * hit (D.out t x) y = r * P x y := by
    have h := eqs (.inr (x, y)) (mem_univ _)
    simp [Fintype.sum_sum_type, Fintype.sum_bool, coef] at h
    simp only [w, r, Fintype.sum_prod_type]
    linarith
  have hz : r * z ≤ c := by
    rcases (show 0 ≤ r from hv _).eq_or_lt with hr | hr
    · obtain ⟨x⟩ := ‹Nonempty X›
      rw [← hr, zero_mul]
      exact le_trans (sum_nonneg fun t _ => mul_nonneg (hv _) (D.nonneg _ x)) (cost x)
    · have hw : D.Feasible P (fun t => w t / r) (c / r) := by
        refine ⟨fun t => div_nonneg (hv _) hr.le, fun x => ?_, fun x y => ?_⟩
        · simp only [div_mul_eq_mul_div, ← sum_div]
          exact div_le_div_of_nonneg_right (cost x) hr.le
        · simp only [div_mul_eq_mul_div, ← sum_div, rows]
          exact mul_div_cancel_left₀ _ hr.ne'
      rw [mul_comm]
      exact (le_div_iff hr).mp (lower _ _ hw)
  simp [Fintype.sum_sum_type, Fintype.sum_bool, rhs]
  simp only [r, c] at hz
  linarith

/-- Every common lower bound on feasible budgets has a dual witness. -/
theorem witness [Nonempty X] (lower : ∀ w c, D.Feasible P w c → z ≤ c) :
    ∃ d : D.Certificate A, z ≤ d.value P := by
  obtain ⟨v, hv⟩ := Elimination.solve univ (coef D P) (rhs z) (balanced lower)
  let μ (x : X) := v (.inl x)
  let u (x : X) (y : A) := v (.inr (x, y))
  have nn (x : X) : 0 ≤ μ x := by
    have h := hv (.inr (.inl x))
    simpa [Fintype.sum_sum_type, coef, rhs, ite_mul, μ] using h
  have norm : ∑ x, μ x = 1 := by
    have hi := hv (.inr (.inr (.inl true)))
    have lo := hv (.inr (.inr (.inl false)))
    simp [Fintype.sum_sum_type, coef, rhs] at hi lo
    exact le_antisymm hi lo
  have bound (t : Tree S L A) :
      ∑ x, pay u x (D.out t x) ≤ ∑ x, μ x * D.cost t.1 x := by
    have h := hv (.inl t)
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, coef, rhs, neg_mul,
      sum_neg_distrib] at h
    simp only [← pay_sum, u, μ, mul_comm (v (.inl _)) _]
    linarith
  refine ⟨⟨μ, u, nn, norm, bound⟩, ?_⟩
  have h := hv (.inr (.inr (.inr ())))
  simpa [Fintype.sum_sum_type, Fintype.sum_prod_type, coef, rhs, Certificate.value, u] using h

/-- Strong duality and dual attainment for any feasible finite erasure LP. -/
theorem strong [Nonempty X] (hp : (D.budgets P).Nonempty) :
    ∃ d : D.Certificate A, d.value P = D.price P := by
  obtain ⟨d, hd⟩ := witness (D := D) (P := P) (z := D.price P)
    (fun _ _ hw => hw.price_le)
  exact ⟨d, le_antisymm (d.le_price hp) hd⟩

end Duality

/-! ## Merging tree weights and output masses

A pushforward adds all weights in a fiber. It does not select a single
preimage. The identity for pairing with a test function is useful both
for costs and for output probabilities. -/

section Push
variable [Fintype A] [Fintype B]

def push (q : A → B) (w : A → ℝ) (b : B) : ℝ :=
  ∑ a, if q a = b then w a else 0

theorem push_nonneg (q : A → B) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) (b : B) :
    0 ≤ push q w b := by
  apply sum_nonneg
  intro a _
  split
  · exact hw a
  · exact le_rfl

theorem push_pair (q : A → B) (w : A → ℝ) (g : B → ℝ) :
    ∑ b, push q w b * g b = ∑ a, w a * g (q a) := by
  simp only [push, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem push_total (q : A → B) (w : A → ℝ) :
    ∑ b, push q w b = ∑ a, w a := by
  simpa using push_pair q w (fun _ => 1)

def mapTree (q : A → B) (t : Tree S L A) : Tree S L B := rename (some ∘ q) t

private theorem count_map (q : A → B) (o : Option A) (b : B) :
    hit (o.bind (some ∘ q)) b =
      ∑ a, if q a = b then hit o a else 0 := by
  cases o with
  | none => simp [hit]
  | some a =>
    simp only [hit, Option.bind_some, Function.comp_apply, Option.some.injEq]
    rw [sum_eq_single a]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp

variable [Fintype S] [Fintype L] [DecidableEq L] {D : Block X S L}
  {P : X → A → ℝ} {w : Tree S L A → ℝ} {c : ℝ}

theorem Block.Feasible.map (hw : D.Feasible P w c) (q : A → B) :
    D.Feasible (fun x => push q (P x)) (push (mapTree q) w) c := by
  refine ⟨push_nonneg _ hw.nonneg, fun x => ?_, fun x b => ?_⟩
  · rw [push_pair]
    exact hw.cost_le x
  · rw [push_pair]
    simp only [mapTree, Block.out_rename, count_map, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [push, ← hw.exact_row]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : q a = b <;> simp [h]

end Push

/-! ## Signed posteriors

No normalization is needed in the pairing argument. The signed coordinate
can be arbitrary at zero mass. Real two-row arrays and their deterministic
coarsenings have explicit representatives below. -/

structure Posterior (A : Type) where
  p : A → ℝ
  b : A → ℝ
  nonneg : ∀ y, 0 ≤ p y

namespace Posterior

def rows (R : Posterior A) (f : X → ℝ) (x : X) (y : A) : ℝ :=
  R.p y * (1 + f x * R.b y)

def fromRows (plus minus : A → ℝ) (hp : ∀ y, 0 ≤ plus y) (hm : ∀ y, 0 ≤ minus y) :
    Posterior A where
  p := fun y => (plus y + minus y) / 2
  b := fun y => (plus y - minus y) / (plus y + minus y)
  nonneg := fun y => div_nonneg (add_nonneg (hp y) (hm y)) (by norm_num)

theorem fromRows_eq {plus minus : A → ℝ} (hp : ∀ y, 0 ≤ plus y) (hm : ∀ y, 0 ≤ minus y)
    (f : X → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (x : X) :
    (fromRows plus minus hp hm).rows f x = if f x = 1 then plus else minus := by
  funext y
  have h1 := hp y
  have h2 := hm y
  by_cases h : plus y + minus y = 0
  · have hp0 : plus y = 0 := by linarith
    have hm0 : minus y = 0 := by linarith
    simp [rows, fromRows, hp0, hm0, ite_apply]
  rcases hf x with hx | hx <;>
    simp [rows, fromRows, hx] <;> field_simp <;> ring

variable [Fintype A]

def moment (R : Posterior A) (y : A) := R.p y * R.b y

def merge (R : Posterior A) (q : A → B) : Posterior B where
  p := push q R.p
  b := fun b => push q R.moment b / push q R.p b
  nonneg := push_nonneg _ R.nonneg

/-- Empty fibers and fibers of zero mass have zero first moment. -/
theorem merge_moment (R : Posterior A) (q : A → B) (b : B) :
    (R.merge q).moment b = push q R.moment b := by
  change push q R.p b * (push q R.moment b / push q R.p b) = _
  by_cases h : push q R.p b = 0
  · rw [h, zero_mul, eq_comm]
    have hh (a : A) : 0 ≤ (if q a = b then R.p a else 0) := by
      split
      · exact R.nonneg _
      · exact le_rfl
    have hz := (sum_eq_zero_iff_of_nonneg (fun a _ => hh a)).mp h
    apply sum_eq_zero
    intro a ha
    have ha' := hz a ha
    by_cases e : q a = b
    · simp [e] at ha'
      simp [e, moment, ha']
    · simp [e]
  · exact mul_div_cancel₀ _ h

theorem merge_rows (R : Posterior A) (f : X → ℝ) (q : A → B) (x : X) :
    (R.merge q).rows f x = push q (R.rows f x) := by
  funext b
  calc
    _ = (R.merge q).p b + f x * (R.merge q).moment b := by
      unfold rows moment
      ring
    _ = push q R.p b + f x * push q R.moment b := by rw [merge_moment]; rfl
    _ = _ := by
      simp only [push, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : q a = b
      · simp only [if_pos h, rows, moment]
        ring
      · simp [h]

end Posterior

/-! ## The common convex function -/

namespace Block.Certificate
variable [Fintype X] {D : Block X S L} (d : D.Certificate A) (f : X → ℝ)

def line (j : Option A) (z : ℝ) : ℝ := ∑ x, (1 + f x * z) * pay d.u x j

theorem line_affine (j : Option A) (z t a b : ℝ) (hab : a + b = 1) :
    d.line f j (a * z + b * t) = a * d.line f j z + b * d.line f j t := by
  simp only [line, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [show b = 1 - a by linarith]
  ring

variable [Fintype A]

private theorem hasWinner (z : ℝ) :
    ∃ j, ∀ i, d.line f i z ≤ d.line f j z := by
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun i => d.line f i z)
    (show (univ : Finset (Option A)).Nonempty from ⟨none, mem_univ _⟩)
  exact ⟨j, fun i => hj i (mem_univ _)⟩

def winner (z : ℝ) : Option A := Classical.choose (d.hasWinner f z)

def phi (z : ℝ) : ℝ := d.line f (d.winner f z) z

theorem line_le (j : Option A) (z : ℝ) : d.line f j z ≤ d.phi f z :=
  Classical.choose_spec (d.hasWinner f z) j

theorem phi_max (z : ℝ) :
    IsGreatest (Set.range (fun j => d.line f j z)) (d.phi f z) := by
  refine ⟨⟨d.winner f z, rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact d.line_le f j z

theorem phi_nonneg (z : ℝ) : 0 ≤ d.phi f z := by
  simpa [line, pay] using d.line_le f none z

theorem phi_zero : d.phi f 0 = 0 := by
  refine le_antisymm ?_ (d.phi_nonneg f 0)
  simpa [phi, line] using d.column_sum (d.winner f 0)

theorem phi_convex : ConvexOn ℝ Set.univ (d.phi f) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ t _ a b ha hb hab
  simp only [smul_eq_mul]
  let j := d.winner f (a * z + b * t)
  change d.line f j (a * z + b * t) ≤ _
  rw [line_affine _ _ _ _ _ _ _ hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (d.line_le f j z) ha)
    (mul_le_mul_of_nonneg_left (d.line_le f j t) hb)

/-- One winning label per new letter, shared over *all* physical inputs. -/
def best (R : Posterior B) : D.Certificate B :=
  d.pull (fun y => d.winner f (R.b y))

variable [Fintype B]

def score (R : Posterior B) : ℝ := ∑ y, R.p y * d.phi f (R.b y)

theorem pull_value (R : Posterior B) (q : B → Option A) :
    (d.pull q).value (R.rows f) = ∑ y, R.p y * d.line f (q y) (R.b y) := by
  simp only [value, pull, Posterior.rows, line, mul_sum, mul_assoc]
  rw [sum_comm]

theorem best_value (R : Posterior B) :
    (d.best f R).value (R.rows f) = d.score f R :=
  d.pull_value f R (fun y => d.winner f (R.b y))

/-- Exact optimization over all relabelings, including repetitions and erasures. -/
theorem score_max (R : Posterior B) :
    IsGreatest (Set.range fun q : B → Option A => (d.pull q).value (R.rows f))
      (d.score f R) := by
  refine ⟨⟨fun y => d.winner f (R.b y), d.best_value f R⟩, ?_⟩
  rintro _ ⟨q, rfl⟩
  change (d.pull q).value (R.rows f) ≤ _
  rw [pull_value]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (d.line_le f _ _) (R.nonneg y)

theorem value_le_score (P : Posterior A) :
    d.value (P.rows f) ≤ d.score f P :=
  (d.score_max f P).2 (Set.mem_range_self (some : A → Option A))

variable [Fintype S] [Fintype L] [DecidableEq L]

/-- Weak bound against a concrete sampler or an unnormalized mixture. -/
theorem score_le_budget (R : Posterior B) {w : Tree S L B → ℝ} {c : ℝ}
    (hw : D.Feasible (R.rows f) w c) : d.score f R ≤ c := by
  rw [← best_value]
  exact (d.best f R).weak hw

/-- The alphabet of the target is independent of that of the certificate. -/
theorem universal (R : Posterior B) (hr : (D.budgets (R.rows f)).Nonempty) :
    d.score f R ≤ D.price (R.rows f) := by
  rw [← best_value]
  exact (d.best f R).le_price hr

/-- Any attaining witness already supports its own target. -/
theorem score_eq_of_optimal (P : Posterior A) (hp : (D.budgets (P.rows f)).Nonempty)
    (opt : d.value (P.rows f) = D.price (P.rows f)) :
    d.score f P = D.price (P.rows f) :=
  le_antisymm (d.universal f P hp) (opt ▸ d.value_le_score f P)

end Block.Certificate

namespace Block
variable [Fintype X] [Fintype S] [Fintype L] [DecidableEq L] [Fintype A] [Fintype B]
  {D : Block X S L} (f : X → ℝ)

/-- (C), with attainment from finite duality. -/
theorem price_max [Nonempty X] (P : Posterior A) (hp : (D.budgets (P.rows f)).Nonempty) :
    IsGreatest (Set.range fun d : D.Certificate A => d.score f P) (D.price (P.rows f)) := by
  obtain ⟨d, hd⟩ := Duality.strong hp
  refine ⟨⟨d, d.score_eq_of_optimal f P hp hd⟩, ?_⟩
  rintro _ ⟨e, rfl⟩
  exact e.universal f P hp

theorem budgets_merge (P : Posterior A) (q : A → B) :
    D.budgets (P.rows f) ⊆ D.budgets ((P.merge q).rows f) := by
  rintro c ⟨w, hw⟩
  have he : (P.merge q).rows f = fun x => push q (P.rows f x) :=
    funext (fun x => P.merge_rows f q x)
  rw [he]
  exact ⟨_, hw.map q⟩

/-- Fix the witness before the partition. No surjectivity or mass floor. -/
theorem Certificate.repartition (d : D.Certificate A) (R : Posterior B)
    (hr : (D.budgets (R.rows f)).Nonempty) {K : Type} [Fintype K] (q : B → K) :
    d.score f (R.merge q) ≤ D.price ((R.merge q).rows f) :=
  d.universal f _ (hr.mono (budgets_merge f R q))

/-- A single maximizer at P supplies all the lower bounds at once. -/
theorem common_witness [Nonempty X] (P : Posterior A) (hp : (D.budgets (P.rows f)).Nonempty) :
    ∃ d : D.Certificate A, d.score f P = D.price (P.rows f) ∧
      ∀ (B : Type) [Fintype B] (q : A → B),
        d.score f (P.merge q) ≤ D.price ((P.merge q).rows f) := by
  obtain ⟨d, hd⟩ := (price_max f P hp).1
  exact ⟨d, hd, fun _ _ q => d.repartition f P hp q⟩

end Block

/-! ## Relation to normalized samplers

A fixed list of skeletons need not implement a restart. We state the
required operational closure at the level of *two deterministic trees*.
With it, one retry against an arbitrary normalized sampler suffices for
an infimum argument. No independence of trial cost and success is used. -/

namespace Block

def fail (o : Option A) : ℝ := if o = none then 1 else 0

def CanRetry (D : Block X S L) (A : Type) : Prop :=
  ∀ t u : Tree S L A, ∃ s : Tree S L A, ∀ x,
    D.out s x = (D.out t x).orElse (fun _ => D.out u x) ∧
    D.cost s.1 x ≤ D.cost t.1 x + fail (D.out t x) * D.cost u.1 x

variable [Fintype S] [Fintype L] [DecidableEq L] [Fintype A] (D : Block X S L)

def normalized (P : X → A → ℝ) : Set ℝ :=
  {c | ∃ w, D.Feasible P w c ∧ ∑ t, w t = 1}

def samplerPrice (P : X → A → ℝ) : ℝ := sInf (D.normalized P)

variable {D} {P : X → A → ℝ} {w v : Tree S L A → ℝ} {c b : ℝ}

private theorem hit_retry (o r : Option A) (y : A) :
    hit (o.orElse (fun _ => r)) y = hit o y + fail o * hit r y := by
  cases o <;> simp [fail, hit]

theorem Feasible.failure_mass (hw : D.Feasible P w c)
    (rows : ∀ x, ∑ y, P x y = 1) (x : X) :
    ∑ t, w t * fail (D.out t x) = (∑ t, w t) - 1 := by
  have complement (o : Option A) : fail o + ∑ y, hit o y = 1 := by
    cases o with
    | none => simp [hit, fail]
    | some a =>
      simp only [fail, hit, Option.some.injEq, if_neg (Option.some_ne_none a), zero_add]
      rw [sum_ite_eq]
      simp
  rw [eq_sub_iff_add_eq, ← rows x]
  simp only [← hw.exact_row]
  rw [sum_comm (s := (univ : Finset A)), ← sum_add_distrib]
  exact sum_congr rfl fun t _ => by rw [← mul_sum, ← mul_add, complement, mul_one]

theorem Feasible.one_le [Nonempty X] (hw : D.Feasible P w c)
    (rows : ∀ x, ∑ y, P x y = 1) : 1 ≤ ∑ t, w t := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [← sub_nonneg, ← hw.failure_mass rows x]
  apply sum_nonneg
  intro t _
  apply mul_nonneg (hw.nonneg _)
  unfold fail
  split <;> simp

theorem Feasible.no_failure (hw : D.Feasible P w c) (hw1 : ∑ t, w t = 1)
    (rows : ∀ x, ∑ y, P x y = 1) (t : Tree S L A) (ht : 0 < w t) (x : X) :
    D.out t x ≠ none := by
  have nz := hw.failure_mass rows x
  rw [hw1, sub_self] at nz
  have nn (s : Tree S L A) : 0 ≤ w s * fail (D.out s x) := by
    apply mul_nonneg (hw.nonneg s)
    unfold fail
    split <;> simp
  have ht0 := (sum_eq_zero_iff_of_nonneg (fun s _ => nn s)).mp nz t (mem_univ _)
  intro e
  simp [fail, e] at ht0
  exact ht.ne' ht0

private theorem product_sum {T : Type} [Fintype T] (w v a h r : T → ℝ)
    (hv : ∑ t, v t = 1) :
    ∑ p : T × T, w p.1 * v p.2 * (a p.1 + h p.1 * r p.2) =
    (∑ t, w t * a t) + (∑ t, w t * h t) * ∑ u, v u * r u := by
  rw [Fintype.sum_prod_type, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  calc
    _ = ∑ u, (w t * a t * v u + w t * h t * (v u * r u)) := by
      refine sum_congr rfl fun u _ => ?_
      ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hv, mul_one, ← mul_sum]

/-- Draw a tree from w/W and, on erasure only, run an exact fallback v. -/
theorem Feasible.retry [Nonempty X] (hw : D.Feasible P w c)
    (closed : D.CanRetry A) (rows : ∀ x, ∑ y, P x y = 1)
    (hb : b ∈ D.normalized P) :
    (c + ((∑ t, w t) - 1) * b) / (∑ t, w t) ∈ D.normalized P := by
  obtain ⟨v, hv, hv1⟩ := hb
  let W := ∑ t, w t
  have hW : 0 ≤ W - 1 := sub_nonneg.mpr (hw.one_le rows)
  have pos : 0 < W := by linarith
  let g (p : Tree S L A × Tree S L A) := Classical.choose (closed p.1 p.2)
  have spec (p : Tree S L A × Tree S L A) (x : X) :=
    Classical.choose_spec (closed p.1 p.2) x
  let m (p : Tree S L A × Tree S L A) := w p.1 * v p.2 / W
  have nn (p : Tree S L A × Tree S L A) : 0 ≤ m p :=
    div_nonneg (mul_nonneg (hw.nonneg _) (hv.nonneg _)) pos.le
  refine ⟨push g m, ⟨push_nonneg _ nn, fun x => ?_, fun x y => ?_⟩, ?_⟩
  · rw [push_pair]
    calc
      _ ≤ ∑ p, m p * (D.cost p.1.1 x + fail (D.out p.1 x) * D.cost p.2.1 x) :=
        sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (spec p x).2 (nn p)
      _ ≤ _ := by
        simp only [m, div_mul_eq_mul_div, ← sum_div]
        rw [product_sum w v (fun t => D.cost t.1 x) (fun t => fail (D.out t x))
          (fun t => D.cost t.1 x) hv1, hw.failure_mass rows]
        exact div_le_div_of_nonneg_right
          (add_le_add (hw.cost_le x) (mul_le_mul_of_nonneg_left (hv.cost_le x) hW)) pos.le
  · rw [push_pair]
    have hout (p : Tree S L A × Tree S L A) :
        D.out (g p) x = (D.out p.1 x).orElse (fun _ => D.out p.2 x) := (spec p x).1
    simp only [hout, hit_retry, m, div_mul_eq_mul_div, ← sum_div]
    rw [product_sum w v (fun t => hit (D.out t x) y) (fun t => fail (D.out t x))
      (fun t => hit (D.out t x) y) hv1, hw.failure_mass rows, hw.exact_row, hv.exact_row]
    apply (div_eq_iff pos.ne').mpr
    dsimp only [W]
    ring
  · rw [push_total, Fintype.sum_prod_type]
    simp only [m, ← sum_div, ← mul_sum, hv1, mul_one]
    exact div_self pos.ne'

theorem normalized_subset : D.normalized P ⊆ D.budgets P := by
  rintro _ ⟨w, hw, _⟩
  exact ⟨w, hw⟩

theorem price_le_sampler [Nonempty X] (hp : (D.normalized P).Nonempty) :
    D.price P ≤ D.samplerPrice P := by
  refine le_csInf hp ?_
  rintro _ ⟨w, hw, _⟩
  exact hw.price_le

/-- Moving the fallback budget down to its infimum cancels the retry
factor. Neither LP is assumed to have a primal optimizer. -/
theorem price_eq_sampler [Nonempty X] (hp : (D.normalized P).Nonempty)
    (closed : D.CanRetry A) (rows : ∀ x, ∑ y, P x y = 1) :
    D.price P = D.samplerPrice P := by
  refine le_antisymm (price_le_sampler hp) (le_csInf (hp.mono normalized_subset) ?_)
  rintro c ⟨w, hw⟩
  have low : BddBelow (D.normalized P) := by
    refine ⟨D.price P, ?_⟩
    rintro _ ⟨v, hv, _⟩
    exact hv.price_le
  let W := ∑ t, w t
  have hW : 1 ≤ W := hw.one_le rows
  have trial (b) (hb : b ∈ D.normalized P) :
      D.samplerPrice P * W ≤ c + (W - 1) * b :=
    (le_div_iff (show 0 < W by linarith)).mp
      (csInf_le low (hw.retry closed rows hb))
  rcases hW.eq_or_lt with he | hgt
  · obtain ⟨b, hb⟩ := hp
    simpa [← he] using trial b hb
  · have pos := sub_pos.mpr hgt
    have h : (D.samplerPrice P * W - c) / (W - 1) ≤ D.samplerPrice P := by
      refine le_csInf hp fun b hb => (div_le_iff pos).mpr ?_
      linarith [trial b hb]
    linarith [(div_le_iff pos).mp h]

variable [Fintype B]

theorem normalized_merge (R : Posterior A) (f : X → ℝ) (q : A → B) :
    D.normalized (R.rows f) ⊆ D.normalized ((R.merge q).rows f) := by
  rintro c ⟨w, hw, hw1⟩
  have he : (R.merge q).rows f = fun x => push q (R.rows f x) :=
    funext (fun x => R.merge_rows f q x)
  rw [he]
  exact ⟨_, hw.map q, (push_total _ _).trans hw1⟩

variable [Fintype X]

theorem Certificate.sampler_lower (d : D.Certificate A) (f : X → ℝ) (R : Posterior B)
    (hr : (D.normalized (R.rows f)).Nonempty) :
    d.score f R ≤ D.samplerPrice (R.rows f) := by
  refine le_csInf hr ?_
  rintro _ ⟨w, hw, _⟩
  exact d.score_le_budget f R hw

/-- (C) for normalized samplers. Only the original alphabet needs retry
closure. The same function bounds every repartition of every other target. -/
theorem sampler_support [Nonempty X] (f : X → ℝ) (R : Posterior A)
    (hr : (D.normalized (R.rows f)).Nonempty)
    (closed : D.CanRetry A) (rows : ∀ x, ∑ y, R.rows f x y = 1) :
    IsGreatest (Set.range fun d : D.Certificate A => d.score f R)
      (D.samplerPrice (R.rows f)) ∧
    ∃ d : D.Certificate A, d.score f R = D.samplerPrice (R.rows f) ∧
      ∀ (B : Type) [Fintype B] (U : Posterior B), (D.normalized (U.rows f)).Nonempty →
        ∀ (K : Type) [Fintype K] (q : B → K),
          d.score f (U.merge q) ≤ D.samplerPrice ((U.merge q).rows f) := by
  have eq := price_eq_sampler hr closed rows
  have h := price_max f R (hr.mono normalized_subset)
  rw [eq] at h
  obtain ⟨d, hd⟩ := h.1
  exact ⟨h, d, hd, fun _ _ U hu _ _ q =>
    d.sampler_lower f _ (hu.mono (normalized_merge U f q))⟩

end Block

/-! ## Why the tree family matters

A restricted menu offers a free constant, a partial test for either
half at cost 1, and the full sign at cost 3. Each partial test collapses
the entire other half onto a single leaf. Two partial tests can pay for
an erasure LP of cost 2, but an exact normalized sampler must use the
full test. This menu does not model all decision trees. -/

namespace Restricted
open Block

abbrev Input := Bool × Bool
abbrev Test := Option (Option Bool)
abbrev Leaf := Option Bool
abbrev Ticket := Tree Test Leaf Bool

def menu : Block Input Test Leaf where
  leaf
    | none, _ => none
    | some none, x => some x.2
    | some (some i), x => if x.1 = i then some x.2 else none
  cost
    | none, _ => 0
    | some none, _ => 3
    | some (some _), _ => 1
  nonneg := by
    rintro (_ | (_ | _)) x <;> norm_num
  idle := ⟨none, fun _ => rfl⟩

def sign (x : Input) : ℝ := if x.2 then 1 else -1

def channel : Posterior Bool where
  p := fun _ => 1 / 2
  b := fun y => if y then 1 else -1
  nonneg := fun _ => by norm_num

private theorem entry (x : Input) (y : Bool) :
    channel.rows sign x y = hit (some x.2) y := by
  rcases x with ⟨i, z⟩
  cases z <;> cases y <;> norm_num [Posterior.rows, channel, sign, hit]

private theorem total (x : Input) : ∑ y, channel.rows sign x y = 1 := by
  rcases x with ⟨i, z⟩
  cases z <;> simp [entry, hit, Fintype.sum_bool]

private theorem partial_budget : (2 : ℝ) ∈ menu.budgets (channel.rows sign) := by
  let g (i : Bool) : Ticket := (some (some i), id)
  let w : Bool → ℝ := fun _ => 1
  refine ⟨push g w, push_nonneg g (fun _ => zero_le_one), fun x => ?_, fun x y => ?_⟩
  · rw [push_pair, Fintype.sum_bool]
    norm_num [w, g, menu]
  · rw [push_pair, Fintype.sum_bool, entry]
    rcases x with ⟨i, z⟩
    cases i <;> simp [g, w, menu, out, hit]

private theorem full_budget : (3 : ℝ) ∈ menu.normalized (channel.rows sign) := by
  let g (_ : Unit) : Ticket := (some none, id)
  let w : Unit → ℝ := fun _ => 1
  refine ⟨push g w, ⟨push_nonneg g (fun _ => zero_le_one), fun x => ?_, fun x y => ?_⟩, ?_⟩
  · rw [push_pair, Fintype.sum_unique]
    simp [g, w, menu]
  · rw [push_pair, Fintype.sum_unique, entry]
    simp [g, w, menu, out]
  · rw [push_total, Fintype.sum_unique]

private theorem forced_full {w : Ticket → ℝ} {c : ℝ}
    (hw : menu.Feasible (channel.rows sign) w c) (hn : ∑ t, w t = 1)
    (t : Ticket) (ht : 0 < w t) : t.1 = some none := by
  have exact_out (x : Input) : menu.out t x = some x.2 := by
    cases ho : menu.out t x with
    | none => exact (hw.no_failure hn total t ht x ho).elim
    | some y =>
      by_cases hy : x.2 = y
      · rw [hy]
      have h := hw.exact_row x y
      have hzero : hit (some x.2) y = 0 := by simp [hit, hy]
      rw [entry, hzero] at h
      have nn (s : Ticket) : 0 ≤ w s * hit (menu.out s x) y := by
        apply mul_nonneg (hw.nonneg _)
        unfold hit
        split <;> simp
      have hz := (sum_eq_zero_iff_of_nonneg (fun s _ => nn s)).mp h t (mem_univ _)
      simp [ho, hit] at hz
      exact (ht.ne' hz).elim
  have separate (i : Bool) : menu.leaf t.1 (i, true) ≠ menu.leaf t.1 (i, false) := by
    intro e
    have he : menu.out t (i, true) = menu.out t (i, false) := congrArg t.2 e
    simp [exact_out] at he
  rcases h : t.1 with _ | (_ | i)
  · have hf := separate true
    simp [h, menu] at hf
  · rfl
  · have hf := separate (!i)
    cases i <;> simp [h, menu] at hf

/-- Even changing the certificate alphabet cannot recover the missing unit. -/
theorem gap :
    menu.price (channel.rows sign) ≤ 2 ∧
    (∀ (A : Type) [Fintype A] (d : menu.Certificate A), d.score sign channel ≤ 2) ∧
    menu.samplerPrice (channel.rows sign) = 3 ∧ ¬ menu.CanRetry Bool := by
  obtain ⟨w, hw⟩ := partial_budget
  have upper := hw.price_le
  have lower : (3 : ℝ) ∈ lowerBounds (menu.normalized (channel.rows sign)) := by
    rintro c ⟨v, hv, hn⟩
    let x : Input := (false, false)
    calc
      (3 : ℝ) = (∑ t, v t) * 3 := by rw [hn, one_mul]
      _ = ∑ t, v t * menu.cost t.1 x := by
        rw [sum_mul]
        refine sum_congr rfl fun t _ => ?_
        rcases (hv.nonneg t).eq_or_lt with he | hp
        · rw [← he, zero_mul, zero_mul]
        · rw [forced_full hv hn t hp]
          rfl
      _ ≤ c := hv.cost_le x
  have feasible : (menu.normalized (channel.rows sign)).Nonempty := ⟨_, full_budget⟩
  have eq : menu.samplerPrice (channel.rows sign) = 3 :=
    le_antisymm (csInf_le ⟨_, lower⟩ full_budget) (le_csInf feasible lower)
  refine ⟨upper, fun _ _ d => d.score_le_budget sign channel hw, eq, fun closed => ?_⟩
  linarith [price_eq_sampler feasible closed total]

end Restricted

end MkReward

/-! Kernel dependency checks for the main results. -/
#print axioms MkReward.Elimination.solve
#print axioms MkReward.Block.Certificate.pull
#print axioms MkReward.Block.Certificate.weak
#print axioms MkReward.Duality.strong
#print axioms MkReward.Block.Feasible.map
#print axioms MkReward.Posterior.fromRows_eq
#print axioms MkReward.Posterior.merge_rows
#print axioms MkReward.Block.Certificate.phi_max
#print axioms MkReward.Block.Certificate.phi_nonneg
#print axioms MkReward.Block.Certificate.phi_zero
#print axioms MkReward.Block.Certificate.phi_convex
#print axioms MkReward.Block.Certificate.score_max
#print axioms MkReward.Block.Certificate.universal
#print axioms MkReward.Block.Certificate.score_eq_of_optimal
#print axioms MkReward.Block.Certificate.repartition
#print axioms MkReward.Block.price_max
#print axioms MkReward.Block.common_witness
#print axioms MkReward.Block.Feasible.no_failure
#print axioms MkReward.Block.Feasible.retry
#print axioms MkReward.Block.price_eq_sampler
#print axioms MkReward.Block.sampler_support
#print axioms MkReward.Restricted.gap
