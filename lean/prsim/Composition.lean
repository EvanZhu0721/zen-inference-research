import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A prior-dependent cost bound for composition of finite decision trees

The main result is PrSim.composition. A Simulator supplies the common tape,
its outer trees, a leaf decoder, and the single-block read identity.
PrSim.hybrid_read gives an alternative way to discharge the last field.
Only the sensitivity and error corollaries need a function being computed.
-/

noncomputable section
open Finset
namespace PrSim

/-! Finite laws, joint observations and total variation. -/

abbrev Prior (p : ℝ) := 0 ≤ p ∧ p ≤ 1

structure Law (A : Type) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace Law

variable {A B : Type} [Fintype A] [Fintype B]

def mean (u : Law A) (f : A → ℝ) := ∑ a, u.mass a * f a

theorem mono (u : Law A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    u.mean f ≤ u.mean g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (u.nonneg a)

theorem mean_mul (u : Law A) (c : ℝ) (f : A → ℝ) :
    u.mean (fun a => c * f a) = c * u.mean f := by
  simp only [mean, mul_sum, mul_left_comm c]

theorem mean_sum (u : Law A) (f : A → B → ℝ) :
    u.mean (fun a => ∑ b, f a b) = ∑ b, u.mean (fun a => f a b) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

theorem exchange (u : Law A) (v : Law B) (f : A → B → ℝ) :
    u.mean (fun a => v.mean (f a)) = v.mean (fun b => u.mean (fun a => f a b)) := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

def mix (u : Bool → Law A) (p : ℝ) (hp : Prior p) : Law A where
  mass a := (1-p) * (u false).mass a + p * (u true).mass a
  nonneg a := add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) ((u false).nonneg a))
    (mul_nonneg hp.1 ((u true).nonneg a))
  total := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, total, total]; ring

theorem mean_mix (u : Bool → Law A) {p : ℝ} (hp : Prior p) (f : A → ℝ) :
    (mix u p hp).mean f = (1-p) * (u false).mean f + p * (u true).mean f := by
  simp only [mean, mix, add_mul, mul_assoc, sum_add_distrib, mul_sum]

def bind (u : Law A) (k : A → Law B) : Law B where
  mass b := u.mean fun a => (k a).mass b
  nonneg b := sum_nonneg fun a _ => mul_nonneg (u.nonneg a) ((k a).nonneg b)
  total := by
    unfold mean
    rw [sum_comm]
    simp only [← mul_sum, total, mul_one]

theorem mean_bind (u : Law A) (k : A → Law B) (f : B → ℝ) :
    (u.bind k).mean f = u.mean fun a => (k a).mean f := by
  simp only [mean, bind, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

open scoped Classical in
def map (u : Law A) (g : A → B) : Law B where
  mass b := ∑ a, if g a = b then u.mass a else 0
  nonneg b := sum_nonneg fun a _ => by split; exact u.nonneg a; exact le_rfl
  total := by rw [sum_comm]; simp [total]

theorem mean_map (u : Law A) (g : A → B) (f : B → ℝ) :
    (u.map g).mean f = u.mean fun a => f (g a) := by
  classical
  simp only [mean, map, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem by_test {u v : Law A} (h : ∀ f : A → ℝ, u.mean f = v.mean f) : u = v := by
  classical
  have hm : u.mass = v.mass := by
    funext a
    simpa [mean, mul_ite] using h (fun x => if x = a then 1 else 0)
  cases u
  cases v
  congr

def tv (u v : Law A) : ℝ := (∑ a, |u.mass a - v.mass a|) / 2

theorem tv_map (u v : Law A) (g : A → B) : tv (u.map g) (v.map g) ≤ tv u v := by
  classical
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  have diff (P : Prop) [Decidable P] (a b : ℝ) :
      (if P then a else 0) - (if P then b else 0) = if P then a - b else 0 := by
    split <;> simp
  simp only [map, ← sum_sub_distrib, diff]
  refine (sum_le_sum fun b _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  simp [apply_ite abs]

theorem sum_fibers {D : A → Type} [∀ a, Fintype (D a)] (f : Sigma D → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, f ⟨a,b⟩ :=
  Finset.sum_sigma univ (fun _ => univ) f

variable {D : A → Type} [∀ a, Fintype (D a)]

/-- The first observation identifies which tree supplied the second. -/
def joint (u : Law A) (k : ∀ a, Law (D a)) : Law (Sigma D) where
  mass x := u.mass x.1 * (k x.1).mass x.2
  nonneg x := mul_nonneg (u.nonneg _) ((k _).nonneg _)
  total := by rw [sum_fibers]; simp only [← mul_sum, total, mul_one]

theorem mean_joint (u : Law A) (k : ∀ a, Law (D a)) (f : Sigma D → ℝ) :
    (u.joint k).mean f = u.mean fun a => (k a).mean (fun b => f ⟨a,b⟩) := by
  unfold mean
  rw [sum_fibers]
  simp only [joint, mul_assoc, mul_sum]

theorem tv_joint (u : Law A) (k l : ∀ a, Law (D a)) :
    tv (u.joint k) (u.joint l) = u.mean fun a => tv (k a) (l a) := by
  unfold tv mean
  rw [sum_fibers]
  simp only [joint, ← mul_sub, abs_mul, abs_of_nonneg (u.nonneg _), ← mul_sum,
    sum_div, mul_div_assoc]

theorem preimage {u : Law A} {g : A → B} {b : B} (h : (u.map g).mass b ≠ 0) :
    ∃ a, u.mass a ≠ 0 ∧ g a = b := by
  classical
  by_contra hn
  apply h
  refine sum_eq_zero fun a _ => ?_
  split
  · exact by_contra fun ha => hn ⟨a,ha,by assumption⟩
  · rfl

theorem image {u : Law A} (g : A → B) {a : A} (h : u.mass a ≠ 0) :
    (u.map g).mass (g a) ≠ 0 := by
  classical
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun x => if g x = g a then u.mass x else 0)
    (fun x _ => by dsimp only; split; exact u.nonneg x; exact le_rfl) (mem_univ a))
  simpa using lt_of_le_of_ne (u.nonneg a) (Ne.symm h)

theorem tv_separate (u v : Law A)
    (h : ∀ a, u.mass a ≠ 0 → v.mass a ≠ 0 → False) : tv u v = 1 := by
  have ha (a : A) : |u.mass a - v.mass a| = u.mass a + v.mass a := by
    by_cases hu : u.mass a = 0
    · simp [hu, abs_of_nonneg (v.nonneg a)]
    · have hv : v.mass a = 0 := by_contra (h a hu)
      simp [hv, abs_of_nonneg (u.nonneg a)]
  simp_rw [tv, ha, sum_add_distrib, total]
  norm_num

theorem mono_on (u : Law A) {f g : A → ℝ} (h : ∀ a, u.mass a ≠ 0 → f a ≤ g a) :
    u.mean f ≤ u.mean g := by
  refine sum_le_sum fun a _ => ?_
  by_cases ha : u.mass a = 0
  · simp [ha]
  exact mul_le_mul_of_nonneg_left (h a ha) (u.nonneg a)

theorem mean_const (u : Law A) (c : ℝ) : u.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, total, one_mul]

theorem mean_affine (u : Law A) (c d : ℝ) (f : A → ℝ) :
    u.mean (fun a => c * f a + d) = c * u.mean f + d := by
  rw [← mean_mul]
  simp only [mean, mul_add, sum_add_distrib, ← sum_mul, total, one_mul]

end Law

/-! Partial binary decision trees. Leaves are positions, including all answers. -/

inductive Tree (Q : Type) where
  | stop
  | ask (q : Q) (next : Bool → Tree Q)

abbrev Bits (Q : Type) := Q → Bool

namespace Tree

variable {Q : Type}

def Leaf : Tree Q → Type
  | .stop => Unit
  | .ask _ k => (b : Bool) × (k b).Leaf

instance leafFinite : (t : Tree Q) → Fintype t.Leaf
  | .stop => inferInstanceAs (Fintype Unit)
  | .ask _ k =>
    letI : ∀ b, Fintype (k b).Leaf := fun b => leafFinite (k b)
    inferInstanceAs (Fintype ((b : Bool) × (k b).Leaf))

def run : (t : Tree Q) → Bits Q → t.Leaf
  | .stop, _ => ()
  | .ask i k, y => ⟨y i, (k (y i)).run y⟩

variable [DecidableEq Q]

/-- Charge a coordinate only on its first query. -/
def hit : Tree Q → Q → Bits Q → ℝ
  | .stop, _, _ => 0
  | .ask j k, i, y => if j = i then 1 else (k (y j)).hit i y

theorem hit_agree (t : Tree Q) (i : Q) {y y' : Bits Q}
    (h : ∀ j, j ≠ i → y j = y' j) : t.hit i y = t.hit i y' := by
  induction t with
  | stop => rfl
  | ask j k ih =>
    by_cases hj : j = i
    · simp [hit, hj]
    · simp only [hit, if_neg hj, h j hj, ih]

variable [Fintype Q]

def cost (t : Tree Q) (y : Bits Q) := ∑ i, t.hit i y

def tau (t : Tree Q) (u : Bool → Law (Bits Q)) :=
  Law.tv ((u false).map t.run) ((u true).map t.run)

end Tree

variable {I K A : Type} [DecidableEq I]

abbrev Others (i : I) (A : Type) := {j : I // j ≠ i} → A

def plug (i : I) (z : Others i A) (a : A) : I → A :=
  (Equiv.funSplitAt i A).symm (a, z)

@[simp] theorem self_plug (i : I) (z : Others i A) (a : A) : plug i z a i = a := by
  simp [plug]

theorem off_plug (i : I) (z : Others i A) (a : A) {j : I} (h : j ≠ i) :
    plug i z a j = z ⟨j,h⟩ := by
  simp [plug, h]

theorem hit_pair (t : Tree I) (i : I) (z : Others i Bool) (b c : Bool) :
    t.hit i (plug i z b) = t.hit i (plug i z c) :=
  t.hit_agree i fun _ h => by rw [off_plug _ _ _ h, off_plug _ _ _ h]

/-- Hardwire all answers outside block i before running the physical tree. -/
def restrictTree (i : I) (x : Others i (Bits K)) : Tree (I × K) → Tree K
  | .stop => .stop
  | .ask (j,k) next =>
    if h : j = i then .ask k (fun b => restrictTree i x (next b))
    else restrictTree i x (next (x ⟨j,h⟩ k))

variable [DecidableEq K]

theorem hit_restrict (i : I) (x : Others i (Bits K)) (t : Tree (I × K))
    (u : Bits K) (s : K) :
    t.hit (i,s) (Function.uncurry (plug i x u)) = (restrictTree i x t).hit s u := by
  induction t with
  | stop => rfl
  | ask q next ih =>
    rcases q with ⟨j,k⟩
    by_cases h : j = i
    · subst j
      simp [Tree.hit, restrictTree, ih, Function.uncurry]
    · simp [Tree.hit, restrictTree, h, ih, Function.uncurry, off_plug _ _ _ h]

/-! Reindexing an entire outer input or an entire physical sample. -/

variable [Fintype I]

theorem sum_plug [Fintype A] (i : I) (f : (I → A) → ℝ) :
    ∑ y, f y = ∑ z : Others i A, ∑ a : A, f (plug i z a) := by
  rw [← (Equiv.funSplitAt i A).symm.sum_comp f, Fintype.sum_prod_type_right]
  rfl

theorem prod_split (i : I) (f : I → ℝ) :
    ∏ j, f j = f i * ∏ j : {j : I // j ≠ i}, f j := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j = i) f]
  congr 1
  rw [prod_eq_single (⟨i,rfl⟩ : {j : I // j = i})]
  · exact fun j _ h => (h (Subtype.ext j.property)).elim
  · simp

def Law.indep [Fintype A] (k : I → Law A) : Law (I → A) where
  mass x := ∏ i, (k i).mass (x i)
  nonneg x := prod_nonneg fun _ _ => Law.nonneg _ _
  total := by
    rw [← Fintype.prod_sum (fun i => (k i).mass)]
    simp [Law.total]

variable [Fintype K]

def blocks (μ : Bool → Law (Bits K)) (y : Bits I) : Law (I → Bits K) :=
  Law.indep fun j => μ (y j)

def draws (μ : Bool → Law (Bits K)) (y : Bits I) : Law (Bits (I × K)) :=
  (blocks μ y).map Function.uncurry

def compose (ν : Bool → Law (Bits I)) (μ : Bool → Law (Bits K))
    (b : Bool) : Law (Bits (I × K)) :=
  (ν b).bind (draws μ)

/-- A single law for all off-block replies works for either completion. -/
theorem mean_blocks (μ : Bool → Law (Bits K)) (i : I) (z : Others i Bool)
    (b : Bool) (f : (I → Bits K) → ℝ) :
    (blocks μ (plug i z b)).mean f =
      (blocks μ z).mean fun x => (μ b).mean fun u => f (plug i x u) := by
  unfold Law.mean
  rw [sum_plug i]
  apply sum_congr rfl
  · intro x _
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [blocks, Law.indep]
    rw [prod_split i, self_plug, self_plug]
    rw [mul_comm ((μ b).mass u), mul_assoc]
    congr 2
    funext j
    rw [off_plug _ _ _ j.property, off_plug _ _ _ j.property]

def blockCost (t : Tree (I × K)) (i : I) (w : Bits (I × K)) := ∑ s : K, t.hit (i,s) w

theorem cost_blocks (t : Tree (I × K)) (w : Bits (I × K)) :
    t.cost w = ∑ i : I, blockCost t i w := Fintype.sum_prod_type

theorem mean_blockCost (μ : Bool → Law (Bits K)) (t : Tree (I × K))
    (i : I) (z : Others i Bool) (b : Bool) :
    (draws μ (plug i z b)).mean (blockCost t i) =
      (blocks μ z).mean fun x => (μ b).mean (restrictTree i x t).cost := by
  unfold draws
  rw [Law.mean_map, mean_blocks]
  simp only [blockCost, hit_restrict]
  rfl

/-! Conditioning without a positivity requirement on either completion. -/

def weight (v : Law (Bits I)) (i : I) (z : Others i Bool) :=
  v.mass (plug i z false) + v.mass (plug i z true)

def prior (v : Law (Bits I)) (i : I) (z : Others i Bool) :=
  v.mass (plug i z true) / weight v i z

theorem weight_nonneg (v : Law (Bits I)) (i : I) (z : Others i Bool) :
    0 ≤ weight v i z := add_nonneg (v.nonneg _) (v.nonneg _)

theorem prior_ok (v : Law (Bits I)) (i : I) (z : Others i Bool) :
    Prior (prior v i z) := by
  unfold prior
  rcases (weight_nonneg v i z).eq_or_lt with h | h
  · simp [← h, Prior]
  exact ⟨div_nonneg (v.nonneg _) h.le,
    (div_le_one h).mpr (le_add_of_nonneg_left (v.nonneg _))⟩

theorem weighted_prior (v : Law (Bits I)) (i : I) (z : Others i Bool) :
    weight v i z * prior v i z = v.mass (plug i z true) := by
  unfold prior
  by_cases h : weight v i z = 0
  · rw [h, zero_mul]
    exact le_antisymm (v.nonneg _) (le_trans (le_add_of_nonneg_left
      (v.nonneg (plug i z false))) h.le)
  exact mul_div_cancel₀ _ h

theorem pair_mean (v : Law (Bits I)) (i : I) (f : Bits I → ℝ) :
    v.mean f = ∑ z : Others i Bool, weight v i z *
      ((1 - prior v i z) * f (plug i z false) + prior v i z * f (plug i z true)) := by
  unfold Law.mean
  rw [sum_plug i]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_bool, mul_add, ← mul_assoc, ← mul_assoc, mul_sub, mul_one,
    weighted_prior]
  unfold weight
  ring

/-- The conditional prior can be used *inside* the average over x.
    No conditioning on a hit event or on the observed request order occurs. -/
theorem mean_restricted (v : Law (Bits I)) (μ : Bool → Law (Bits K))
    (t : Tree (I × K)) (i : I) :
    (v.bind (draws μ)).mean (blockCost t i) =
      ∑ z : Others i Bool, weight v i z * (blocks μ z).mean fun x =>
        (Law.mix μ _ (prior_ok v i z)).mean (restrictTree i x t).cost := by
  rw [Law.mean_bind, pair_mean v i]
  refine sum_congr rfl fun z _ => ?_
  rw [mean_blockCost, mean_blockCost]
  simp only [Law.mean_mix]
  simp only [Law.mean, mul_sum, mul_add, sum_add_distrib, mul_left_comm]

/-! The simulator boundary. A single random tape determines the outer tree
    and the deterministic map back to a physical leaf, for all inputs. -/

structure Simulator (μ : Bool → Law (Bits K)) (t : Tree (I × K)) (R : Type)
    [Fintype R] where
  tape : Law R
  outer : R → Tree I
  render : ∀ r, (outer r).Leaf → t.Leaf
  leaf : ∀ y : Bits I, (draws μ y).map t.run =
    tape.map (fun r => render r ((outer r).run y))
  read : ∀ (i : I) (z : Others i Bool),
    tape.mean (fun r => (outer r).hit i (plug i z false)) =
      (blocks μ z).mean (fun x => (restrictTree i x t).tau μ)

namespace Simulator

variable {R : Type} [Fintype R] {μ : Bool → Law (Bits K)} {t : Tree (I × K)}
    (s : Simulator μ t R)

theorem read_both (i : I) (z : Others i Bool) (b : Bool) :
    s.tape.mean (fun r => (s.outer r).hit i (plug i z b)) =
      (blocks μ z).mean (fun x => (restrictTree i x t).tau μ) := by
  simp_rw [hit_pair _ i z b false]
  exact s.read _ _

def history (s : Simulator μ t R) (v : Law (Bits I)) :
    Law ((r : R) × (s.outer r).Leaf) :=
  Law.joint (D := fun r => (s.outer r).Leaf) s.tape fun r => v.map (s.outer r).run

theorem render_law (v : Law (Bits I)) :
    (v.bind (draws μ)).map t.run =
      (s.history v).map (fun h => s.render h.1 h.2) := by
  classical
  have test (f : t.Leaf → ℝ) :
      ((v.bind (draws μ)).map t.run).mean f =
        ((s.history v).map (fun h => s.render h.1 h.2)).mean f := by
    rw [Law.mean_map, Law.mean_bind, Law.mean_map, history, Law.mean_joint]
    simp_rw [Law.mean_map]
    rw [← Law.exchange v s.tape (fun y r => f (s.render r ((s.outer r).run y)))]
    congr 1
    funext y
    rw [← Law.mean_map (draws μ y) t.run f, s.leaf, Law.mean_map]
  exact Law.by_test test

theorem variation (ν : Bool → Law (Bits I)) :
    t.tau (compose ν μ) ≤ s.tape.mean (fun r => (s.outer r).tau ν) := by
  unfold Tree.tau compose
  rw [s.render_law (ν false), s.render_law (ν true)]
  refine (Law.tv_map _ _ _).trans_eq ?_
  unfold history
  rw [Law.tv_joint]

end Simulator

/-! A lower-level entry point for the online construction.
    The Boolean in the joint law is the flag "read". -/

theorem Law.tv_overlap {A : Type} [Fintype A] (u v : Law A) :
    Law.tv u v = 1 - ∑ a, min (u.mass a) (v.mass a) := by
  have hd (a : A) :
      |u.mass a - v.mass a| = u.mass a + v.mass a - 2 * min (u.mass a) (v.mass a) := by
    rcases le_total (u.mass a) (v.mass a) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp only [Law.tv, hd, sum_sub_distrib, sum_add_distrib, ← mul_sum, Law.total]
  ring

def flagMass {A : Type} [Fintype A] (joint : Law (A × Bool)) (b : Bool) :=
  ∑ a, joint.mass (a,b)

theorem flag_tv {A : Type} [Fintype A] (u v : Law A) (joint : Law (A × Bool))
    (unreadMass : ∀ a, joint.mass (a,false) = min (u.mass a) (v.mass a)) :
    flagMass joint true = Law.tv u v := by
  have ht := joint.total
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool] at ht
  simp only [unreadMass] at ht
  rw [Law.tv_overlap, ← ht, add_sub_cancel_right]
  rfl

/-- To discharge Simulator.read, it suffices to supply the local flag law
    on the false completion and the hybrid replacement identity for this flag. -/
theorem hybrid_read {R : Type} [Fintype R] (ρ : Law R) (d : R → Tree I)
    (μ : Bool → Law (Bits K)) (t : Tree (I × K)) (i : I) (z : Others i Bool)
    (localLaw : ∀ x : Others i (Bits K), Law ((restrictTree i x t).Leaf × Bool))
    (hybrid : ρ.mean (fun r => (d r).hit i (plug i z false)) =
      (blocks μ z).mean (fun x => flagMass (localLaw x) true))
    (residual : ∀ x a, (localLaw x).mass (a,false) =
      min (((μ false).map (restrictTree i x t).run).mass a)
        (((μ true).map (restrictTree i x t).run).mass a)) :
    ρ.mean (fun r => (d r).hit i (plug i z false)) =
      (blocks μ z).mean (fun x => (restrictTree i x t).tau μ) := by
  rw [hybrid]
  exact congrArg (blocks μ z).mean (funext fun x => flag_tv _ _ _ (residual x))

/-! The cost comparison. The two hypotheses concern individual deterministic
    trees, never the average cost or variation of a composite simulation. -/

def Priced {Q : Type} [DecidableEq Q] [Fintype Q] (u : Bool → Law (Bits Q))
    (F : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ (t : Tree Q) (p : ℝ) (hp : Prior p),
    C * F p * t.tau u ≤ (Law.mix u p hp).mean t.cost

def charge (v : Law (Bits I)) (F : ℝ → ℝ) (d : Tree I) (i : I) :=
  ∑ z : Others i Bool, weight v i z *
    (F (prior v i z) * d.hit i (plug i z false))

def price (v : Law (Bits I)) (F : ℝ → ℝ) (d : Tree I) := ∑ i, charge v F d i

def OuterBound (ν : Bool → Law (Bits I)) (F : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ (d : Tree I) (p : ℝ) (hp : Prior p),
    L * F p * d.tau ν ≤ price (Law.mix ν p hp) F d

theorem mix_mean_compose (ν : Bool → Law (Bits I)) (μ : Bool → Law (Bits K))
    {p : ℝ} (hp : Prior p) (f : Bits (I × K) → ℝ) :
    (Law.mix (compose ν μ) p hp).mean f =
      ((Law.mix ν p hp).bind (draws μ)).mean f := by
  rw [Law.mean_mix, Law.mean_bind, Law.mean_mix]
  simp only [compose, Law.mean_bind]

namespace Simulator

variable {R : Type} [Fintype R] {μ : Bool → Law (Bits K)} {t : Tree (I × K)}
    {F : ℝ → ℝ} {C L : ℝ} (s : Simulator μ t R)

theorem mean_charge (v : Law (Bits I)) (F : ℝ → ℝ) (i : I) :
    s.tape.mean (fun r => charge v F (s.outer r) i) =
      ∑ z : Others i Bool, weight v i z * (F (prior v i z) *
        (blocks μ z).mean (fun x => (restrictTree i x t).tau μ)) := by
  unfold charge
  rw [Law.mean_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Law.mean_mul, Law.mean_mul, s.read]

theorem one_block (v : Law (Bits I)) (inner : Priced μ F C) (i : I) :
    C * s.tape.mean (fun r => charge v F (s.outer r) i) ≤
      (v.bind (draws μ)).mean (blockCost t i) := by
  rw [mean_restricted, s.mean_charge, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm C, ← mul_assoc C, ← Law.mean_mul]
  exact mul_le_mul_of_nonneg_left
    ((blocks μ z).mono fun x => inner (restrictTree i x t) _ (prior_ok v i z))
    (weight_nonneg v i z)

theorem cost_bound (v : Law (Bits I)) (inner : Priced μ F C) :
    C * s.tape.mean (fun r => price v F (s.outer r)) ≤
      (v.bind (draws μ)).mean t.cost := by
  rw [show t.cost = fun w => ∑ i, blockCost t i w from funext (cost_blocks t)]
  unfold price
  rw [Law.mean_sum, Law.mean_sum, mul_sum]
  exact sum_le_sum fun i _ => s.one_block v inner i

/-- A fixed prior only needs (6) on the outer trees used at that prior. -/
theorem step (ν : Bool → Law (Bits I)) (inner : Priced μ F C) (hC : 0 ≤ C)
    {p : ℝ} (hp : Prior p) (hL : 0 ≤ L * F p)
    (outer : ∀ r, s.tape.mass r ≠ 0 →
      L * F p * (s.outer r).tau ν ≤ price (Law.mix ν p hp) F (s.outer r)) :
    C * L * F p * t.tau (compose ν μ) ≤ (Law.mix (compose ν μ) p hp).mean t.cost := by
  rw [mix_mean_compose, mul_assoc C L, mul_assoc C]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hC) (s.cost_bound _ inner)
  refine (mul_le_mul_of_nonneg_left (s.variation ν) hL).trans ?_
  rw [← Law.mean_mul]
  exact s.tape.mono_on outer

end Simulator

theorem Tree.hit_nonneg {Q : Type} [DecidableEq Q] (t : Tree Q) (i : Q) (y : Bits Q) :
    0 ≤ t.hit i y := by
  induction t with
  | stop => exact le_rfl
  | ask j k ih => rw [Tree.hit]; split; exact zero_le_one; exact ih _

/-- L and F need no extra sign restriction. Nonpositive target prices
    already follow from the nonnegativity of the physical cost. -/
theorem composition (ν : Bool → Law (Bits I)) (μ : Bool → Law (Bits K))
    {F : ℝ → ℝ} {C L : ℝ} (hC : 0 ≤ C) (inner : Priced μ F C)
    (sim : ∀ t : Tree (I × K), ∃ (R : Type) (_ : Fintype R), Nonempty (Simulator μ t R))
    (outer : OuterBound ν F L) : Priced (compose ν μ) F (C * L) := by
  intro t p hp
  rcases le_total 0 (L * F p) with h | h
  · obtain ⟨R, hR, ⟨s⟩⟩ := sim t
    exact s.step ν inner hC hp h (fun r _ => outer (s.outer r) _ hp)
  · apply le_trans _ (show 0 ≤ (Law.mix (compose ν μ) p hp).mean t.cost from
      sum_nonneg fun w _ => mul_nonneg (Law.nonneg _ _) (sum_nonneg fun i _ => t.hit_nonneg i w))
    rw [mul_assoc C L]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC h)
      (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))

/-! Full-cube correctness and the sensitive-coordinate term in (3). -/

def Computes {Q : Type} (t : Tree Q) (g : Bits Q → Bool) :=
  ∃ out : t.Leaf → Bool, ∀ y, out (t.run y) = g y

def Supported (μ : Bool → Law (Bits K)) (g : Bits K → Bool) :=
  ∀ b x, (μ b).mass x ≠ 0 → g x = b

def gate (f : Bits I → Bool) (g : Bits K → Bool) (w : Bits (I × K)) : Bool :=
  f (fun i => g (fun k => w (i,k)))

def sensitive (f : Bits I → Bool) (i : I) (z : Others i Bool) :=
  f (plug i z false) ≠ f (plug i z true)

def differs (f : Bits I → Bool) (i : I) (z : Others i Bool) : ℝ :=
  if f (plug i z false) = f (plug i z true) then 0 else 1

def sensitivity (f : Bits I → Bool) (y : Bits I) : ℝ :=
  ∑ i : I, differs f i (fun j => y j)

theorem good_blocks {μ : Bool → Law (Bits K)} {g : Bits K → Bool}
    (hg : Supported μ g) {y : Bits I} {x : I → Bits K} (hx : (blocks μ y).mass x ≠ 0) :
    ∀ j, g (x j) = y j := by
  intro j
  apply hg
  intro h
  apply hx
  exact prod_eq_zero (mem_univ j) h

theorem branch_eq {Q : Type} (q : Q) (k : Bool → Tree Q) (y w : Bits Q)
    (b : Bool) (hy : y q = b) (hw : w q = b) :
    (Tree.ask q k).run y = (Tree.ask q k).run w ↔ (k b).run y = (k b).run w := by
  let leaf (u : Bits Q) (c : Bool) : (c : Bool) × (k c).Leaf := ⟨c, (k c).run u⟩
  change leaf y (y q) = leaf w (w q) ↔ _
  rw [hy, hw]
  simp [leaf]

/-- Equality of restricted transcripts forces equality of physical transcripts. -/
theorem same_leaf (i : I) (x : Others i (Bits K)) (t : Tree (I × K)) {u v : Bits K}
    (h : (restrictTree i x t).run u = (restrictTree i x t).run v) :
    t.run (Function.uncurry (plug i x u)) = t.run (Function.uncurry (plug i x v)) := by
  induction t with
  | stop => rfl
  | ask q next ih =>
    rcases q with ⟨j,k⟩
    by_cases hj : j = i
    · subst j
      rw [restrictTree, dif_pos rfl] at h
      have he : u k = v k := congrArg Sigma.fst h
      rw [branch_eq _ _ _ _ _ he rfl] at h
      apply (branch_eq _ _ _ _ (v k) ?_ ?_).mpr (ih _ h)
      · simp [Function.uncurry, he]
      · simp [Function.uncurry]
    · rw [restrictTree, dif_neg hj] at h
      apply (branch_eq _ _ _ _ (x ⟨j,hj⟩ k) ?_ ?_).mpr (ih _ h)
      · simp [Function.uncurry, off_plug _ _ _ hj]
      · simp [Function.uncurry, off_plug _ _ _ hj]

theorem restrict_correct {μ : Bool → Law (Bits K)} {g : Bits K → Bool}
    {t : Tree (I × K)} {f : Bits I → Bool} {i : I} {z : Others i Bool}
    {x : Others i (Bits K)} (hg : Supported μ g) (ht : Computes t (gate f g))
    (hs : sensitive f i z) (hx : (blocks μ z).mass x ≠ 0) :
    Computes (restrictTree i x t) g := by
  classical
  obtain ⟨out, ho⟩ := ht
  have hgate (u : Bits K) : out (t.run (Function.uncurry (plug i x u))) =
      f (plug i z (g u)) := by
    rw [ho]
    apply congrArg f
    change (fun j => g (plug i x u j)) = plug i z (g u)
    funext j
    by_cases hj : j = i
    · simp [hj]
    · rw [off_plug _ _ _ hj, off_plug _ _ _ hj, good_blocks hg hx]
  refine ⟨fun a => decide (∃ u, (restrictTree i x t).run u = a ∧ g u = true), fun u => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  refine ⟨?_, fun h => ⟨u, rfl, h⟩⟩
  rintro ⟨v,h,hv⟩
  have he := congrArg out (same_leaf i x t h)
  rw [hgate, hgate, hv] at he
  cases hu : g u with
  | false => rw [hu] at he; exact (hs he.symm).elim
  | true => rfl

theorem full_variation {μ : Bool → Law (Bits K)} {g : Bits K → Bool}
    {t : Tree K} (hg : Supported μ g) (ht : Computes t g) : t.tau μ = 1 := by
  obtain ⟨out, ho⟩ := ht
  apply Law.tv_separate
  intro a h₀ h₁
  obtain ⟨x,hx,ex⟩ := Law.preimage h₀
  obtain ⟨y,hy,ey⟩ := Law.preimage h₁
  have h := congrArg out (ex.trans ey.symm)
  rw [ho, ho, hg _ _ hx, hg _ _ hy] at h
  contradiction

namespace Simulator

variable {R : Type} [Fintype R] {μ : Bool → Law (Bits K)} {t : Tree (I × K)}
    {f : Bits I → Bool} {g : Bits K → Bool} (s : Simulator μ t R)
    (hg : Supported μ g) (ht : Computes t (gate f g))

theorem outer_correct {r : R} (hr : s.tape.mass r ≠ 0) : Computes (s.outer r) f := by
  obtain ⟨out,ho⟩ := ht
  refine ⟨fun a => out (s.render r a), fun y => ?_⟩
  have hm := Law.image (fun r => s.render r ((s.outer r).run y)) hr
  rw [← s.leaf y] at hm
  obtain ⟨w,hw,ew⟩ := Law.preimage hm
  obtain ⟨x,hx,rfl⟩ := Law.preimage hw
  dsimp only at ew ⊢
  rw [← ew, ho]
  exact congrArg f (funext (good_blocks hg hx))

theorem forced {i : I} {z : Others i Bool} (hs : sensitive f i z) (b : Bool) :
    s.tape.mean (fun r => (s.outer r).hit i (plug i z b)) = 1 := by
  rw [s.read_both, ← Law.mean_const (blocks μ z) 1]
  apply le_antisymm
  · exact (blocks μ z).mono_on fun _ hx =>
      (full_variation hg (restrict_correct hg ht hs hx)).le
  · exact (blocks μ z).mono_on fun _ hx =>
      (full_variation hg (restrict_correct hg ht hs hx)).ge

end Simulator

/-- The two one-sided partial bounds are the constant-price case of (4). -/
theorem flat_price {μ : Bool → Law (Bits K)} {l : ℝ}
    (partialCost : ∀ (t : Tree K) b, l * t.tau μ ≤ (μ b).mean t.cost) :
    Priced μ (fun _ => 1) l := by
  intro t p hp
  rw [Law.mean_mix, mul_one]
  calc
    _ = (1-p) * (l * t.tau μ) + p * (l * t.tau μ) := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (partialCost t false) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (partialCost t true) hp.1)

theorem sensitive_cost {μ : Bool → Law (Bits K)} {t : Tree (I × K)}
    {f : Bits I → Bool} {g : Bits K → Bool} {l d : ℝ} (hg : Supported μ g)
    (ht : Computes t (gate f g)) (inner : Priced μ (fun _ => 1) l)
    (full : ∀ (a : Tree K), Computes a g → ∀ b, d ≤ (μ b).mean a.cost)
    (i : I) (z : Others i Bool) {x : Others i (Bits K)} (hx : (blocks μ z).mass x ≠ 0)
    {p : ℝ} (hp : Prior p) :
    l * (restrictTree i x t).tau μ + (d-l) * differs f i z ≤
      (Law.mix μ p hp).mean (restrictTree i x t).cost := by
  unfold differs
  split
  · simpa using inner (restrictTree i x t) p hp
  · rename_i h
    have hc := restrict_correct hg ht (show sensitive f i z from h) hx
    rw [full_variation hg hc, Law.mean_mix]
    calc
      _ = (1-p) * d + p * d := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (full _ hc false) (sub_nonneg.mpr hp.2))
        (mul_le_mul_of_nonneg_left (full _ hc true) hp.1)

theorem mean_off (v : Law (Bits I)) (i : I) (a : Others i Bool → ℝ) :
    v.mean (fun y => a (fun j => y j)) = ∑ z, weight v i z * a z := by
  rw [pair_mean v i]
  refine sum_congr rfl fun z _ => ?_
  have he (b : Bool) : (fun j : {j : I // j ≠ i} => plug i z b j) = z :=
    funext fun j => off_plug i z b j.property
  rw [he, he]
  ring

theorem mean_hit (v : Law (Bits I)) (a : Tree I) (i : I) :
    v.mean (a.hit i) = charge v (fun _ => 1) a i := by
  rw [pair_mean v i]
  refine sum_congr rfl fun z _ => ?_
  rw [hit_pair _ i z true false]
  ring

/-- Scalar refinement for the sensitive case in §2, retaining the fair component. -/
theorem fair_component {p c₀ c₁ a d : ℝ} (hp : Prior p)
    (h₀ : d ≤ c₀) (h₁ : d ≤ c₁) (hfair : a ≤ (c₀+c₁)/2) :
    d + 2 * min p (1-p) * (a-d) ≤ (1-p)*c₀ + p*c₁ := by
  rcases le_total p (1-p) with h | h
  · rw [min_eq_left h]
    have e := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr h)
    have f := mul_le_mul_of_nonneg_left hfair hp.1
    linarith only [e,f]
  · rw [min_eq_right h]
    have e := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h)
    have f := mul_le_mul_of_nonneg_left hfair (sub_nonneg.mpr hp.2)
    linarith only [e,f]

namespace Simulator

variable {R : Type} [Fintype R] {μ : Bool → Law (Bits K)} {t : Tree (I × K)}
    {f : Bits I → Bool} {g : Bits K → Bool} {l d : ℝ}
    (s : Simulator μ t R) (v : Law (Bits I))
    (hg : Supported μ g) (ht : Computes t (gate f g))
    (inner : Priced μ (fun _ => 1) l)
    (full : ∀ (a : Tree K), Computes a g → ∀ b, d ≤ (μ b).mean a.cost)

theorem block_excess (i : I) :
    l * s.tape.mean (fun r => v.mean ((s.outer r).hit i)) +
        (d-l) * v.mean (fun y => differs f i (fun j => y j)) ≤
      (v.bind (draws μ)).mean (blockCost t i) := by
  simp_rw [mean_hit]
  rw [s.mean_charge, mean_off v i (differs f i), mean_restricted, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [one_mul, mul_left_comm l, mul_left_comm (d-l), ← mul_add, ← Law.mean_affine]
  exact mul_le_mul_of_nonneg_left
    ((blocks μ z).mono_on fun _ hx => sensitive_cost hg ht inner full i z hx (prior_ok v i z))
    (weight_nonneg v i z)

/-- (3) in lower-bound form. Any bound δ valid on all full-cube correct
    deterministic outer trees transfers to every correct physical tree. -/
theorem replacement {δ : ℝ} (hl : 0 ≤ l)
    (lower : ∀ a : Tree I, Computes a f → δ ≤ v.mean a.cost) :
    l * δ + (d-l) * v.mean (sensitivity f) ≤ (v.bind (draws μ)).mean t.cost := by
  have hlower : δ ≤ s.tape.mean (fun r => v.mean (s.outer r).cost) := by
    rw [← Law.mean_const s.tape δ]
    exact s.tape.mono_on fun _ hr => lower _ (s.outer_correct hg ht hr)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hlower hl) (le_refl _)) ?_
  rw [show t.cost = fun w => ∑ i, blockCost t i w from funext (cost_blocks t)]
  have ec (r : R) : v.mean (s.outer r).cost = ∑ i, v.mean ((s.outer r).hit i) := by
    change v.mean (fun y => ∑ i, (s.outer r).hit i y) = _
    rw [Law.mean_sum]
  simp_rw [ec]
  rw [Law.mean_sum, Law.mean_sum, show sensitivity f =
      fun y => ∑ i : I, differs f i (fun j => y j) from rfl, Law.mean_sum,
    mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => s.block_excess v hg ht inner full i

end Simulator

/-! Interpolation in §3. Only the outer inequality needs concavity. -/

def blend (s a b : ℝ) := (1-s) * a + s * b

def ConcavePrice (F : ℝ → ℝ) :=
  ∀ {s a b}, Prior s → Prior a → Prior b → blend s (F a) (F b) ≤ F (blend s a b)

/-- Interpolate total mass and mass of ones. No ratio is constrained
    when the corresponding total is zero. -/
theorem perspective {F : ℝ → ℝ} (hf : ConcavePrice F)
    {s a b c x y z : ℝ} (hs : Prior s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : Prior x) (hy : Prior y)
    (total : c = blend s a b) (ones : c*z = blend s (a*x) (b*y)) :
    blend s (a * F x) (b * F y) ≤ c * F z := by
  have h₀ := mul_nonneg (sub_nonneg.mpr hs.2) ha
  have h₁ := mul_nonneg hs.1 hb
  unfold blend at total ones ⊢
  rcases (show 0 ≤ c by rw [total]; exact add_nonneg h₀ h₁).eq_or_lt with h | h
  · have e₀ : (1-s)*a = 0 := by linarith only [total, h, h₀, h₁]
    have e₁ : s*b = 0 := by linarith only [total, h, h₀, h₁]
    rw [← mul_assoc, ← mul_assoc s, e₀, e₁, ← h]
    simp
  let t := s*b/c
  have ht : Prior t := ⟨div_nonneg h₁ h.le, (div_le_one h).mpr
    (by rw [total]; exact le_add_of_nonneg_left h₀)⟩
  have hright : c*t = s*b := mul_div_cancel₀ _ h.ne'
  have hleft : c*(1-t) = (1-s)*a := by rw [mul_sub, mul_one, hright, total]; ring
  have distribute (u v : ℝ) :
      c * blend t u v = (1-s)*(a*u) + s*(b*v) := by
    rw [blend, mul_add, ← mul_assoc, ← mul_assoc c t, hleft, hright, mul_assoc, mul_assoc]
  have hz : z = blend t x y := mul_left_cancel₀ h.ne' (ones.trans (distribute x y).symm)
  rw [← distribute, hz]
  exact mul_le_mul_of_nonneg_left (hf ht hx hy) h.le

theorem blend_sum {B : Type} [Fintype B] (s : ℝ) (u v : B → ℝ) :
    blend s (∑ i, u i) (∑ i, v i) = ∑ i, blend s (u i) (v i) := by
  simp only [blend, mul_sum, sum_add_distrib]

theorem blend_mul (s a b c : ℝ) : blend s a b * c = blend s (a*c) (b*c) := by
  simp only [blend, add_mul, mul_assoc]

theorem mix_mass (ν : Bool → Law (Bits I)) {s p q : ℝ} (hp : Prior p)
    (hq : Prior q) (hr : Prior (blend s p q)) (y : Bits I) :
    (Law.mix ν _ hr).mass y =
      blend s ((Law.mix ν _ hp).mass y) ((Law.mix ν _ hq).mass y) := by
  simp only [Law.mix, blend]
  ring

theorem concave_price (ν : Bool → Law (Bits I)) {F : ℝ → ℝ}
    (hf : ConcavePrice F) (a : Tree I) {s p q : ℝ}
    (hs : Prior s) (hp : Prior p) (hq : Prior q) (hr : Prior (blend s p q)) :
    blend s (price (Law.mix ν _ hp) F a) (price (Law.mix ν _ hq) F a) ≤
      price (Law.mix ν _ hr) F a := by
  unfold price
  rw [blend_sum]
  refine sum_le_sum fun i _ => ?_
  unfold charge
  rw [blend_sum]
  refine sum_le_sum fun z _ => ?_
  simp only [← mul_assoc]
  rw [← blend_mul]
  apply mul_le_mul_of_nonneg_right _ (a.hit_nonneg _ _)
  apply perspective hf hs (weight_nonneg _ _ _) (weight_nonneg _ _ _)
    (prior_ok _ _ _) (prior_ok _ _ _)
  · unfold weight
    rw [mix_mass ν hp hq hr, mix_mass ν hp hq hr]
    unfold blend
    ring
  · simp only [weighted_prior]
    exact mix_mass ν hp hq hr _

/-- Each prior lies on some affine segment of F with checked endpoints.
    Endpoint adjacency and the identity of a minimizing tree are immaterial. -/
def Covers (S : ℝ → Prop) (F : ℝ → ℝ) :=
  ∀ r, Prior r → ∃ p q s, S p ∧ S q ∧ Prior p ∧ Prior q ∧ Prior s ∧
    r = blend s p q ∧ F r = blend s (F p) (F q)

theorem chord_bound {F : ℝ → ℝ} {s p q a b c k : ℝ} (hs : Prior s)
    (h : F (blend s p q) = blend s (F p) (F q)) (h₁ : k*F p ≤ a)
    (h₂ : k*F q ≤ b) (hc : blend s a b ≤ c) : k*F (blend s p q) ≤ c := by
  apply le_trans _ hc
  rw [h, mul_comm, blend_mul, mul_comm (F p), mul_comm (F q)]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left h₂ hs.1)

theorem inner_knots (μ : Bool → Law (Bits K)) {F : ℝ → ℝ} {C : ℝ} {S : ℝ → Prop}
    (cover : Covers S F)
    (checked : ∀ (a : Tree K) p (hp : Prior p), S p →
      C * F p * a.tau μ ≤ (Law.mix μ _ hp).mean a.cost) : Priced μ F C := by
  intro a r hr
  obtain ⟨p,q,s,sp,sq,hp,hq,hs,rfl,h⟩ := cover r hr
  have c₁ := checked a p hp sp
  have c₂ := checked a q hq sq
  rw [mul_right_comm] at c₁ c₂ ⊢
  refine chord_bound hs h c₁ c₂ ?_
  simp only [Law.mean_mix, blend]
  exact le_of_eq (by ring)

theorem outer_knots (ν : Bool → Law (Bits I)) {F : ℝ → ℝ} {L : ℝ} {S : ℝ → Prop}
    (hf : ConcavePrice F) (cover : Covers S F)
    (checked : ∀ (a : Tree I) p (hp : Prior p), S p →
      L * F p * a.tau ν ≤ price (Law.mix ν _ hp) F a) : OuterBound ν F L := by
  intro a r hr
  obtain ⟨p,q,s,sp,sq,hp,hq,hs,rfl,h⟩ := cover r hr
  have c₁ := checked a p hp sp
  have c₂ := checked a q hq sq
  rw [mul_right_comm] at c₁ c₂ ⊢
  exact chord_bound hs h c₁ c₂ (concave_price ν hf a hs hp hq hr)

/-! The pointwise error consequence for a finite randomized algorithm. -/

theorem supported_compose {ν : Bool → Law (Bits I)} {μ : Bool → Law (Bits K)}
    {f : Bits I → Bool} {g : Bits K → Bool} (hf : Supported ν f) (hg : Supported μ g) :
    Supported (compose ν μ) (gate f g) := by
  intro b w hw
  by_contra h
  apply hw
  refine sum_eq_zero fun y _ => ?_
  by_cases hy : (ν b).mass y = 0
  · exact mul_eq_zero_of_left hy _
  apply mul_eq_zero_of_right
  by_contra hx
  obtain ⟨x,hm,rfl⟩ := Law.preimage hx
  exact h ((congrArg f (funext (good_blocks hg hm))).trans (hf _ _ hy))

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem bool_gap (u v : Law Bool) :
    v.mean bit - u.mean bit ≤ Law.tv u v := by
  have hu := u.total
  have hv := v.total
  rw [Fintype.sum_bool] at hu hv
  simp [Law.mean, Law.tv, Fintype.sum_bool, bit]
  linarith only [hu,hv,neg_le_abs (u.mass true - v.mass true),
    le_abs_self (u.mass false - v.mass false)]

theorem output_gap (μ : Bool → Law (Bits K)) (t : Tree K) (out : t.Leaf → Bool) :
    (μ true).mean (fun x => bit (out (t.run x))) -
      (μ false).mean (fun x => bit (out (t.run x))) ≤ t.tau μ := by
  have h := (bool_gap (((μ false).map t.run).map out)
    (((μ true).map t.run).map out)).trans (Law.tv_map _ _ out)
  simpa only [Law.mean_map] using h

/-- Uniform expected distinct-probe budget and pointwise error. No
    correctness or support requirement is made on individual tapes. -/
theorem randomized_lower {R : Type} [Fintype R] (ρ : Law R) (d : R → Tree K)
    (out : ∀ r, (d r).Leaf → Bool) {μ : Bool → Law (Bits K)}
    {g : Bits K → Bool} {F : ℝ → ℝ} {C p ε B : ℝ}
    (priced : Priced μ F C) (hg : Supported μ g) (hp : Prior p) (hc : 0 ≤ C*F p)
    (accuracy : ∀ y, |ρ.mean (fun r => bit (out r ((d r).run y))) - bit (g y)| ≤ ε)
    (budget : ∀ y, ρ.mean (fun r => (d r).cost y) ≤ B) :
    (1 - 2*ε) * (C*F p) ≤ B := by
  let a := fun (r : R) y => bit (out r ((d r).run y))
  have high : 1-ε ≤ ρ.mean (fun r => (μ true).mean (a r)) := by
    rw [Law.exchange, ← Law.mean_const (μ true) (1-ε)]
    refine (μ true).mono_on fun y hy => ?_
    have h := (abs_le.mp (accuracy y)).1
    rw [hg _ _ hy, show bit true = 1 by rfl] at h
    change 1-ε ≤ ρ.mean (fun r => bit (out r ((d r).run y)))
    linarith only [h]
  have low : ρ.mean (fun r => (μ false).mean (a r)) ≤ ε := by
    rw [Law.exchange, ← Law.mean_const (μ false) ε]
    refine (μ false).mono_on fun y hy => ?_
    have h := (abs_le.mp (accuracy y)).2
    rwa [hg _ _ hy, show bit false = 0 by rfl, sub_zero] at h
  have gap : 1-2*ε ≤ ρ.mean (fun r => (d r).tau μ) := by
    have h := ρ.mono (f := fun r => (μ true).mean (a r) - (μ false).mean (a r))
      (g := fun r => (d r).tau μ) fun r => output_gap μ (d r) (out r)
    have sub (f g : R → ℝ) : ρ.mean (fun r => f r - g r) = ρ.mean f - ρ.mean g := by
      simp only [Law.mean, mul_sub, sum_sub_distrib]
    rw [sub] at h
    linarith only [h, high, low]
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left gap hc).trans ?_
  rw [← Law.mean_mul]
  refine (ρ.mono (g := fun r => (Law.mix μ _ hp).mean (d r).cost)
    (fun r => priced (d r) _ hp)).trans ?_
  rw [Law.exchange, ← Law.mean_const (Law.mix μ _ hp) B]
  exact (Law.mix μ _ hp).mono budget

/-! The conditioning trap in §1. -/

def unread (d : Tree I) (i : I) (y : Bits I) := 1 - d.hit i y

/-- Cross-multiplied posterior identity, valid even if unread mass vanishes. -/
theorem unread_pair {R : Type} [Fintype R] (v : Law (Bits I)) (ρ : Law R)
    (d : R → Tree I) (i : I) (z : Others i Bool) :
    let u := fun b => v.mass (plug i z b) *
      ρ.mean (fun r => unread (d r) i (plug i z b))
    u true = prior v i z * (u false + u true) := by
  dsimp only [unread]
  simp_rw [hit_pair _ i z true false]
  have h := weighted_prior v i z
  unfold weight at h
  rw [← add_mul, ← mul_assoc, mul_comm (prior v i z), h]

namespace Trap

/-- A fair head and a uniform choice of no matching tail, B, C or D.
    These are the eight equally weighted rows of U in §1. -/
def row (s : Bool × Bool × Bool) : Bits (Fin 4) := fun i =>
  if i = 0 then s.1
  else if (i = 1 ∧ s.2 = (false,true)) ∨ (i = 2 ∧ s.2 = (true,false)) ∨
      (i = 3 ∧ s.2 = (true,true)) then s.1
  else !s.1

def coins : Law (Bool × Bool × Bool) where
  mass _ := 1 / 8
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

def inspect : Tree (Fin 4) :=
  .ask 1 fun b => if b then .ask 0 (fun _ => .stop) else .stop

def headOne (y : Bits (Fin 4)) : ℝ := if y 0 then 1 else 0

theorem selected_prior :
    let v := coins.map row
    v.mean headOne = 1/2 ∧ v.mean (unread inspect 0) = 1/2 ∧
    v.mean (fun y => headOne y * unread inspect 0 y) / v.mean (unread inspect 0) = 3/4 := by
  dsimp only
  simp only [Law.mean_map]
  norm_num [Law.mean, Fintype.sum_prod_type, Fintype.sum_bool, coins, row, inspect,
    Tree.hit, unread, headOne]

end Trap

/-! Sign audit. Both premise inequalities can be vacuous for negative
    scales, even for a realizable, exactly simulated, single-bit gate. -/
namespace Sign

open scoped Classical in
def point {A : Type} [Fintype A] (a : A) : Law A where
  mass x := if a = x then 1 else 0
  nonneg _ := by dsimp only; split; exact zero_le_one; exact le_rfl
  total := by simp

theorem at_point {A : Type} [Fintype A] (a : A) (f : A → ℝ) :
    (point a).mean f = f a := by
  classical
  simp [Law.mean, point, ite_mul]

def idLaw (b : Bool) : Law (Bits Unit) := point (fun _ => b)
def readBit (y : Bits Unit) := y ()

theorem id_support : Supported idLaw readBit := by
  intro b x hx
  have e : (fun _ : Unit => b) = x := by
    by_contra h
    simp [idLaw, point, h] at hx
  rw [← e]
  rfl

theorem id_draws (y : Bits Unit) (t : Tree (Unit × Unit)) :
    (draws idLaw y).map t.run = point (t.run (fun _ => y ())) := by
  apply Law.by_test
  intro f
  rw [Law.mean_map, draws, Law.mean_map, at_point]
  rw [← Law.mean_const (blocks idLaw y) (f _)]
  have e (x : Unit → Bits Unit) (hx : (blocks idLaw y).mass x ≠ 0) :
      Function.uncurry x = (fun _ : Unit × Unit => y ()) := by
    funext _
    exact good_blocks id_support hx ()
  apply le_antisymm
  · exact (blocks idLaw y).mono_on fun x hx => le_of_eq (by rw [e x hx])
  · exact (blocks idLaw y).mono_on fun x hx => le_of_eq (by rw [e x hx])

def probe {Q : Type} (i : Q) : Tree Q := .ask i (fun _ => .stop)

/-- In the one-bit experiment, query the outer bit precisely when the
    physical tree starts. All subsequent physical replies are then fixed. -/
theorem realizable (t : Tree (Unit × Unit)) : Nonempty (Simulator idLaw t Unit) := by
  cases t with
  | stop =>
    refine ⟨⟨point (), fun _ => .stop, fun _ _ => (), ?_, ?_⟩⟩
    · intro y
      rw [id_draws]
      apply Law.by_test
      intro f
      rw [at_point, Law.mean_map, at_point]
      rfl
    · intro i z
      have he : (idLaw false).map (Tree.stop (Q := Unit)).run =
          (idLaw true).map (Tree.stop (Q := Unit)).run := by
        apply Law.by_test
        intro f
        rw [Law.mean_map, Law.mean_map, idLaw, idLaw, at_point, at_point]
        rfl
      rw [at_point]
      simp [Tree.hit, restrictTree, Tree.tau, he, Law.tv, Law.mean_const]
  | ask j k =>
    refine ⟨⟨point (), fun _ => probe (),
      fun _ a => (Tree.ask j k).run (fun _ => a.1), ?_, ?_⟩⟩
    · intro y
      rw [id_draws]
      apply Law.by_test
      intro f
      rw [at_point, Law.mean_map, at_point]
      rfl
    · intro i z
      have h (x : Others i (Bits Unit)) :
          (restrictTree i x (Tree.ask j k)).tau idLaw = 1 := by
        apply full_variation id_support
        rcases j with ⟨⟨⟩,⟨⟩⟩
        cases i
        rw [restrictTree, dif_pos rfl]
        exact ⟨fun a => a.1, fun _ => rfl⟩
      simp only [at_point, probe, Tree.hit, h, Law.mean_const]
      simp

theorem sign_counterexample :
    let F := fun _ : ℝ => (1:ℝ)
    Priced idLaw F (-1) ∧ (∀ t : Tree (Unit × Unit), Nonempty (Simulator idLaw t Unit)) ∧
    OuterBound idLaw F (-2) ∧ ¬ Priced (compose idLaw idLaw) F ((-1)*(-2)) := by
  have hn (a : Tree Unit) : 0 ≤ a.tau idLaw :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  refine ⟨?_, realizable, ?_, ?_⟩
  · intro a p hp
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hn a))
      (sum_nonneg fun y _ => mul_nonneg (Law.nonneg _ _)
        (sum_nonneg fun i _ => a.hit_nonneg i y))
  · intro a p hp
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hn a))
      (sum_nonneg fun i _ => sum_nonneg fun z _ =>
        mul_nonneg (weight_nonneg _ _ _) (mul_nonneg zero_le_one (a.hit_nonneg _ _)))
  · intro h
    let t := probe ((),())
    have comp : Computes t (gate readBit readBit) := ⟨fun a => a.1, fun _ => rfl⟩
    have ht := full_variation (supported_compose id_support id_support) comp
    have hc : t.cost = fun _ => 1 := by
      funext w
      simp [Tree.cost, t, probe, Tree.hit]
    have bad := h t 0 (by norm_num [Prior])
    rw [ht, hc, Law.mean_const] at bad
    norm_num at bad

end Sign

#print axioms PrSim.Law.tv_map
#print axioms PrSim.Law.tv_joint
#print axioms PrSim.mean_restricted
#print axioms PrSim.hybrid_read
#print axioms PrSim.Simulator.read_both
#print axioms PrSim.Simulator.variation
#print axioms PrSim.Simulator.cost_bound
#print axioms PrSim.Simulator.step
#print axioms PrSim.composition
#print axioms PrSim.Simulator.replacement
#print axioms PrSim.Simulator.forced
#print axioms PrSim.fair_component
#print axioms PrSim.inner_knots
#print axioms PrSim.outer_knots
#print axioms PrSim.supported_compose
#print axioms PrSim.randomized_lower
#print axioms PrSim.unread_pair
#print axioms PrSim.Trap.selected_prior
#print axioms PrSim.Sign.sign_counterexample

end PrSim
