import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Two hidden signs in one adaptive query tree

A finite seed chooses a deterministic program. Each query reads a single bit
from one physical input. The program sees neither hidden sign. A path contains
every query, its answer and the terminal label. No balance, query order or
read-once condition is imposed on the program.
-/

namespace FxSign

/-- The two children of a query can have unrelated shapes and stopping times. -/
inductive Tree (I J O : Type) where
  | stop (label : O)
  | askA (index : I) (next : Bool → Tree I J O)
  | askD (index : J) (next : Bool → Tree I J O)

/-- The constructor records which physical group was queried at this step. -/
inductive Path (I J O : Type) where
  | stop (label : O)
  | askA (index : I) (answer : Bool) (tail : Path I J O)
  | askD (index : J) (answer : Bool) (tail : Path I J O)

variable {I J O : Type}

def Tree.run (x : I → Bool) (y : J → Bool) : Tree I J O → Path I J O
  | .stop o => .stop o
  | .askA i k => .askA i (x i) (Tree.run x y (k (x i)))
  | .askD j k => .askD j (y j) (Tree.run x y (k (y j)))

/-- Replay the reported answers in the program, checking indices and the stop. -/
def Tree.Legal : Tree I J O → Path I J O → Prop
  | .stop o, .stop z => o = z
  | .askA i k, .askA j b p => i = j ∧ (k b).Legal p
  | .askD i k, .askD j b p => i = j ∧ (k b).Legal p
  | _, _ => False

def Path.FitsA (x : I → Bool) : Path I J O → Prop
  | .stop _ => True
  | .askA i b p => x i = b ∧ p.FitsA x
  | .askD _ _ p => p.FitsA x

def Path.FitsD (y : J → Bool) : Path I J O → Prop
  | .stop _ => True
  | .askA _ _ p => p.FitsD y
  | .askD j b p => y j = b ∧ p.FitsD y

/-- Exact description of every execution fiber, including impossible paths. -/
theorem Tree.run_eq_iff (t : Tree I J O) (x : I → Bool) (y : J → Bool) (p : Path I J O) :
    t.run x y = p ↔ t.Legal p ∧ p.FitsA x ∧ p.FitsD y := by
  induction t generalizing p with
  | stop o => cases p <;> simp [run, Legal, Path.FitsA, Path.FitsD]
  | askA i k ih =>
    cases p with
    | askA j b q =>
      by_cases hij : i = j
      · subst j
        by_cases hb : x i = b
        · subst b
          simp [run, Legal, Path.FitsA, Path.FitsD, ih]
        · simp [run, Legal, Path.FitsA, hb]
      · simp [run, Legal, hij]
    | _ => simp [run, Legal]
  | askD i k ih =>
    cases p with
    | askD j b q =>
      by_cases hij : i = j
      · subst j
        by_cases hb : y i = b
        · subst b
          simp [run, Legal, Path.FitsA, Path.FitsD, ih]
        · simp [run, Legal, Path.FitsD, hb]
      · simp [run, Legal, hij]
    | _ => simp [run, Legal]

/-- Even two different seed programs reporting the same path permit crossing inputs. -/
theorem Tree.cross {t t' : Tree I J O} {x x' : I → Bool} {y y' : J → Bool}
    {p : Path I J O} (h : t.run x y = p) (h' : t'.run x' y' = p) :
    t.run x y' = p ∧ t'.run x' y = p := by
  rw [run_eq_iff] at h h'
  exact ⟨(run_eq_iff ..).2 ⟨h.1, h.2.1, h'.2.2⟩,
    (run_eq_iff ..).2 ⟨h'.1, h'.2.1, h.2.2⟩⟩

noncomputable section

open scoped Classical
open Finset

variable {S X Y K R : Type}

/-- Nonnegative finite weights. Global normalization is optional. -/
structure Weights (B : Type) where
  val : B → ℝ
  nonneg : ∀ b, 0 ≤ val b

/-- A sign together with a physical draw from its row. True means +1. -/
def Weights.fair (row : Bool → Weights X) : Weights (Bool × X) where
  val a := (row a.1).val a.2 / 2
  nonneg a := div_nonneg ((row a.1).nonneg a.2) (by norm_num)

theorem Weights.fair_sign_mass [Fintype X] (row : Bool → Weights X)
    (h : ∀ b, ∑ x, (row b).val x = 1) (b : Bool) :
    ∑ x, (Weights.fair row).val (b, x) = 1 / 2 := by
  simp only [Weights.fair, div_eq_mul_inv, ← Finset.sum_mul, h]

/-- Arbitrary local dependence between a sign and its own physical input is allowed. -/
structure Experiment (S X Y I J O : Type) where
  coin : Weights S
  groupA : Weights (Bool × X)
  groupD : Weights (Bool × Y)
  readA : X → I → Bool
  readD : Y → J → Bool
  program : S → Tree I J O

abbrev World (S X Y : Type) := S × (Bool × X) × (Bool × Y)

/-- Evaluate the sign, a statistic of a latent local state. -/
def sign (a : Bool × X) : ℝ := if a.1 then 1 else -1

namespace Experiment

variable (e : Experiment S X Y I J O)

/-- Independence is imposed only on the initial draws. -/
def weight (w : World S X Y) : ℝ :=
  e.coin.val w.1 * e.groupA.val w.2.1 * e.groupD.val w.2.2

/-- Use the identity tag for the full transcript or a constant to hide the seed. -/
def record (tag : S → K) (w : World S X Y) : K × Path I J O :=
  (tag w.1, (e.program w.1).run (e.readA w.2.1.2) (e.readD w.2.2.2))

/-- The seed test uses only the proposed record. Each input test uses one side. -/
theorem record_eq_iff (tag : S → K) (s : S) (a : Bool × X) (d : Bool × Y)
    (k : K) (p : Path I J O) :
    e.record tag (s, a, d) = (k, p) ↔
      (tag s = k ∧ (e.program s).Legal p) ∧ p.FitsA (e.readA a.2) ∧ p.FitsD (e.readD d.2) := by
  simp only [record, Prod.mk.injEq, Tree.run_eq_iff, and_assoc]

/-- Actual weight of a world restricted to any observed event. -/
def onFiber (obs : World S X Y → R) (r : R) (w : World S X Y) : ℝ :=
  if obs w = r then e.weight w else 0

theorem onFiber_nonneg (obs : World S X Y → R) (r : R) (w : World S X Y) :
    0 ≤ e.onFiber obs r w := by
  unfold onFiber weight
  split
  · exact mul_nonneg (mul_nonneg (e.coin.nonneg _) (e.groupA.nonneg _)) (e.groupD.nonneg _)
  · exact le_rfl

variable [Fintype S] [Fintype X] [Fintype Y]

/-- Sum directly over the independent seed and both signed physical draws. -/
def moment (obs : World S X Y → R) (r : R) (f : Bool × X → ℝ) (g : Bool × Y → ℝ) : ℝ :=
  ∑ w, e.onFiber obs r w * f w.2.1 * g w.2.2

def mass (obs : World S X Y → R) (r : R) : ℝ := e.moment obs r 1 1

theorem mass_eq_sum (obs : World S X Y → R) (r : R) :
    e.mass obs r = ∑ w, e.onFiber obs r w := by
  simp only [mass, moment, Pi.one_apply, mul_one]

theorem mass_nonneg (obs : World S X Y → R) (r : R) : 0 ≤ e.mass obs r := by
  rw [mass_eq_sum]
  exact sum_nonneg fun w _ => e.onFiber_nonneg obs r w

/-- The raw moment really vanishes on null fibers, before any divisions. -/
theorem moment_of_mass_zero (obs : World S X Y → R) (r : R)
    (h : e.mass obs r = 0) (f : Bool × X → ℝ) (g : Bool × Y → ℝ) :
    e.moment obs r f g = 0 := by
  rw [mass_eq_sum] at h
  have hz := (sum_eq_zero_iff_of_nonneg (fun w _ => e.onFiber_nonneg obs r w)).mp h
  exact sum_eq_zero fun w hw => by rw [hz w hw, zero_mul, zero_mul]

/-- Conditional expectation of the product on positive mass, extended by zero. -/
def post (obs : World S X Y → R) (r : R) (f : Bool × X → ℝ) (g : Bool × Y → ℝ) : ℝ :=
  e.moment obs r f g / e.mass obs r

theorem mass_mul_post (obs : World S X Y → R) (r : R)
    (f : Bool × X → ℝ) (g : Bool × Y → ℝ) :
    e.mass obs r * e.post obs r f g = e.moment obs r f g := by
  by_cases h : e.mass obs r = 0
  · rw [h, zero_mul, e.moment_of_mass_zero obs r h]
  · exact mul_div_cancel₀ _ h

/-- The three separate sums are a consequence of executing the tree. -/
theorem moment_factor (tag : S → K) (k : K) (p : Path I J O)
    (f : Bool × X → ℝ) (g : Bool × Y → ℝ) :
    e.moment (e.record tag) (k, p) f g =
      (∑ s, if tag s = k ∧ (e.program s).Legal p then e.coin.val s else 0) *
      (∑ a : Bool × X, if p.FitsA (e.readA a.2) then e.groupA.val a * f a else 0) *
      (∑ d : Bool × Y, if p.FitsD (e.readD d.2) then e.groupD.val d * g d else 0) := by
  unfold moment
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [Fintype.sum_prod_type]
  conv_rhs =>
    lhs
    rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d _
  simp only [onFiber, record_eq_iff, weight]
  by_cases hs : tag s = k ∧ (e.program s).Legal p
  · by_cases ha : p.FitsA (e.readA a.2)
    · by_cases hd : p.FitsD (e.readD d.2)
      · simp only [hs, ha, hd, and_self, if_true]
        ring
      · simp [hd]
    · simp [ha]
  · simp [hs]

/-- Every two-by-two minor of the bilinear moment table vanishes. -/
theorem moment_minor (tag : S → K) (t : K × Path I J O)
    (f f' : Bool × X → ℝ) (g g' : Bool × Y → ℝ) :
    e.moment (e.record tag) t f g * e.moment (e.record tag) t f' g' =
    e.moment (e.record tag) t f g' * e.moment (e.record tag) t f' g := by
  obtain ⟨k, p⟩ := t
  simp only [moment_factor]
  ring

/-- Conditional independence of the signed physical states for arbitrary tests. -/
theorem posterior_product (tag : S → K) (t : K × Path I J O)
    (f : Bool × X → ℝ) (g : Bool × Y → ℝ) :
    e.post (e.record tag) t f g =
    e.post (e.record tag) t f 1 * e.post (e.record tag) t 1 g := by
  unfold post
  by_cases h : e.mass (e.record tag) t = 0
  · simp [h]
  · rw [div_mul_div_comm, ← e.moment_minor tag t f 1 g 1]
    exact (mul_div_mul_right _ _ h).symm

/-- On a fixed supported path, even the values of the posterior moments
are unchanged when the seed is disclosed, hidden or grouped differently. -/
theorem post_eq_across_tags {L : Type} (tag : S → K) (tag' : S → L)
    (k : K) (l : L) (p : Path I J O)
    (hk : e.mass (e.record tag) (k, p) ≠ 0) (hl : e.mass (e.record tag') (l, p) ≠ 0)
    (f : Bool × X → ℝ) (g : Bool × Y → ℝ) :
    e.post (e.record tag) (k, p) f g = e.post (e.record tag') (l, p) f g := by
  unfold post
  apply (div_eq_div_iff hk hl).2
  simp only [mass, moment_factor]
  ring

/-- The sign identity for the full transcript, including the private seed. -/
theorem sign_posterior (t : S × Path I J O) :
    e.post (e.record id) t sign sign =
    e.post (e.record id) t sign 1 * e.post (e.record id) t 1 sign :=
  e.posterior_product id t sign sign

/-- Unnormalized identity even at zero mass, for any seed tag. -/
theorem sign_moment (tag : S → K) (t : K × Path I J O) :
    e.moment (e.record tag) t sign sign =
    e.mass (e.record tag) t *
      (e.post (e.record tag) t sign 1 * e.post (e.record tag) t 1 sign) := by
  rw [← e.posterior_product, e.mass_mul_post]

/-- Partition a finite experiment by the actual observations. The codomain can
be infinite, as it is for paths of unbounded finite length. -/
theorem sum_moment [DecidableEq R] (obs : World S X Y → R) (f : Bool × X → ℝ) (g : Bool × Y → ℝ)
    (h : R → ℝ) :
    (∑ w, e.weight w * f w.2.1 * g w.2.2 * h (obs w)) =
    ∑ r ∈ univ.image obs, e.moment obs r f g * h r := by
  simp only [moment, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [Finset.sum_eq_single (obs w)]
  · simp [onFiber]
  · intro r _ hr
    simp [onFiber, Ne.symm hr]
  · intro hn
    exact (hn (mem_image_of_mem obs (mem_univ w))).elim

/-- Test the two signs against any function of the record, e.g. an output event. -/
theorem sign_disintegration (tag : S → K) (h : K × Path I J O → ℝ) :
    (∑ w, e.weight w * sign w.2.1 * sign w.2.2 * h (e.record tag w)) =
    ∑ t ∈ univ.image (e.record tag),
      e.mass (e.record tag) t *
        (e.post (e.record tag) t sign 1 * e.post (e.record tag) t 1 sign) * h t := by
  rw [e.sum_moment (e.record tag) sign sign h]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [e.sign_moment]

end Experiment

/-- Erase the entire query path, keeping only the output label. -/
def Path.output : Path I J O → O
  | .stop o => o
  | .askA _ _ p => p.output
  | .askD _ _ p => p.output

namespace OutputOnly

/-- Unit weights on (true,true) and (false,false). Each physical bit reveals
its own sign if queried. -/
def copyBit : Weights (Bool × Bool) where
  val a := if a.1 = a.2 then 1 else 0
  nonneg a := by
    change (0 : ℝ) ≤ if a.1 = a.2 then 1 else 0
    split <;> norm_num

/-- A fair seed chooses one group and the program returns its one-bit answer. -/
def selector : Experiment Bool Bool Bool Unit Unit Bool where
  coin := ⟨fun _ => 1, fun _ => zero_le_one⟩
  groupA := copyBit
  groupD := copyBit
  readA x _ := x
  readD y _ := y
  program s := if s then .askA () Tree.stop else .askD () Tree.stop

def observed (w : World Bool Bool Bool) : Bool := (selector.record id w).2.output

/-- Sum over both seed values and all signed inputs via the same execution semantics. -/
theorem selected_moment (f g : Bool × Bool → ℝ) :
    selector.moment observed true f g =
      f (true, true) * g (true, true) + f (true, true) * g (false, false) +
      (f (true, true) * g (true, true) + f (false, false) * g (true, true)) := by
  simp [Experiment.moment, World, Fintype.sum_prod_type, Fintype.sum_bool,
    Experiment.onFiber, Experiment.weight, observed, Experiment.record, selector,
    copyBit, Tree.run, Path.output]

/-- Retaining the answer without the queried group can destroy independence. -/
theorem output_counterexample :
    selector.mass observed true = 4 ∧
    selector.post observed true sign 1 = 1 / 2 ∧
    selector.post observed true 1 sign = 1 / 2 ∧
    selector.post observed true sign sign = 0 ∧
    selector.post observed true sign sign ≠
      selector.post observed true sign 1 * selector.post observed true 1 sign := by
  norm_num [Experiment.post, Experiment.mass, selected_moment, sign]

end OutputOnly
end
end FxSign

#print axioms FxSign.Tree.run_eq_iff
#print axioms FxSign.Tree.cross
#print axioms FxSign.Weights.fair_sign_mass
#print axioms FxSign.Experiment.record_eq_iff
#print axioms FxSign.Experiment.onFiber_nonneg
#print axioms FxSign.Experiment.mass_eq_sum
#print axioms FxSign.Experiment.mass_nonneg
#print axioms FxSign.Experiment.moment_of_mass_zero
#print axioms FxSign.Experiment.mass_mul_post
#print axioms FxSign.Experiment.moment_factor
#print axioms FxSign.Experiment.moment_minor
#print axioms FxSign.Experiment.posterior_product
#print axioms FxSign.Experiment.post_eq_across_tags
#print axioms FxSign.Experiment.sign_posterior
#print axioms FxSign.Experiment.sign_moment
#print axioms FxSign.Experiment.sum_moment
#print axioms FxSign.Experiment.sign_disintegration
#print axioms FxSign.OutputOnly.selected_moment
#print axioms FxSign.OutputOnly.output_counterexample
