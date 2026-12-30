import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.BigOperators.Fin

/-!
# From one-block domination to the upper half of the escape argument

All laws are tables of real atom masses. The two arguments of `eval` are
the table and the test function. In particular, evaluation on the joint
space always sums over *all* assignments, even for a product test.
-/

noncomputable section
open scoped BigOperators Classical

namespace EscapeTensor

variable {X : Type*}

/-- Integration against a finite, possibly signed table. -/
def eval [Fintype X] (μ f : X → ℝ) : ℝ := ∑ x, μ x * f x

/-- Real indicator of an event. -/
def ind (T : Set X) (x : X) : ℝ := if x ∈ T then 1 else 0

theorem eval_nonneg [Fintype X] {μ f : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x) : 0 ≤ eval μ f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hf x)

theorem ind_nonneg (T : Set X) (x : X) : 0 ≤ ind T x := by
  unfold ind
  split <;> simp

section Products

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}

/-- Pointwise product, used both for atom masses and for separable tests. -/
def tensor (f : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ := ∏ i, f i (x i)

/-- Product table of identical block laws. -/
def iid (ι : Type*) [Fintype ι] (μ : X → ℝ) : (ι → X) → ℝ :=
  tensor (fun _ : ι => μ)

theorem tensor_nonneg {ν : ∀ i, Ω i → ℝ} (hν : ∀ i x, 0 ≤ ν i x)
    (x : ∀ i, Ω i) : 0 ≤ tensor ν x :=
  Finset.prod_nonneg fun i _ => hν i (x i)

variable [DecidableEq ι] [∀ i, Fintype (Ω i)]

/-- Finite distributivity, with no positivity or normalization assumption. -/
theorem eval_tensor (μ f : ∀ i, Ω i → ℝ) :
    eval (tensor μ) (tensor f) = ∏ i, eval (μ i) (f i) := by
  unfold eval tensor
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => μ i a * f i a)).symm

theorem tensor_mass_one {μ : ∀ i, Ω i → ℝ} (hμ : ∀ i, ∑ a, μ i a = 1) :
    ∑ x, tensor μ x = 1 := by
  unfold tensor
  rw [← Fintype.prod_sum]
  simp [hμ]

/-- A test that reads one block has its original integral under the joint law. -/
theorem eval_coordinate [Fintype X] {μ : X → ℝ} (hm : ∑ a, μ a = 1)
    (i : ι) (f : X → ℝ) :
    eval (iid ι μ) (fun x => f (x i)) = eval μ f := by
  let F := fun (j : ι) (a : X) => if j = i then f a else 1
  have hf : (fun x : ι → X => f (x i)) = tensor F := by
    funext x
    simp [tensor, F]
  have he (j : ι) : eval μ (F j) = if j = i then eval μ f else 1 := by
    by_cases h : j = i <;> simp [eval, F, h, hm]
  rw [hf, iid, eval_tensor]
  simp [he]

/-- Local linear bounds give one exponential with an additive exponent.
No division by a test mass is needed, even on null events. -/
theorem tensor_exp (σ ν f : ∀ i, Ω i → ℝ) (t : ι → ℝ)
    (hn : ∀ i, 0 ≤ eval (ν i) (f i))
    (hl : ∀ i, |eval (σ i) (f i)| ≤ (1 + t i) * eval (ν i) (f i)) :
    |eval (tensor σ) (tensor f)| ≤ Real.exp (∑ i, t i) * eval (tensor ν) (tensor f) := by
  rw [eval_tensor, eval_tensor, Finset.abs_prod, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) ?_
  intro i _
  apply (hl i).trans
  apply mul_le_mul_of_nonneg_right _ (hn i)
  rw [add_comm]
  exact Real.add_one_le_exp _

end Products

section Mixtures

variable [Fintype X] {J : Type*} [Fintype J]

/-- Linearity for arbitrary real coefficients and signed atom masses. -/
theorem eval_sum (μ : X → ℝ) (w : J → ℝ) (f : J → X → ℝ) :
    eval μ (fun x => ∑ j, w j * f j x) = ∑ j, w j * eval μ (f j) := by
  unfold eval
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- A common domination factor extends to the nonnegative cone of tests. -/
theorem eval_sum_bound (σ ν : X → ℝ) (w : J → ℝ) (f : J → X → ℝ) (C : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hf : ∀ j, |eval σ (f j)| ≤ C * eval ν (f j)) :
    |eval σ (fun x => ∑ j, w j * f j x)| ≤ C * eval ν (fun x => ∑ j, w j * f j x) := by
  rw [eval_sum, eval_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul, abs_of_nonneg (hw j), mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hf j) (hw j)

/-- Only an upper envelope on the test is used at this step. -/
theorem eval_le_cap {ν g : X → ℝ} {b : ℝ}
    (hn : ∀ x, 0 ≤ ν x) (hm : ∑ x, ν x = 1) (hg : ∀ x, g x ≤ b) :
    eval ν g ≤ b := by
  calc
    eval ν g ≤ ∑ x, ν x * b :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg x) (hn x)
    _ = b := by rw [← Finset.sum_mul, hm, one_mul]

end Mixtures

section Cylinders

variable {ι B : Type*}

/-- A partial assignment. Values of the pattern off the pinned set are ignored. -/
def cylinder (S : Finset B) (v : B → Bool) : Set (B → Bool) :=
  {x | ∀ b ∈ S, x b = v b}

/-- A single global set of pinned bits, with each bit addressed by block and position. -/
def joint (S : Finset (ι × B)) (v : ι → B → Bool) : Set (ι → B → Bool) :=
  {x | ∀ p ∈ S, x p.1 p.2 = v p.1 p.2}

variable [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]

def slice (S : Finset (ι × B)) (i : ι) : Finset B :=
  Finset.univ.filter fun b => (i, b) ∈ S

/-- Each pin contributes to exactly one block width. -/
theorem sum_widths (S : Finset (ι × B)) :
    ∑ i, (slice S i).card = S.card := by
  simp only [slice, Finset.card_filter]
  rw [← Fintype.sum_prod_type' (f := fun i b => if (i, b) ∈ S then 1 else 0)]
  simp [← Finset.card_filter, Finset.filter_mem_eq_inter]

/-- The indicator of the global predicate factors over the actual slices. -/
theorem ind_joint (S : Finset (ι × B)) (v : ι → B → Bool) :
    ind (joint S v) = tensor (fun i => ind (cylinder (slice S i) (v i))) := by
  funext x
  have h : x ∈ joint S v ↔ ∀ i, x i ∈ cylinder (slice S i) (v i) := by
    constructor
    · intro hx i b hb
      exact hx (i, b) (Finset.mem_filter.mp hb).2
    · intro hx p hp
      exact hx p.1 p.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  unfold ind tensor
  rw [Fintype.prod_boole]
  simp only [h]

/-- Embed the pins of a single block into the joint coordinate set. -/
def onBlock (i : ι) (S : Finset B) : Finset (ι × B) :=
  S.map ⟨fun b => (i, b), fun _ _ h => (Prod.mk.inj h).2⟩

theorem ind_onBlock (i : ι) (S : Finset B) (v : B → Bool) (x : ι → B → Bool) :
    ind (joint (onBlock i S) (fun _ => v)) x = ind (cylinder S v) (x i) := by
  have h : x ∈ joint (onBlock i S) (fun _ => v) ↔ x i ∈ cylinder S v := by
    simp [joint, onBlock, cylinder, Finset.forall_mem_map]
  simp only [ind, h]

/-- Equation (3), quantified over all partial assignments of one block. -/
def OneBlock (σ ν : (B → Bool) → ℝ) (A : ℝ) : Prop :=
  ∀ (S : Finset B) (v : B → Bool),
    |eval σ (ind (cylinder S v))| ≤
      (1 + 45 * (S.card : ℝ) / A) * eval ν (ind (cylinder S v))

/-- The displayed bound immediately before (4). The exponent uses the
cardinality of the global pinned set, without an assumed width identity. -/
theorem product_cylinder {σ ν : (B → Bool) → ℝ} {A : ℝ}
    (hν : ∀ x, 0 ≤ ν x) (h3 : OneBlock σ ν A)
    (S : Finset (ι × B)) (v : ι → B → Bool) :
    |eval (iid ι σ) (ind (joint S v))| ≤
      Real.exp (45 * (S.card : ℝ) / A) * eval (iid ι ν) (ind (joint S v)) := by
  have he : 45 * (S.card : ℝ) / A = ∑ i, 45 * ((slice S i).card : ℝ) / A := by
    rw [← sum_widths S, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  rw [ind_joint, he]
  exact tensor_exp (fun _ : ι => σ) (fun _ : ι => ν) _ _
    (fun _ => eval_nonneg hν (ind_nonneg _)) (fun i => h3 (slice S i) (v i))

variable {J : Type*} [Fintype J]

/-- Equation (4) for any Boolean target and any finite family of cylinders.
The coefficients need not sum to one. -/
theorem equation_four {σ ν : (B → Bool) → ℝ} {A ε : ℝ} {d : ℕ}
    (hA : 0 < A) (hν : ∀ x, 0 ≤ ν x) (hm : ∑ x, ν x = 1) (h3 : OneBlock σ ν A)
    (S : J → Finset (ι × B)) (v : J → ι → B → Bool) (w : J → ℝ)
    (hd : ∀ j, (S j).card ≤ d) (hw : ∀ j, 0 ≤ w j)
    (g : (ι → B → Bool) → ℝ) (target : (ι → B → Bool) → Bool)
    (hg : ∀ x, g x = ∑ j, w j * ind (joint (S j) (v j)) x)
    (herr : ∀ x, |g x - (if target x then 1 else 0)| ≤ ε) :
    |eval (iid ι σ) g| ≤ Real.exp (45 * (d : ℝ) / A) * eval (iid ι ν) g ∧
    Real.exp (45 * (d : ℝ) / A) * eval (iid ι ν) g ≤
      (1 + ε) * Real.exp (45 * (d : ℝ) / A) := by
  have hn : ∀ x, 0 ≤ iid ι ν x := tensor_nonneg (fun _ : ι => hν)
  constructor
  · rw [funext hg]
    apply eval_sum_bound _ _ _ _ _ hw
    intro j
    refine (product_cylinder hν h3 (S j) (v j)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (eval_nonneg hn (ind_nonneg _))
    apply Real.exp_le_exp_of_le
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hd j)) (by norm_num)) hA.le
  · rw [mul_comm (1 + ε)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply eval_le_cap hn (tensor_mass_one (fun _ : ι => hm))
    intro x
    have hb : (if target x then (1 : ℝ) else 0) ≤ 1 := by split <;> simp
    rw [add_comm]
    exact (sub_le_iff_le_add.mp (abs_le.mp (herr x)).2).trans (add_le_add_left hb ε)

end Cylinders

/-! ## Why pointwise nonnegativity cannot replace coefficient nonnegativity

On three bits, start from independent fair coins and move a tenth of the law
to the two constant strings, split equally. Both laws are probabilities.
The test for all bits equal has a signed representation of width two.
-/
namespace Boundary

abbrev Bit := Fin 3
abbrev Input := Bit → Bool

def ν : Input → ℝ := tensor (fun _ : Bit => fun _ : Bool => (1 : ℝ) / 2)

def σ (x : Input) : ℝ :=
  9 / 10 * ν x + (if x = (fun _ => true) then 1 / 20 else 0) +
    (if x = (fun _ => false) then 1 / 20 else 0)

theorem eval_spike (f : Input → ℝ) :
    eval σ f = 9 / 10 * eval ν f + 1 / 20 * f (fun _ => true) +
      1 / 20 * f (fun _ => false) := by
  simp [eval, σ, add_mul, mul_assoc, ite_mul, Finset.sum_add_distrib, Finset.mul_sum]

theorem fair_event (S : Finset Bit) (v : Input) :
    eval ν (ind (cylinder S v)) = (1 / 2 : ℝ) ^ S.card := by
  let f := fun (i : Bit) (b : Bool) => if i ∈ S → b = v i then (1 : ℝ) else 0
  have hf : ind (cylinder S v) = tensor f := by
    funext x
    unfold tensor
    simp only [f, Fintype.prod_boole, ind, cylinder, Set.mem_setOf_eq]
    split <;> rename_i h <;> simp [h]
  have hi (i : Bit) :
      eval (fun _ => (1 : ℝ) / 2) (f i) = if i ∈ S then (1 : ℝ) / 2 else 1 := by
    by_cases h : i ∈ S <;> cases e : v i <;> norm_num [f, eval, Fintype.sum_bool, h, e]
  rw [hf, ν, eval_tensor]
  simp_rw [hi]
  rw [← Finset.prod_filter (fun i => i ∈ S) (fun _ => (1 : ℝ) / 2)]
  simp [Finset.filter_mem_eq_inter]

theorem fair_nonneg (x : Input) : 0 ≤ ν x :=
  tensor_nonneg (fun _ _ => by norm_num) x

theorem spike_nonneg (x : Input) : 0 ≤ σ x := by
  unfold σ
  apply add_nonneg
  · exact add_nonneg (mul_nonneg (by norm_num) (fair_nonneg x)) (by split <;> norm_num)
  · split <;> norm_num

/-- A nonempty set of pins excludes at least one constant string. -/
theorem spike_bound : OneBlock σ ν 450 := by
  intro S v
  rw [abs_of_nonneg (eval_nonneg spike_nonneg (ind_nonneg _)), eval_spike, fair_event]
  by_cases he : S = ∅
  · norm_num [he, ind, cylinder]
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hsum : ind (cylinder S v) (fun _ => true) +
      ind (cylinder S v) (fun _ => false) ≤ 1 := by
    unfold ind
    split
    · next ht =>
      have hn : (fun _ => false) ∉ cylinder S v := fun hf =>
        Bool.false_ne_true ((hf i hi).trans (ht i hi).symm)
      simp [hn]
    · split <;> norm_num
  have hmin : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hmax : S.card ≤ 3 := by simpa [Bit] using S.card_le_univ
  have cases3 : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases cases3 with h | h | h <;> rw [h] <;> norm_num <;> linarith

/-- The empty clause contributes one. Each directed edge on the three-cycle
subtracts one on a transition from true to false. -/
def pins : Option Bit → Finset Bit
  | none => ∅
  | some i => {i, i + 1}

def pattern : Option Bit → Input
  | none => fun _ => false
  | some i => fun j => decide (j = i)

def weight : Option Bit → ℝ
  | none => 1
  | some _ => -1

def test (x : Input) : ℝ :=
  ∑ j, weight j * ind (cylinder (pins j) (pattern j)) x

theorem two_pins (i : Bit) : (pins (some i)).card = 2 := by
  have h : ∀ j : Fin 3, j ≠ j + 1 := by decide
  simp [pins, h i]

theorem test_exact (x : Input) :
    test x = if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0 := by
  have cycle : (2 : Bit) + 1 = 0 := rfl
  have step : (1 : Bit) + 1 = 2 := rfl
  simp [test, Fintype.sum_option, Fin.sum_univ_three, weight, ind, cylinder, pins,
    pattern, cycle, step]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

theorem fair_test : eval ν test = 1 / 4 := by
  unfold test
  rw [eval_sum]
  simp_rw [fair_event]
  rw [Fintype.sum_option]
  simp_rw [two_pins]
  norm_num [weight, pins, Bit]

theorem spike_test : eval σ test = 13 / 40 := by
  rw [eval_spike, fair_test, test_exact, test_exact]
  norm_num

/-- Even an exact Boolean function need not obey the first inequality in
(4) if the width-two expansion uses signed coefficients. -/
theorem signed_failure {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (∀ x, 0 ≤ ν x) ∧ (∑ x, ν x = 1) ∧ (∀ x, 0 ≤ σ x) ∧ (∑ x, σ x = 1) ∧
    OneBlock σ ν 450 ∧ (∀ j, (onBlock i (pins j)).card ≤ 2) ∧
    (∀ x : ι → Input, test (x i) =
      ∑ j, weight j * ind (joint (onBlock i (pins j)) (fun _ => pattern j)) x) ∧
    (∀ x : ι → Input, test (x i) = if x i 0 = x i 1 ∧ x i 1 = x i 2 then 1 else 0) ∧
    Real.exp (45 * 2 / 450) * eval (iid ι ν) (fun x => test (x i)) <
      |eval (iid ι σ) (fun x => test (x i))| := by
  have hn : ∑ x, ν x = 1 :=
    tensor_mass_one (fun _ : Bit => by norm_num [Fintype.sum_bool])
  have hs : ∑ x, σ x = 1 := by
    have he := eval_spike (fun _ => 1)
    norm_num [eval, hn] at he
    exact he
  refine ⟨fair_nonneg, hn, spike_nonneg, hs, spike_bound, ?_, ?_,
    (fun x => test_exact (x i)), ?_⟩
  · rintro (_ | j)
    · simp [onBlock, pins]
    · simp [onBlock, two_pins]
  · intro x
    simp only [ind_onBlock, test]
  · rw [eval_coordinate hn, eval_coordinate hs, fair_test, spike_test,
      abs_of_pos (by norm_num : (0 : ℝ) < 13 / 40)]
    have he := Real.exp_bound_div_one_sub_of_interval
      (x := 45 * 2 / 450) (by norm_num) (by norm_num)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 1 / 4))
    norm_num

end Boundary

end EscapeTensor

#print axioms EscapeTensor.eval_tensor
#print axioms EscapeTensor.tensor_mass_one
#print axioms EscapeTensor.eval_coordinate
#print axioms EscapeTensor.tensor_exp
#print axioms EscapeTensor.sum_widths
#print axioms EscapeTensor.ind_joint
#print axioms EscapeTensor.product_cylinder
#print axioms EscapeTensor.eval_sum_bound
#print axioms EscapeTensor.equation_four
#print axioms EscapeTensor.Boundary.spike_bound
#print axioms EscapeTensor.Boundary.signed_failure
