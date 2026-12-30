import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring

/-!
# A signed product law for recursive ternary majority

A block is a point of a finite type. Its Boolean label can forget information,
but approximants and signed weights still see the entire block. Inputs at height
`k` are flat arrays of `3 ^ k` blocks. The tree splits them into consecutive
thirds by a bijection. No assumption about the sign of an individual weight
or about the range of an approximant is used.
-/

noncomputable section
namespace EscapeTree

variable {α : Type*}

/-- The indicator of a Boolean event, valued in the reals. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- One atom of the signed product measure on all length-`n` arrays. -/
def productWeight (σ : α → ℝ) (n : ℕ) (x : Fin n → α) : ℝ := ∏ i, σ (x i)

section Finite
variable [Fintype α]

def mass (σ : α → ℝ) : ℝ := ∑ x, σ x

/-- Total variation mass, with no factor of one half. -/
def l1 (σ : α → ℝ) : ℝ := ∑ x, |σ x|

theorem l1_nonneg (σ : α → ℝ) : 0 ≤ l1 σ :=
  Finset.sum_nonneg fun x _ => abs_nonneg (σ x)

/-- Integration by a finite signed sum, without any implicit normalization. -/
def mean (σ f : α → ℝ) : ℝ := ∑ x, σ x * f x

def sideMass (σ : α → ℝ) (label : α → Bool) (b : Bool) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => label x = b), σ x

theorem mean_bit (σ : α → ℝ) (label : α → Bool) :
    mean σ (fun x => bit (label x)) = sideMass σ label true := by
  simp [mean, sideMass, Finset.sum_filter, bit, mul_ite]

theorem sideMass_add (σ : α → ℝ) (label : α → Bool) :
    sideMass σ label true + sideMass σ label false = mass σ := by
  simp only [sideMass, Finset.sum_filter, ← Finset.sum_add_distrib, mass]
  apply Finset.sum_congr rfl
  intro x _
  cases label x <;> simp

theorem sideMass_true {σ : α → ℝ} {label : α → Bool}
    (hm : mass σ = 1) (hzero : sideMass σ label false = -2 / 3) :
    sideMass σ label true = 5 / 3 := by
  have h := sideMass_add σ label
  rw [hm, hzero] at h
  rw [eq_sub_of_add_eq h]
  ring

theorem mass_product (σ : α → ℝ) (n : ℕ) :
    mass (productWeight σ n) = mass σ ^ n := by
  simpa only [mass, productWeight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using (Fintype.prod_sum (κ := fun _ : Fin n => α) (fun _ x => σ x)).symm

theorem l1_product (σ : α → ℝ) (n : ℕ) :
    l1 (productWeight σ n) = l1 σ ^ n := by
  simp only [l1, productWeight, Finset.abs_prod]
  exact mass_product (fun x => |σ x|) n

/-- Factor an arbitrary separable test, including tests of signed inputs. -/
theorem mean_product (σ : α → ℝ) (n : ℕ) (f : Fin n → α → ℝ) :
    mean (productWeight σ n) (fun x => ∏ i, f i (x i)) =
      ∏ i, mean σ (f i) := by
  simpa only [mean, productWeight, Finset.prod_mul_distrib]
    using (Fintype.prod_sum (κ := fun _ : Fin n => α) (fun i x => σ x * f i x)).symm

theorem mean_three (σ a b c : α → ℝ) :
    (∑ x : Fin 3 → α, productWeight σ 3 x * (a (x 0) * b (x 1) * c (x 2))) =
      mean σ a * mean σ b * mean σ c := by
  have h := mean_product σ 3 ![a, b, c]
  simp only [Fin.prod_univ_three] at h
  exact h

end Finite

/-- A Boolean gate. Its real polynomial is derived separately. -/
def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def P (z : ℝ) : ℝ := 3 * z ^ 2 - 2 * z ^ 3

theorem bit_majority (a b c : Bool) :
    bit (majority a b c) =
      bit a * bit b + bit a * bit c + bit b * bit c - bit a * bit b * bit c * 2 := by
  cases a <;> cases b <;> cases c <;> simp [bit, majority]
  ring

/-- The factor `mass σ` comes from the unused coordinate in each pair term. -/
theorem mean_majority [Fintype α] (σ : α → ℝ) (label : α → Bool) :
    mean (productWeight σ 3)
        (fun x => bit (majority (label (x 0)) (label (x 1)) (label (x 2)))) =
      3 * (mean σ (fun a => bit (label a))) ^ 2 * mass σ -
      2 * (mean σ (fun a => bit (label a))) ^ 3 := by
  let f := fun a => bit (label a)
  have hunit : mean σ (fun _ => 1) = mass σ := by simp [mean, mass]
  have h01 := mean_three σ f f (fun _ => 1)
  have h02 := mean_three σ f (fun _ => 1) f
  have h12 := mean_three σ (fun _ => 1) f f
  simp only [one_mul, mul_one, hunit] at h01 h02 h12
  unfold mean
  simp only [bit_majority, mul_sub, mul_add, ← mul_assoc _ _ (2 : ℝ),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [h01, h02, h12, mean_three σ f f f]
  dsimp [mean, f]
  ring

/-- The location of an entry within one of the three consecutive subarrays. -/
def branchIndex (k : ℕ) : Fin 3 × Fin (3 ^ k) ≃ Fin (3 ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' 3 k).symm)

/-- Regroup the full input without duplicating or discarding any coordinate. -/
def split (α : Type*) (k : ℕ) :
    (Fin (3 ^ (k + 1)) → α) ≃ (Fin 3 → Fin (3 ^ k) → α) :=
  (Equiv.arrowCongr (branchIndex k).symm (Equiv.refl α)).trans
    (Equiv.curry (Fin 3) (Fin (3 ^ k)) α)

theorem split_apply (k : ℕ) (x : Fin (3 ^ (k + 1)) → α) (b : Fin 3) (i : Fin (3 ^ k)) :
    split α k x b i = x (branchIndex k (b, i)) := rfl

theorem productWeight_split (σ : α → ℝ) (k : ℕ) (x : Fin (3 ^ (k + 1)) → α) :
    productWeight σ (3 ^ (k + 1)) x =
      productWeight (productWeight σ (3 ^ k)) 3 (split α k x) := by
  unfold productWeight
  rw [← (branchIndex k).prod_comp (fun i => σ (x i)), Fintype.prod_prod_type]
  rfl

/-- Evaluate the actual Boolean tree on a flat array of blocks. -/
def tree (label : α → Bool) : (k : ℕ) → (Fin (3 ^ k) → α) → Bool
  | 0, x => label (x 0)
  | k + 1, x =>
      majority (tree label k (split α k x 0)) (tree label k (split α k x 1))
        (tree label k (split α k x 2))

/-- The real target for a uniform approximation on full block assignments. -/
def target (label : α → Bool) (k : ℕ) (x : Fin (3 ^ k) → α) : ℝ :=
  bit (tree label k x)

section FiniteTree
variable [Fintype α]

theorem tree_mass {σ : α → ℝ} (hm : mass σ = 1) (k : ℕ) :
    mass (productWeight σ (3 ^ k)) = 1 := by
  rw [mass_product, hm, one_pow]

theorem tree_l1 {σ : α → ℝ} (hl : l1 σ ≤ 3) (k : ℕ) :
    l1 (productWeight σ (3 ^ k)) ≤ 3 ^ (3 ^ k : ℕ) := by
  rw [l1_product]
  exact pow_le_pow_left (l1_nonneg σ) hl _

/-- Reindex the weighted sum before evaluating the gate. -/
theorem tree_step {σ : α → ℝ} (hm : mass σ = 1) (label : α → Bool) (k : ℕ) :
    mean (productWeight σ (3 ^ (k + 1))) (target label (k + 1)) =
      P (mean (productWeight σ (3 ^ k)) (target label k)) := by
  calc
    _ = mean (productWeight (productWeight σ (3 ^ k)) 3)
          (fun y => bit (majority (tree label k (y 0)) (tree label k (y 1))
            (tree label k (y 2)))) := by
      apply Fintype.sum_equiv (split α k)
      intro x
      rw [productWeight_split]
      rfl
    _ = _ := by
      rw [mean_majority, tree_mass hm, mul_one]
      rfl

/-- Every real starting bias arising from a mass-one signed law is allowed. -/
theorem tree_bias {σ : α → ℝ} (hm : mass σ = 1) (label : α → Bool) (k : ℕ) :
    mean (productWeight σ (3 ^ k)) (target label k) =
      P^[k] (sideMass σ label true) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, ← mean_bit]
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) α)
    intro x
    change (∏ i : Fin 1, σ (x i)) * bit (label (x 0)) = σ (x 0) * bit (label (x 0))
    rw [Fin.prod_univ_one]
  | succ k ih => rw [tree_step hm, ih, Function.iterate_succ_apply']

theorem tree_expectation {σ : α → ℝ} {label : α → Bool}
    (hm : mass σ = 1) (hb : sideMass σ label true = 5 / 3) (k : ℕ) :
    mean (productWeight σ (3 ^ k)) (target label k) = P^[k] (5 / 3) := by
  rw [tree_bias hm, hb]

/-- Duality between uniform error and total variation for a finite signed sum. -/
theorem mean_error (w f g : α → ℝ) {ε : ℝ} (h : ∀ x, |g x - f x| ≤ ε) :
    |mean w g - mean w f| ≤ ε * l1 w := by
  unfold mean l1
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro x _
  rw [← mul_sub, abs_mul, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)

/-- Sharpness for real-valued approximants with no range or width constraint. -/
theorem mean_error_attained (w f : α → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ g : α → ℝ, (∀ x, |g x - f x| ≤ ε) ∧ |mean w g - mean w f| = ε * l1 w := by
  let g := fun x => f x + if w x < 0 then -ε else ε
  refine ⟨g, ?_, ?_⟩
  · intro x
    dsimp [g]
    rw [add_sub_cancel_left]
    split <;> simp [abs_of_nonneg hε]
  have heq : mean w g - mean w f = ε * l1 w := by
    unfold mean l1
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← mul_sub]
    dsimp [g]
    rw [add_sub_cancel_left]
    split
    next hn => rw [abs_of_neg hn, mul_neg, mul_neg, mul_comm]
    next hp => rw [abs_of_nonneg (le_of_not_gt hp), mul_comm]
  rw [heq, abs_of_nonneg (mul_nonneg hε (l1_nonneg w))]

section Approximation
variable {σ : α → ℝ} {label : α → Bool} {k : ℕ} {ε : ℝ}
  {g : (Fin (3 ^ k) → α) → ℝ}

/-- The exact amplification factor uses the variation of the original block
law, even when there is cancellation among blocks with the same label. -/
theorem tree_error (hm : mass σ = 1) (hb : sideMass σ label true = 5 / 3)
    (hg : ∀ x, |g x - target label k x| ≤ ε) :
    |mean (productWeight σ (3 ^ k)) g - P^[k] (5 / 3)| ≤ ε * l1 σ ^ (3 ^ k : ℕ) := by
  rw [← tree_expectation hm hb k, ← l1_product]
  exact mean_error _ _ _ hg

theorem tree_error_attained (hm : mass σ = 1) (hb : sideMass σ label true = 5 / 3)
    (k : ℕ) (hε : 0 ≤ ε) :
    ∃ g : (Fin (3 ^ k) → α) → ℝ, (∀ x, |g x - target label k x| ≤ ε) ∧
      |mean (productWeight σ (3 ^ k)) g - P^[k] (5 / 3)| = ε * l1 σ ^ (3 ^ k : ℕ) := by
  rw [← tree_expectation hm hb k, ← l1_product]
  exact mean_error_attained _ _ hε

theorem tree_error_bound (hm : mass σ = 1) (hb : sideMass σ label true = 5 / 3)
    (hl : l1 σ ≤ 3) (hε : 0 ≤ ε) (hg : ∀ x, |g x - target label k x| ≤ ε) :
    |mean (productWeight σ (3 ^ k)) g - P^[k] (5 / 3)| ≤ ε * 3 ^ (3 ^ k : ℕ) := by
  rw [← tree_expectation hm hb k]
  exact (mean_error _ _ _ hg).trans (mul_le_mul_of_nonneg_left (tree_l1 hl k) hε)

/-- The first lower estimate after (4) in the derivation. -/
theorem tree_lower (hm : mass σ = 1) (hb : sideMass σ label true = 5 / 3)
    (hg : ∀ x, |g x - target label k x| ≤ ε) :
    |P^[k] (5 / 3)| - ε * l1 σ ^ (3 ^ k : ℕ) ≤ |mean (productWeight σ (3 ^ k)) g| := by
  rw [sub_le_comm]
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [abs_sub_comm]
  exact tree_error hm hb hg

theorem tree_lower_one (hm : mass σ = 1) (hb : sideMass σ label true = 5 / 3)
    (hl : l1 σ ≤ 3) (hε : 0 ≤ ε) (hsmall : ε * 3 ^ (3 ^ k : ℕ) ≤ 1)
    (hg : ∀ x, |g x - target label k x| ≤ ε) :
    |P^[k] (5 / 3)| - 1 ≤ |mean (productWeight σ (3 ^ k)) g| := by
  rw [sub_le_comm]
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [abs_sub_comm]
  exact (tree_error_bound hm hb hl hε hg).trans hsmall

/-- Entry point using exactly the block bounds stated before (3).
The law is on full assignments, including every atom on each side. -/
theorem block_witness (hm : mass σ = 1) (hzero : sideMass σ label false = -2 / 3)
    (hl : l1 σ ≤ 44 / 15) (k : ℕ) :
    mass (productWeight σ (3 ^ k)) = 1 ∧
    l1 (productWeight σ (3 ^ k)) ≤ 3 ^ (3 ^ k : ℕ) ∧
    mean (productWeight σ (3 ^ k)) (target label k) = P^[k] (5 / 3) ∧
    ∀ (ε : ℝ) (g : (Fin (3 ^ k) → α) → ℝ), 0 ≤ ε →
      (∀ x, |g x - target label k x| ≤ ε) →
      |mean (productWeight σ (3 ^ k)) g - P^[k] (5 / 3)| ≤ ε * 3 ^ (3 ^ k : ℕ) := by
  have hb := sideMass_true hm hzero
  have h3 : l1 σ ≤ 3 := hl.trans (by norm_num)
  exact ⟨tree_mass hm k, tree_l1 h3 k, tree_expectation hm hb k,
    fun _ _ hε hg => tree_error_bound hm hb h3 hε hg⟩

end Approximation
end FiniteTree

section Grouping

/-- Split a raw input of height `H + k` into `3 ^ k` disjoint blocks of height `H`. -/
def blocks (α : Type*) (H k : ℕ) :
    (Fin (3 ^ (H + k)) → α) ≃ (Fin (3 ^ k) → Fin (3 ^ H) → α) :=
  let index : Fin (3 ^ k) × Fin (3 ^ H) ≃ Fin (3 ^ (H + k)) :=
    finProdFinEquiv.trans (finCongr ((Nat.mul_comm _ _).trans (pow_add 3 H k).symm))
  (Equiv.arrowCongr index.symm (Equiv.refl α)).trans
    (Equiv.curry (Fin (3 ^ k)) (Fin (3 ^ H)) α)

/-- Splitting into blocks commutes with splitting at the root. -/
theorem split_blocks (H k : ℕ) (x : Fin (3 ^ (H + (k + 1))) → α) (b : Fin 3) :
    split (Fin (3 ^ H) → α) k (blocks α H (k + 1) x) b =
      blocks α H k (split α (H + k) x b) := by
  funext i j
  apply congrArg x
  apply Fin.ext
  change j.val + 3 ^ H * (i.val + 3 ^ k * b.val) =
    j.val + 3 ^ H * i.val + 3 ^ (H + k) * b.val
  rw [pow_add]
  ring

/-- The block target agrees pointwise with the unsplit tree, including
the boundary cases of a single block and a single leaf per block. -/
theorem tree_blocks (label : α → Bool) (H k : ℕ) (x : Fin (3 ^ (H + k)) → α) :
    tree (tree label H) k (blocks α H k x) = tree label (H + k) x := by
  induction k with
  | zero =>
    change tree label H (blocks α H 0 x 0) = tree label H x
    apply congrArg (tree label H)
    funext j
    apply congrArg x
    apply Fin.ext
    change j.val + 3 ^ H * 0 = j.val
    simp
  | succ k ih =>
    change tree (tree label H) (k + 1) (blocks α H (k + 1) x) =
      tree label (H + k + 1) x
    simp only [tree, split_blocks, ih]

/-- Transfer a uniform approximation on the raw Boolean cube to the product
law on blocks. The approximant may distinguish blocks of equal majority. -/
theorem raw_tree_error {H k : ℕ} {σ : (Fin (3 ^ H) → Bool) → ℝ}
    {g : (Fin (3 ^ (H + k)) → Bool) → ℝ} {ε : ℝ}
    (hm : mass σ = 1) (hb : sideMass σ (tree id H) true = 5 / 3)
    (hg : ∀ x, |g x - target id (H + k) x| ≤ ε) :
    |mean (productWeight σ (3 ^ k)) (fun y => g ((blocks Bool H k).symm y)) -
      P^[k] (5 / 3)| ≤ ε * l1 σ ^ (3 ^ k : ℕ) := by
  apply tree_error hm hb
  intro y
  obtain ⟨x, rfl⟩ := (blocks Bool H k).surjective y
  rw [Equiv.symm_apply_apply, target, tree_blocks]
  exact hg x

end Grouping

section Checks

/-- Reusing one block at every leaf leaves its label unchanged. -/
theorem tree_constant (label : α → Bool) (k : ℕ) (a : α) :
    tree label k (fun _ => a) = label a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change majority (tree label k (fun _ => a)) (tree label k (fun _ => a))
      (tree label k (fun _ => a)) = label a
    rw [ih]
    cases label a <;> rfl

/-- A shared input has the correct one-leaf marginal but already gives
the wrong expectation at the first gate. -/
theorem copied_ne_product [Fintype α] {σ : α → ℝ} {label : α → Bool}
    (hm : mass σ = 1) (hb : sideMass σ label true = 5 / 3) :
    mean σ (fun a => target label 1 (fun _ => a)) ≠
      mean (productWeight σ (3 ^ 1)) (target label 1) := by
  rw [tree_expectation hm hb]
  simp only [target, tree_constant, mean_bit, hb]
  norm_num [P]

/-- Moving mass between true atoms leaves both side masses invariant. -/
def testWeight (δ : ℝ) : Fin 3 → ℝ := ![5 / 3 + δ, -δ, -2 / 3]
def testLabel : Fin 3 → Bool := ![true, true, false]

theorem test_data {δ : ℝ} (hδ : 0 ≤ δ) :
    mass (testWeight δ) = 1 ∧ sideMass (testWeight δ) testLabel true = 5 / 3 ∧
      sideMass (testWeight δ) testLabel false = -2 / 3 ∧ l1 (testWeight δ) = 7 / 3 + 2 * δ := by
  have hp : 0 ≤ 5 / 3 + δ := add_nonneg (by norm_num) hδ
  norm_num [mass, sideMass, l1, Finset.sum_filter, Fin.sum_univ_three, testLabel, testWeight,
    abs_of_nonneg hp, abs_of_nonneg hδ, abs_of_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num)]
  ring

/-- The relaxed bound of three can be attained if only `l1 σ ≤ 3` is imposed. -/
theorem three_attained (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ g : (Fin (3 ^ k) → Fin 3) → ℝ, (∀ x, |g x - target testLabel k x| ≤ ε) ∧
      |mean (productWeight (testWeight (1 / 3)) (3 ^ k)) g - P^[k] (5 / 3)| =
        ε * 3 ^ (3 ^ k : ℕ) := by
  obtain ⟨hm, hb, _, hl⟩ := test_data (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  norm_num at hl
  simpa only [hl] using tree_error_attained hm hb k hε

/-- Even at the paper's tighter variation bound, replacing the block by its
two signed label masses can underestimate the error of a full-input test. -/
theorem label_bound_fails (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let σ := testWeight (3 / 10)
    l1 σ = 44 / 15 ∧
    |sideMass σ testLabel true| + |sideMass σ testLabel false| = 7 / 3 ∧
    ∃ g : (Fin (3 ^ k) → Fin 3) → ℝ, (∀ x, |g x - target testLabel k x| ≤ ε) ∧
      ε * (7 / 3) ^ (3 ^ k : ℕ) <
        |mean (productWeight σ (3 ^ k)) g - P^[k] (5 / 3)| := by
  obtain ⟨hm, hb, hz, hl⟩ := test_data (show (0 : ℝ) ≤ 3 / 10 by norm_num)
  norm_num at hl
  obtain ⟨g, hg, he⟩ := tree_error_attained hm hb k hε.le
  refine ⟨hl, ?_, g, hg, ?_⟩
  · rw [hb, hz, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 3),
      abs_of_neg (by norm_num : (-2 : ℝ) / 3 < 0)]
    norm_num
  · rw [he, hl]
    exact mul_lt_mul_of_pos_left
      (pow_lt_pow_left (by norm_num) (by norm_num) (pow_ne_zero _ (by norm_num))) hε

end Checks

/- Kernel dependency audit. -/
#print axioms l1_nonneg
#print axioms mean_bit
#print axioms sideMass_add
#print axioms sideMass_true
#print axioms mass_product
#print axioms l1_product
#print axioms mean_product
#print axioms mean_three
#print axioms bit_majority
#print axioms mean_majority
#print axioms split_apply
#print axioms productWeight_split
#print axioms tree_mass
#print axioms tree_l1
#print axioms tree_step
#print axioms tree_bias
#print axioms tree_expectation
#print axioms mean_error
#print axioms mean_error_attained
#print axioms tree_error
#print axioms tree_error_attained
#print axioms tree_error_bound
#print axioms tree_lower
#print axioms tree_lower_one
#print axioms block_witness
#print axioms split_blocks
#print axioms tree_blocks
#print axioms raw_tree_error
#print axioms tree_constant
#print axioms copied_ne_product
#print axioms test_data
#print axioms three_attained
#print axioms label_bound_fails

end EscapeTree
