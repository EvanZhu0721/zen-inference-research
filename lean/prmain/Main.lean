import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive observations of independent signs

A terminal atom is a leaf, including all free branch choices. The channel law
is multiplied along the actual path. No posterior or drift law is a field
of a policy. All sums below are finite.
-/

open scoped BigOperators
noncomputable section
namespace Zen.NoisySigns

variable {ι : Type}

/-- A separate reliability for each label. -/
structure Channel (ι : Type) where
  bias : ι → ℝ
  pos : ∀ i, 0 < bias i
  lt_one : ∀ i, bias i < 1

abbrev Table (ι : Type) := ι → Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

def hit (x : ℝ) : ℝ := (1 + x) / 2
def miss (x : ℝ) : ℝ := (1 - x) / 2

theorem hit_pos (c : Channel ι) (i : ι) : 0 < hit (c.bias i) := by
  unfold hit
  linarith [c.pos i]

theorem miss_pos (c : Channel ι) (i : ι) : 0 < miss (c.bias i) := by
  unfold miss
  linarith [c.lt_one i]

/-- A query has two possible replies. A free choice has a fixed local bias. -/
inductive Op (ι : Type) where
  | query (i : ι)
  | coin (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1)

/-- Both subtrees are arbitrary, including an immediate stop on either side. -/
inductive Tree (ι : Type) where
  | stop
  | branch (o : Op ι) (yes no : Tree ι)

abbrev Path (ι : Type) := List (Op ι × Bool)

def Tree.Leaf : Tree ι → Type
  | .stop => Unit
  | .branch _ l r => l.Leaf ⊕ r.Leaf

instance Tree.finiteLeaves : (t : Tree ι) → Fintype t.Leaf
  | .stop => inferInstanceAs (Fintype Unit)
  | .branch _ l r =>
    letI := finiteLeaves l
    letI := finiteLeaves r
    inferInstanceAs (Fintype (l.Leaf ⊕ r.Leaf))

def Tree.trace : (t : Tree ι) → t.Leaf → Path ι
  | .stop, _ => []
  | .branch o l r, x =>
    Sum.elim (fun y => (o, true) :: l.trace y) (fun y => (o, false) :: r.trace y) x

/-- The transcript identifies a unique leaf, even when subtrees coincide. -/
theorem Tree.trace_injective (t : Tree ι) : Function.Injective t.trace := by
  induction t with
  | stop => exact fun x y _ => @Subsingleton.elim Unit _ x y
  | branch o l r il ir =>
    intro x y
    change l.Leaf ⊕ r.Leaf at x y
    cases x <;> cases y <;> simp [Tree.trace, il.eq_iff, ir.eq_iff]
    · exact fun h => congrArg Sum.inl h
    · exact fun h => congrArg Sum.inr h

def step (c : Channel ι) (a : Table ι) (o : Op ι) (z : Bool) : ℝ :=
  match o with
  | .query i => if z = a i then hit (c.bias i) else miss (c.bias i)
  | .coin p _ _ => if z then p else 1 - p

theorem step_nonneg (c : Channel ι) (a : Table ι) (o : Op ι) (z : Bool) :
    0 ≤ step c a o z := by
  cases o with
  | query i => exact iteInduction (fun _ => (hit_pos c i).le) (fun _ => (miss_pos c i).le)
  | coin p lo hi => cases z <;> simp [step, lo, sub_nonneg.mpr hi]

theorem step_total (c : Channel ι) (a : Table ι) (o : Op ι) :
    step c a o true + step c a o false = 1 := by
  cases o with
  | query i => cases h : a i <;> simp [step, h, hit, miss] <;> ring
  | coin p _ _ => simp [step]

def likelihood (c : Channel ι) (a : Table ι) : Path ι → ℝ
  | [] => 1
  | (o,z) :: p => step c a o z * likelihood c a p

theorem likelihood_nonneg (c : Channel ι) (a : Table ι) (p : Path ι) :
    0 ≤ likelihood c a p := by
  induction p with
  | nil => exact zero_le_one
  | cons e _ ih => exact mul_nonneg (step_nonneg c a e.1 e.2) ih

/-- Expectation under the leaf law for a fixed hidden table. -/
def run (c : Channel ι) (a : Table ι) (t : Tree ι) (f : Path ι → ℝ) : ℝ :=
  ∑ l : t.Leaf, likelihood c a (t.trace l) * f (t.trace l)

theorem run_stop (c : Channel ι) (a : Table ι) (f : Path ι → ℝ) :
    run c a .stop f = f [] := by
  change (∑ _ : Unit, 1 * f []) = _
  simp

theorem run_branch (c : Channel ι) (a : Table ι) (o : Op ι) (l r : Tree ι)
    (f : Path ι → ℝ) :
    run c a (.branch o l r) f =
      step c a o true * run c a l (fun p => f ((o,true) :: p)) +
      step c a o false * run c a r (fun p => f ((o,false) :: p)) := by
  unfold run
  change (∑ x : l.Leaf ⊕ r.Leaf, likelihood c a ((Tree.branch o l r).trace x) *
    f ((Tree.branch o l r).trace x)) = _
  rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Tree.trace, Sum.elim_inl, Sum.elim_inr, likelihood, mul_assoc]

theorem run_const (c : Channel ι) (a : Table ι) (t : Tree ι) (x : ℝ) :
    run c a t (fun _ => x) = x := by
  induction t with
  | stop => exact run_stop c a _
  | branch o l r il ir =>
    rw [run_branch, il, ir, ← add_mul, step_total, one_mul]

theorem leaf_total (c : Channel ι) (a : Table ι) (t : Tree ι) :
    ∑ l : t.Leaf, likelihood c a (t.trace l) = 1 := by
  simpa only [run, mul_one] using run_const c a t 1




section Counts

variable [DecidableEq ι]

/-- Count only replies of sign b at label i. Free choices never count. -/
def tick (o : Op ι) (z : Bool) (i : ι) (b : Bool) : ℕ :=
  match o with
  | .query j => if i = j ∧ z = b then 1 else 0
  | .coin _ _ _ => 0

def count : Path ι → ι → Bool → ℕ
  | [], _, _ => 0
  | (o,z) :: p, i, b => tick o z i b + count p i b

def N (p : Path ι) (i : ι) : ℕ := count p i true + count p i false

def K (p : Path ι) (i : ι) : ℝ := (count p i true : ℝ) - count p i false

def excess (c : Channel ι) (a : Table ι) (i : ι) (p : Path ι) : ℝ :=
  sign (a i) * K p i - c.bias i * N p i

theorem excess_cons (c : Channel ι) (a : Table ι) (i : ι)
    (o : Op ι) (z : Bool) (p : Path ι) :
    excess c a i ((o,z) :: p) = excess c a i [(o,z)] + excess c a i p := by
  simp only [excess, K, N, count, Nat.cast_add, Nat.cast_zero]
  ring

/-- The centered increment vanishes in expectation at the node actually used. -/
theorem step_centered (c : Channel ι) (a : Table ι) (i : ι) (o : Op ι) :
    step c a o true * excess c a i [(o,true)] +
    step c a o false * excess c a i [(o,false)] = 0 := by
  cases o with
  | coin p _ _ => simp [excess, K, N, count, tick]
  | query j =>
    by_cases h : i = j
    · subst j
      cases e : a i <;> simp [excess, K, N, count, tick, step, sign, e, hit, miss] <;> ring
    · simp [excess, K, N, count, tick, h]

theorem run_add_const (c : Channel ι) (a : Table ι) (t : Tree ι) (x : ℝ)
    (f : Path ι → ℝ) :
    run c a t (fun p => x + f p) = x + run c a t f := by
  calc
    _ = run c a t (fun _ => x) + run c a t f := by
      simp only [run, mul_add, Finset.sum_add_distrib]
    _ = _ := by rw [run_const]

theorem run_cons_excess (c : Channel ι) (a : Table ι) (t : Tree ι) (i : ι)
    (o : Op ι) (z : Bool) :
    run c a t (fun p => excess c a i ((o,z) :: p)) =
    excess c a i [(o,z)] + run c a t (excess c a i) := by
  rw [← run_add_const]
  exact congrArg (run c a t) (funext (excess_cons c a i o z))

theorem run_centered (c : Channel ι) (a : Table ι) (t : Tree ι) (i : ι) :
    run c a t (excess c a i) = 0 := by
  induction t with
  | stop => simp [run_stop, excess, K, N, count]
  | branch o l r il ir =>
    rw [run_branch]
    rw [run_cons_excess, run_cons_excess, il, ir, add_zero, add_zero]
    exact step_centered c a i o

/-- The first cost equality holds pointwise in the hidden table. -/
theorem fixed_table_cost (c : Channel ι) (a : Table ι) (t : Tree ι) (i : ι) :
    run c a t (fun p => sign (a i) * K p i) =
    c.bias i * run c a t (fun p => (N p i : ℝ)) := by
  have h := run_centered c a t i
  simp only [run, excess, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h
  unfold run
  rw [h]
  simp only [Finset.mul_sum, mul_left_comm (c.bias i)]

end Counts


/-! ## Likelihood of a transcript -/

/-- The factors contributed by the two reply counts at one label. -/
def score (x : ℝ) (u d : ℕ) (b : Bool) : ℝ :=
  (if b then hit x else miss x) ^ u * (if b then miss x else hit x) ^ d

theorem score_pos (c : Channel ι) (i : ι) (u d : ℕ) (b : Bool) :
    0 < score (c.bias i) u d b := by
  cases b
  · exact mul_pos (pow_pos (miss_pos c i) u) (pow_pos (hit_pos c i) d)
  · exact mul_pos (pow_pos (hit_pos c i) u) (pow_pos (miss_pos c i) d)

theorem score_add (x : ℝ) (u d v w : ℕ) (b : Bool) :
    score x (u + v) (d + w) b = score x u d b * score x v w b := by
  unfold score
  rw [pow_add, pow_add]
  ring

def freeStep (o : Op ι) (z : Bool) : ℝ :=
  match o with
  | .query _ => 1
  | .coin p _ _ => if z then p else 1 - p

def freeWeight : Path ι → ℝ
  | [] => 1
  | (o,z) :: p => freeStep o z * freeWeight p

section Factorization

variable [Fintype ι] [DecidableEq ι]

def localScore (c : Channel ι) (p : Path ι) (i : ι) (b : Bool) : ℝ :=
  score (c.bias i) (count p i true) (count p i false) b

theorem step_factor (c : Channel ι) (a : Table ι) (o : Op ι) (z : Bool) :
    step c a o z = freeStep o z *
      ∏ i, score (c.bias i) (tick o z i true) (tick o z i false) (a i) := by
  cases o with
  | coin p lo hi => simp [step, freeStep, tick, score]
  | query j =>
    have h (i : ι) :
        score (c.bias i) (tick (.query j) z i true) (tick (.query j) z i false) (a i) =
          if i = j then step c a (.query i) z else 1 := by
      by_cases e : i = j
      · subst j
        cases z <;> cases b : a i <;> simp [tick, score, step, b]
      · simp [tick, score, e]
    simp only [h, Fintype.prod_ite_eq', freeStep, one_mul]

/-- Choices of label add no factor beyond the queried channel. -/
theorem likelihood_factor (c : Channel ι) (a : Table ι) (p : Path ι) :
    likelihood c a p = freeWeight p * ∏ i, localScore c p i (a i) := by
  induction p with
  | nil => simp [likelihood, freeWeight, localScore, count, score]
  | cons e p ih =>
    obtain ⟨o,z⟩ := e
    rw [likelihood, ih, step_factor, freeWeight]
    simp only [localScore, count, score_add, Finset.prod_mul_distrib]
    ring

/-- Each table has the same product prior mass. -/
def uniform (ι : Type) [Fintype ι] : ℝ := ∏ _ : ι, (1 / 2 : ℝ)

theorem uniform_pos : 0 < uniform ι :=
  Finset.prod_pos (fun _ _ => by norm_num)

theorem uniform_total : (∑ _ : Table ι, uniform ι) = 1 := by
  unfold uniform
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun _ _ => (1 / 2 : ℝ))]
  norm_num [Fintype.sum_bool]

/-- For p = t.trace l, this is the joint mass of (a,l). -/
def joint (c : Channel ι) (p : Path ι) (a : Table ι) : ℝ :=
  uniform ι * likelihood c a p

def evidence (c : Channel ι) (p : Path ι) : ℝ := ∑ a : Table ι, joint c p a

theorem joint_nonneg (c : Channel ι) (p : Path ι) (a : Table ι) : 0 ≤ joint c p a :=
  mul_nonneg uniform_pos.le (likelihood_nonneg c a p)

theorem evidence_nonneg (c : Channel ι) (p : Path ι) : 0 ≤ evidence c p :=
  Finset.sum_nonneg (fun a _ => joint_nonneg c p a)

theorem evidence_total (c : Channel ι) (t : Tree ι) :
    (∑ l : t.Leaf, evidence c (t.trace l)) = 1 := by
  unfold evidence joint
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, leaf_total, mul_one, uniform_total]

def normalizer (c : Channel ι) (p : Path ι) (i : ι) : ℝ :=
  ∑ b, localScore c p i b

theorem normalizer_pos (c : Channel ι) (p : Path ι) (i : ι) :
    0 < normalizer c p i := by
  rw [normalizer, Fintype.sum_bool]
  exact add_pos (score_pos c i _ _ true) (score_pos c i _ _ false)

def marginal (c : Channel ι) (p : Path ι) (i : ι) (b : Bool) : ℝ :=
  localScore c p i b / normalizer c p i

theorem marginal_pos (c : Channel ι) (p : Path ι) (i : ι) (b : Bool) :
    0 < marginal c p i b :=
  div_pos (score_pos c i _ _ b) (normalizer_pos c p i)

theorem marginal_total (c : Channel ι) (p : Path ι) (i : ι) :
    ∑ b, marginal c p i b = 1 := by
  unfold marginal
  rw [← Finset.sum_div]
  exact div_self (normalizer_pos c p i).ne'

theorem evidence_factor (c : Channel ι) (p : Path ι) :
    evidence c p = uniform ι * (freeWeight p * ∏ i, normalizer c p i) := by
  unfold evidence joint normalizer
  simp only [likelihood_factor, ← Finset.mul_sum]
  rw [Fintype.prod_sum (κ := fun _ : ι => Bool) (localScore c p)]

/-- In a given tree the support of the leaf law depends only on free choices. -/
theorem evidence_pos_iff (c : Channel ι) (p : Path ι) :
    0 < evidence c p ↔ 0 < freeWeight p := by
  have h : 0 < ∏ i, normalizer c p i :=
    Finset.prod_pos fun i _ => normalizer_pos c p i
  rw [evidence_factor, mul_pos_iff_of_pos_left uniform_pos, mul_pos_iff_of_pos_right h]

/-- Bayes in multiplication form, also valid on zero-mass branches. -/
theorem joint_factor (c : Channel ι) (p : Path ι) (a : Table ι) :
    joint c p a = evidence c p * ∏ i, marginal c p i (a i) := by
  have h : 0 < ∏ i, normalizer c p i :=
    Finset.prod_pos fun i _ => normalizer_pos c p i
  unfold joint marginal
  rw [evidence_factor, likelihood_factor, Finset.prod_div_distrib,
    mul_assoc, mul_assoc, mul_div_cancel₀ _ h.ne']

def posterior (c : Channel ι) (p : Path ι) (a : Table ι) : ℝ :=
  joint c p a / evidence c p

theorem posterior_total (c : Channel ι) (p : Path ι) (hp : 0 < evidence c p) :
    (∑ a : Table ι, posterior c p a) = 1 := by
  unfold posterior
  rw [← Finset.sum_div]
  exact div_self hp.ne'

theorem posterior_product (c : Channel ι) (p : Path ι) (hp : 0 < evidence c p)
    (a : Table ι) :
    posterior c p a = ∏ i, marginal c p i (a i) := by
  rw [posterior, joint_factor, mul_div_cancel_left₀ _ hp.ne']

end Factorization


/-! ## Posterior reliability on the original hyperbolic scale -/

/-- The real logarithmic formula for atanh on (0,1). -/
def delta (x : ℝ) : ℝ := Real.log ((1 + x) / (1 - x)) / 2

def m (x k : ℝ) : ℝ := Real.tanh (k * delta x)

/-- The convention at a tie is positive. -/
def direction (s : ℝ) : ℝ := if 0 ≤ s then 1 else -1

private theorem ratio_form (x y : ℝ) (hy : y ≠ 0) :
    (x - y) / (x + y) = (x / y - 1) / (x / y + 1) := by
  calc
    _ = ((x - y) / y) / ((x + y) / y) := (div_div_div_cancel_right _ hy).symm
    _ = _ := by rw [sub_div, add_div, div_self hy]

private theorem tanh_ratio (u : ℝ) :
    Real.tanh u = (Real.exp (u - -u) - 1) / (Real.exp (u - -u) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    div_div_div_cancel_right _ (two_ne_zero' ℝ), ratio_form _ _ (Real.exp_pos _).ne',
    Real.exp_sub]

variable [DecidableEq ι]

theorem score_odds (c : Channel ι) (p : Path ι) (i : ι) :
    localScore c p i true / localScore c p i false =
    Real.exp (K p i * delta (c.bias i) - -(K p i * delta (c.bias i))) := by
  let x := c.bias i
  have h : (1 + x) / (1 - x) = hit x / miss x :=
    (div_div_div_cancel_right _ (two_ne_zero' ℝ)).symm
  have hpos : 0 < (1 + x) / (1 - x) := by
    rw [h]
    exact div_pos (hit_pos c i) (miss_pos c i)
  have e : K p i * delta x - -(K p i * delta x) =
      (count p i true : ℝ) * Real.log ((1 + x) / (1 - x)) -
      (count p i false : ℝ) * Real.log ((1 + x) / (1 - x)) := by
    unfold K delta
    ring
  rw [e, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hpos, h,
    div_pow, div_pow, div_div_div_eq]
  rfl

theorem score_tanh (c : Channel ι) (p : Path ι) (i : ι) :
    (localScore c p i true - localScore c p i false) /
    (localScore c p i true + localScore c p i false) = m (c.bias i) (K p i) := by
  have h : 0 < localScore c p i false := score_pos c i _ _ false
  rw [ratio_form _ _ h.ne', score_odds, m, tanh_ratio]

theorem marginal_tanh (c : Channel ι) (p : Path ι) (i : ι) :
    ∑ b, marginal c p i b * sign b = Real.tanh (K p i * delta (c.bias i)) := by
  simp only [Fintype.sum_bool, marginal, normalizer, sign, Bool.false_eq_true,
    ↓reduceIte, mul_one, mul_neg, ← sub_eq_add_neg, ← sub_div]
  exact score_tanh c p i

theorem marginal_mean (c : Channel ι) (p : Path ι) (i : ι) :
    ∑ b, marginal c p i b * sign b = direction (K p i) * m (c.bias i) |K p i| := by
  rw [marginal_tanh]
  by_cases h : 0 ≤ K p i
  · simp [direction, m, h, abs_of_nonneg h]
  · simp [direction, m, h, abs_of_neg (lt_of_not_ge h), neg_mul, Real.tanh_neg]


variable [Fintype ι]

/-- Integrate one coordinate of a finite product. No positivity needed. -/
theorem product_test (q : ι → Bool → ℝ) (hq : ∀ j, ∑ b, q j b = 1)
    (i : ι) (f : Bool → ℝ) :
    ∑ a : Table ι, (∏ j, q j (a j)) * f (a i) = ∑ b, q i b * f b := by
  let g (j : ι) (b : Bool) := q j b * (if i = j then f b else 1)
  have h (j : ι) : ∑ b, g j b = if i = j then ∑ b, q j b * f b else 1 := by
    by_cases e : i = j <;> simp only [g, e, ↓reduceIte, mul_one, hq]
  calc
    _ = ∑ a : Table ι, ∏ j, g j (a j) := by
      simp only [g, Finset.prod_mul_distrib, Fintype.prod_ite_eq]
    _ = ∏ j, ∑ b, g j b := (Fintype.prod_sum (κ := fun _ : ι => Bool) g).symm
    _ = _ := by simp only [h, Fintype.prod_ite_eq]

/-- This statement uses the conditional law only on positive-mass paths. -/
theorem posterior_mean (c : Channel ι) (p : Path ι) (hp : 0 < evidence c p) (i : ι) :
    ∑ a : Table ι, posterior c p a * sign (a i) =
      direction (K p i) * m (c.bias i) |K p i| := by
  simp only [posterior_product c p hp]
  rw [product_test _ (marginal_total c p), marginal_mean]

theorem marginal_closed (c : Channel ι) (p : Path ι) (i : ι) (b : Bool) :
    marginal c p i b =
      (1 + sign b * (direction (K p i) * m (c.bias i) |K p i|)) / 2 := by
  have h := marginal_total c p i
  rw [Fintype.sum_bool] at h
  rw [← marginal_mean, Fintype.sum_bool]
  cases b <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- Full terminal Bayes formula, expressed solely through signed reply sums. -/
theorem terminal_posterior (c : Channel ι) (t : Tree ι) (l : t.Leaf)
    (hl : 0 < evidence c (t.trace l)) (a : Table ι) :
    posterior c (t.trace l) a =
      ∏ i, (1 + sign (a i) *
        (direction (K (t.trace l) i) * m (c.bias i) |K (t.trace l) i|)) / 2 := by
  rw [posterior_product c _ hl]
  simp only [marginal_closed]

/-- The unnormalized version avoids a support condition in later sums. -/
theorem joint_test (c : Channel ι) (p : Path ι) (i : ι) (f : Bool → ℝ) :
    ∑ a : Table ι, joint c p a * f (a i) =
      evidence c p * ∑ b, marginal c p i b * f b := by
  simp only [joint_factor, mul_assoc, ← Finset.mul_sum,
    product_test _ (marginal_total c p)]

theorem direction_mul (s : ℝ) : direction s * s = |s| := by
  by_cases h : 0 ≤ s
  · simp [direction, h, abs_of_nonneg h]
  · simp [direction, h, abs_of_neg (lt_of_not_ge h)]

theorem joint_cost (c : Channel ι) (p : Path ι) (i : ι) :
    ∑ a : Table ι, joint c p a * (sign (a i) * K p i) =
    evidence c p * (|K p i| * m (c.bias i) |K p i|) := by
  rw [joint_test c p i (fun b => sign b * K p i)]
  congr 1
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [marginal_mean, mul_right_comm, direction_mul]

/-! ## The two orders of summation -/

/-- Joint expectation, first running the policy at each fixed table. -/
def expect (c : Channel ι) (t : Tree ι) (f : Table ι → Path ι → ℝ) : ℝ :=
  ∑ a : Table ι, uniform ι * run c a t (f a)

theorem expect_by_leaf (c : Channel ι) (t : Tree ι) (f : Table ι → Path ι → ℝ) :
    expect c t f =
      ∑ l : t.Leaf, ∑ a : Table ι, joint c (t.trace l) a * f a (t.trace l) := by
  unfold expect run joint
  simp only [Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem expect_path (c : Channel ι) (t : Tree ι) (f : Path ι → ℝ) :
    expect c t (fun _ => f) = ∑ l : t.Leaf, evidence c (t.trace l) * f (t.trace l) := by
  rw [expect_by_leaf]
  simp only [evidence, Finset.sum_mul]

/-- Equation (1), simultaneously for all finite adaptive trees and labels. -/
theorem cost_identity (c : Channel ι) (t : Tree ι) (i : ι) :
    expect c t (fun a p => sign (a i) * K p i) =
      c.bias i * expect c t (fun _ p => (N p i : ℝ)) ∧
    expect c t (fun a p => sign (a i) * K p i) =
      expect c t (fun _ p => |K p i| * m (c.bias i) |K p i|) := by
  constructor
  · unfold expect
    simp only [fixed_table_cost, Finset.mul_sum, mul_left_comm (c.bias i)]
  · rw [expect_by_leaf, expect_path]
    simp only [joint_cost]


/-! ## Why the second equality needs averaging

Repeat the query exactly when the first reply is positive. At a fixed
positive hidden sign, the posterior expression strictly exceeds the
scaled cost for every channel in the stated range.
-/

def repeatOnPlus (i : ι) : Tree ι :=
  .branch (.query i) (.branch (.query i) .stop .stop) .stop

private theorem m_one (c : Channel ι) (i : ι) : m (c.bias i) 1 = c.bias i := by
  have h := score_tanh c [(.query i, true)] i
  norm_num [localScore, score, K, count, tick] at h
  have he : hit (c.bias i) + miss (c.bias i) = 1 := by unfold hit miss; ring
  rw [← h, he]
  unfold hit miss
  ring

private theorem m_two (c : Channel ι) (i : ι) :
    m (c.bias i) 2 * (1 + c.bias i ^ 2) = 2 * c.bias i := by
  have h := score_tanh c [(.query i, true), (.query i, true)] i
  norm_num [localScore, score, K, count, tick] at h
  have hp : 0 < hit (c.bias i) ^ 2 + miss (c.bias i) ^ 2 :=
    add_pos (pow_pos (hit_pos c i) _) (pow_pos (miss_pos c i) _)
  have e := (div_eq_iff hp.ne').mp h
  unfold hit miss at e
  linarith only [e]

theorem fixed_table_gap (c : Channel ι) (a : Table ι) (i : ι) (ha : a i = true) :
    (run c a (repeatOnPlus i) (fun p => |K p i| * m (c.bias i) |K p i|) -
     c.bias i * run c a (repeatOnPlus i) (fun p => (N p i : ℝ))) *
     (1 + c.bias i ^ 2) = c.bias i ^ 2 * (1 - c.bias i ^ 2) := by
  norm_num [repeatOnPlus, run_branch, run_stop, step, ha, N, K, tick, count, m_one]
  unfold hit miss
  have h := congrArg (fun y : ℝ => (1 + c.bias i) ^ 2 * y) (m_two c i)
  dsimp only at h
  linarith only [h]

theorem fixed_table_strict (c : Channel ι) (a : Table ι) (i : ι) (ha : a i = true) :
    c.bias i * run c a (repeatOnPlus i) (fun p => (N p i : ℝ)) <
      run c a (repeatOnPlus i) (fun p => |K p i| * m (c.bias i) |K p i|) := by
  have hp := pow_pos (c.pos i) 2
  have hs : 0 < 1 - c.bias i ^ 2 := by
    nlinarith [c.pos i, c.lt_one i]
  have h := mul_pos hp hs
  rw [← fixed_table_gap c a i ha] at h
  exact sub_pos.mp (pos_of_mul_pos_left h (add_pos zero_lt_one hp).le)

#print axioms Tree.trace_injective
#print axioms fixed_table_cost
#print axioms likelihood_factor
#print axioms evidence_pos_iff
#print axioms posterior_total
#print axioms leaf_total
#print axioms joint_factor
#print axioms evidence_total
#print axioms posterior_product
#print axioms posterior_mean
#print axioms terminal_posterior
#print axioms cost_identity
#print axioms fixed_table_gap
#print axioms fixed_table_strict

end Zen.NoisySigns
