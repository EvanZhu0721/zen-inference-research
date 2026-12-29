import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open Finset
noncomputable section
namespace RealNew

/-!
Newton interpolation and the balanced mixture in thresholds.md, section 4.
For example, range (M+1) indexes the complete prefix from 0 through M.
-/

/-- Only the finite prefix up to M matters. -/
def Increasing (x : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ M → x i < x j

/-- Order k divided difference starting at node a. -/
def dd (x F : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, a => F a
  | k+1, a => (dd x F k (a+1) - dd x F k a) / (x (a+k+1) - x a)

def basis (x : ℕ → ℝ) (a k : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ range k, (t - x (a+i))

def interp (x F : ℕ → ℝ) (a m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (m+1), dd x F k a * basis x a k t

section Interpolation
variable {x : ℕ → ℝ} {M : ℕ} (F : ℕ → ℝ)

theorem dd_step (hx : Increasing x M) (a k : ℕ) (h : a+k+1 ≤ M) :
    dd x F k (a+1) - dd x F k a = dd x F (k+1) a * (x (a+k+1) - x a) := by
  conv_rhs => rw [dd]
  rw [div_mul_cancel₀ _ (sub_pos.mpr (hx a _ (by omega) h)).ne']

theorem basis_last (x : ℕ → ℝ) (a k : ℕ) (t : ℝ) :
    basis x a (k+1) t = basis x a k t * (t - x (a+k)) :=
  prod_range_succ _ _

theorem basis_first (x : ℕ → ℝ) (a k : ℕ) (t : ℝ) :
    basis x a (k+1) t = basis x (a+1) k t * (t - x a) := by
  unfold basis
  rw [prod_range_succ']
  congr 1
  apply prod_congr rfl
  intro i _
  rw [show a + (i + 1) = a + 1 + i by omega]

theorem interp_succ (x : ℕ → ℝ) (a m : ℕ) (t : ℝ) :
    interp x F a (m+1) t =
      interp x F a m t + dd x F (m+1) a * basis x a (m+1) t :=
  sum_range_succ _ _

/-- Moving the left end of a stencil changes the interpolant by one product. -/
theorem slide (hx : Increasing x M) (a m : ℕ) (h : a+m+1 ≤ M) (t : ℝ) :
    interp x F a (m+1) t =
      interp x F (a+1) m t + dd x F (m+1) a * basis x (a+1) (m+1) t := by
  induction m with
  | zero =>
    rw [interp_succ, basis_first, basis_last]
    simp [interp, basis]
    linear_combination -(dd_step F hx a 0 h)
  | succ m ih =>
    rw [interp_succ, ih (by omega), interp_succ F x (a+1), basis_first x a,
      basis_last x (a+1) (m+1), show a+1+(m+1) = a+(m+1)+1 by omega]
    linear_combination -(basis x (a+1) (m+1) t) * dd_step F hx a (m+1) h

theorem interp_last (hx : Increasing x M) (a m : ℕ) (h : a+m ≤ M) :
    interp x F a m (x (a+m)) = F (a+m) := by
  induction m generalizing a with
  | zero => simp [interp, basis, dd]
  | succ m ih =>
    rw [slide F hx a m h, basis_last, show a+m.succ = a+1+m by omega, sub_self,
      mul_zero, mul_zero, add_zero, ih (a+1) (by omega)]

theorem basis_vanishes (x : ℕ → ℝ) (j k : ℕ) (h : j < k) :
    basis x 0 k (x j) = 0 := by
  apply prod_eq_zero (mem_range.mpr h)
  simp

/-- Interpolation at every node, with the same full sum at each one. -/
theorem newton (hx : Increasing x M) (j : ℕ) (hj : j ≤ M) :
    F j = ∑ k ∈ range (M+1), dd x F k 0 * basis x 0 k (x j) := by
  have h := interp_last F hx 0 j (by omega)
  rw [zero_add] at h
  rw [← h]
  unfold interp
  apply sum_subset (range_mono (Nat.succ_le_succ hj))
  intro k _ hk
  rw [basis_vanishes x j k (by simp only [mem_range] at hk; omega), mul_zero]

end Interpolation

section Series
variable {x F : ℕ → ℝ} {M : ℕ}

/-- Multiplication by the node coordinate has a two-term rule in this basis. -/
theorem dd_mul_node (hx : Increasing x M) (F : ℕ → ℝ) (a k : ℕ) (h : a+k+1 ≤ M) :
    dd x (fun i => x i * F i) (k+1) a =
      x (a+k+1) * dd x F (k+1) a + dd x F k a := by
  induction k generalizing a with
  | zero =>
    conv_lhs => rw [dd]
    rw [div_eq_iff (sub_pos.mpr (hx a _ (by omega) h)).ne']
    change x (a+1) * dd x F 0 (a+1) - x a * dd x F 0 a = _
    linear_combination x (a+1) * dd_step F hx a 0 h
  | succ k ih =>
    rw [dd, div_eq_iff (sub_pos.mpr (hx a _ (by omega) h)).ne',
      ih (a+1) (by omega), ih a (by omega),
      show a+1+k+1 = a+k.succ+1 by omega]
    linear_combination x (a+k.succ+1) * dd_step F hx a (k+1) h + dd_step F hx a k (by omega)

theorem dd_constant (x : ℕ → ℝ) (c : ℝ) (k a : ℕ) :
    dd x (fun _ => c) (k+1) a = 0 := by
  induction k generalizing a with
  | zero => simp [dd]
  | succ k ih => rw [dd, ih, ih, sub_self, zero_div]

theorem dd_monomial_nonneg (hx : Increasing x M) (hp : ∀ i ≤ M, 0 ≤ x i)
    (c : ℝ) (hc : 0 ≤ c) (d k a : ℕ) (h : a+k ≤ M) :
    0 ≤ dd x (fun i => c * x i ^ d) k a := by
  induction d generalizing k with
  | zero =>
    simp only [pow_zero, mul_one]
    cases k with
    | zero => exact hc
    | succ k => rw [dd_constant]
  | succ d ih =>
    cases k with
    | zero => exact mul_nonneg hc (pow_nonneg (hp a h) _)
    | succ k =>
      have he : (fun i => c * x i ^ (d+1)) = fun i => x i * (c * x i ^ d) := by
        funext i
        ring
      rw [he, dd_mul_node hx _ a k h]
      exact add_nonneg (mul_nonneg (hp _ h) (ih _ h)) (ih k (by omega))

/-- A finite stencil commutes with any series summing at each of its nodes. -/
theorem dd_hasSum {ι : Type*} (g : ι → ℕ → ℝ)
    (hs : ∀ i ≤ M, HasSum (fun d => g d i) (F i))
    (x : ℕ → ℝ) (k a : ℕ) (h : a+k ≤ M) :
    HasSum (fun d => dd x (g d) k a) (dd x F k a) := by
  induction k generalizing a with
  | zero => exact hs a h
  | succ k ih =>
    exact ((ih (a+1) (by omega)).sub (ih a (by omega))).div_const (x (a+k+1) - x a)

/-- Pointwise convergence suffices, even at the radius of convergence. -/
theorem dd_series_nonneg (hx : Increasing x M) (hp : ∀ i ≤ M, 0 ≤ x i)
    (c : ℕ → ℝ) (hc : ∀ d, 0 ≤ c d)
    (hs : ∀ i ≤ M, HasSum (fun d => c d * x i ^ d) (F i))
    (k a : ℕ) (h : a+k ≤ M) : 0 ≤ dd x F k a := by
  have ht := dd_hasSum (fun d i => c d * x i ^ d) hs x k a h
  rw [← ht.tsum_eq]
  exact tsum_nonneg (fun d => dd_monomial_nonneg hx hp (c d) (hc d) d k a h)

end Series

/-! ## A discrete positivity test that avoids an analytic extension of the data -/

/-- Ordinary forward differences, kept separate from the divided differences. -/
def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, F, a => F a
  | m+1, F, a => diff m F (a+1) - diff m F a

/-- The discrete product rule truncates after two terms for an affine factor. -/
theorem diff_affine (d G : ℕ → ℝ) (r : ℝ) (hd : ∀ i, d (i+1) = d i - r)
    (m a : ℕ) :
    diff (m+1) (fun i => d i * G i) a =
      d (a+m+1) * diff (m+1) G a - ((m:ℝ)+1) * r * diff m G a := by
  induction m generalizing a with
  | zero =>
    simp only [diff, Nat.add_zero, Nat.cast_zero, hd]
    ring
  | succ m ih =>
    rw [diff, ih (a+1), ih a, show a+1+m+1 = a+m.succ+1 by omega,
      hd (a+m.succ), Nat.cast_succ, show a + m.succ = a+m+1 by omega]
    simp only [diff]
    ring

section Positivity
variable {x : ℕ → ℝ} {M : ℕ}

theorem diff_step (hx : Increasing x M) (F : ℕ → ℝ) (k m a : ℕ)
    (h : a+k+1+m ≤ M) :
    diff m (fun i => (x (i+k+1) - x i) * dd x F (k+1) i) a =
      diff (m+1) (dd x F k) a := by
  induction m generalizing a with
  | zero =>
    simp only [diff]
    rw [dd_step F hx a k h, mul_comm]
  | succ m ih =>
    conv_lhs => rw [diff, ih (a+1) (by omega), ih a (by omega)]
    rfl

/-- For each fixed span, the gap drops by the same nonnegative amount
at each shift. The grid itself only needs to increase up to M. -/
def AffineGaps (x : ℕ → ℝ) : Prop :=
  ∀ k, ∃ r : ℝ, 0 ≤ r ∧ ∀ i,
    x (i+1+k+1) - x (i+1) = (x (i+k+1) - x i) - r

/-- At order m the only correction uses order m-1 in the same row. -/
theorem diff_row_bound (hx : Increasing x M) (hg : AffineGaps x) (F : ℕ → ℝ)
    (k m a : ℕ) (h : a+k+1+m ≤ M)
    (hl : ∀ l < m, 0 ≤ diff l (dd x F (k+1)) a) :
    diff (m+1) (dd x F k) a ≤
      (x (a+m+k+1) - x (a+m)) * diff m (dd x F (k+1)) a := by
  have e := diff_step hx F k m a h
  cases m with
  | zero => exact ge_of_eq e
  | succ m =>
    obtain ⟨r, hr, hgk⟩ := hg k
    rw [diff_affine _ _ r hgk] at e
    rw [← e]
    exact sub_le_self _ (mul_nonneg (mul_nonneg (by positivity) hr) (hl m (by omega)))

/-- On a grid with affine decreasing gaps, nonnegative forward differences
of the input propagate to every row of the divided-difference table. -/
theorem diff_dd_nonneg (hx : Increasing x M) (hg : AffineGaps x)
    (F : ℕ → ℝ) (hf : ∀ m a, a+m ≤ M → 0 ≤ diff m F a)
    (k m a : ℕ) (h : a+k+m ≤ M) : 0 ≤ diff m (dd x F k) a := by
  induction k generalizing m with
  | zero => exact hf m a h
  | succ k ih =>
    induction m using Nat.strong_induction_on with
    | h m im =>
      have hp := sub_pos.mpr (hx (a+m) (a+m+k+1) (by omega) (by omega))
      apply nonneg_of_mul_nonneg_right _ hp
      exact le_trans (ih (m+1) (by omega))
        (diff_row_bound hx hg F k m a h (fun l hl => im l hl (by omega)))

/-- Strict positivity of just the top forward difference suffices if the
remaining differences are nonnegative. -/
theorem diff_dd_pos (hx : Increasing x M) (hg : AffineGaps x)
    (F : ℕ → ℝ) (hf : ∀ m a, a+m ≤ M → 0 ≤ diff m F a)
    (k m a : ℕ) (h : a+k+m ≤ M) (ht : 0 < diff (k+m) F a) :
    0 < diff m (dd x F k) a := by
  induction k generalizing m with
  | zero => rw [zero_add] at ht; exact ht
  | succ k ih =>
    have hp := sub_pos.mpr (hx (a+m) (a+m+k+1) (by omega) (by omega))
    rw [show k.succ+m = k+(m+1) by omega] at ht
    apply pos_of_mul_pos_right _ hp.le
    exact lt_of_lt_of_le (ih (m+1) (by omega) ht)
      (diff_row_bound hx hg F k m a h (fun l _ =>
        diff_dd_nonneg hx hg F hf (k+1) l a (by omega)))

end Positivity

/-! ## The quadratic grid and the forced data -/

/-- Use real subtraction in the extension beyond n. Only j ≤ n is sampled. -/
def node (n j : ℕ) : ℝ := (j:ℝ) * ((n:ℝ) - j)

theorem node_gap (n i j : ℕ) :
    node n j - node n i = ((j:ℝ) - i) * ((n:ℝ) - j - i) := by
  unfold node
  ring

theorem node_increasing (n : ℕ) : Increasing (node n) (n/2) := by
  intro i j hij hj
  apply sub_pos.mp
  rw [node_gap]
  apply mul_pos
  · exact sub_pos.mpr (by exact_mod_cast hij)
  · apply sub_pos.mpr
    apply lt_sub_iff_add_lt.mpr
    exact_mod_cast (show i+j < n by omega)

theorem node_nonneg (n j : ℕ) (h : j ≤ n) : 0 ≤ node n j :=
  mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast h))

/-- The falling factorial is zero beyond its natural support. -/
theorem falling_step (a k : ℕ) :
    (a.descFactorial (k+1) : ℝ) = ((a:ℝ) - k) * a.descFactorial k := by
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  rcases le_or_lt k a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_of_lt h, Nat.cast_zero, mul_zero, mul_zero]

/-- No bound on k is needed, including when a factor vanishes. -/
theorem newton_factors (n j k : ℕ) (h : j ≤ n) :
    (j.descFactorial k : ℝ) * (n-j).descFactorial k =
      ∏ i ∈ range k, (node n j - node n i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [falling_step, falling_step, Nat.cast_sub h, prod_range_succ, ← ih, node_gap]
    ring

def forced (n : ℕ) (b : ℝ) (j : ℕ) : ℝ := (1-b)^(n-j) * (1+b)^j

/-- Forward differences have a closed form, also for b = 0 or 1. -/
theorem diff_forced (n : ℕ) (b : ℝ) (m a : ℕ) (h : a+m ≤ n) :
    diff m (forced n b) a = (2*b)^m * (1-b)^(n-(a+m)) * (1+b)^a := by
  induction m generalizing a with
  | zero => simp [diff, forced]
  | succ m ih =>
    rw [diff, ih (a+1) (by omega), ih a (by omega),
      show n-(a+1+m) = n-(a+m.succ) by omega,
      show n-(a+m) = n-(a+m.succ)+1 by omega,
      pow_succ (1-b), pow_succ (1+b), pow_succ (2*b)]
    ring

theorem node_affine_gaps (n : ℕ) : AffineGaps (node n) := by
  intro l
  refine ⟨2 * ((l:ℝ)+1), by positivity, ?_⟩
  intro i
  simp only [node, Nat.cast_add, Nat.cast_one]
  ring

theorem forced_diff_nonneg (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (m a : ℕ) (h : a+m ≤ n/2) : 0 ≤ diff m (forced n b) a := by
  rw [diff_forced _ _ _ _ (by omega)]
  have : 0 ≤ 1-b := sub_nonneg.mpr hb'
  positivity

theorem forced_dd_nonneg (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (k a : ℕ) (h : a+k ≤ n/2) : 0 ≤ dd (node n) (forced n b) k a :=
  diff_dd_nonneg (node_increasing n) (node_affine_gaps n)
    (forced n b) (forced_diff_nonneg n b hb hb') k 0 a h

theorem forced_dd_pos (n : ℕ) (b : ℝ) (hb : 0 < b) (hb' : b < 1)
    (k a : ℕ) (h : a+k ≤ n/2) : 0 < dd (node n) (forced n b) k a := by
  apply diff_dd_pos (node_increasing n) (node_affine_gaps n)
    (forced n b) (forced_diff_nonneg n b hb.le hb'.le) k 0 a h
  rw [diff_forced _ _ _ _ (by omega)]
  have : 0 < 1-b := sub_pos.mpr hb'
  positivity

/-! ## Exact binomial law of a balanced component -/

/-- Under Q the number j of positive votes has weights choose(n,j) / 2^n. -/
def avg (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range (n+1), (n.choose j : ℝ) * f j) / (2:ℝ)^n

/-- Density for k prescribed votes of each sign, at a total of j positives. -/
def H (n k j : ℕ) : ℝ :=
  (4:ℝ)^k / (n.descFactorial (2*k) : ℝ) *
    ((j.descFactorial k : ℝ) * (n-j).descFactorial k)

theorem H_nonneg (n k j : ℕ) : 0 ≤ H n k j := by
  unfold H
  positivity

theorem desc_pos (n k : ℕ) (h : k ≤ n) : 0 < (n.descFactorial k : ℝ) := by
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Nat.descFactorial_eq_zero_iff_lt.mp
    (Nat.not_lt.mpr h)))

/-- Count the same configurations by choosing all plus sites first or
by choosing the ordered balanced sites first. -/
theorem count_balanced (n k j : ℕ) (h : 2*k+j ≤ n) :
    n.choose (k+j) * ((k+j).descFactorial k * (n-(k+j)).descFactorial k) =
      n.descFactorial (2*k) * (n-2*k).choose j := by
  have h₁ : k+j ≤ n := by omega
  have h₂ : j ≤ n-2*k := by omega
  have h₃ : 2*k ≤ n := by omega
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (n-2*k-j)))
  calc
    _ = n.choose (k+j) *
        (((k+j)-k).factorial * (k+j).descFactorial k) *
        (((n-(k+j))-k).factorial * (n-(k+j)).descFactorial k) := by
          rw [show k+j-k = j by omega, show n-(k+j)-k = n-2*k-j by omega]
          ring
    _ = n.factorial := by
          rw [Nat.factorial_mul_descFactorial (by omega : k ≤ k+j),
            Nat.factorial_mul_descFactorial (by omega : k ≤ n-(k+j)),
            Nat.choose_mul_factorial_mul_factorial h₁]
    _ = ((n-2*k).choose j * j.factorial * (n-2*k-j).factorial) *
        n.descFactorial (2*k) := by
          rw [Nat.choose_mul_factorial_mul_factorial h₂,
            Nat.factorial_mul_descFactorial h₃]
    _ = _ := by ring

theorem balanced_term (n k j : ℕ) (h : 2*k+j ≤ n) :
    (n.choose (k+j) : ℝ) * H n k (k+j) = (4:ℝ)^k * (n-2*k).choose j := by
  have e : (n.choose (k+j) : ℝ) *
      (((k+j).descFactorial k : ℝ) * (n-(k+j)).descFactorial k) =
      (n.descFactorial (2*k) : ℝ) * (n-2*k).choose j := by
    exact_mod_cast count_balanced n k j h
  unfold H
  rw [mul_left_comm, e, ← mul_assoc,
    div_mul_cancel₀ _ (desc_pos n (2*k) (by omega)).ne']

/-- Exact pushforward on vote counts, valid for every test function. -/
theorem balanced_avg (n k : ℕ) (hk : 2*k ≤ n) (f : ℕ → ℝ) :
    avg n (fun j => H n k j * f j) = avg (n-2*k) (fun i => f (k+i)) := by
  let g := fun j => (n.choose j : ℝ) * (H n k j * f j)
  have hsum : ∑ j ∈ range (n+1), g j = ∑ j ∈ Ico k (n-k+1), g j := by
    symm
    apply sum_subset
    · intro j hj
      simp only [mem_Ico, mem_range] at hj ⊢
      omega
    · intro j hj hnot
      simp only [mem_Ico] at hnot
      simp only [mem_range] at hj
      rcases (show j < k ∨ n-j < k by omega) with h | h
      · simp [g, H, Nat.descFactorial_of_lt h]
      · simp [g, H, Nat.descFactorial_of_lt h]
  have hp : (2:ℝ)^n = 4^k * 2^(n-2*k) := by
    calc
      _ = (2:ℝ)^(2*k+(n-2*k)) := by rw [Nat.add_sub_of_le hk]
      _ = _ := by rw [pow_add, pow_mul]; norm_num
  unfold avg
  rw [hsum, sum_Ico_eq_sum_range, show n-k+1-k = n-2*k+1 by omega, hp]
  have ht : ∑ j ∈ range (n-2*k+1), g (k+j) =
      4^k * ∑ j ∈ range (n-2*k+1), ((n-2*k).choose j : ℝ) * f (k+j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    dsimp [g]
    rw [← mul_assoc, balanced_term n k j (by omega), mul_assoc]
  rw [ht, mul_div_mul_left _ _ (by positivity : (4:ℝ)^k ≠ 0)]

theorem avg_one (n : ℕ) : avg n (fun _ => 1) = 1 := by
  unfold avg
  simp only [mul_one]
  have e : ∑ j ∈ range (n+1), (n.choose j : ℝ) = (2:ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [e, div_self (by positivity)]

theorem H_normalized (n k : ℕ) (hk : 2*k ≤ n) : avg n (H n k) = 1 := by
  simpa only [mul_one, avg_one] using balanced_avg n k hk (fun _ => 1)

/-! ## From the node values to the complete folded density -/

def J (n j : ℕ) := min j (n-j)

theorem J_le (n j : ℕ) : J n j ≤ n/2 := by
  unfold J
  omega

theorem H_fold (n k j : ℕ) (hj : j ≤ n) : H n k (J n j) = H n k j := by
  rcases le_total j (n-j) with h | h
  · rw [J, min_eq_left h]
  · rw [J, min_eq_right h]
    unfold H
    rw [Nat.sub_sub_self hj, mul_comm ((n-j).descFactorial k : ℝ)]

def alpha (n : ℕ) (F : ℕ → ℝ) (k : ℕ) : ℝ :=
  (n.descFactorial (2*k) : ℝ) / 4^k * dd (node n) F k 0

def mixture (n : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ range (n/2+1), w k * H n k j

def mass (n : ℕ) (F : ℕ → ℝ) : ℝ := avg n (fun j => F (J n j))

/-- q is the prescribed mass. A probability of immediate reading additionally
requires q ≤ 1, established separately for the forced data. -/
structure Balanced (n : ℕ) (F : ℕ → ℝ) (q : ℝ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ k ≤ n/2, 0 ≤ w k
  density : ∀ j ≤ n, F (J n j) = mixture n w j
  total : ∑ k ∈ range (n/2+1), w k = q

theorem alpha_times_H (n : ℕ) (F : ℕ → ℝ) (j k : ℕ) (hj : j ≤ n) (hk : k ≤ n/2) :
    alpha n F k * H n k j = dd (node n) F k 0 * basis (node n) 0 k (node n j) := by
  have hn := (desc_pos n (2*k) (by omega)).ne'
  unfold alpha H basis
  rw [newton_factors n j k hj]
  simp only [zero_add]
  field_simp
  ring

/-- Formula (4), as an identity of signed weights before testing positivity. -/
theorem node_expansion (n : ℕ) (F : ℕ → ℝ) (j : ℕ) (hj : j ≤ n/2) :
    F j = mixture n (alpha n F) j := by
  rw [newton F (node_increasing n) j hj, mixture]
  apply sum_congr rfl
  intro k hk
  exact (alpha_times_H n F j k (by omega) (Nat.le_of_lt_succ (mem_range.mp hk))).symm

theorem folded_expansion (n : ℕ) (F : ℕ → ℝ) (j : ℕ) (hj : j ≤ n) :
    F (J n j) = mixture n (alpha n F) j := by
  rw [node_expansion n F _ (J_le n j)]
  unfold mixture
  apply sum_congr rfl
  intro k _
  rw [H_fold n k j hj]

theorem avg_congr (n : ℕ) {f g : ℕ → ℝ} (he : ∀ j ≤ n, f j = g j) :
    avg n f = avg n g := by
  unfold avg
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [he j (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem mixture_avg (n : ℕ) (w f : ℕ → ℝ) :
    avg n (fun j => mixture n w j * f j) =
      ∑ k ∈ range (n/2+1), w k * avg (n-2*k) (fun i => f (k+i)) := by
  calc
    _ = ∑ k ∈ range (n/2+1), w k * avg n (fun j => H n k j * f j) := by
      unfold avg mixture
      simp only [sum_mul, mul_sum, sum_div]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      simp only [mem_range] at hk
      rw [balanced_avg n k (by omega)]

theorem mixture_mass (n : ℕ) (w : ℕ → ℝ) :
    avg n (mixture n w) = ∑ k ∈ range (n/2+1), w k := by
  simpa only [mul_one, avg_one] using mixture_avg n w (fun _ => 1)

theorem alpha_total (n : ℕ) (F : ℕ → ℝ) :
    ∑ k ∈ range (n/2+1), alpha n F k = mass n F := by
  rw [← mixture_mass, mass]
  exact (avg_congr n (folded_expansion n F)).symm

/-- The forward criterion for general discrete data. -/
theorem balanced_of_differences (n : ℕ) (F : ℕ → ℝ) (q : ℝ) (hq : q = mass n F)
    (hd : ∀ k ≤ n/2, 0 ≤ dd (node n) F k 0) : Balanced n F q (alpha n F) := by
  refine ⟨?_, folded_expansion n F, (alpha_total n F).trans hq.symm⟩
  intro k hk
  exact mul_nonneg (by positivity) (hd k hk)

theorem balanced_of_series (n : ℕ) (F : ℕ → ℝ) (q : ℝ) (hq : q = mass n F)
    (c : ℕ → ℝ) (hc : ∀ d, 0 ≤ c d)
    (hs : ∀ i ≤ n/2, HasSum (fun d => c d * node n i ^ d) (F i)) :
    Balanced n F q (alpha n F) := by
  apply balanced_of_differences n F q hq
  intro k hk
  exact dd_series_nonneg (node_increasing n) (fun i _ => node_nonneg n i (by omega))
    c hc hs k 0 (by omega)

/-- No sign, interpolation, or normalization hypotheses on the coefficients. -/
theorem forced_balanced (n : ℕ) (b q : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hq : q = mass n (forced n b)) :
    Balanced n (forced n b) q (alpha n (forced n b)) := by
  apply balanced_of_differences n _ q hq
  intro k hk
  exact forced_dd_nonneg n b hb hb' k 0 (by omega)

theorem forced_le_one (n j : ℕ) (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) (hj : j ≤ n/2) :
    forced n b j ≤ 1 := by
  have hm := sub_nonneg.mpr hb'
  have hp : 0 ≤ 1+b := by positivity
  have he : forced n b j = (1-b)^(n-2*j) * ((1-b)*(1+b))^j := by
    unfold forced
    rw [show n-j = n-2*j+j by omega, pow_add, mul_pow, mul_assoc]
  rw [he]
  exact mul_le_one (pow_le_one _ hm (by linarith)) (by positivity)
    (pow_le_one _ (mul_nonneg hm hp) (by nlinarith [sq_nonneg b]))

theorem forced_mass_bounds (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 ≤ mass n (forced n b) ∧ mass n (forced n b) ≤ 1 := by
  constructor
  · rw [← alpha_total]
    have hi := forced_balanced n b _ hb hb' rfl
    exact sum_nonneg fun k hk => hi.nonneg k (Nat.le_of_lt_succ (mem_range.mp hk))
  · rw [← avg_one n, mass]
    unfold avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (forced_le_one n _ b hb hb' (J_le n i)) (by positivity)

/-! ## The cost identity for this mixture -/

/-- n minus the squared sum of the n votes, with j positive votes. -/
def score (n j : ℕ) : ℝ := (n:ℝ) - (2*(j:ℝ) - n)^2

private def pairScore (p l : ℕ) : ℝ := (p:ℝ) + l - ((p:ℝ) - l)^2

private theorem centered_sum (n : ℕ) :
    ∑ j ∈ range (n+1), (n.choose j : ℝ) * pairScore j (n-j) = 0 := by
  induction n with
  | zero => simp [pairScore]
  | succ n ih =>
    rw [Finset.sum_choose_succ_mul, ← sum_add_distrib]
    calc
      _ = 2 * ∑ j ∈ range (n+1), (n.choose j : ℝ) * pairScore j (n-j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
        rw [show n+1-j = n-j+1 by omega]
        simp only [pairScore, Nat.cast_add, Nat.cast_one]
        ring
      _ = 0 := by rw [ih, mul_zero]

theorem avg_score (n : ℕ) : avg n (score n) = 0 := by
  have hs : ∀ j ≤ n, score n j = pairScore j (n-j) := by
    intro j hj
    unfold score pairScore
    rw [Nat.cast_sub hj]
    ring
  rw [avg_congr n hs]
  unfold avg
  rw [centered_sum, zero_div]

theorem shifted_score (n k : ℕ) (hk : 2*k ≤ n) :
    avg (n-2*k) (fun j => score n (k+j)) = 2*(k:ℝ) := by
  have he : ∀ j, score n (k+j) = score (n-2*k) j + 2*(k:ℝ) := by
    intro j
    unfold score
    rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat]
    ring
  calc
    _ = avg (n-2*k) (score (n-2*k)) + 2*(k:ℝ) * avg (n-2*k) (fun _ => 1) := by
      unfold avg
      simp only [he, mul_add, sum_add_distrib, add_div, mul_one, ← mul_div_assoc, mul_sum]
      congr 2
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [avg_score, avg_one, zero_add, mul_one]

/-- The proposed cost is the second-moment expression for every such density. -/
theorem mixture_cost (n : ℕ) (F : ℕ → ℝ) (w : ℕ → ℝ)
    (he : ∀ j ≤ n, F (J n j) = mixture n w j) :
    ∑ k ∈ range (n/2+1), w k * (2*(k:ℝ)) =
      avg n (fun j => score n j * F (J n j)) := by
  have hs : ∀ j ≤ n, score n j * F (J n j) = mixture n w j * score n j := by
    intro j hj
    rw [he j hj, mul_comm]
  rw [avg_congr n hs, mixture_avg]
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hk
  rw [shifted_score n k (by omega)]

theorem forced_result (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let F := forced n b
    let q := mass n F
    let w := alpha n F
    (0 ≤ q ∧ q ≤ 1) ∧ Balanced n F q w ∧
      ∑ k ∈ range (n/2+1), w k * (2*(k:ℝ)) =
        avg n (fun j => score n j * F (J n j)) := by
  have hi := forced_balanced n b _ hb hb' rfl
  exact ⟨forced_mass_bounds n b hb hb', hi, mixture_cost n _ _ hi.density⟩

/-! ## Triangular uniqueness and a failed weakening of positivity -/

theorem mixture_row (n : ℕ) (w : ℕ → ℝ) (j : ℕ) (hj : j ≤ n/2) :
    mixture n w j = (∑ k ∈ range j, w k * H n k j) + w j * H n j j := by
  rw [← sum_range_succ]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hj))
  intro k _ hk
  have h : j < k := by simp only [mem_range] at hk; omega
  simp [H, Nat.descFactorial_of_lt h]

theorem H_diagonal_pos (n j : ℕ) (hj : j ≤ n/2) : 0 < H n j j :=
  mul_pos (div_pos (by positivity) (desc_pos n _ (by omega)))
    (mul_pos (desc_pos j j le_rfl) (desc_pos (n-j) j (by omega)))

/-- Uniqueness even for signed weights, on exactly the indices in the mixture. -/
theorem weights_unique (n : ℕ) (v w : ℕ → ℝ)
    (he : ∀ j ≤ n/2, mixture n v j = mixture n w j) :
    ∀ k ≤ n/2, v k = w k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hs : ∑ i ∈ range k, v i * H n i k = ∑ i ∈ range k, w i * H n i k := by
      apply sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi) ((mem_range.mp hi).le.trans hk)]
    have ht := he k hk
    rw [mixture_row n v k hk, mixture_row n w k hk, hs] at ht
    exact mul_right_cancel₀ (H_diagonal_pos n k hk).ne' (add_left_cancel ht)

/-- Every balanced size is necessary for the forced data at interior b.
The conclusion is restricted to representations in the stated family. -/
theorem full_support (n : ℕ) (b : ℝ) (hb : 0 < b) (hb' : b < 1) (w : ℕ → ℝ)
    (he : ∀ j ≤ n/2, forced n b j = mixture n w j) :
    ∀ k ≤ n/2, 0 < w k := by
  intro k hk
  have hu := weights_unique n w (alpha n (forced n b))
    (fun j hj => (he j hj).symm.trans (node_expansion n _ j hj))
  rw [hu k hk, alpha]
  exact mul_pos (div_pos (desc_pos n _ (by omega)) (by positivity))
    (forced_dd_pos n b hb hb' k 0 (by omega))

/-- Intrinsic criterion for a balanced mixture of the prescribed mass.
This converse concerns mixtures, without quantification over stopping policies. -/
theorem balanced_iff (n : ℕ) (F : ℕ → ℝ) (q : ℝ) :
    (∃ w, Balanced n F q w) ↔
      q = mass n F ∧ ∀ k ≤ n/2, 0 ≤ dd (node n) F k 0 := by
  constructor
  · rintro ⟨w, hw⟩
    have he : ∀ j ≤ n, mixture n w j = mixture n (alpha n F) j := by
      intro j hj
      rw [← hw.density j hj, folded_expansion n F j hj]
    constructor
    · rw [← hw.total, ← mixture_mass, avg_congr n he, mixture_mass, alpha_total]
    · intro k hk
      have heq := weights_unique n w (alpha n F) (fun j hj => he j (by omega)) k hk
      have hp := hw.nonneg k hk
      rw [heq, alpha] at hp
      exact nonneg_of_mul_nonneg_right hp (div_pos (desc_pos n _ (by omega)) (by positivity))
  · rintro ⟨hq, hd⟩
    exact ⟨alpha n F, balanced_of_differences n F q hq hd⟩

/-- A bounded, strictly increasing density on nodes 0, 3, 4. -/
def exampleData (j : ℕ) : ℝ := if j = 0 then 1/8 else if j = 1 then 7/8 else 15/16

theorem increasing_insufficient :
    Increasing exampleData (4/2) ∧
    (∀ j ≤ 4/2, 0 < exampleData j ∧ exampleData j < 1) ∧
    dd (node 4) exampleData 2 0 = -3/64 ∧
    (∀ q, ¬ ∃ w, Balanced 4 exampleData q w) := by
  have hd : dd (node 4) exampleData 2 0 = -3/64 := by
    norm_num [dd, node, exampleData]
  refine ⟨?_, ?_, hd, ?_⟩
  · intro i j hij hj
    have h : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [exampleData]
  · intro j _
    unfold exampleData
    split_ifs <;> norm_num
  · intro q h
    have hp := ((balanced_iff _ _ _).mp h).2 2 (by omega)
    rw [hd] at hp
    norm_num at hp

end RealNew
end

/- Kernel dependency audit for the main results. -/
#print axioms RealNew.newton
#print axioms RealNew.dd_series_nonneg
#print axioms RealNew.diff_dd_nonneg
#print axioms RealNew.diff_dd_pos
#print axioms RealNew.newton_factors
#print axioms RealNew.forced_dd_nonneg
#print axioms RealNew.forced_dd_pos
#print axioms RealNew.balanced_avg
#print axioms RealNew.H_normalized
#print axioms RealNew.node_expansion
#print axioms RealNew.alpha_total
#print axioms RealNew.balanced_of_series
#print axioms RealNew.forced_balanced
#print axioms RealNew.mixture_cost
#print axioms RealNew.forced_result
#print axioms RealNew.weights_unique
#print axioms RealNew.full_support
#print axioms RealNew.balanced_iff
#print axioms RealNew.increasing_insufficient
