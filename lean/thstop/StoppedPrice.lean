import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive sign requests with no deterministic time bound

The time index counts requests. A terminal atom contains a finite trace, but
there is no bound on the lengths of different atoms. All series are real.
The proof uses two disintegrations of actual terminal mass: by request time
and observed prefix, then by terminal record under the uniform table prior.

* `Policy.price_identity` starts from local actions and a termination law.
* `stopped_price_series` includes convergence for a terminal-atom process.
* `corrected_kernel` gives the return kernel when every label is noisy.
* `Twice.return_failure` tests the restriction to returns.
* `FirstPositive.integrable` witnesses unbounded, finite-mean work.
-/

noncomputable section
open scoped BigOperators

namespace StoppedPrice

variable {ι R : Type}

abbrev Table (ι : Type) := ι → Bool
abbrev Trace (ι : Type) := List (ι × Bool)

def sign (b : Bool) : ℝ := if b then 1 else -1

structure Channel (ι : Type) where
  bias : ι → ℝ
  pos : ∀ i, 0 < bias i
  le_one : ∀ i, bias i ≤ 1

def reply (x : ℝ) (b z : Bool) : ℝ :=
  if b = z then (1 + x) / 2 else (1 - x) / 2

theorem reply_total (x : ℝ) (b : Bool) :
    reply x b true + reply x b false = 1 := by
  cases b <;> simp [reply] <;> ring

theorem reply_mean (x : ℝ) (b : Bool) :
    sign b * (reply x b true - reply x b false) = x := by
  cases b <;> simp [sign, reply] <;> ring

variable [DecidableEq ι]

/-- Mass of all completed records extending the chronological prefix p. -/
def visit (w : R → ℝ) (v : R → Trace ι) (p : Trace ι) : ℝ :=
  ∑' r, if (v r).take p.length = p then w r else 0

/-- An atom may retain a terminal tag, output or private random choices.
Distinct atoms can have the same trace. The two local kernels cannot see
the table. Their laws are cross-multiplied to cover unreached histories.
Total mass one encodes almost sure stopping, including both kinds of exit. -/
structure Process (c : Channel ι) (R : Type) where
  trace : R → Trace ι
  weight : Table ι → R → ℝ
  nonneg : ∀ a r, 0 ≤ weight a r
  total : ∀ a, HasSum (weight a) 1
  ask : Trace ι → ι → ℝ
  exit : R → ℝ
  ask_prob : ∀ p i, ask p i ∈ Set.Icc (0 : ℝ) 1
  exit_prob : ∀ r, exit r ∈ Set.Icc (0 : ℝ) 1
  edge : ∀ a p i z, visit (weight a) trace (p ++ [(i, z)]) =
    visit (weight a) trace p * ask p i * reply (c.bias i) (a i) z
  close : ∀ a r, weight a r = visit (weight a) trace (trace r) * exit r

variable {c : Channel ι} (P : Process c R)

def FiniteWork : Prop :=
  ∀ a, Summable fun r => P.weight a r * (P.trace r).length

/-- Use the same decidable equality for counting and for the event indicators. -/
abbrev occurrences {α : Type} [DecidableEq α] (p : List α) (e : α) := p.count e

def N (p : Trace ι) (i : ι) : ℕ := occurrences p (i, true) + occurrences p (i, false)

def K (p : Trace ι) (i : ι) : ℝ := (occurrences p (i, true) : ℝ) - occurrences p (i, false)

/-! ## Actual events at a fixed time -/

/-- Time starts at zero. A missing entry contributes to neither reply. -/
def atTime (a : Table ι) (n : ℕ) (i : ι) (z : Bool) : ℝ :=
  ∑' r, if (P.trace r).get? n = some (i, z) then P.weight a r else 0

def requested (a : Table ι) (n : ℕ) (i : ι) : ℝ :=
  atTime P a n i true + atTime P a n i false

private theorem prefix_snoc {α : Type} (p v : List α) (e : α) :
    v.take (p ++ [e]).length = p ++ [e] ↔
      v.take p.length = p ∧ v.get? p.length = some e := by
  induction p generalizing v with
  | nil => cases v <;> simp
  | cons x p ih =>
    cases v with
    | nil => simp
    | cons y v => simp only [List.cons_append, List.length_cons, List.take_cons,
        List.get?_cons_succ, List.cons.injEq, ih, and_assoc]

private theorem lengths_match {α : Type} {v p : List α} {n : ℕ} {e : α}
    (h : v.take n = p) (he : v.get? n = some e) : p.length = n := by
  have hn : n < v.length := by
    by_contra hle
    rw [List.get?_eq_none.mpr (le_of_not_gt hle)] at he
    contradiction
  rw [← h, List.length_take, min_eq_left hn.le]

/-- Partition the event at time n by the *preceding* observed history.
The result is a HasSum, even when the collection of prefixes is infinite. -/
theorem prefix_partition (a : Table ι) (n : ℕ) (i : ι) (z : Bool) :
    HasSum (fun p : Trace ι => if p.length = n then
      visit (P.weight a) P.trace (p ++ [(i, z)]) else 0) (atTime P a n i z) := by
  let f (r : R) := if (P.trace r).get? n = some (i, z) then P.weight a r else 0
  have hs : Summable f := by
    apply Summable.of_nonneg_of_le _ _ (P.total a).summable
    · intro r
      simp only [f]
      split <;> simp [P.nonneg]
    · intro r
      simp only [f]
      split <;> simp [P.nonneg]
  have part := hs.hasSum.tsum_fiberwise (fun r => (P.trace r).take n)
  refine part.congr_fun ?_
  intro p
  rw [tsum_subtype]
  by_cases hp : p.length = n
  · rw [if_pos hp, visit]
    apply tsum_congr
    intro r
    simp only [prefix_snoc, hp]
    simp [Set.indicator, f, ite_and]
  · rw [if_neg hp]
    symm
    refine (hasSum_zero.congr_fun ?_).tsum_eq
    intro r
    by_cases ht : (P.trace r).take n = p
    · have no : (P.trace r).get? n ≠ some (i, z) :=
        fun hz => hp (lengths_match ht hz)
      simp only [Set.indicator, f, if_neg no, ite_self]
    · simp [Set.indicator, ht]

/-- The actual marginal probability of requesting i and receiving z. -/
theorem reply_at_time (a : Table ι) (n : ℕ) (i : ι) (z : Bool) :
    atTime P a n i z = requested P a n i * reply (c.bias i) (a i) z := by
  let q := ∑' p : Trace ι, if p.length = n then
    visit (P.weight a) P.trace p * P.ask p i else 0
  have factor (b : Bool) : atTime P a n i b = q * reply (c.bias i) (a i) b := by
    rw [← (prefix_partition P a n i b).tsum_eq]
    simp only [q]
    rw [← tsum_mul_right]
    apply tsum_congr
    intro p
    split <;> simp [P.edge]
  unfold requested
  rw [factor, factor, factor, ← mul_add, reply_total, mul_one]

theorem drift_at_time (a : Table ι) (n : ℕ) (i : ι) :
    sign (a i) * (atTime P a n i true - atTime P a n i false) =
      c.bias i * requested P a n i := by
  rw [reply_at_time, reply_at_time, ← mul_sub, mul_left_comm,
    reply_mean, mul_comm]

/-! ## From individual times to an integrable stopping time -/

private theorem count_series {α : Type} [DecidableEq α] (p : List α) (e : α) :
    HasSum (fun n => if p.get? n = some e then (1 : ℝ) else 0) (p.count e : ℝ) := by
  induction p with
  | nil => simpa using (hasSum_zero (β := ℕ) (α := ℝ))
  | cons x p ih =>
    rw [List.count_cons, Nat.cast_add]
    have h := (hasSum_nat_add_iff
      (f := fun n => if (x :: p).get? n = some e then (1 : ℝ) else 0) 1).mp
        (by simpa using ih : HasSum _ (p.count e : ℝ))
    rw [Finset.range_one, Finset.sum_singleton] at h
    by_cases he : e = x <;> simp [he, eq_comm] at h ⊢ <;> exact h

theorem count_summable (hw : FiniteWork P) (a : Table ι) (e : ι × Bool) :
    Summable fun r => P.weight a r * (occurrences (P.trace r) e : ℝ) := by
  refine Summable.of_nonneg_of_le (fun r => mul_nonneg (P.nonneg a r) (Nat.cast_nonneg _))
    (fun r => mul_le_mul_of_nonneg_left ?_ (P.nonneg a r)) (hw a)
  exact Nat.cast_le.mpr (List.count_le_length _ _)

/-- Nonnegative Fubini on records × times. Finite work controls the row sums. -/
theorem reply_series (hw : FiniteWork P) (a : Table ι) (i : ι) (z : Bool) :
    HasSum (fun n => atTime P a n i z)
      (∑' r, P.weight a r * (occurrences (P.trace r) (i, z) : ℝ)) := by
  let f (r : R) (n : ℕ) :=
    if (P.trace r).get? n = some (i, z) then P.weight a r else 0
  have row (r : R) : HasSum (f r) (P.weight a r * (occurrences (P.trace r) (i, z) : ℝ)) := by
    refine ((count_series (P.trace r) (i, z)).mul_left (P.weight a r)).congr_fun ?_
    intro n
    simp [f, mul_ite]
  have hn (r : R) (n : ℕ) : 0 ≤ f r n := by
    simp only [f]
    split <;> simp [P.nonneg]
  have hs : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun x => hn x.1 x.2)).mpr
      ⟨fun r => (row r).summable, ?_⟩
    change Summable fun r => ∑' n, f r n
    simp only [fun r => (row r).tsum_eq]
    exact count_summable P hw a (i, z)
  have hcol := (summable_prod_of_nonneg (f := Function.uncurry (fun n r => f r n))
    (fun x => hn x.2 x.1)).mp hs.prod_symm
  apply hcol.2.hasSum_iff.mpr
  change (∑' n, ∑' r, f r n) = _
  rw [tsum_comm hs]
  exact tsum_congr fun r => (row r).tsum_eq

def meanN (a : Table ι) (i : ι) : ℝ :=
  ∑' r, P.weight a r * (N (P.trace r) i : ℝ)

theorem meanN_series (hw : FiniteWork P) (a : Table ι) (i : ι) :
    HasSum (fun r => P.weight a r * (N (P.trace r) i : ℝ)) (meanN P a i) := by
  apply Summable.hasSum
  simpa only [N, Nat.cast_add, mul_add] using
    (count_summable P hw a (i, true)).add (count_summable P hw a (i, false))

theorem request_series (hw : FiniteWork P) (a : Table ι) (i : ι) :
    HasSum (fun n => requested P a n i) (meanN P a i) := by
  have h := (count_summable P hw a (i, true)).hasSum.add
    (count_summable P hw a (i, false)).hasSum
  have hN : HasSum (fun r => P.weight a r * (N (P.trace r) i : ℝ)) _ :=
    h.congr_fun (by intro r; simp only [N, Nat.cast_add, mul_add])
  rw [meanN, hN.tsum_eq]
  exact (reply_series P hw a i true).add (reply_series P hw a i false)

/-- Fixed-table stopped drift, including absolute summability of the signed payoff.
The identity comes from matching the two HasSum values for the time series. -/
theorem stopped_drift (hw : FiniteWork P) (a : Table ι) (i : ι) :
    HasSum (fun r => P.weight a r * (sign (a i) * K (P.trace r) i))
      (c.bias i * meanN P a i) := by
  have step := ((reply_series P hw a i true).sub
    (reply_series P hw a i false)).mul_left (sign (a i))
  have drift := (request_series P hw a i).mul_left (c.bias i)
  have eq := step.unique (drift.congr_fun fun n => drift_at_time P a n i)
  rw [← eq]
  refine (((count_summable P hw a (i, true)).hasSum.sub
    (count_summable P hw a (i, false)).hasSum).mul_left (sign (a i))).congr_fun ?_
  intro r
  rw [K, mul_left_comm, mul_sub]

/-! ## Likelihood at a terminal atom

The policy only enters through a factor common to all tables. Other
coordinates are allowed to have bias one, so a score need not be positive.
-/

def score (c : Channel ι) (p : Trace ι) (i : ι) (b : Bool) : ℝ :=
  reply (c.bias i) b true ^ occurrences p (i, true) *
  reply (c.bias i) b false ^ occurrences p (i, false)

theorem reply_nonneg (c : Channel ι) (i : ι) (b z : Bool) :
    0 ≤ reply (c.bias i) b z := by
  unfold reply
  split <;> linarith [c.pos i, c.le_one i]

theorem score_nonneg (c : Channel ι) (p : Trace ι) (i : ι) (b : Bool) :
    0 ≤ score c p i b :=
  mul_nonneg (pow_nonneg (reply_nonneg c i b true) _)
    (pow_nonneg (reply_nonneg c i b false) _)

private theorem score_snoc (c : Channel ι) (p : Trace ι) (j : ι) (z : Bool)
    (i : ι) (b : Bool) :
    score c (p ++ [(j, z)]) i b =
      score c p i b * (if i = j then reply (c.bias i) b z else 1) := by
  simp only [score, occurrences, List.count_append, List.count_cons, pow_add]
  by_cases h : i = j <;> cases z <;> simp [h] <;> ring

variable [Fintype ι]

theorem visit_likelihood (p : Trace ι) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ a : Table ι, visit (P.weight a) P.trace p =
      t * ∏ i, score c p i (a i) := by
  induction p using List.reverseRecOn with
  | nil =>
    refine ⟨1, zero_le_one, fun a => ?_⟩
    simp [visit, score, occurrences, (P.total a).tsum_eq]
  | append_singleton p e ih =>
    obtain ⟨j, z⟩ := e
    obtain ⟨t, ht, fact⟩ := ih
    refine ⟨t * P.ask p j, mul_nonneg ht (P.ask_prob p j).1, fun a => ?_⟩
    rw [P.edge, fact]
    simp only [score_snoc, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    ring

theorem terminal_likelihood (r : R) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ a : Table ι, P.weight a r =
      t * ∏ i, score c (P.trace r) i (a i) := by
  obtain ⟨t, ht, fact⟩ := visit_likelihood P (P.trace r)
  refine ⟨t * P.exit r, mul_nonneg ht (P.exit_prob r).1, fun a => ?_⟩
  rw [P.close, fact, mul_right_comm]

def prior (ι : Type) [Fintype ι] : ℝ := ∏ _ : ι, (1 / 2 : ℝ)

theorem prior_nonneg : 0 ≤ prior ι :=
  Finset.prod_nonneg fun _ _ => by norm_num

theorem prior_total : (∑ _ : Table ι, prior ι) = 1 := by
  rw [prior, ← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun _ _ => (1 / 2 : ℝ))]
  norm_num [Fintype.sum_bool]

def joint (r : R) (a : Table ι) : ℝ := prior ι * P.weight a r

def evidence (r : R) : ℝ := ∑ a, joint P r a

theorem joint_nonneg (r : R) (a : Table ι) : 0 ≤ joint P r a :=
  mul_nonneg prior_nonneg (P.nonneg a r)

theorem evidence_nonneg (r : R) : 0 ≤ evidence P r :=
  Finset.sum_nonneg fun a _ => joint_nonneg P r a

theorem evidence_total : HasSum (evidence P) 1 := by
  rw [← prior_total (ι := ι)]
  exact hasSum_sum (f := fun a => fun r => joint P r a) fun a _ =>
    by simpa only [mul_one] using (P.total a).mul_left (prior ι)

def normScore (c : Channel ι) (p : Trace ι) (i : ι) : ℝ := ∑ b, score c p i b

def marginal (c : Channel ι) (p : Trace ι) (i : ι) (b : Bool) : ℝ :=
  score c p i b / normScore c p i

def posterior (r : R) (a : Table ι) : ℝ := joint P r a / evidence P r

theorem posterior_total (r : R) (h : 0 < evidence P r) :
    (∑ a, posterior P r a) = 1 := by
  simp only [posterior, ← Finset.sum_div]
  exact div_self h.ne'

theorem posterior_product (r : R) (h : 0 < evidence P r) (a : Table ι) :
    posterior P r a = ∏ i, marginal c (P.trace r) i (a i) := by
  obtain ⟨t, _, fact⟩ := terminal_likelihood P r
  have ev : evidence P r = (prior ι * t) * ∏ i, normScore c (P.trace r) i := by
    simp only [evidence, joint, fact, ← mul_assoc, ← Finset.mul_sum,
      normScore, Fintype.prod_sum]
  have hn : prior ι * t ≠ 0 := by
    intro hz
    rw [ev, hz, zero_mul] at h
    exact lt_irrefl _ h
  rw [posterior, joint, fact, ← mul_assoc, ev, mul_div_mul_left _ _ hn]
  simp only [marginal, Finset.prod_div_distrib]

/-- Every coordinate factor is a probability law at a possible record.
This also treats exact channels, whose scores can vanish. -/
theorem marginal_total (r : R) (h : 0 < evidence P r) (i : ι) :
    (∑ b, marginal c (P.trace r) i b) = 1 := by
  have hprod : (∏ j, ∑ b, marginal c (P.trace r) j b) = 1 := by
    rw [Fintype.prod_sum]
    simp only [← posterior_product P r h]
    exact posterior_total P r h
  have hn := Finset.prod_ne_zero_iff.mp (ne_zero_of_eq_one hprod) i (Finset.mem_univ _)
  simp only [marginal, ← Finset.sum_div] at hn ⊢
  exact div_self (fun hz => hn (by rw [hz, zero_div]))

theorem posterior_test (r : R) (h : 0 < evidence P r) (i : ι) (f : Bool → ℝ) :
    ∑ a, posterior P r a * f (a i) =
      ∑ b, marginal c (P.trace r) i b * f b := by
  let g (j : ι) (b : Bool) :=
    marginal c (P.trace r) j b * (if j = i then f b else 1)
  have hg (j : ι) : (∑ b, g j b) =
      if j = i then ∑ b, marginal c (P.trace r) j b * f b else 1 := by
    by_cases he : j = i <;> simp only [g, he, ↓reduceIte, mul_one, marginal_total P r h]
  calc
    _ = ∑ a : Table ι, ∏ j, g j (a j) := by
      simp only [posterior_product P r h, g, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    _ = ∏ j, ∑ b, g j b := (Fintype.prod_sum (κ := fun _ : ι => Bool) g).symm
    _ = _ := by simp only [hg, Fintype.prod_ite_eq']

/-! ## The hyperbolic price, on the original real scale -/

/-- The real inverse hyperbolic tangent on the noisy channel domain. -/
def delta (x : ℝ) : ℝ := Real.log ((1 + x) / (1 - x)) / 2

def m (x k : ℝ) : ℝ := Real.tanh (k * delta x)

def price (x k : ℝ) : ℝ := k * m x k / x

private theorem tanh_odds (u : ℝ) :
    Real.tanh u = (Real.exp (u - -u) - 1) / (Real.exp (u - -u) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    div_div_div_cancel_right _ (two_ne_zero' ℝ), Real.exp_sub]
  rw [← div_div_div_cancel_right (Real.exp u - Real.exp (-u)) (Real.exp_pos (-u)).ne']
  rw [sub_div, add_div, div_self (Real.exp_pos (-u)).ne']

theorem score_odds (c : Channel ι) (p : Trace ι) (i : ι) (hi : c.bias i < 1) :
    score c p i true / score c p i false =
      Real.exp (K p i * delta (c.bias i) - -(K p i * delta (c.bias i))) := by
  let x := c.bias i
  let u := occurrences p (i, true)
  let d := occurrences p (i, false)
  have hp : 0 < (1 + x) / (1 - x) :=
    div_pos (add_pos zero_lt_one (c.pos i)) (sub_pos.mpr hi)
  have h : K p i * delta x - -(K p i * delta x) =
      u * Real.log ((1 + x) / (1 - x)) - d * Real.log ((1 + x) / (1 - x)) := by
    simp only [K, delta, u, d]
    ring
  rw [h, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp,
    ← div_div_div_cancel_right (1 + x) (two_ne_zero' ℝ)]
  have hh (n : ℕ) : ((1 + x) / 2 / ((1 - x) / 2)) ^ n =
      ((1 + x) / 2) ^ n / ((1 - x) / 2) ^ n := div_pow _ _ _
  rw [hh u, hh d, div_div_div_eq]
  simp only [score, reply, x, u, d, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]

theorem marginal_mean (c : Channel ι) (p : Trace ι) (i : ι) (hi : c.bias i < 1) :
    ∑ b, marginal c p i b * sign b = m (c.bias i) (K p i) := by
  have hn : 0 < score c p i false := by
    simp only [score, reply, Bool.false_eq_true, ↓reduceIte]
    exact mul_pos (pow_pos (div_pos (sub_pos.mpr hi) (by norm_num)) _)
      (pow_pos (div_pos (add_pos zero_lt_one (c.pos i)) (by norm_num)) _)
  simp only [Fintype.sum_bool, marginal, sign, Bool.false_eq_true, ↓reduceIte,
    mul_one, mul_neg, ← sub_eq_add_neg, ← sub_div, normScore]
  rw [m, tanh_odds, ← score_odds c p i hi]
  rw [← div_div_div_cancel_right (score c p i true - score c p i false) hn.ne']
  rw [sub_div, add_div, div_self hn.ne']

theorem posterior_mean (r : R) (h : 0 < evidence P r) (i : ι) (hi : c.bias i < 1) :
    ∑ a, posterior P r a * sign (a i) = m (c.bias i) (K (P.trace r) i) := by
  rw [posterior_test P r h i sign, marginal_mean c _ i hi]

theorem abs_payoff (x s : ℝ) : s * m x s = |s| * m x |s| := by
  rcases le_or_gt 0 s with h | h
  · rw [abs_of_nonneg h]
  · simp [abs_of_neg h, m, neg_mul, Real.tanh_neg]

/-- The tie direction is positive. -/
def direction (s : ℝ) : ℝ := if 0 ≤ s then 1 else -1

theorem signed_mean (x s : ℝ) : m x s = direction s * m x |s| := by
  rcases le_or_gt 0 s with h | h
  · simp [direction, h, abs_of_nonneg h]
  · simp [direction, not_le.mpr h, abs_of_neg h, m, neg_mul, Real.tanh_neg]

theorem marginal_closed (r : R) (h : 0 < evidence P r) (i : ι) (hi : c.bias i < 1)
    (b : Bool) : marginal c (P.trace r) i b =
      (1 + sign b * m (c.bias i) (K (P.trace r) i)) / 2 := by
  have ht := marginal_total P r h i
  have hm := marginal_mean c (P.trace r) i hi
  simp only [Fintype.sum_bool, sign, Bool.false_eq_true, ↓reduceIte] at ht hm
  cases b <;> simp [sign] <;> linarith

/-- Multiplication of sign vectors in Boolean encoding. -/
def correct (y x : Table ι) : Table ι := fun i => y i == x i

theorem correct_twice (y x : Table ι) : correct y (correct y x) = x := by
  funext i
  simp only [correct]
  cases y i <;> cases x i <;> rfl

theorem sign_correct (y x : Table ι) (i : ι) :
    sign (correct y x i) = sign (y i) * sign (x i) := by
  simp only [correct]
  cases y i <;> cases x i <;> norm_num [sign]

/-- Equation (3) at a positive terminal atom, for noisy labels.
Given the output y, the event X = x is exactly the table a = y * x. -/
theorem corrected_kernel (r : R) (h : 0 < evidence P r) (noisy : ∀ i, c.bias i < 1)
    (y x : Table ι) :
    posterior P r (correct y x) = prior ι * ∏ i,
      (1 + (sign (y i) * direction (K (P.trace r) i)) *
        m (c.bias i) |K (P.trace r) i| * sign (x i)) := by
  rw [posterior_product P r h, prior, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [marginal_closed P r h i (noisy i), sign_correct, signed_mean]
  ring

/-- The zero-evidence case is an equality of unnormalized weights, with no
conditional expectation assigned on null events. -/
theorem joint_payoff (r : R) (i : ι) (hi : c.bias i < 1) :
    (∑ a, joint P r a * (sign (a i) * K (P.trace r) i)) =
      evidence P r * (|K (P.trace r) i| * m (c.bias i) |K (P.trace r) i|) := by
  rcases (evidence_nonneg P r).eq_or_lt with hz | hp
  · have hj : ∀ a, joint P r a = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => joint_nonneg P r b)).mp
        hz.symm a (Finset.mem_univ a)
    simp [hj, ← hz]
  · have hj (a : Table ι) : joint P r a = evidence P r * posterior P r a := by
      rw [posterior, mul_div_cancel₀ _ hp.ne']
    simp only [hj, mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [posterior_mean P r hp i hi, mul_assoc (evidence P r) |K (P.trace r) i|, ← abs_payoff]
    ring

/-- The book's expectation over uniform tables, expressed through terminal mass. -/
def expected (f : R → ℝ) : ℝ := ∑' r, evidence P r * f r

def cost (i : ι) (r : R) : ℝ := price (c.bias i) |K (P.trace r) i|

theorem expected_count (hw : FiniteWork P) (i : ι) :
    HasSum (fun r => evidence P r * (N (P.trace r) i : ℝ))
      (∑ a : Table ι, prior ι * meanN P a i) := by
  have hs := hasSum_sum (s := Finset.univ)
    (fun a _ => (meanN_series P hw a i).mul_left (prior ι))
  exact hs.congr_fun (fun r => by simp only [evidence, joint, Finset.sum_mul, mul_assoc])

theorem expected_payoff (hw : FiniteWork P) (i : ι) (hi : c.bias i < 1) :
    HasSum (fun r => evidence P r *
      (|K (P.trace r) i| * m (c.bias i) |K (P.trace r) i|))
      (c.bias i * expected P (fun r => (N (P.trace r) i : ℝ))) := by
  rw [expected, (expected_count P hw i).tsum_eq, Finset.mul_sum]
  have hs := hasSum_sum (s := Finset.univ)
    (fun a _ => (stopped_drift P hw a i).mul_left (prior ι))
  simp only [mul_left_comm (prior ι) (c.bias i)] at hs
  refine hs.congr_fun ?_
  intro r
  rw [← joint_payoff P r i hi]
  simp only [joint, mul_assoc]

/-- Equation (2), in HasSum form so convergence is part of the statement. -/
theorem stopped_price_series (hw : FiniteWork P) (i : ι) (hi : c.bias i < 1) :
    HasSum (fun r => evidence P r * cost P i r)
      (expected P (fun r => (N (P.trace r) i : ℝ))) := by
  have hs := (expected_payoff P hw i hi).mul_right (c.bias i)⁻¹
  rw [mul_right_comm, ← div_eq_mul_inv, div_self (c.pos i).ne', one_mul] at hs
  simpa only [cost, price, div_eq_mul_inv, mul_assoc] using hs

theorem stopped_price (hw : FiniteWork P) (i : ι) (hi : c.bias i < 1) :
    expected P (fun r => (N (P.trace r) i : ℝ)) =
      expected P (fun r => price (c.bias i) |K (P.trace r) i|) :=
  (stopped_price_series P hw i hi).tsum_eq.symm

/-! ## What survives restriction to return records -/

theorem price_nonneg {x k : ℝ} (hx : 0 < x) (h1 : x < 1) (hk : 0 ≤ k) :
    0 ≤ price x k := by
  have hδ : 0 ≤ delta x := by
    apply div_nonneg _ (by norm_num)
    apply Real.log_nonneg
    exact (le_div_iff (sub_pos.mpr h1)).mpr (by linarith)
  have hu := mul_nonneg hk hδ
  apply div_nonneg (mul_nonneg hk _) hx.le
  rw [m, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
    (neg_le_self hu))) (by norm_num)) (Real.cosh_pos _).le

/-- A record can be discarded or fractionally retained after stopping.
The budget on the right is still that of the full experiment. -/
theorem retained_price (hw : FiniteWork P) (i : ι) (hi : c.bias i < 1)
    (keep : R → ℝ) (hkeep : ∀ r, keep r ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun r => evidence P r * keep r * cost P i r) ∧
    (∑' r, evidence P r * keep r * cost P i r) ≤
      expected P (fun r => (N (P.trace r) i : ℝ)) := by
  have hc (r : R) : 0 ≤ cost P i r := price_nonneg (c.pos i) hi (abs_nonneg _)
  have hn (r : R) : 0 ≤ evidence P r * keep r * cost P i r :=
    mul_nonneg (mul_nonneg (evidence_nonneg P r) (hkeep r).1) (hc r)
  have hl (r : R) : evidence P r * keep r * cost P i r ≤ evidence P r * cost P i r :=
    mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (evidence_nonneg P r) (hkeep r).2) (hc r)
  have hs := stopped_price_series P hw i hi
  have hsub := Summable.of_nonneg_of_le hn hl hs.summable
  exact ⟨hsub, hasSum_le hl hsub.hasSum hs⟩

/-! ## From a generative policy to the terminal-atom model

Choose a label or a particular terminal outcome at each prefix. No mass
of completed paths is specified in this construction. In particular we
must prove that the forward mass reaching p really is the total mass of
its terminal extensions. In an infinite tree this uses almost sure halting.
-/

structure Policy (ι R : Type) [DecidableEq ι] [Fintype ι] where
  trace : R → Trace ι
  ask : Trace ι → ι → ℝ
  exit : R → ℝ
  ask_prob : ∀ p i, ask p i ∈ Set.Icc (0 : ℝ) 1
  exit_prob : ∀ r, exit r ∈ Set.Icc (0 : ℝ) 1
  actions : ∀ p, HasSum (fun r => if trace r = p then exit r else 0)
    (1 - ∑ i, ask p i)

namespace Policy

variable (Q : Policy ι R) (c : Channel ι)

/-- Forward cylinder probabilities, evaluated along a single finite prefix. -/
def arrive (a : Table ι) (p : Trace ι) : ℝ :=
  List.reverseRecOn (motive := fun _ => ℝ) p 1 fun v e t =>
    t * Q.ask v e.1 * reply (c.bias e.1) (a e.1) e.2

theorem root (a : Table ι) : Q.arrive c a [] = 1 := by
  simp only [arrive, List.reverseRecOn_nil]

theorem advance (a : Table ι) (p : Trace ι) (e : ι × Bool) :
    Q.arrive c a (p ++ [e]) =
      Q.arrive c a p * Q.ask p e.1 * reply (c.bias e.1) (a e.1) e.2 := by
  simp only [arrive, List.reverseRecOn_concat]

theorem arrive_nonneg (a : Table ι) (p : Trace ι) : 0 ≤ Q.arrive c a p := by
  induction p using List.reverseRecOn with
  | nil => rw [root]; exact zero_le_one
  | append_singleton p e ih =>
    rw [advance]
    exact mul_nonneg (mul_nonneg ih (Q.ask_prob p e.1).1) (reply_nonneg c _ _ _)

def mass (a : Table ι) (r : R) : ℝ :=
  Q.arrive c a (Q.trace r) * Q.exit r

theorem mass_nonneg (a : Table ι) (r : R) : 0 ≤ Q.mass c a r :=
  mul_nonneg (Q.arrive_nonneg c a _) (Q.exit_prob r).1

def Halts : Prop := ∀ a, HasSum (Q.mass c a) 1

private theorem exits (a : Table ι) (p : Trace ι) :
    HasSum (fun r => if Q.trace r = p then Q.mass c a r else 0)
      (Q.arrive c a p - ∑ e : ι × Bool, Q.arrive c a (p ++ [e])) := by
  have children : (∑ e : ι × Bool, Q.arrive c a (p ++ [e])) =
      Q.arrive c a p * ∑ i, Q.ask p i := by
    simp only [Fintype.sum_prod_type, advance, ← Finset.mul_sum, Fintype.sum_bool,
      reply_total, mul_one]
  rw [children, ← mul_one (Q.arrive c a p), mul_assoc, one_mul, ← mul_sub]
  refine ((Q.actions p).mul_left _).congr_fun ?_
  intro r
  by_cases h : Q.trace r = p <;> simp [mass, h]

private theorem split_atom (v p : Trace ι) (w : ℝ) :
    (if v.take p.length = p then w else 0) =
      (if v = p then w else 0) +
      ∑ e : ι × Bool, if v.take (p ++ [e]).length = p ++ [e] then w else 0 := by
  simp only [prefix_snoc, ite_and]
  by_cases h : v.take p.length = p
  · simp only [h, ↓reduceIte]
    cases hg : v.get? p.length with
    | none =>
      have hv : v = p := (List.take_all_of_le (List.get?_eq_none.mp hg)).symm.trans h
      simp [hv]
    | some x =>
      have hv : v ≠ p := by
        intro he
        subst v
        rw [List.get?_eq_none.mpr le_rfl] at hg
        contradiction
      simp [hv]
  · have hv : v ≠ p := by
      intro he
      subst v
      exact h (by simp)
    simp [h, hv]

private def portion (a : Table ι) (p : Trace ι) (r : R) : ℝ :=
  if (Q.trace r).take p.length = p then Q.mass c a r else 0

private theorem portion_nonneg (a : Table ι) (p : Trace ι) (r : R) :
    0 ≤ Q.portion c a p r := by
  unfold portion
  split <;> simp [mass_nonneg]

private theorem portion_summable (halt : Q.Halts c) (a : Table ι) (p : Trace ι) :
    Summable (Q.portion c a p) := by
  refine Summable.of_nonneg_of_le (Q.portion_nonneg c a p) ?_ (halt a).summable
  intro r
  unfold portion
  split <;> simp [mass_nonneg]

/-- Every finite collection of terminal extensions fits inside the arrival mass.
Induct on remaining depth for this collection alone. -/
private theorem finite_bound (a : Table ι) (s : Finset R) (n : ℕ) (p : Trace ι)
    (depth : ∀ r ∈ s, (Q.trace r).length < p.length + n) :
    ∑ r ∈ s, Q.portion c a p r ≤ Q.arrive c a p := by
  induction n generalizing p with
  | zero =>
    have hz (r : R) (hr : r ∈ s) : Q.portion c a p r = 0 := by
      apply if_neg
      intro he
      have hd := congrArg List.length he
      rw [List.length_take] at hd
      have := depth r hr
      omega
    rw [Finset.sum_eq_zero hz]
    exact Q.arrive_nonneg c a p
  | succ n ih =>
    have he := Q.exits c a p
    have bound := sum_le_tsum s
      (fun r _ => show 0 ≤ (if Q.trace r = p then Q.mass c a r else 0) from
        by split <;> simp [mass_nonneg]) he.summable
    rw [he.tsum_eq] at bound
    have hc (e : ι × Bool) :
        ∑ r ∈ s, Q.portion c a (p ++ [e]) r ≤ Q.arrive c a (p ++ [e]) := by
      apply ih
      intro r hr
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using depth r hr
    simp only [portion, split_atom (p := p)]
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := s) (t := Finset.univ)]
    exact (add_le_add bound (Finset.sum_le_sum (fun e _ => hc e))).trans
      (sub_add_cancel _ _).le

theorem visit_le (halt : Q.Halts c) (a : Table ι) (p : Trace ι) :
    visit (Q.mass c a) Q.trace p ≤ Q.arrive c a p := by
  apply tsum_le_of_sum_le (Q.portion_summable c halt a p)
  intro s
  apply Q.finite_bound c a s (s.sup (fun r => (Q.trace r).length) + 1) p
  intro r hr
  have h : (Q.trace r).length ≤ s.sup (fun r => (Q.trace r).length) :=
    Finset.le_sup (f := fun r => (Q.trace r).length) hr
  omega

private theorem visit_balance (halt : Q.Halts c) (a : Table ι) (p : Trace ι) :
    visit (Q.mass c a) Q.trace p =
      (Q.arrive c a p - ∑ e : ι × Bool, Q.arrive c a (p ++ [e])) +
      ∑ e : ι × Bool, visit (Q.mass c a) Q.trace (p ++ [e]) := by
  have kids := hasSum_sum (s := Finset.univ)
    (fun e _ => (Q.portion_summable c halt a (p ++ [e])).hasSum)
  apply HasSum.tsum_eq
  exact ((Q.exits c a p).add kids).congr_fun fun r => split_atom (Q.trace r) p _

/-- No probability can escape down an infinite branch. At the root the
deficit is zero by termination. At any node it is a sum of nonnegative
child deficits, so each of those must be zero as well. -/
theorem visit_eq_arrive (halt : Q.Halts c) (a : Table ι) (p : Trace ι) :
    visit (Q.mass c a) Q.trace p = Q.arrive c a p := by
  induction p using List.reverseRecOn with
  | nil => simp [visit, (halt a).tsum_eq, root]
  | append_singleton p e ih =>
    have eq : (∑ d : ι × Bool, visit (Q.mass c a) Q.trace (p ++ [d])) =
        ∑ d : ι × Bool, Q.arrive c a (p ++ [d]) := by
      have hb := Q.visit_balance c halt a p
      rw [ih] at hb
      linarith
    exact (Finset.sum_eq_sum_iff_of_le
      (fun d _ => Q.visit_le c halt a (p ++ [d]))).mp eq e (Finset.mem_univ e)

/-- The only global hypothesis for obtaining the event laws is termination. -/
def toProcess (halt : Q.Halts c) : Process c R where
  trace := Q.trace
  weight := Q.mass c
  nonneg := Q.mass_nonneg c
  total := halt
  ask := Q.ask
  exit := Q.exit
  ask_prob := Q.ask_prob
  exit_prob := Q.exit_prob
  edge a p i z := by
    rw [Q.visit_eq_arrive c halt, Q.visit_eq_arrive c halt, advance]
  close a r := by rw [Q.visit_eq_arrive c halt, mass]

/-- Equation (2) directly for a policy. The sums here are written out over the
terminal atoms, with the uniform prior on all fixed tables made explicit. -/
theorem price_identity (halt : Q.Halts c)
    (work : ∀ a, Summable fun r => Q.mass c a r * (Q.trace r).length)
    (i : ι) (hi : c.bias i < 1) :
    (∑' r, (∑ a, prior ι * Q.mass c a r) * (N (Q.trace r) i : ℝ)) =
      ∑' r, (∑ a, prior ι * Q.mass c a r) * price (c.bias i) |K (Q.trace r) i| :=
  stopped_price (Q.toProcess c halt) work i hi

end Policy

/-! ## A counterexample to conditioning the drift on returning

For any noisy channel on one label, ask twice. Return exactly on
disagreement and read otherwise. Both outcomes are counted as stops.
-/

namespace Twice

abbrev Record := Bool × Bool

def trace (r : Record) : Trace Unit := [((), r.1), ((), r.2)]

def weight (c : Channel Unit) (a : Table Unit) (r : Record) : ℝ :=
  reply (c.bias ()) (a ()) r.1 * reply (c.bias ()) (a ()) r.2

theorem total (c : Channel Unit) (a : Table Unit) :
    HasSum (weight c a) 1 := by
  apply ((hasSum_fintype _).summable).hasSum_iff.mpr
  simp only [tsum_fintype, Fintype.sum_prod_type, weight, ← Finset.mul_sum,
    Fintype.sum_bool, reply_total, mul_one]

private theorem one (c : Channel Unit) (a : Table Unit) (z : Bool) :
    visit (weight c a) trace [((), z)] = reply (c.bias ()) (a ()) z := by
  cases z <;> simp [visit, trace, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
    weight, ← mul_add, reply_total]

private theorem two (c : Channel Unit) (a : Table Unit) (r : Record) :
    visit (weight c a) trace (trace r) = weight c a r := by
  obtain ⟨b, d⟩ := r
  cases b <;> cases d <;>
    simp [visit, trace, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]

def process (c : Channel Unit) : Process c Record where
  trace := trace
  weight := weight c
  nonneg a r := mul_nonneg (reply_nonneg _ _ _ _) (reply_nonneg _ _ _ _)
  total := total c
  ask p _ := if p.length < 2 then 1 else 0
  exit _ := 1
  ask_prob p i := by by_cases hp : p.length < 2 <;> simp [hp]
  exit_prob _ := by simp
  edge a p i z := by
    cases i
    match p with
    | [] => simp [one, show visit (weight c a) trace [] = 1 by
        simp [visit, (total c a).tsum_eq]]
    | [((), v)] =>
      rw [one]
      simpa [weight, trace] using two c a (v, z)
    | x :: y :: p =>
      have h (r : Record) :
          (trace r).take ((x :: y :: p) ++ [((), z)]).length ≠ (x :: y :: p) ++ [((), z)] := by
        intro he
        have he' := congrArg List.length he
        simp [List.length_take, trace] at he'
      have hn : ¬ (x :: y :: p).length < 2 := by simp only [List.length_cons]; omega
      simp only [visit, if_neg (h _), tsum_zero, if_neg hn, mul_zero, zero_mul]
  close a r := by rw [two, mul_one]

theorem finite (c : Channel Unit) : FiniteWork (process c) :=
  fun _ => (hasSum_fintype _).summable

/-- On disagreement the likelihood is the same at both possible tables. -/
theorem disagreement_mass (c : Channel Unit) (r : Record) (h : r.1 ≠ r.2) :
    evidence (process c) r = (1 - c.bias () ^ 2) / 4 := by
  have hw (a : Table Unit) : (process c).weight a r = (1 - c.bias () ^ 2) / 4 := by
    change weight c a r = _
    obtain ⟨b, d⟩ := r
    cases b <;> cases d <;> cases ha : a () <;> simp [weight, reply, ha] at h ⊢ <;> ring
  simp only [evidence, joint, hw, ← Finset.sum_mul, prior_total, one_mul]

/-- The expected cost restricted to returns, before normalization. -/
theorem return_work (c : Channel Unit) :
    expected (process c) (fun r => if r.1 ≠ r.2 then
      (N ((process c).trace r) () : ℝ) else 0) = 1 - c.bias () ^ 2 := by
  have h₁ := disagreement_mass c (true, false) (by decide)
  have h₂ := disagreement_mass c (false, true) (by decide)
  change (∑' r : Record, evidence (process c) r *
    (if r.1 ≠ r.2 then (N (trace r) () : ℝ) else 0)) = _
  simp [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
    h₁, h₂, trace, N, occurrences, List.count_cons]
  ring

theorem return_price (c : Channel Unit) :
    expected (process c) (fun r => if r.1 ≠ r.2 then cost (process c) () r else 0) = 0 := by
  change (∑' r : Record, evidence (process c) r *
    (if r.1 ≠ r.2 then price (c.bias ()) |K (trace r) ()| else 0)) = _
  simp [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
    price, trace, K, occurrences, List.count_cons]

theorem return_failure (c : Channel Unit) (hi : c.bias () < 1) :
    FiniteWork (process c) ∧
    expected (process c) (fun r => if r.1 ≠ r.2 then cost (process c) () r else 0) <
    expected (process c) (fun r => if r.1 ≠ r.2 then
      (N ((process c).trace r) () : ℝ) else 0) := by
  refine ⟨finite c, ?_⟩
  rw [return_price, return_work]
  nlinarith [c.pos ()]

end Twice

/-! ## An unbounded instance

Ask until the first positive reply. Atom n has n negative replies and
one positive reply. Every such length has positive mass at either table.
-/

namespace FirstPositive

def failures (n : ℕ) : Trace Unit := List.replicate n ((), false)
def trace (n : ℕ) : Trace Unit := failures n ++ [((), true)]

theorem length (n : ℕ) : (trace n).length = n + 1 := by simp [trace, failures]

open scoped Classical in
def policy : Policy Unit ℕ where
  trace := trace
  ask p _ := if ∃ n, p = trace n then 0 else 1
  exit _ := 1
  ask_prob p _ := by by_cases h : ∃ n, p = trace n <;> simp [h]
  exit_prob _ := by simp
  actions p := by
    by_cases h : ∃ n, p = trace n
    · simp only [if_pos h, Finset.sum_const_zero, sub_zero]
      obtain ⟨n, rfl⟩ := h
      have inj : Function.Injective trace := by
        intro i j h
        simpa only [length, Nat.add_right_cancel_iff] using congrArg List.length h
      simpa only [inj.eq_iff] using (hasSum_ite_eq n (1 : ℝ))
    · have no (n : ℕ) : trace n ≠ p := fun he => h ⟨n, he.symm⟩
      simpa [h, no] using (hasSum_zero (β := ℕ) (α := ℝ))

theorem ask (n : ℕ) : policy.ask (failures n) () = 1 := by
  have h : ¬ ∃ k, failures n = trace k := by
    rintro ⟨k, hk⟩
    have hmem : ((), true) ∈ failures n := hk.symm ▸ (by simp [trace] : ((), true) ∈ trace k)
    have : ((), true) = ((), false) := List.eq_of_mem_replicate hmem
    contradiction
  simp [policy, h]

variable (c : Channel Unit)

def q (a : Table Unit) := reply (c.bias ()) (a ()) false

theorem geometric_mass (a : Table Unit) (n : ℕ) :
    policy.mass c a n = q c a ^ n * (1 - q c a) := by
  have hf : policy.arrive c a (failures n) = q c a ^ n := by
    induction n with
    | zero => simp [failures, Policy.root]
    | succ n ih =>
      have step : failures (n + 1) = failures n ++ [((), false)] := List.replicate_succ' _ _
      rw [step, Policy.advance, ih, pow_succ, ask, mul_one]
      rfl
  have hr := reply_total (c.bias ()) (a ())
  change policy.arrive c a (failures n ++ [((), true)]) * 1 = _
  rw [Policy.advance, hf, ask, mul_one, mul_one]
  congr 1
  exact eq_sub_of_add_eq hr

theorem q_range (hi : c.bias () < 1) (a : Table Unit) : 0 < q c a ∧ q c a < 1 := by
  unfold q reply
  split <;> constructor <;> linarith [c.pos ()]

theorem unbounded (hi : c.bias () < 1) (a : Table Unit) (n : ℕ) :
    n < (policy.trace n).length ∧ 0 < policy.mass c a n := by
  obtain ⟨hp, hlt⟩ := q_range c hi a
  rw [geometric_mass]
  exact ⟨by change n < (trace n).length; rw [length]; exact Nat.lt_succ_self n,
    mul_pos (pow_pos hp _) (sub_pos.mpr hlt)⟩

theorem halts (hi : c.bias () < 1) : policy.Halts c := by
  intro a
  obtain ⟨hp, hlt⟩ := q_range c hi a
  have hs := (hasSum_geometric_of_lt_one hp.le hlt).mul_right (1 - q c a)
  rw [inv_mul_cancel (sub_pos.mpr hlt).ne'] at hs
  exact hs.congr_fun (geometric_mass c a)

theorem integrable (hi : c.bias () < 1) :
    FiniteWork (policy.toProcess c (halts c hi)) := by
  intro a
  obtain ⟨hp, hlt⟩ := q_range c hi a
  have hn : ‖q c a‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hp]; exact hlt
  have h₁ := (hasSum_coe_mul_geometric_of_norm_lt_one hn).summable
  have h₂ := (hasSum_geometric_of_lt_one hp.le hlt).summable
  refine ((h₁.add h₂).mul_right (1 - q c a)).congr ?_
  intro n
  change _ = policy.mass c a n * (trace n).length
  rw [geometric_mass, length, Nat.cast_add, Nat.cast_one]
  ring

end FirstPositive

end StoppedPrice

#print axioms StoppedPrice.prefix_partition
#print axioms StoppedPrice.reply_series
#print axioms StoppedPrice.stopped_drift
#print axioms StoppedPrice.expected_count
#print axioms StoppedPrice.terminal_likelihood
#print axioms StoppedPrice.evidence_total
#print axioms StoppedPrice.posterior_product
#print axioms StoppedPrice.posterior_mean
#print axioms StoppedPrice.correct_twice
#print axioms StoppedPrice.corrected_kernel
#print axioms StoppedPrice.stopped_price_series
#print axioms StoppedPrice.stopped_price
#print axioms StoppedPrice.retained_price
#print axioms StoppedPrice.Policy.visit_eq_arrive
#print axioms StoppedPrice.Policy.price_identity
#print axioms StoppedPrice.Twice.return_failure
#print axioms StoppedPrice.FirstPositive.unbounded
#print axioms StoppedPrice.FirstPositive.integrable
