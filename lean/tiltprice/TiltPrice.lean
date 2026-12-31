import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The multiscale coin comparison (Appendix J, Lemma 5)

A pointwise packing bound limits the number of nonzero second differences.
A separate tree argument prices any finite portfolio of comparisons, before
either the time or the scale limit is taken. All probabilities are real.
-/

open Real Finset Filter Topology
noncomputable section
namespace TiltPrice

/-! ## Exact coin tilts -/

theorem cosh_lower (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  have h := sum_le_tsum (range 2) (fun i _ => by
    exact div_nonneg (pow_nonneg (sq_nonneg x) i |>.trans_eq (pow_mul x 2 i).symm)
      (Nat.cast_nonneg _)) (hasSum_cosh x).summable
  rw [(hasSum_cosh x).tsum_eq] at h
  norm_num [sum_range_succ, Nat.factorial] at h
  exact h

theorem log_cosh_bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1 / 4) :
    x ^ 2 / 4 ≤ log (cosh x) ∧ log (cosh x) ≤ x ^ 2 / 2 := by
  have h2 : x ^ 2 ≤ 1 := by nlinarith
  refine ⟨?_, (log_le_iff_le_exp (cosh_pos x)).2 (cosh_le_exp_half_sq x)⟩
  rw [← Real.exp_le_exp, Real.exp_log (cosh_pos x)]
  refine (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
    (le_trans ?_ (cosh_lower x))
  rw [div_le_iff (by linarith : 0 < 1 - x ^ 2 / 4)]
  nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 2 - x ^ 2 by linarith)]

theorem tanh_bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1 / 4) :
    x / 2 ≤ tanh x ∧ tanh x ≤ x := by
  rw [tanh_eq_sinh_div_cosh, le_div_iff (cosh_pos x), div_le_iff (cosh_pos x)]
  constructor
  · have hc : cosh x ≤ 2 := by
      have h2 : x ^ 2 ≤ 1 := by nlinarith
      refine (cosh_le_exp_half_sq x).trans
        ((exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_)
      rw [div_le_iff (by linarith : 0 < 1 - x ^ 2 / 2)]
      linarith
    have h := sum_le_tsum (range 1) (fun i _ => by positivity) (hasSum_sinh x).summable
    rw [(hasSum_sinh x).tsum_eq] at h
    norm_num [sum_range_succ, Nat.factorial] at h
    nlinarith only [h, mul_le_mul_of_nonneg_left hc hx]
  · have h := (hasSum_cosh x).mul_left x
    rw [← (hasSum_sinh x).tsum_eq, ← h.tsum_eq]
    refine tsum_le_tsum (fun i => ?_) (hasSum_sinh x).summable h.summable
    rw [← mul_div_assoc, pow_succ, mul_comm x]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ _)))

/-- The level is offset by two, so the type contains exactly the allowed tilts. -/
abbrev Tilt := ℕ × Bool

def lam (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 2)
def orient (b : Bool) (s : ℝ) := if b then s else -s
def bias (i : Tilt) := (1 + orient i.2 (tanh (lam i.1))) / 2
def exponent (i : Tilt) (n s : ℝ) :=
  lam i.1 * orient i.2 s - n * log (cosh (lam i.1))
def like (i : Tilt) (n s : ℝ) := exp (exponent i n s)
def weight (i : Tilt) : ℝ := 4 ^ (i.1 + 2)

theorem lam_pos (k : ℕ) : 0 < lam k := by unfold lam; positivity

theorem lam_le (k : ℕ) : lam k ≤ 1 / 4 := by
  unfold lam
  calc
    _ ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by norm_num

theorem weight_cancel (i : Tilt) : weight i * lam i.1 ^ 2 = 1 := by
  unfold weight lam
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
  norm_num

theorem weight_pos (i : Tilt) : 0 < weight i := by unfold weight; positivity

theorem orient_abs (b : Bool) (s : ℝ) : |orient b s| = |s| := by
  cases b <;> simp [orient]

theorem shift_bound (i : Tilt) : |orient i.2 (tanh (lam i.1))| ≤ lam i.1 := by
  have h := tanh_bounds (lam_pos i.1).le (lam_le i.1)
  rw [orient_abs, abs_of_nonneg (by linarith [lam_pos i.1] : 0 ≤ tanh (lam i.1))]
  exact h.2

theorem bias_valid (i : Tilt) : 0 ≤ bias i ∧ bias i ≤ 1 := by
  obtain ⟨l, r⟩ := abs_le.mp ((shift_bound i).trans (lam_le i.1))
  unfold bias
  constructor <;> linarith

theorem exp_step (x : ℝ) :
    exp (x - log (cosh x)) = 1 + tanh x ∧
    exp (-x - log (cosh x)) = 1 - tanh x := by
  rw [exp_sub, exp_sub, exp_log (cosh_pos x), tanh_eq_sinh_div_cosh,
    ← cosh_add_sinh, ← cosh_sub_sinh, add_div, sub_div, div_self (cosh_pos x).ne']
  exact ⟨rfl, rfl⟩

theorem like_step (i : Tilt) (n s : ℝ) :
    like i (n + 1) (s + 1) = like i n s * (1 + orient i.2 (tanh (lam i.1))) ∧
    like i (n + 1) (s - 1) = like i n s * (1 - orient i.2 (tanh (lam i.1))) := by
  rcases i with ⟨k, b⟩
  have h := exp_step (lam k)
  cases b <;> simp only [like, exponent, orient, Bool.false_eq_true, ↓reduceIte,
    ← sub_eq_add_neg, sub_neg_eq_add, ← h.1, ← h.2, ← exp_add] <;>
    constructor <;> congr 1 <;> ring

/-! ## A quadratic majorant with compactly supported drift -/

def g (x : ℝ) := if x ≤ 2 then 0 else if x ≤ 3 then (x - 2)^2 / 2 else x - 5 / 2
def slope (x : ℝ) := if x ≤ 2 then 0 else if x ≤ 3 then x - 2 else 1

theorem g_nonneg (x : ℝ) : 0 ≤ g x := by
  unfold g
  split
  · exact le_rfl
  split
  · positivity
  · linarith

theorem g_ge (x : ℝ) : x - 5 / 2 ≤ g x := by
  unfold g
  split
  · linarith
  split
  · linarith only [sq_nonneg (x - 3)]
  · exact le_rfl

theorem g_low {x : ℝ} (hx : x ≤ 2) : g x = 0 := if_pos hx

theorem g_high {x : ℝ} (hx : 3 ≤ x) : g x = x - 5 / 2 := by
  rcases hx.eq_or_lt with h | h
  · subst x; norm_num [g]
  · rw [g, if_neg (by linarith), if_neg (by linarith)]

theorem g_quad (x : ℝ) : g x ≤ (x - 2)^2 / 2 := by
  unfold g
  split
  · positivity
  split
  · exact le_rfl
  · linarith only [sq_nonneg (x - 3)]

theorem g_tangent (x y : ℝ) :
    g y ≤ g x + slope x * (y - x) + (y - x)^2 / 2 := by
  by_cases h : x ≤ 2
  · rw [g_low h, slope, if_pos h, zero_mul, zero_add]
    rcases le_total y 2 with h' | h'
    · rw [g_low h']; positivity
    · exact (g_quad y).trans (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ 2 * y - x - 2 by linarith)])
  rw [show g x = (if x ≤ 3 then (x - 2)^2 / 2 else x - 5 / 2) from if_neg h,
    slope, if_neg h]
  by_cases k : x ≤ 3
  · rw [if_pos k, if_pos k]
    linarith only [g_quad y]
  rw [if_neg k, if_neg k]
  rcases le_total 3 y with h' | h'
  · rw [g_high h']; linarith only [sq_nonneg (y - x)]
  · nlinarith only [g_quad y, mul_nonneg (show 0 ≤ x - 3 by linarith)
      (show 0 ≤ x + 3 - 2 * y by linarith)]

def drift (x u : ℝ) := (g (x * (1 + u)) + g (x * (1 - u))) / 2 - g x

theorem drift_le (x u : ℝ) : drift x u ≤ (x * u)^2 / 2 := by
  unfold drift
  linarith only [g_tangent x (x * (1 + u)), g_tangent x (x * (1 - u))]

theorem drift_support {x u : ℝ} (hx : 0 ≤ x) (hu : |u| ≤ 1 / 4)
    (ha : drift x u ≠ 0) : 8 / 5 < x ∧ x < 4 := by
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  have l := mul_le_mul_of_nonneg_left hl hx
  have r := mul_le_mul_of_nonneg_left hr hx
  constructor
  · by_contra! h
    apply ha
    unfold drift
    rw [g_low (by linarith), g_low (by linarith), g_low (by linarith)]
    norm_num
  · by_contra! h
    apply ha
    unfold drift
    rw [g_high (by linarith), g_high (by linarith), g_high (by linarith)]
    ring

theorem exponent_bounds {z u : ℝ} (hu : |u| ≤ 1 / 4)
    (ha : drift (exp z) u ≠ 0) : 1 / 3 < z ∧ z < 2 := by
  obtain ⟨l, r⟩ := drift_support (exp_pos z).le hu ha
  constructor <;> rw [← Real.exp_lt_exp]
  · refine lt_trans ?_ l
    exact lt_of_le_of_lt (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
      (by norm_num)
  · refine lt_of_lt_of_le r ?_
    have h : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith

theorem weighted_drift_le (i : Tilt) (x : ℝ) (hx : 0 ≤ x) :
    weight i * drift x (orient i.2 (tanh (lam i.1))) ≤ 8 := by
  let u := orient i.2 (tanh (lam i.1))
  by_cases h : drift x u = 0
  · change weight i * drift x u ≤ 8
    rw [h, mul_zero]; norm_num
  have hx4 := (drift_support hx ((shift_bound i).trans (lam_le i.1)) h).2
  have hu : (x * u)^2 ≤ (4 * lam i.1)^2 := by
    rw [← sq_abs (x * u), abs_mul, abs_of_nonneg hx]
    exact pow_le_pow_left (by positivity)
      (mul_le_mul hx4.le (shift_bound i) (abs_nonneg _) (by norm_num)) 2
  calc
    _ ≤ weight i * ((4 * lam i.1)^2 / 2) :=
      mul_le_mul_of_nonneg_left ((drift_le x u).trans (by linarith only [hu])) (weight_pos i).le
    _ = 8 * (weight i * lam i.1 ^ 2) := by ring
    _ = 8 := by rw [weight_cancel, mul_one]

/-! ## Packing the nonzero second differences

No restriction such as |s| ≤ n or parity of s is needed. The following
argument works for a general sequence of quadratic normalizers.
-/

theorem lam_gap {a b : ℕ} (h : a + 4 ≤ b) : 16 * lam b ≤ lam a := by
  have h' : lam b ≤ lam (a + 4) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ ≤ 16 * lam (a + 4) := by linarith
    _ = _ := by
      unfold lam
      rw [show a + 4 + 2 = a + 2 + 4 by omega, pow_add]
      ring

theorem four_positions (D : Finset Tilt)
    (hsign : ∀ i ∈ D, ∀ j ∈ D, i.2 = j.2)
    (hgap : ∀ i ∈ D, ∀ j ∈ D, ¬ (i.1 + 4 ≤ j.1)) : D.card ≤ 4 := by
  rcases D.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨a, ha, hmin⟩ := D.exists_min_image Prod.fst h
  rw [← card_range 4]
  refine card_le_card_of_injOn (fun i : Tilt => i.1 - a.1) ?_ ?_
  · intro i hi
    apply mem_range.mpr
    change i.1 - a.1 < 4
    have := hgap a ha i hi
    omega
  · intro i hi j hj hij
    apply Prod.ext _ (hsign i hi j hj)
    change i.1 - a.1 = j.1 - a.1 at hij
    have := hmin i hi
    have := hmin j hj
    omega

def Band (ψ : ℕ → ℝ) (n s : ℝ) (i : Tilt) :=
  1 / 3 < lam i.1 * orient i.2 s - n * ψ i.1 ∧
  lam i.1 * orient i.2 s - n * ψ i.1 < 2

theorem eight_positions {ψ : ℕ → ℝ}
    (hψ : ∀ k, lam k ^ 2 / 4 ≤ ψ k ∧ ψ k ≤ lam k ^ 2 / 2)
    {n : ℝ} (hn : 0 ≤ n) (s : ℝ) (D : Finset Tilt)
    (hd : ∀ i ∈ D, Band ψ n s i) : D.card ≤ 8 := by
  have hbase (i : Tilt) (hi : i ∈ D) :
      1 / 3 + n * lam i.1 ^ 2 / 4 < lam i.1 * orient i.2 s ∧
      lam i.1 * orient i.2 s < 2 + n * lam i.1 ^ 2 / 2 := by
    obtain ⟨l, r⟩ := hd i hi
    obtain ⟨l', r'⟩ := hψ i.1
    constructor <;> linarith only [l, r, mul_le_mul_of_nonneg_left l' hn,
      mul_le_mul_of_nonneg_left r' hn]
  have hpos (i : Tilt) (hi : i ∈ D) : 0 < orient i.2 s := by
    apply pos_of_mul_pos_right _ (lam_pos i.1).le
    linarith only [(hbase i hi).1, mul_nonneg hn (sq_nonneg (lam i.1))]
  have hsign (i : Tilt) (hi : i ∈ D) (j : Tilt) (hj : j ∈ D) : i.2 = j.2 := by
    have a := hpos i hi
    have b := hpos j hj
    cases hi' : i.2 <;> cases hj' : j.2 <;> first | rfl |
      (simp [hi', hj', orient] at a b; linarith)
  -- Below the split, bound λ|s|. Above it, bound |s| between multiples of nλ.
  let small := fun i : Tilt => n * lam i.1 ^ 2 ≤ 1
  have low (i : Tilt) (hi : i ∈ D.filter small) :
      1 / 3 < lam i.1 * |s| ∧ lam i.1 * |s| < 3 := by
    obtain ⟨h, h'⟩ := mem_filter.mp hi
    change n * lam i.1 ^ 2 ≤ 1 at h'
    rw [← orient_abs i.2 s, abs_of_pos (hpos i h)]
    obtain ⟨l, r⟩ := hbase i h
    constructor <;> linarith only [h', l, r, mul_nonneg hn (sq_nonneg (lam i.1))]
  have high (i : Tilt) (hi : i ∈ D.filter (fun i => ¬ small i)) :
      n * lam i.1 / 4 < |s| ∧ |s| < 3 * n * lam i.1 := by
    obtain ⟨h, h'⟩ := mem_filter.mp hi
    change ¬ n * lam i.1 ^ 2 ≤ 1 at h'
    rw [← orient_abs i.2 s, abs_of_pos (hpos i h)]
    obtain ⟨l, r⟩ := hbase i h
    constructor <;> apply lt_of_mul_lt_mul_left _ (lam_pos i.1).le <;>
      linarith only [l, r, h']
  have c₁ : (D.filter small).card ≤ 4 := by
    apply four_positions _ (fun i hi j hj =>
      hsign i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
    intro i hi j hj hgap
    linarith only [(low i hi).2, (low j hj).1,
      mul_le_mul_of_nonneg_right (lam_gap hgap) (abs_nonneg s)]
  have c₂ : (D.filter (fun i => ¬ small i)).card ≤ 4 := by
    apply four_positions _ (fun i hi j hj =>
      hsign i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
    intro i hi j hj hgap
    linarith only [(high i hi).1, (high j hj).2, mul_le_mul_of_nonneg_left (lam_gap hgap) hn,
      mul_nonneg hn (lam_pos j.1).le]
  -- Count each sign-level pair in its unique half of the partition.
  have part := sum_filter_add_sum_filter_not D small (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at part
  omega

def charge (i : Tilt) (n s : ℝ) :=
  drift (like i n s) (orient i.2 (tanh (lam i.1)))

theorem active_card_le (D : Finset Tilt) {n : ℝ} (hn : 0 ≤ n) (s : ℝ) :
    (D.filter (fun i => charge i n s ≠ 0)).card ≤ 8 := by
  refine eight_positions (ψ := fun k => log (cosh (lam k)))
    (fun k => log_cosh_bounds (lam_pos k).le (lam_le k)) hn s _ ?_
  intro i hi
  exact exponent_bounds ((shift_bound i).trans (lam_le i.1)) (mem_filter.mp hi).2

theorem charge_sum (D : Finset Tilt) {n : ℝ} (hn : 0 ≤ n) (s : ℝ) :
    ∑ i ∈ D, weight i * charge i n s ≤ 64 := by
  let F := D.filter (fun i => charge i n s ≠ 0)
  have eq : ∑ i ∈ F, weight i * charge i n s = ∑ i ∈ D, weight i * charge i n s := by
    apply sum_subset (filter_subset _ _)
    intro i hi hf
    have h : charge i n s = 0 := by
      by_contra h
      exact hf (mem_filter.mpr ⟨hi, h⟩)
    rw [h, mul_zero]
  rw [← eq]
  calc
    _ ≤ ∑ _i ∈ F, (8 : ℝ) :=
      sum_le_sum fun i _ => weighted_drift_le i _ (exp_pos _).le
    _ = (F.card : ℝ) * 8 := by simp
    _ ≤ 64 := by
      have h : (F.card : ℝ) ≤ 8 := by exact_mod_cast active_card_le D hn s
      linarith

/-! ## A common rule, and a Bellman inequality for general rewards

Words store the latest toss first. At a fixed prefix the masses below
integrate private randomness only. The input coin probabilities enter
through tree, never through the policy.
-/

abbrev Word := List Bool

def incoming (ask : Word → ℝ) : Word → ℝ
  | [] => 1
  | _ :: w => ask w

structure Policy (α : Type*) [Fintype α] where
  stop : Word → α → ℝ
  ask : Word → ℝ
  stop_nn : ∀ w a, 0 ≤ stop w a
  ask_nn : ∀ w, 0 ≤ ask w
  balance : ∀ w, (∑ a, stop w a) + ask w = incoming ask w

variable {α : Type*} [Fintype α]

def tree (t : ℝ) (f : Word → ℝ) : ℕ → Word → ℝ
  | 0, _ => 0
  | d + 1, w => f w + t * tree t f d (true :: w) + (1 - t) * tree t f d (false :: w)

theorem tree_sum {ι : Type*} (D : Finset ι) (t : ℝ) (f : ι → Word → ℝ)
    (d : ℕ) (w : Word) :
    tree t (fun v => ∑ i ∈ D, f i v) d w = ∑ i ∈ D, tree t (f i) d w := by
  induction d generalizing w with
  | zero => simp [tree]
  | succ d ih => simp only [tree, ih, mul_sum, sum_add_distrib]

theorem tree_mul (t c : ℝ) (f : Word → ℝ) (d : ℕ) (w : Word) :
    tree t (fun v => c * f v) d w = c * tree t f d w := by
  induction d generalizing w with
  | zero => simp [tree]
  | succ d ih => simp only [tree, ih]; ring

theorem tree_sub (t : ℝ) (f h : Word → ℝ) (d : ℕ) (w : Word) :
    tree t (fun v => f v - h v) d w = tree t f d w - tree t h d w := by
  induction d generalizing w with
  | zero => simp [tree]
  | succ d ih => simp only [tree, ih]; ring

theorem tree_mono {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {f : Word → ℝ} (hf : ∀ w, 0 ≤ f w) (w : Word) :
    Monotone (fun d => tree t f d w) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d generalizing w with
  | zero => simpa [tree] using hf w
  | succ d ih =>
    conv_rhs => rw [tree]
    rw [tree]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) ht))
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr ht'))

theorem arrival_nn (p : Policy α) (w : Word) : 0 ≤ incoming p.ask w := by
  cases w
  · exact zero_le_one
  · exact p.ask_nn _

def stopped (p : Policy α) (w : Word) := ∑ a, p.stop w a

/-- A terminal reward can have either sign. The capital left over at the
truncation depth can be discarded because V is nonnegative. -/
theorem bellman (p : Policy α) (F V : Word → ℝ) (r : ℝ)
    (hV : ∀ w, 0 ≤ V w)
    (hstop : ∀ w, F w ≤ stopped p w * V w)
    (hstep : ∀ w, (V (true :: w) + V (false :: w)) / 2 ≤ V w + r)
    (d : ℕ) (w : Word) :
    tree (1/2) F d w ≤ incoming p.ask w * V w + r * tree (1/2) p.ask d w := by
  induction d generalizing w with
  | zero =>
    simpa [tree] using mul_nonneg (arrival_nn p w) (hV w)
  | succ d ih =>
    have h := ih (true :: w)
    have k := ih (false :: w)
    simp only [incoming] at h k
    simp only [tree]
    rw [← p.balance w]
    have a := hstop w
    unfold stopped at a
    linarith only [h, k, a, mul_le_mul_of_nonneg_left (hstep w) (p.ask_nn w)]

def score : Word → ℝ
  | [] => 0
  | true :: w => score w + 1
  | false :: w => score w - 1

def L (i : Tilt) (w : Word) := like i w.length (score w)

theorem L_root (i : Tilt) : L i [] = 1 := by
  rcases i with ⟨k,b⟩
  cases b <;> simp [L, like, exponent, score, orient]

theorem L_children (i : Tilt) (w : Word) :
    L i (true :: w) = L i w * (1 + orient i.2 (tanh (lam i.1))) ∧
    L i (false :: w) = L i w * (1 - orient i.2 (tanh (lam i.1))) := by
  simpa only [L, score, List.length_cons, Nat.cast_add, Nat.cast_one] using
    like_step i w.length (score w)

/-- Exact change of input law for arbitrary real prefix rewards. -/
theorem reweight (i : Tilt) (f : Word → ℝ) (d : ℕ) (w : Word) :
    tree (1/2) (fun v => L i v * f v) d w = L i w * tree (bias i) f d w := by
  induction d generalizing w with
  | zero => simp [tree]
  | succ d ih =>
    simp only [tree, ih, (L_children i w).1, (L_children i w).2]
    unfold bias
    ring

def capital (D : Finset Tilt) (w : Word) := ∑ i ∈ D, weight i * g (L i w)

theorem capital_nn (D : Finset Tilt) (w : Word) : 0 ≤ capital D w :=
  sum_nonneg fun i _ => mul_nonneg (weight_pos i).le (g_nonneg _)

theorem capital_root (D : Finset Tilt) : capital D [] = 0 := by
  simp [capital, L_root, g_low (show (1 : ℝ) ≤ 2 by norm_num)]

theorem capital_step (D : Finset Tilt) (w : Word) :
    (capital D (true :: w) + capital D (false :: w)) / 2 ≤ capital D w + 64 := by
  rw [← sub_le_iff_le_add']
  unfold capital
  rw [← sum_add_distrib, sum_div, ← sum_sub_distrib]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (charge_sum D (Nat.cast_nonneg w.length) (score w))
  intro i _
  rw [(L_children i w).1, (L_children i w).2]
  unfold charge drift L
  ring

/-! ## Finite comparisons

An event can include the time, the transcript, and the answer. Only the
private mass on which it occurs at each terminal prefix is needed.
-/

def Allowed (p : Policy α) (f : Word → ℝ) :=
  ∀ w, 0 ≤ f w ∧ f w ≤ stopped p w

def cost (p : Policy α) (d : ℕ) := tree (1/2) p.ask d []

def payment (D : Finset Tilt) (f : Tilt → Word → ℝ) (w : Word) :=
  ∑ i ∈ D, weight i * (L i w * f i w - 5 / 2 * f i w)

theorem payment_le (p : Policy α) (D : Finset Tilt) (f : Tilt → Word → ℝ)
    (hf : ∀ i, Allowed p (f i)) (w : Word) :
    payment D f w ≤ stopped p w * capital D w := by
  unfold payment capital
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h := (hf i w).1
  calc
    _ = weight i * ((L i w - 5 / 2) * f i w) := by ring
    _ ≤ weight i * (g (L i w) * stopped p w) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (g_ge _) (hf i w).2 h (g_nonneg _)) (weight_pos i).le
    _ = _ := by ring

theorem payment_eq (D : Finset Tilt) (f : Tilt → Word → ℝ) (d : ℕ) :
    tree (1/2) (payment D f) d [] =
      ∑ i ∈ D, weight i * (tree (bias i) (f i) d [] - 5 / 2 * tree (1/2) (f i) d []) := by
  unfold payment
  rw [tree_sum D (1/2) (fun i v => weight i * (L i v * f i v - 5 / 2 * f i v))]
  refine sum_congr rfl (fun i _ => ?_)
  rw [tree_mul _ _ (fun v => L i v * f i v - 5 / 2 * f i v),
      tree_sub _ (fun v => L i v * f i v) (fun v => 5 / 2 * f i v),
      reweight, L_root, one_mul, tree_mul]

theorem finite_comparison (p : Policy α) (D : Finset Tilt) (f : Tilt → Word → ℝ)
    (hf : ∀ i, Allowed p (f i)) (d : ℕ) :
    ∑ i ∈ D, weight i * (tree (bias i) (f i) d [] - 5 / 2 * tree (1/2) (f i) d []) ≤
      64 * cost p d := by
  have h := bellman p (payment D f) (capital D) 64 (capital_nn D)
    (payment_le p D f hf) (capital_step D) d []
  rwa [capital_root, mul_zero, zero_add, payment_eq] at h

/-! ## Removing the time cutoff -/

theorem tree_le {p : Policy α} {f : Word → ℝ} (hf : Allowed p f)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (d : ℕ) (w : Word) :
    tree t f d w ≤ incoming p.ask w := by
  induction d generalizing w with
  | zero => exact arrival_nn p w
  | succ d ih =>
    have a : tree t f d (true :: w) ≤ p.ask w := ih _
    have b : tree t f d (false :: w) ≤ p.ask w := ih _
    rw [tree, ← p.balance w]
    have h := (hf w).2
    unfold stopped at h
    linarith only [h, mul_le_mul_of_nonneg_left a ht,
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr ht')]

/-- Probability of a finite stop in the event, including arbitrary late stops. -/
def prob (t : ℝ) (f : Word → ℝ) := ⨆ d : ℕ, tree t f d []

theorem prob_limit {p : Policy α} {f : Word → ℝ} (hf : Allowed p f)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Tendsto (fun d => tree t f d []) atTop (𝓝 (prob t f)) := by
  apply tendsto_atTop_ciSup (tree_mono ht ht' (fun w => (hf w).1) [])
  exact ⟨1, by rintro _ ⟨d, rfl⟩; exact tree_le hf ht ht' d []⟩

/-- B is any real upper bound on the expected fair number of tosses.
This formulation does not assign a real value to a divergent sum. -/
def Budget (p : Policy α) (B : ℝ) := ∀ d, cost p d ≤ B

theorem comparison (p : Policy α) {B : ℝ} (hB : Budget p B)
    (D : Finset Tilt) (f : Tilt → Word → ℝ) (hf : ∀ i, Allowed p (f i)) :
    ∑ i ∈ D, weight i * (prob (bias i) (f i) - 5 / 2 * prob (1/2) (f i)) ≤ 64 * B := by
  have lim : Tendsto (fun d => ∑ i ∈ D, weight i *
      (tree (bias i) (f i) d [] - 5 / 2 * tree (1/2) (f i) d [])) atTop
      (𝓝 (∑ i ∈ D, weight i * (prob (bias i) (f i) - 5 / 2 * prob (1/2) (f i)))) := by
    refine tendsto_finset_sum D (fun i _ => ?_)
    have a := prob_limit (hf i) (bias_valid i).1 (bias_valid i).2
    have b := prob_limit (hf i) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    exact (a.sub (b.const_mul (5/2))).const_mul (weight i)
  exact le_of_tendsto lim (eventually_of_forall (fun d =>
    (finite_comparison p D f hf d).trans (mul_le_mul_of_nonneg_left (hB d) (by norm_num))))

/-! ## Maximizing separately at each tilt and summing all levels -/

def event (p : Policy α) (A : Finset α) (w : Word) := ∑ a ∈ A, p.stop w a

theorem event_allowed (p : Policy α) (A : Finset α) : Allowed p (event p A) := by
  intro w
  exact ⟨sum_nonneg (fun a _ => p.stop_nn w a),
    sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun a _ _ => p.stop_nn w a)⟩

def excess (p : Policy α) (i : Tilt) (A : Finset α) :=
  prob (bias i) (event p A) - 5 / 2 * prob (1/2) (event p A)

theorem exists_best (p : Policy α) (i : Tilt) :
    ∃ A, ∀ C, excess p i C ≤ excess p i A := by
  obtain ⟨A, _, h⟩ := (univ : Finset α).powerset.exists_max_image (excess p i)
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  exact ⟨A, fun C => h C (mem_powerset.mpr (subset_univ _))⟩

def best (p : Policy α) (i : Tilt) := Classical.choose (exists_best p i)
def price (p : Policy α) (i : Tilt) := weight i * excess p i (best p i)

theorem price_max (p : Policy α) (i : Tilt) :
    IsGreatest (Set.range (fun A => weight i * excess p i A)) (price p i) := by
  refine ⟨⟨best p i, rfl⟩, ?_⟩
  rintro _ ⟨A, rfl⟩
  exact mul_le_mul_of_nonneg_left (Classical.choose_spec (exists_best p i) A) (weight_pos i).le

theorem prob_empty (p : Policy α) (t : ℝ) : prob t (event p ∅) = 0 := by
  have h (d : ℕ) (w : Word) : tree t (event p ∅) d w = 0 := by
    induction d generalizing w with
    | zero => rfl
    | succ d ih => simp [tree, ih, event]
  simp only [prob, h, ciSup_const]

theorem price_nn (p : Policy α) (i : Tilt) : 0 ≤ price p i := by
  have h := (price_max p i).2 ⟨∅, rfl⟩
  simpa [excess, prob_empty] using h

theorem finite_prices (p : Policy α) {B : ℝ} (hB : Budget p B) (D : Finset Tilt) :
    ∑ i ∈ D, price p i ≤ 64 * B :=
  comparison p hB D (fun i => event p (best p i)) (fun _ => event_allowed p _)

/-- Equation (17), in a form that also proves convergence of the series. -/
theorem multiscale (p : Policy α) {B : ℝ} (hB : Budget p B) :
    Summable (price p) ∧ (∑' i : Tilt, price p i) ≤ 64 * B := by
  have h := summable_of_sum_le (price_nn p) (finite_prices p hB)
  exact ⟨h, tsum_le_of_sum_le h (finite_prices p hB)⟩

theorem cost_mono (p : Policy α) : Monotone (cost p) :=
  tree_mono (by norm_num) (by norm_num) p.ask_nn []

theorem cost_limit (p : Policy α) {B : ℝ} (hB : Budget p B) :
    Tendsto (cost p) atTop (𝓝 (⨆ d, cost p d)) :=
  tendsto_atTop_ciSup (cost_mono p) ⟨B, by rintro _ ⟨d, rfl⟩; exact hB d⟩

theorem multiscale_mean (p : Policy α) (h : BddAbove (Set.range (cost p))) :
    Summable (price p) ∧ (∑' i : Tilt, price p i) ≤ 64 * (⨆ d, cost p d) :=
  multiscale p (fun d => le_ciSup h d)

/-- The extended expectation, including the case of infinite fair cost. -/
def expected (p : Policy α) : ENNReal := ⨆ d, ENNReal.ofReal (cost p d)

theorem budget_of_finite (p : Policy α) (h : expected p ≠ ⊤) :
    Budget p (expected p).toReal := by
  intro d
  exact (ENNReal.ofReal_le_iff_le_toReal h).mp
    (le_iSup (fun n => ENNReal.ofReal (cost p n)) d)

/-- The two signs are summed at every level, also for an infinite RHS. -/
theorem equation17 (p : Policy α) :
    (∑' k : ℕ, ∑ b : Bool, ENNReal.ofReal (price p (k, b))) ≤
      ENNReal.ofReal 64 * expected p := by
  by_cases h : expected p = ⊤
  · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 64)).ne']
    exact le_top
  have eq := ENNReal.tsum_prod' (f := fun i : Tilt => ENNReal.ofReal (price p i))
  simp only [tsum_fintype] at eq
  rw [← eq, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le (fun D => ?_)
  have a := ENNReal.ofReal_le_ofReal (finite_prices p (budget_of_finite p h) D)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => price_nn p i),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 64), ENNReal.ofReal_toReal h] at a
  exact a

/-! ## The quadratic obligation in (14)

Both signs have the same obligation. Keeping both improves the explicit
coefficient in the counting argument by a factor of two.
-/

def Quadratic (p : Policy α) (A : Finset α) (b h : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → b * prob t (event p A) = h + 2 * (t - 1/2)^2

theorem tilted_excess {p : Policy α} {A : Finset α} {b h : ℝ}
    (he : Quadratic p A b h) (i : Tilt) :
    b * excess p i A = tanh (lam i.1)^2 / 2 - 3 * h / 2 := by
  have fair := he (1/2) (by norm_num) (by norm_num)
  have tilt := he (bias i) (bias_valid i).1 (bias_valid i).2
  have sq : (bias i - 1/2)^2 = tanh (lam i.1)^2 / 4 := by
    rcases i with ⟨k, s⟩
    cases s <;> simp [bias, orient] <;> ring
  rw [sq] at tilt
  unfold excess
  linarith only [fair, tilt]

theorem price_floor {p : Policy α} {A : Finset α} {b h : ℝ}
    (he : Quadratic p A b h) (hb : 0 ≤ b) (i : Tilt)
    (hk : 24 * h ≤ lam i.1 ^ 2) : 1 / 16 ≤ b * price p i := by
  have ht := (tanh_bounds (lam_pos i.1).le (lam_le i.1)).1
  have ht2 := pow_le_pow_left (div_nonneg (lam_pos i.1).le (by norm_num : (0:ℝ) ≤ 2)) ht 2
  have floor : lam i.1 ^ 2 / 16 ≤ b * excess p i A := by
    rw [tilted_excess he]
    linarith only [ht2, hk]
  calc
    _ = weight i * (lam i.1 ^ 2 / 16) := by rw [← mul_div_assoc, weight_cancel]
    _ ≤ weight i * (b * excess p i A) := mul_le_mul_of_nonneg_left floor (weight_pos i).le
    _ = b * (weight i * excess p i A) := by ring
    _ ≤ b * price p i :=
      mul_le_mul_of_nonneg_left ((price_max p i).2 ⟨A, rfl⟩) hb

theorem count_prices {p : Policy α} {A : Finset α} {b h B : ℝ}
    (he : Quadratic p A b h) (hb : 0 ≤ b) (hB : Budget p B)
    (D : Finset Tilt) (hd : ∀ i ∈ D, 24 * h ≤ lam i.1 ^ 2) :
    (D.card : ℝ) ≤ 1024 * b * B := by
  have a : ∑ _i ∈ D, (1 / 16 : ℝ) ≤ ∑ i ∈ D, b * price p i :=
    sum_le_sum fun i hi => price_floor he hb i (hd i hi)
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at a
  linarith only [a, mul_le_mul_of_nonneg_left (finite_prices p hB D) hb]

theorem dyadic_selection {p : Policy α} {A : Finset α} {b h B : ℝ}
    (he : Quadratic p A b h) (hb : 0 ≤ b) (hh : 0 ≤ h) (hB : Budget p B)
    (N : ℕ) (hn : 24 * h * 4 ^ (N + 1) ≤ 1) : (N : ℝ) ≤ 512 * b * B := by
  let D : Finset Tilt := range N ×ˢ univ
  have hd (i : Tilt) (hi : i ∈ D) : 24 * h ≤ lam i.1 ^ 2 := by
    have hlt := mem_range.mp (mem_product.mp hi).1
    have hw : weight i ≤ 4 ^ (N + 1) :=
      pow_le_pow_right (by norm_num : (1:ℝ) ≤ 4) (by omega)
    apply le_of_mul_le_mul_left _ (weight_pos i)
    rw [weight_cancel, mul_comm]
    exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 24 * h)).trans hn
  have hcard : D.card = N * 2 := by simp [D]
  have a := count_prices he hb hB D hd
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat] at a
  linarith only [a]

theorem first_excluded_level {p : Policy α} {A : Finset α} {b h B : ℝ}
    (he : Quadratic p A b h) (hb : 0 ≤ b) (hh : 0 ≤ h) (hB : Budget p B) :
    1 < 24 * h * 4 ^ (⌊512 * b * B⌋₊ + 1 + 1) := by
  by_contra! h
  have a := dyadic_selection he hb hh hB (⌊512 * b * B⌋₊ + 1) h
  rw [Nat.cast_add, Nat.cast_one] at a
  exact (not_lt.mpr a) (Nat.lt_floor_add_one _)

theorem zero_gap_no_budget {p : Policy α} {A : Finset α} {b : ℝ}
    (he : Quadratic p A b 0) (hb : 0 ≤ b) (B : ℝ) : ¬ Budget p B := by
  intro hB
  have h := first_excluded_level he hb le_rfl hB
  norm_num at h

theorem log_lower {p : Policy α} {A : Finset α} {b h B : ℝ}
    (he : Quadratic p A b h) (hb : 0 ≤ b) (hh : 0 < h) (hB : Budget p B) :
    log (1 / h) < log 24 + (512 * b * B + 2) * log 4 := by
  have hB0 : 0 ≤ B := hB 0
  have hcut := first_excluded_level he hb hh.le hB
  have hlt : 1 / h < 24 * 4 ^ (⌊512 * b * B⌋₊ + 1 + 1) := by
    rw [div_lt_iff hh]
    linarith only [hcut]
  have hl := log_lt_log (by positivity) hlt
  rw [log_mul (by norm_num) (by positivity), Real.log_pow] at hl
  push_cast at hl
  have hu := mul_le_mul_of_nonneg_right
    (Nat.floor_le (by positivity : 0 ≤ 512 * b * B)) (log_pos (by norm_num : (1:ℝ) < 4)).le
  linarith only [hu, hl]

/-- The fair lower bound of Theorem 4, per original trial.
The input is the remaining branch's obligation (14). -/
theorem theorem4_lower {p : Policy α} {A : Finset α} {M B : ℝ}
    (hM : 2 ≤ M)
    (he : Quadratic p A (1/2 + 1/(2*(M-1))) (1/(2*(M-1)))) (hB : Budget p B) :
    log M < log 24 + (512 * (1/2 + 1/(2*(M-1))) * B + 2) * log 4 := by
  have hh : 0 < 1/(2*(M-1)) := by
    have : 0 < M - 1 := by linarith
    positivity
  have hm : M ≤ 1 / (1 / (2 * (M - 1))) := by
    rw [one_div, one_div, inv_inv]
    linarith
  exact lt_of_le_of_lt (log_le_log (by linarith) hm) (log_lower he (by linarith) hh hB)

/-! ## Audit of the tree semantics -/

theorem stopped_allowed (p : Policy α) : Allowed p (stopped p) :=
  event_allowed p univ

theorem prob_bounds {p : Policy α} {f : Word → ℝ} (hf : Allowed p f)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ prob t f ∧ prob t f ≤ 1 := by
  have h := prob_limit hf ht ht'
  constructor
  · exact ge_of_tendsto h (eventually_of_forall (fun d =>
      tree_mono ht ht' (fun w => (hf w).1) [] (Nat.zero_le d)))
  · exact le_of_tendsto h (eventually_of_forall (fun d => tree_le hf ht ht' d []))

/-- Terminal probabilities on the finite alphabet add up atom by atom. -/
theorem event_law (p : Policy α) (A : Finset α) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    prob t (event p A) = ∑ a ∈ A, prob t (event p {a}) := by
  have h : Tendsto (fun d => ∑ a ∈ A, tree t (event p {a}) d []) atTop
      (𝓝 (∑ a ∈ A, prob t (event p {a}))) :=
    tendsto_finset_sum A (fun a _ => prob_limit (event_allowed p {a}) ht ht')
  have eq (d : ℕ) : tree t (event p A) d [] = ∑ a ∈ A, tree t (event p {a}) d [] := by
    have e : event p A = fun v => ∑ a ∈ A, event p {a} v := by
      funext v
      simp [event]
    rw [e, tree_sum A t (fun a => event p {a})]
  simp_rw [← eq] at h
  exact tendsto_nhds_unique (prob_limit (event_allowed p A) ht ht') h

/-- Asking for toss number d+1 means no stop through depth d. -/
theorem tail_step (p : Policy α) (t : ℝ) (d : ℕ) (w : Word) :
    tree t p.ask (d+1) w - tree t p.ask d w =
      incoming p.ask w - tree t (stopped p) (d+1) w := by
  induction d generalizing w with
  | zero =>
    simp only [tree, stopped]
    linarith only [p.balance w]
  | succ d ih =>
    have h : stopped p w + p.ask w = incoming p.ask w := p.balance w
    have a := ih (true :: w)
    have b := ih (false :: w)
    simp only [incoming] at a b
    conv_lhs =>
      lhs
      rw [tree]
    conv_lhs =>
      rhs
      rw [tree]
    conv_rhs =>
      rhs
      rw [tree]
    linarith only [h, congrArg (fun x => t * x) a, congrArg (fun x => (1-t) * x) b]

theorem cost_tail_sum (p : Policy α) (d : ℕ) :
    cost p d = ∑ n ∈ range d, (1 - tree (1/2) (stopped p) (n+1) []) := by
  induction d with
  | zero => simp [cost, tree]
  | succ d ih =>
    rw [sum_range_succ, ← ih]
    have a := tail_step p (1/2) d []
    simp only [incoming] at a
    unfold cost
    linarith only [a]

/-- A finite fair budget already forces almost sure stopping at the fair input. -/
theorem fair_stops (p : Policy α) {B : ℝ} (hB : Budget p B) :
    prob (1/2) (stopped p) = 1 := by
  have h := stopped_allowed p
  have ht : (0:ℝ) ≤ 1/2 := by norm_num
  have ht' : (1:ℝ)/2 ≤ 1 := by norm_num
  refine le_antisymm (prob_bounds h ht ht').2 ?_
  by_contra! hlt
  have hpos := sub_pos.mpr hlt
  obtain ⟨d, hd⟩ := exists_nat_gt (B / (1 - prob (1/2) (stopped p)))
  rw [div_lt_iff hpos] at hd
  apply (not_le.mpr hd)
  refine le_trans ?_ (hB d)
  rw [cost_tail_sum]
  have bdd : BddAbove (Set.range (fun n => tree (1/2) (stopped p) n [])) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact tree_le h ht ht' n []⟩
  calc
    _ = ∑ _n ∈ range d, (1 - prob (1/2) (stopped p)) := by simp
    _ ≤ _ := sum_le_sum (fun n _ => sub_le_sub_left (le_ciSup bdd (n+1)) _)

/-! ## Stress test for the subtraction coefficient

A single toss is enough to refute the analogous bound with coefficient one.
The same event works at every positive tilt.
-/

def oneToss : Policy Bool where
  ask w := if w = [] then 1 else 0
  stop w a := if w = [a] then 1 else 0
  ask_nn w := by dsimp only; split <;> norm_num
  stop_nn w a := by dsimp only; split <;> norm_num
  balance w := by
    cases w with
    | nil => simp [incoming]
    | cons a w => cases w <;> cases a <;> simp [incoming, Fintype.sum_bool]

theorem oneToss_budget : Budget oneToss 1 := by
  have z (d : ℕ) (w : Word) (a : Bool) : tree (1/2) oneToss.ask d (a :: w) = 0 := by
    induction d generalizing w a with
    | zero => rfl
    | succ d ih => simp only [tree, ih]; simp [oneToss]
  intro d
  cases d with
  | zero => exact zero_le_one
  | succ d => simp only [cost, tree, z]; simp [oneToss]

theorem oneToss_law (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (A : Finset Bool) :
    prob t (event oneToss A) =
      t * event oneToss A [true] + (1 - t) * event oneToss A [false] := by
  have z (d : ℕ) (w : Word) (a b : Bool) :
      tree t (event oneToss A) d (a :: b :: w) = 0 := by
    induction d generalizing w a b with
    | zero => rfl
    | succ d ih => simp only [tree, ih]; simp [event, oneToss]
  refine tendsto_nhds_unique (prob_limit (event_allowed oneToss A) ht ht')
    (tendsto_const_nhds.congr' ?_)
  apply eventually_atTop.2
  refine ⟨2, fun d hd => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm]
  have h0 : event oneToss A [] = 0 := by simp [event, oneToss]
  simp only [tree, h0, z, mul_zero, add_zero, zero_add]

theorem unit_penalty_counterexample :
    Budget oneToss 1 ∧ (∀ t, 0 ≤ t → t ≤ 1 → prob t (stopped oneToss) = 1) ∧
    ∀ C : ℝ, ∃ i : Tilt, C < weight i *
      (prob (bias i) (event oneToss {true}) - prob (1/2) (event oneToss {true})) := by
  refine ⟨oneToss_budget, ?_, ?_⟩
  · intro t ht ht'
    change prob t (event oneToss univ) = 1
    rw [oneToss_law t ht ht']
    simp [event, oneToss, Fintype.sum_bool]
  intro C
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  let i : Tilt := (k, true)
  refine ⟨i, ?_⟩
  have head (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      prob t (event oneToss {true}) = t := by
    rw [oneToss_law t ht ht']
    simp [event, oneToss]
  rw [head _ (bias_valid i).1 (bias_valid i).2, head _ (by norm_num) (by norm_num)]
  have inv : 2 ^ k * lam k = 1 / 4 := by
    unfold lam
    rw [pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  have bound : lam k / 4 ≤ bias i - 1/2 := by
    have h := (tanh_bounds (lam_pos k).le (lam_le k)).1
    simp only [i, bias, orient, ↓reduceIte]
    linarith only [h]
  refine lt_of_lt_of_le hk (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left bound (weight_pos i).le))
  apply mul_right_cancel₀ (lam_pos k).ne'
  rw [inv]
  calc
    _ = weight i * lam k ^ 2 / 4 := by rw [show weight i * lam k ^ 2 = 1 from weight_cancel i]
    _ = _ := by ring

end TiltPrice
end

/- Kernel dependency audit for the comparison and its application. -/
#print axioms TiltPrice.log_cosh_bounds
#print axioms TiltPrice.tanh_bounds
#print axioms TiltPrice.like_step
#print axioms TiltPrice.drift_le
#print axioms TiltPrice.drift_support
#print axioms TiltPrice.weighted_drift_le
#print axioms TiltPrice.eight_positions
#print axioms TiltPrice.active_card_le
#print axioms TiltPrice.charge_sum
#print axioms TiltPrice.bellman
#print axioms TiltPrice.reweight
#print axioms TiltPrice.capital_step
#print axioms TiltPrice.finite_comparison
#print axioms TiltPrice.comparison
#print axioms TiltPrice.price_max
#print axioms TiltPrice.finite_prices
#print axioms TiltPrice.multiscale
#print axioms TiltPrice.multiscale_mean
#print axioms TiltPrice.equation17
#print axioms TiltPrice.price_floor
#print axioms TiltPrice.dyadic_selection
#print axioms TiltPrice.zero_gap_no_budget
#print axioms TiltPrice.log_lower
#print axioms TiltPrice.theorem4_lower
#print axioms TiltPrice.event_law
#print axioms TiltPrice.cost_tail_sum
#print axioms TiltPrice.fair_stops
#print axioms TiltPrice.unit_penalty_counterexample
