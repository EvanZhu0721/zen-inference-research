import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact simulation of disagreement with a fresh unknown coin

Words store the latest flip first. The policy records absolute masses on the
private tape, conditional only on supplying the indicated word. Coin weights
are inserted by `treeSum`. A cutoff in a sum counts nodes of depth < d.
-/

open Filter Topology
namespace FairPair
noncomputable section

abbrev Word := List Bool

/-- Supply a fixed word to the algorithm. Count the tape mass returning one
exactly there, and the tape mass asking for another flip exactly there. -/
structure Policy where
  yes : Word → ℝ
  ask : Word → ℝ

def incoming (p : Policy) : Word → ℝ
  | [] => 1
  | _ :: w => p.ask w

/-- Unused incoming mass returns zero. No restriction on the number of flips. -/
structure Legal (p : Policy) : Prop where
  yes : ∀ w, 0 ≤ p.yes w
  ask : ∀ w, 0 ≤ p.ask w
  split : ∀ w, p.yes w + p.ask w ≤ incoming p w

theorem Legal.arrival {p : Policy} (hp : Legal p) (w : Word) : 0 ≤ incoming p w :=
  (add_nonneg (hp.yes w) (hp.ask w)).trans (hp.split w)

/-- Sum node rewards against the product law of the supplied bits. -/
def treeSum (t : ℝ) (f : Word → ℝ) : ℕ → Word → ℝ
  | 0, _ => 0
  | d + 1, w => f w + t * treeSum t f d (true :: w) +
      (1 - t) * treeSum t f d (false :: w)

theorem tree_mono {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {f : Word → ℝ} (hf : ∀ w, 0 ≤ f w) (w : Word) :
    Monotone (fun d => treeSum t f d w) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d generalizing w with
  | zero => simpa [treeSum] using hf w
  | succ d ih =>
    rw [treeSum, treeSum]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) ht))
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr ht'))

def accept (p : Policy) (t : ℝ) (d : ℕ) := treeSum t p.yes d []

/-- Only the probability of reporting one is required. This also covers the
lower bound when some runs never return. -/
def Exact (p : Policy) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Tendsto (accept p t) atTop (𝓝 (2 * t * (1 - t)))

/-- Fair expected number of flips, truncated after d queries. -/
def cost (p : Policy) (d : ℕ) := treeSum (1/2) p.ask d []

/-- The same price criterion covers finite and infinite mean cost. -/
def PriceAtMost (p : Policy) (C : ℝ) : Prop := ∀ d, cost p d ≤ C

def mean (p : Policy) (f : Word → ℝ) (d : ℕ) :=
  treeSum (1/2) (fun w => p.yes w * f w) d []

def time (w : Word) : ℝ := w.length

variable {p : Policy}

theorem mean_mono (hp : Legal p) {f : Word → ℝ} (hf : ∀ w, 0 ≤ f w) :
    Monotone (mean p f) :=
  tree_mono (by norm_num) (by norm_num) (fun w => mul_nonneg (hp.yes w) (hf w)) []

theorem accept_le (hp : Legal p) (he : Exact p) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (d : ℕ) : accept p t d ≤ 2 * t * (1 - t) := by
  apply ge_of_tendsto (he t ht ht')
  exact (eventually_ge_atTop d).mono fun _ h => tree_mono ht ht' hp.yes [] h

/-- Endpoint tests eliminate all yes stops before the second flip. -/
theorem no_early_yes (hp : Legal p) (he : Exact p) (w : Word) (hw : w.length < 2) :
    p.yes w = 0 := by
  have h₀ := accept_le hp he (t := 0) (by norm_num) (by norm_num) 2
  have h₁ := accept_le hp he (t := 1) (by norm_num) (by norm_num) 2
  norm_num [accept, treeSum] at h₀ h₁
  have hr := hp.yes []
  have hf := hp.yes [false]
  have ht := hp.yes [true]
  match w with
  | [] => linarith
  | [false] => linarith
  | [true] => linarith
  | _ :: _ :: _ =>
    simp at hw
    omega

private theorem time_aux (hp : Legal p) (d : ℕ) (w : Word) :
    treeSum (1/2) (fun v => p.yes v * time v) d w ≤
      incoming p w * time w + treeSum (1/2) p.ask d w := by
  induction d generalizing w with
  | zero =>
    simp only [treeSum, add_zero]
    exact mul_nonneg (hp.arrival w) (Nat.cast_nonneg _)
  | succ d ih =>
    have a := ih (true :: w)
    have b := ih (false :: w)
    have c := mul_le_mul_of_nonneg_right (hp.split w) (show 0 ≤ time w from Nat.cast_nonneg _)
    rw [treeSum, treeSum]
    simp only [incoming, time, List.length_cons, Nat.cast_succ] at a b
    unfold time at c ⊢
    linarith only [a, b, c]

theorem time_le_cost (hp : Legal p) (d : ℕ) : mean p time d ≤ cost p d := by
  simpa [mean, time, cost] using time_aux hp d []

/-! ## A local bound on the fair tree -/

def step : Bool → ℤ
  | true => 1
  | false => -1

def score : Word → ℤ
  | [] => 0
  | b :: w => score w + step b

def square (w : Word) : ℝ := (score w : ℝ) ^ 2

theorem score_bound (w : Word) : (score w).natAbs ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons b w ih =>
    rw [score, List.length_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ih (by cases b <;> decide))

/-- Penalty at absolute score 0, 1, 2 and above. -/
def penalty (s : ℤ) : ℤ :=
  if s.natAbs ≤ 1 then 2 * (s.natAbs : ℤ)
  else if s.natAbs = 2 then 8 else 6 + 2 * (s.natAbs : ℤ)

theorem penalty_drift (s : ℤ) :
    2 * penalty s ≤ penalty (s + 1) + penalty (s + -1) + 2 := by
  unfold penalty
  split_ifs <;> omega

theorem penalty_square (s : ℤ) : penalty s ≤ 2 * s ^ 2 := by
  rw [← Int.natAbs_pow_two]
  have h : (0 : ℤ) ≤ s.natAbs := Int.ofNat_nonneg _
  unfold penalty
  split_ifs with h₁ h₂
  · have he : s.natAbs = 0 ∨ s.natAbs = 1 := by omega
    rcases he with he | he <;> rw [he] <;> norm_num
  · rw [h₂]
    norm_num
  · have hs : (3 : ℤ) ≤ s.natAbs := by omega
    nlinarith

def value (w : Word) : ℤ :=
  if w.length = 0 then 0 else if w.length = 1 then 3
  else 6 + 2 * (w.length : ℤ) - penalty (score w)

theorem value_nonneg (w : Word) : 0 ≤ value w := by
  have h := score_bound w
  unfold value penalty
  split_ifs <;> omega

theorem value_drift (w : Word) :
    value (true :: w) + value (false :: w) ≤ 2 * (value w + 3) := by
  match w with
  | [] => decide
  | [true] => decide
  | [false] => decide
  | a :: b :: v =>
    have h := penalty_drift (score (a :: b :: v))
    simp only [value, List.length_cons, Nat.succ_ne_zero, Nat.add_one_ne_zero,
      Nat.cast_succ, score, step] at h ⊢
    split_ifs <;> omega

def reward (w : Word) : ℝ := 6 + 2 * time w - 2 * square w

theorem stop_bound (hp : Legal p) (he : Exact p) (w : Word) :
    p.yes w * reward w ≤ p.yes w * (value w : ℝ) := by
  by_cases h : w.length < 2
  · rw [no_early_yes hp he w h, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ (hp.yes w)
  have hs : (penalty (score w) : ℝ) ≤ 2 * (score w : ℝ) ^ 2 := by
    exact_mod_cast penalty_square (score w)
  rw [value, if_neg (by omega), if_neg (by omega)]
  unfold reward time square
  push_cast
  linarith

private theorem combine_node {x y q a b l m v s t i : ℝ}
    (left : a ≤ q * s + 3 * l) (right : b ≤ q * t + 3 * m)
    (drift : q * (s + t) ≤ q * (2 * (v + 3)))
    (split : (y + q) * v ≤ i * v) (stop : x ≤ y * v) :
    x + 1/2 * a + (1 - 1/2) * b ≤ i * v + 3 * (q + 1/2 * l + (1 - 1/2) * m) := by
  linarith

private theorem budget_aux (hp : Legal p) (he : Exact p) (d : ℕ) (w : Word) :
    treeSum (1/2) (fun v => p.yes v * reward v) d w ≤
      incoming p w * (value w : ℝ) + 3 * treeSum (1/2) p.ask d w := by
  have hv : (0 : ℝ) ≤ value w := by exact_mod_cast value_nonneg w
  induction d generalizing w with
  | zero =>
    simp only [treeSum, mul_zero, add_zero]
    exact mul_nonneg (hp.arrival w) hv
  | succ d ih =>
    have a := ih (true :: w) (by exact_mod_cast value_nonneg _)
    have b := ih (false :: w) (by exact_mod_cast value_nonneg _)
    simp only [incoming] at a b
    have drift : (value (true :: w) : ℝ) + value (false :: w) ≤
        2 * ((value w : ℝ) + 3) := by exact_mod_cast value_drift w
    have c := mul_le_mul_of_nonneg_left drift (hp.ask w)
    have e := mul_le_mul_of_nonneg_right (hp.split w) hv
    rw [treeSum, treeSum]
    exact combine_node a b c e (stop_bound hp he w)

theorem fair_budget (hp : Legal p) (he : Exact p) (d : ℕ) :
    mean p reward d ≤ 3 * cost p d := by
  simpa only [mean, cost, show value [] = 0 by rfl, Int.cast_zero, mul_zero, zero_add]
    using budget_aux hp he d []

/-! ## A nonnegative second difference, word by word -/

/-- Likelihood relative to the fair coin at t = (1 + u) / 2. -/
def like (u : ℝ) : Word → ℝ
  | [] => 1
  | b :: w => (1 + (step b : ℝ) * u) * like u w

private theorem counts (w : Word) :
    ∃ a b : ℕ, w.length = a + b ∧ ∀ u, like u w = (1 + u)^a * (1 - u)^b := by
  induction w with
  | nil => exact ⟨0, 0, rfl, by simp [like]⟩
  | cons x w ih =>
    obtain ⟨a, b, hn, h⟩ := ih
    cases x with
    | false =>
      refine ⟨a, b + 1, by rw [List.length_cons, hn, Nat.add_assoc], ?_⟩
      intro u
      simp only [like, step, h, pow_succ, Int.cast_neg, Int.cast_one]
      ring
    | true =>
      refine ⟨a + 1, b, by rw [List.length_cons, hn]; omega, ?_⟩
      intro u
      simp only [like, step, h, pow_succ, Int.cast_one]
      ring

/-- Pair opposite outcomes first, then use Bernoulli's inequality on the
remaining power and on the paired factor. -/
private theorem paired {u : ℝ} (lo : -1 ≤ u) (hi : u ≤ 1) (m k : ℕ) :
    2 - ((m : ℝ) + (m + k : ℕ)) * u^2 ≤
      (1 + u)^m * (1 - u)^(m+k) + (1 - u)^m * (1 + u)^(m+k) := by
  have h : 0 ≤ 1 - u^2 := by nlinarith
  have h₁ := one_add_mul_le_pow (a := u) (by linarith) k
  have h₂ := one_add_mul_le_pow (a := -u) (by linarith) k
  have h₃ := one_add_mul_le_pow (a := -(u^2)) (by linarith) m
  rw [← sub_eq_add_neg] at h₂ h₃
  have hk : 2 ≤ (1 - u)^k + (1 + u)^k := by linarith only [h₁, h₂]
  calc
    _ ≤ (1 - u^2)^m * 2 := by
      push_cast
      nlinarith only [h₃, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg u)]
    _ ≤ (1 - u^2)^m * ((1 - u)^k + (1 + u)^k) :=
      mul_le_mul_of_nonneg_left hk (pow_nonneg h m)
    _ = _ := by
      rw [show 1 - u^2 = (1 + u) * (1 - u) by ring, mul_pow, pow_add, pow_add]
      ring

theorem like_lower (w : Word) {u : ℝ} (lo : -1 ≤ u) (hi : u ≤ 1) :
    2 - time w * u^2 ≤ like u w + like (-u) w := by
  obtain ⟨a, b, hn, h⟩ := counts w
  rw [time, hn, Nat.cast_add, h, h, ← sub_eq_add_neg, sub_neg_eq_add]
  rcases le_total a b with hab | hba
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact paired lo hi a k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [add_comm ((↑(b + k : ℕ)) : ℝ), mul_comm ((1 + u)^(b+k)),
      mul_comm ((1 - u)^(b+k)), add_comm (_ * _) (_ * _)]
    exact paired lo hi b k

/-- Polynomial remainder after removing the constant and linear terms.
Defined at zero too, so no interchange with an infinite sum is needed. -/
def rest (u : ℝ) : Word → ℝ
  | [] => 0
  | b :: w => (1 + (step b : ℝ) * u) * rest u w + (step b : ℝ) * (score w : ℝ)

theorem like_expand (w : Word) (u : ℝ) :
    like u w = 1 + (score w : ℝ) * u + u^2 * rest u w := by
  induction w with
  | nil => simp [like, score, rest]
  | cons b w ih =>
    rw [like, ih, score, rest, Int.cast_add]
    ring

theorem rest_zero (w : Word) : 2 * rest 0 w = square w - time w := by
  induction w with
  | nil => simp [rest, square, score, time]
  | cons b w ih =>
    cases b <;>
      simp only [rest, step, square, score, time, List.length_cons, Int.cast_add,
        Int.cast_one, Int.cast_neg, Nat.cast_succ] at ih ⊢ <;> linarith

theorem rest_continuous (w : Word) : Continuous (fun u => rest u w) := by
  induction w with
  | nil => exact continuous_const
  | cons b w ih =>
    simp only [rest]
    exact ((continuous_const.add (continuous_const.mul continuous_id)).mul ih).add continuous_const

def gap (u : ℝ) (w : Word) : ℝ := time w + rest u w + rest (-u) w

theorem gap_id (w : Word) (u : ℝ) :
    u^2 * (gap u w - time w) = like u w + like (-u) w - 2 := by
  rw [gap, like_expand, like_expand]
  ring

theorem gap_zero : gap 0 = square := by
  funext w
  rw [gap, neg_zero]
  linarith only [rest_zero w]

theorem gap_nonneg {u : ℝ} (lo : -1 ≤ u) (hi : u ≤ 1) (w : Word) :
    0 ≤ gap u w := by
  by_cases hu : u = 0
  · rw [hu, gap_zero, square]
    exact sq_nonneg _
  apply (mul_le_mul_left (sq_pos_of_ne_zero hu)).mp
  linarith only [gap_id w u, like_lower w lo hi]

theorem gap_continuous (w : Word) : Continuous (fun u => gap u w) :=
  (continuous_const.add (rest_continuous w)).add ((rest_continuous w).comp continuous_neg)

/-! ## Transport to a biased coin and take limits in order -/

private theorem tree_add (t : ℝ) (d : ℕ) (w : Word) (f g : Word → ℝ) :
    treeSum t (fun v => f v + g v) d w = treeSum t f d w + treeSum t g d w := by
  induction d generalizing w with
  | zero => simp [treeSum]
  | succ d ih => simp only [treeSum, ih]; ring

private theorem tree_sub (t : ℝ) (d : ℕ) (w : Word) (f g : Word → ℝ) :
    treeSum t (fun v => f v - g v) d w = treeSum t f d w - treeSum t g d w := by
  induction d generalizing w with
  | zero => simp [treeSum]
  | succ d ih => simp only [treeSum, ih]; ring

private theorem tree_scale (t : ℝ) (d : ℕ) (w : Word) (c : ℝ) (f : Word → ℝ) :
    treeSum t (fun v => c * f v) d w = c * treeSum t f d w := by
  induction d generalizing w with
  | zero => simp [treeSum]
  | succ d ih => simp only [treeSum, ih]; ring

theorem reweight (f : Word → ℝ) (u : ℝ) (d : ℕ) (w : Word) :
    treeSum (1/2) (fun v => f v * like u v) d w =
      like u w * treeSum ((1 + u)/2) f d w := by
  induction d generalizing w with
  | zero => simp [treeSum]
  | succ d ih =>
    simp only [treeSum, ih, like, step, Int.cast_neg, Int.cast_one]
    ring

theorem transport (p : Policy) (d : ℕ) (u : ℝ) :
    u^2 * (mean p (gap u) d - mean p time d) =
      accept p ((1 + u)/2) d + accept p ((1 + -u)/2) d - 2 * accept p (1/2) d := by
  have point : (fun w => u^2 * (p.yes w * gap u w - p.yes w * time w)) =
      (fun w => p.yes w * like u w + p.yes w * like (-u) w - 2 * p.yes w) := by
    funext w
    rw [← mul_sub, mul_left_comm, gap_id]
    ring
  have eq := congrArg (fun f => treeSum (1/2) f d []) point
  simp only [tree_scale, tree_sub, tree_add, reweight, like, one_mul] at eq
  exact eq

private theorem tree_cont (f : ℝ → Word → ℝ) (hf : ∀ w, Continuous (fun u => f u w))
    (d : ℕ) (w : Word) : Continuous (fun u => treeSum (1/2) (f u) d w) := by
  induction d generalizing w with
  | zero => exact continuous_const
  | succ d ih =>
    simp only [treeSum]
    exact ((hf w).add (continuous_const.mul (ih _))).add (continuous_const.mul (ih _))

theorem gap_mean_cont (p : Policy) (d : ℕ) : Continuous (fun u => mean p (gap u) d) :=
  tree_cont (fun u w => p.yes w * gap u w)
    (fun w => continuous_const.mul (gap_continuous w)) d []

/-- For nonzero bias, compare a fixed prefix against all longer prefixes,
then send the longer horizon to infinity using exactness at three inputs. -/
theorem gap_bound (hp : Legal p) (he : Exact p) {B : ℝ}
    (hb : ∀ m, mean p time m ≤ B) (d : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    mean p (gap u) d + 1 ≤ B := by
  have h₁ := he ((1 + u)/2) (by linarith) (by linarith)
  have h₂ := he ((1 + -u)/2) (by linarith) (by linarith)
  have hf := he (1/2) (by norm_num) (by norm_num)
  have lim := (h₁.add h₂).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hf)
  have h : u^2 * (mean p (gap u) d - B) ≤
      2 * ((1 + u)/2) * (1 - (1 + u)/2) +
      2 * ((1 + -u)/2) * (1 - (1 + -u)/2) - 2 * (2 * (1/2) * (1 - 1/2)) := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop d] with m hm
    rw [← transport]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (mean_mono hp (gap_nonneg (by linarith) hu'.le) hm) (hb m)) (sq_nonneg _)
  apply (mul_le_mul_left (sq_pos_of_ne_zero hu.ne')).mp
  linarith only [h]

private theorem small_bias : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u ∧ u < 1 := by
  have hs : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < 1 :=
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ u in 𝓝 (0 : ℝ), u < 1).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hs] with u hu hu'
  exact ⟨hu, hu'⟩

/-- One-sided second moment inequality. Only the *fixed* prefix is taken
to zero bias, even when there is no common stopping horizon. -/
theorem moment_prefix (hp : Legal p) (he : Exact p) {B : ℝ}
    (hb : ∀ m, mean p time m ≤ B) (d : ℕ) : mean p square d + 1 ≤ B := by
  have h : Tendsto (fun u => mean p (gap u) d + 1) (𝓝[>] (0 : ℝ))
      (𝓝 (mean p (gap 0) d + 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (((gap_mean_cont p d).add continuous_const).tendsto 0)
  rw [gap_zero] at h
  apply le_of_tendsto h
  exact small_bias.mono fun _ hu => gap_bound hp he hb d hu.1 hu.2

/-! ## A sharp bound without a depth cutoff -/

theorem reward_identity (p : Policy) (d : ℕ) :
    mean p reward d =
      6 * accept p (1/2) d + 2 * mean p time d - 2 * mean p square d := by
  have point : (fun w => p.yes w * reward w) =
      (fun w => 6 * p.yes w + 2 * (p.yes w * time w) - 2 * (p.yes w * square w)) := by
    funext w
    unfold reward
    ring
  unfold mean accept
  rw [point]
  simp only [tree_scale, tree_sub, tree_add]

/-- Finite fair price implies existence of both restricted moments.
The second one is controlled by the first, with a unit gap. -/
theorem moment (hp : Legal p) (he : Exact p) {C : ℝ} (hc : PriceAtMost p C) :
    ∃ B S : ℝ, Tendsto (mean p time) atTop (𝓝 B) ∧
      Tendsto (mean p square) atTop (𝓝 S) ∧ S + 1 ≤ B := by
  have hm : Monotone (mean p time) := mean_mono hp (fun _ => Nat.cast_nonneg _)
  have hb : BddAbove (Set.range (mean p time)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact (time_le_cost hp d).trans (hc d)
  let B := ⨆ d, mean p time d
  have bound := moment_prefix hp he (B := B) (fun d => le_ciSup hb d)
  have sm : Monotone (mean p square) := mean_mono hp (fun _ => sq_nonneg _)
  have sb : BddAbove (Set.range (mean p square)) := by
    refine ⟨B - 1, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact le_sub_iff_add_le.mpr (bound d)
  refine ⟨B, _, tendsto_atTop_ciSup hm hb, tendsto_atTop_ciSup sm sb, ?_⟩
  exact le_sub_iff_add_le.mp (ciSup_le fun d => le_sub_iff_add_le.mpr (bound d))

/-- Every upper bound on the truncated expected costs is at least 5/3.
No termination assumption and no uniform integrability assumption. -/
theorem lower (hp : Legal p) (he : Exact p) {C : ℝ} (hc : PriceAtMost p C) :
    5/3 ≤ C := by
  obtain ⟨B, S, ht, hs, hgap⟩ := moment hp he hc
  have hf := he (1/2) (by norm_num) (by norm_num)
  have hlim := (((tendsto_const_nhds (x := (6 : ℝ))).mul hf).add
    ((tendsto_const_nhds (x := (2 : ℝ))).mul ht)).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul hs)
  have h : 6 * (2 * (1/2) * (1 - 1/2)) + 2 * B - 2 * S ≤ 3 * C := by
    apply le_of_tendsto' hlim
    intro d
    rw [← reward_identity]
    exact (fair_budget hp he d).trans (mul_le_mul_of_nonneg_left (hc d) (by norm_num))
  linarith only [h, hgap]

theorem lower_of_limit (hp : Legal p) (he : Exact p) {C : ℝ}
    (hc : Tendsto (cost p) atTop (𝓝 C)) : 5/3 ≤ C := by
  apply lower hp he
  intro d
  apply ge_of_tendsto hc
  exact (eventually_ge_atTop d).mono fun _ h =>
    tree_mono (by norm_num) (by norm_num) hp.ask [] h

/-! ## Finite depth, both output laws, and equality of moments -/

/-- Private mass returning zero at this word. -/
def no (p : Policy) (w : Word) := incoming p w - p.yes w - p.ask w

def reject (p : Policy) (t : ℝ) (d : ℕ) := treeSum t (no p) d []

/-- The two unconditional return probabilities converge to masses adding
to one at each input, expressing pointwise almost sure termination. -/
def Simulates (p : Policy) : Prop :=
  Exact p ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    Tendsto (reject p t) atTop (𝓝 (1 - 2 * t * (1 - t)))

def Capped (p : Policy) (N : ℕ) : Prop := ∀ w : Word, N ≤ w.length → p.ask w = 0

def FiniteExact (p : Policy) (N : ℕ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → accept p t (N + 1) = 2 * t * (1 - t)

variable {N : ℕ}

theorem finite_moment (he : FiniteExact p N) :
    mean p time (N + 1) = mean p square (N + 1) + 1 := by
  have h : Tendsto (fun u => mean p (gap u) (N + 1) + 1) (𝓝[>] (0 : ℝ))
      (𝓝 (mean p (gap 0) (N + 1) + 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (((gap_mean_cont p (N + 1)).add continuous_const).tendsto 0)
  rw [gap_zero] at h
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h
  filter_upwards [small_bias] with u hu
  obtain ⟨hu, hu'⟩ := hu
  have eq := transport p (N+1) u
  rw [he _ (by linarith) (by linarith), he _ (by linarith) (by linarith),
    he _ (by norm_num) (by norm_num)] at eq
  apply mul_left_cancel₀ (sq_pos_of_ne_zero hu.ne').ne'
  linarith only [eq]

private theorem tree_zero (t : ℝ) (f : Word → ℝ) (d : ℕ) (w : Word)
    (hf : ∀ v : Word, w.length ≤ v.length → f v = 0) : treeSum t f d w = 0 := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    have h (b : Bool) := ih (b :: w) (fun v h => hf v ((Nat.le_succ _).trans h))
    simp [treeSum, h, hf w le_rfl]

private theorem tree_stable (t : ℝ) (f : Word → ℝ) (n d : ℕ) (w : Word)
    (hd : n ≤ d) (hf : ∀ v : Word, w.length + n ≤ v.length → f v = 0) :
    treeSum t f d w = treeSum t f n w := by
  induction n generalizing d w with
  | zero => exact tree_zero t f d w hf
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      have h (b : Bool) := ih d (b :: w) (by omega) (fun v hv =>
        hf v (by rw [List.length_cons] at hv; omega))
      simp only [treeSum, h]

theorem cost_stable (hn : Capped p N) {d : ℕ} (hd : N ≤ d) :
    cost p d = cost p N :=
  tree_stable _ _ _ _ [] hd (by simpa using hn)

theorem accept_stable (hp : Legal p) (hn : Capped p N) (t : ℝ) {d : ℕ}
    (hd : N + 1 ≤ d) : accept p t d = accept p t (N + 1) := by
  apply tree_stable _ _ _ _ [] hd
  intro v hv
  cases v with
  | nil => simp at hv
  | cons b w =>
    have h := hp.split (b :: w)
    simp only [List.length_nil, zero_add, List.length_cons] at hv
    simp only [incoming, hn w (by omega)] at h
    linarith only [h, hp.yes (b :: w), hp.ask (b :: w)]

private theorem mass_aux (p : Policy) (t : ℝ) (n : ℕ) (w : Word)
    (h : ∀ v : Word, w.length + n ≤ v.length → p.ask v = 0) :
    treeSum t p.yes (n+1) w + treeSum t (no p) (n+1) w = incoming p w := by
  induction n generalizing w with
  | zero =>
    simp only [treeSum, no, h w le_rfl]
    ring
  | succ n ih =>
    have hc (b : Bool) := ih (b :: w) (fun v hv =>
      h v (by rw [List.length_cons] at hv; omega))
    have a := hc true
    have b := hc false
    rw [incoming] at a b
    rw [treeSum, treeSum.eq_2 t (no p), no]
    rw [show treeSum t (no p) (n+1) (true :: w) =
      p.ask w - treeSum t p.yes (n+1) (true :: w) by linarith only [a],
      show treeSum t (no p) (n+1) (false :: w) =
      p.ask w - treeSum t p.yes (n+1) (false :: w) by linarith only [b]]
    ring

theorem finite_simulates (hp : Legal p) (hn : Capped p N) (he : FiniteExact p N) :
    Simulates p := by
  constructor
  · intro t ht ht'
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (N + 1)] with d hd
    exact ((accept_stable hp hn t hd).trans (he t ht ht')).symm
  · intro t ht ht'
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (N + 1)] with d hd
    cases d with
    | zero => omega
    | succ d =>
      have h : accept p t (d + 1) + reject p t (d + 1) = 1 :=
        mass_aux p t d [] (fun v hv => hn v (by simp at hv; omega))
      rw [accept_stable hp hn t hd, he t ht ht'] at h
      linarith

/-- At most N flips, with arbitrary splitting of private probability mass. -/
theorem finite_lower (hp : Legal p) (hn : Capped p N) (he : FiniteExact p N) :
    5/3 ≤ cost p N := by
  have h := fair_budget hp (finite_simulates hp hn he).1 (N+1)
  rw [reward_identity, he _ (by norm_num) (by norm_num), finite_moment he,
    cost_stable hn (Nat.le_succ N)] at h
  linarith only [h]

/-! ## The matching policy -/

/-- One third of the tape returns zero at the root. The other two thirds
stop at the first change or the third toss, whichever comes first. -/
def firstChange : Policy where
  yes
    | [b, a] => if b = a then 0 else 2/3
    | [c, b, a] => if b = a ∧ c ≠ b then 2/3 else 0
    | _ => 0
  ask
    | [] | [_] => 2/3
    | [b, a] => if b = a then 2/3 else 0
    | _ => 0

theorem firstChange_legal : Legal firstChange := by
  have all (w : Word) :
      0 ≤ firstChange.yes w ∧ 0 ≤ firstChange.ask w ∧
      firstChange.yes w + firstChange.ask w ≤ incoming firstChange w := by
    match w with
    | [] => norm_num [firstChange, incoming]
    | [_] => norm_num [firstChange, incoming]
    | [b, a] => by_cases h : b = a <;> norm_num [firstChange, incoming, h]
    | [c, b, a] =>
      by_cases h : b = a
      · subst b
        by_cases k : c = a <;> norm_num [firstChange, incoming, k]
      · norm_num [firstChange, incoming, h]
    | _ :: _ :: _ :: _ :: _ => norm_num [firstChange, incoming]
  exact ⟨fun w => (all w).1, fun w => (all w).2.1, fun w => (all w).2.2⟩

theorem firstChange_capped : Capped firstChange 3 := by
  intro w hw
  match w with
  | [] | [_] | [_, _] => simp at hw
  | _ :: _ :: _ :: _ => rfl

theorem firstChange_exact : FiniteExact firstChange 3 := by
  intro t _ _
  norm_num [accept, treeSum, firstChange]
  ring

theorem firstChange_simulates : Simulates firstChange :=
  finite_simulates firstChange_legal firstChange_capped firstChange_exact

theorem firstChange_cost : cost firstChange 3 = 5/3 := by
  norm_num [cost, treeSum, firstChange]

theorem firstChange_limit : Tendsto (cost firstChange) atTop (𝓝 (5/3)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 3] with d hd
  exact ((cost_stable firstChange_capped hd).trans firstChange_cost).symm

/-- Exact minimum of fair mean flips for pointwise terminating simulators. -/
theorem optimal : IsLeast {C : ℝ | ∃ p : Policy,
    Legal p ∧ Simulates p ∧ Tendsto (cost p) atTop (𝓝 C)} (5/3) := by
  refine ⟨⟨firstChange, firstChange_legal, firstChange_simulates, firstChange_limit⟩, ?_⟩
  rintro C ⟨p, hp, hs, hc⟩
  exact lower_of_limit hp hs.1 hc

/-! ## From an arbitrary private probability space to the tree -/

open MeasureTheory

inductive Action where
  | yes | no | ask
  deriving DecidableEq

/-- After fixing all private randomness, the action at a history is deterministic.
In particular it cannot inspect the unknown bias. -/
structure Rule (Ω : Type*) [MeasurableSpace Ω] where
  act : Word → Ω → Action
  meas : ∀ w a, MeasurableSet {ω | act w ω = a}

namespace Rule

variable {Ω : Type*} [MeasurableSpace Ω] (r : Rule Ω) (μ : Measure Ω)

/-- Expected count of a given action on the next d nodes, conditional on
the private tape. For yes this counts a return, for ask it counts flips. -/
def run (t : ℝ) (a : Action) : ℕ → Word → Ω → ℝ
  | 0, _, _ => 0
  | d+1, w, ω =>
    (if r.act w ω = a then 1 else 0) +
      if r.act w ω = .ask then
        t * run t a d (true :: w) ω + (1-t) * run t a d (false :: w) ω
      else 0

def reached : Word → Set Ω
  | [] => Set.univ
  | _ :: w => reached w ∩ {ω | r.act w ω = .ask}

def event (w : Word) (a : Action) := r.reached w ∩ {ω | r.act w ω = a}

theorem reached_meas (w : Word) : MeasurableSet (r.reached w) := by
  induction w with
  | nil => exact MeasurableSet.univ
  | cons _ w ih => exact ih.inter (r.meas w .ask)

theorem event_meas (w : Word) (a : Action) : MeasurableSet (r.event w a) :=
  (r.reached_meas w).inter (r.meas w a)

def policy : Policy where
  yes w := (μ (r.event w .yes)).toReal
  ask w := (μ (r.event w .ask)).toReal

variable [IsProbabilityMeasure μ]

theorem incoming_eq (w : Word) :
    incoming (r.policy μ) w = (μ (r.reached w)).toReal := by
  cases w with
  | nil => simp [incoming, reached, measure_univ]
  | cons => rfl

theorem legal : Legal (r.policy μ) := by
  refine ⟨fun _ => ENNReal.toReal_nonneg, fun _ => ENNReal.toReal_nonneg, ?_⟩
  intro w
  have disj : Disjoint (r.event w .yes) (r.event w .ask) := by
    apply Set.disjoint_left.mpr
    intro ω h k
    exact Action.noConfusion (h.2.symm.trans k.2)
  have sub : r.event w .yes ∪ r.event w .ask ⊆ r.reached w := by
    rintro ω (h | h) <;> exact h.1
  rw [incoming_eq]
  simp only [policy]
  rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
    ← measure_union disj (r.event_meas w .ask)]
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono sub)

private theorem unfold_run (t : ℝ) (a : Action) (d : ℕ) (w : Word) (ω : Ω) :
    treeSum t (fun v => (r.event v a).indicator (fun _ => (1:ℝ)) ω) d w =
      (r.reached w).indicator (r.run t a d w) ω := by
  classical
  induction d generalizing w with
  | zero => simp [treeSum, Set.indicator, run]
  | succ d ih =>
    rw [treeSum, ih, ih]
    by_cases h : ω ∈ r.reached w
    · by_cases k : r.act w ω = .ask <;>
        simp [Set.indicator, event, reached, h, k, run, add_assoc]
    · simp [Set.indicator, event, reached, h]

private theorem integrate_tree (t : ℝ) (a : Action) (d : ℕ) (w : Word) :
    let f := fun ω => treeSum t (fun v => (r.event v a).indicator (fun _ => (1:ℝ)) ω) d w
    Integrable f μ ∧ (∫ ω, f ω ∂μ) =
      treeSum t (fun v => (μ (r.event v a)).toReal) d w := by
  induction d generalizing w with
  | zero => exact ⟨integrable_const 0, integral_zero _ _⟩
  | succ d ih =>
    obtain ⟨hi, ei⟩ := ih (true :: w)
    obtain ⟨hj, ej⟩ := ih (false :: w)
    have h₀ := (integrable_const (μ := μ) (1:ℝ)).indicator (r.event_meas w a)
    have h₁ := hi.const_mul t
    have h₂ := hj.const_mul (1 - t)
    refine ⟨(h₀.add h₁).add h₂, ?_⟩
    simp only [treeSum]
    erw [integral_add (h₀.add h₁) h₂, integral_add h₀ h₁, integral_mul_left,
      integral_mul_left, ei, ej, integral_indicator_const _ (r.event_meas w a), smul_eq_mul,
      mul_one]

/-- Integrate the deterministic execution directly over the tape.
All sums here are finite, even for rules without a depth bound. -/
theorem run_mean (t : ℝ) (a : Action) (d : ℕ) :
    Integrable (r.run t a d []) μ ∧
    (∫ ω, r.run t a d [] ω ∂μ) = treeSum t (fun v => (μ (r.event v a)).toReal) d [] := by
  simpa only [unfold_run, reached, Set.indicator_univ] using r.integrate_tree μ t a d []

theorem no_eq (w : Word) : (μ (r.event w .no)).toReal = no (r.policy μ) w := by
  have disj {a b : Action} (h : a ≠ b) : Disjoint (r.event w a) (r.event w b) :=
    Set.disjoint_left.mpr fun _ hw hk => h (hw.2.symm.trans hk.2)
  have h : r.reached w = r.event w .yes ∪ r.event w .ask ∪ r.event w .no := by
    ext ω
    simp only [event, Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
    cases r.act w ω <;> simp
  have hd : Disjoint (r.event w .yes ∪ r.event w .ask) (r.event w .no) :=
    Set.disjoint_union_left.mpr ⟨disj (by decide), disj (by decide)⟩
  have hd' : Disjoint (r.event w .yes) (r.event w .ask) := disj (by decide)
  rw [no, incoming_eq, h, measure_union hd (r.event_meas w .no),
    ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
    measure_union hd' (r.event_meas w .ask),
    ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  simp only [policy]
  ring

def average (t : ℝ) (a : Action) (d : ℕ) := ∫ ω, r.run t a d [] ω ∂μ

theorem yes_average (t : ℝ) : r.average μ t .yes = accept (r.policy μ) t :=
  funext fun d => (r.run_mean μ t .yes d).2

theorem ask_average : r.average μ (1/2) .ask = cost (r.policy μ) :=
  funext fun d => (r.run_mean μ (1/2) .ask d).2

theorem no_average (t : ℝ) : r.average μ t .no = reject (r.policy μ) t := by
  funext d
  unfold average reject
  rw [(r.run_mean μ t .no d).2]
  simp only [r.no_eq μ]

/-- No cutoff is shared across tapes or required across biases. -/
def Correct : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    Tendsto (r.average μ t .yes) atTop (𝓝 (2*t*(1-t))) ∧
    Tendsto (r.average μ t .no) atTop (𝓝 (1 - 2*t*(1-t)))

theorem correct_iff : r.Correct μ ↔ Simulates (r.policy μ) := by
  simp only [Correct, yes_average, no_average, Simulates, Exact, forall_and]

theorem tape_lower (he : r.Correct μ) {C : ℝ}
    (hc : Tendsto (r.average μ (1/2) .ask) atTop (𝓝 C)) : 5/3 ≤ C := by
  rw [ask_average] at hc
  exact lower_of_limit (r.legal μ) ((r.correct_iff μ).mp he).1 hc

end Rule

/-! ## Realizability by one private uniform variable -/

def uniform : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance uniform_probability : IsProbabilityMeasure uniform where
  measure_univ := by
    rw [uniform, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

theorem Legal.incoming_le (hp : Legal p) (w : Word) : incoming p w ≤ 1 := by
  induction w with
  | nil => exact le_rfl
  | cons _ w ih =>
    change p.ask w ≤ 1
    linarith only [hp.yes w, hp.split w, ih]

/-- The continuing tapes form a nested interval along each branch. -/
def choose (p : Policy) (w : Word) (x : ℝ) : Action :=
  if x < p.ask w then .ask else if x < p.ask w + p.yes w then .yes else .no

theorem choose_ask (p : Policy) (w : Word) :
    {x | choose p w x = .ask} = Set.Iio (p.ask w) := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_Iio, choose]
  split_ifs <;> simp_all

theorem choose_yes (p : Policy) (w : Word) :
    {x | choose p w x = .yes} = Set.Ico (p.ask w) (p.ask w + p.yes w) := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_Ico, choose]
  split_ifs <;> simp_all [not_lt]

def realize (p : Policy) : Rule ℝ where
  act := choose p
  meas := by
    intro w a
    cases a with
    | ask => rw [choose_ask]; exact measurableSet_Iio
    | yes => rw [choose_yes]; exact measurableSet_Ico
    | no =>
      have h : {x | choose p w x = .no} =
          Set.Ici (p.ask w) ∩ Set.Ici (p.ask w + p.yes w) := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Ici, choose]
        split_ifs <;> simp_all [not_lt]
      rw [h]
      exact measurableSet_Ici.inter measurableSet_Ici

private theorem reached_lt (hp : Legal p) (w : Word) {x : ℝ} (hx : x < incoming p w) :
    x ∈ (realize p).reached w := by
  induction w with
  | nil => exact Set.mem_univ x
  | cons _ w ih =>
    change x < p.ask w at hx
    exact ⟨ih (by linarith only [hx, hp.split w, hp.yes w]), if_pos hx⟩

theorem realize_ask (hp : Legal p) (w : Word) :
    ((realize p).policy uniform).ask w = p.ask w := by
  have ha : p.ask w ≤ incoming p w := by linarith only [hp.split w, hp.yes w]
  have h : (realize p).event w .ask ∩ Set.Ico 0 1 = Set.Ico 0 (p.ask w) := by
    change ((realize p).reached w ∩ {x | choose p w x = .ask}) ∩ _ = _
    rw [choose_ask]
    ext x
    constructor
    · rintro ⟨⟨_, hx⟩, h₀, _⟩
      exact ⟨h₀, hx⟩
    · rintro ⟨h₀, hx⟩
      exact ⟨⟨reached_lt hp w (hx.trans_le ha), hx⟩, h₀, hx.trans_le (ha.trans (hp.incoming_le w))⟩
  change (uniform ((realize p).event w .ask)).toReal = _
  rw [uniform, Measure.restrict_apply ((realize p).event_meas _ _), h, Real.volume_Ico,
    sub_zero, ENNReal.toReal_ofReal (hp.ask w)]

theorem realize_yes (hp : Legal p) (w : Word) :
    ((realize p).policy uniform).yes w = p.yes w := by
  have ha : p.ask w + p.yes w ≤ incoming p w := by rw [add_comm]; exact hp.split w
  have h : (realize p).event w .yes ∩ Set.Ico 0 1 =
      Set.Ico (p.ask w) (p.ask w + p.yes w) := by
    change ((realize p).reached w ∩ {x | choose p w x = .yes}) ∩ _ = _
    rw [choose_yes]
    ext x
    constructor
    · exact fun h => h.1.2
    · rintro ⟨h₀, hx⟩
      exact ⟨⟨reached_lt hp w (hx.trans_le ha), h₀, hx⟩, (hp.ask w).trans h₀,
        hx.trans_le (ha.trans (hp.incoming_le w))⟩
  change (uniform ((realize p).event w .yes)).toReal = _
  rw [uniform, Measure.restrict_apply ((realize p).event_meas _ _), h, Real.volume_Ico,
    add_sub_cancel_left, ENNReal.toReal_ofReal (hp.yes w)]

theorem realize_policy (hp : Legal p) : (realize p).policy uniform = p := by
  have ha := funext (realize_ask hp)
  have hy := funext (realize_yes hp)
  cases p
  exact congrArg₂ Policy.mk hy ha

theorem tape_sharp :
    (realize firstChange).Correct uniform ∧
    Tendsto ((realize firstChange).average uniform (1/2) .ask) atTop (𝓝 (5/3)) := by
  rw [Rule.correct_iff, Rule.ask_average, realize_policy firstChange_legal]
  exact ⟨firstChange_simulates, firstChange_limit⟩

/-! ## A falsification test for replacing exactness by three samples -/

/-- With probability 4/7, wait for a change up to four flips. -/
private def four : Policy where
  yes
    | [b, a] => if b = a then 0 else 4/7
    | [c, b, a] => if b = a ∧ c ≠ b then 4/7 else 0
    | [d, c, b, a] => if b = a ∧ c = b ∧ d ≠ c then 4/7 else 0
    | _ => 0
  ask
    | [] | [_] => 4/7
    | [b, a] => if b = a then 4/7 else 0
    | [c, b, a] => if b = a ∧ c = b then 4/7 else 0
    | _ => 0

private theorem four_legal : Legal four := by
  have all (w : Word) :
      0 ≤ four.yes w ∧ 0 ≤ four.ask w ∧ four.yes w + four.ask w ≤ incoming four w := by
    match w with
    | [] | [_] => norm_num [four, incoming]
    | [b, a] => by_cases h : b = a <;> norm_num [four, incoming, h]
    | [c, b, a] | [_, c, b, a] =>
      simp only [four, incoming]
      split_ifs <;> first | norm_num; done | tauto
    | _ :: _ :: _ :: _ :: _ :: _ => norm_num [four, incoming]
  exact ⟨fun w => (all w).1, fun w => (all w).2.1, fun w => (all w).2.2⟩

/-- The endpoints and the fair input alone cannot certify the price.
Both output masses agree there. A fourth test at 1/4 exposes the error. -/
theorem three_points_insufficient :
    ∃ p : Policy, Legal p ∧ Capped p 4 ∧
      (∀ t : ℝ, t = 0 ∨ t = 1/2 ∨ t = 1 →
        accept p t 5 = 2*t*(1-t) ∧ reject p t 5 = 1 - 2*t*(1-t)) ∧
      accept p (1/4) 5 ≠ 2*(1/4)*(1-1/4) ∧ cost p 4 = 11/7 ∧ cost p 4 < 5/3 := by
  have cap : Capped four 4 := by
    intro w hw
    match w with
    | [] | [_] | [_, _] | [_, _, _] => simp at hw
    | _ :: _ :: _ :: _ :: _ => rfl
  have law (t : ℝ) : accept four t 5 = 4/7 * (1 - t^4 - (1-t)^4) := by
    norm_num [accept, treeSum, four]
    ring
  have bill : cost four 4 = 11/7 := by norm_num [cost, treeSum, four]
  refine ⟨four, four_legal, cap, ?_, ?_, bill, by rw [bill]; norm_num⟩
  · intro t ht
    have h : accept four t 5 = 2*t*(1-t) := by
      rw [law]
      rcases ht with rfl | rfl | rfl <;> norm_num
    have m : accept four t 5 + reject four t 5 = 1 :=
      mass_aux four t 4 [] (by simpa using cap)
    exact ⟨h, by linarith only [m, h]⟩
  · rw [law]
    norm_num

#print axioms FairPair.three_points_insufficient
#print axioms FairPair.Rule.run_mean
#print axioms FairPair.Rule.tape_lower
#print axioms FairPair.realize_policy
#print axioms FairPair.tape_sharp
#print axioms FairPair.finite_moment
#print axioms FairPair.finite_lower
#print axioms FairPair.moment
#print axioms FairPair.lower
#print axioms FairPair.lower_of_limit
#print axioms FairPair.firstChange_simulates
#print axioms FairPair.firstChange_limit
#print axioms FairPair.optimal

end
end FairPair
