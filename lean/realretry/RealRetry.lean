import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree one with a cached private value

The probability space for each finite prefix is explicit. A stage contributes
only on prefixes that have continued at every earlier draw. All sums over the
unbounded number of stages are proved with `HasSum`.
-/

noncomputable section

namespace RealRetry

open Finset

/-- A finite probability law, allowing atoms of mass zero. -/
structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

namespace Law

variable {Ω : Type*} [Fintype Ω] (P : Law Ω)

def mean (w : Ω → ℝ) : ℝ := ∑ x, P.p x * w x

theorem mean_one : P.mean (fun _ => 1) = 1 := by
  simpa [mean] using P.total

theorem mean_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) : 0 ≤ P.mean w :=
  sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (hw x)

theorem mean_complement (w : Ω → ℝ) :
    P.mean (fun x => 1 - w x) = 1 - P.mean w := by
  simp only [mean, mul_sub, mul_one, sum_sub_distrib, P.total]

/-- The chronological prefix consists of n fresh draws and then the current draw.
The factors `keep j` are continuation indicators in the application. -/
def stage (keep : ℕ → Ω → ℝ) (n : ℕ) (w : Ω → ℝ) : ℝ :=
  ∑ xs : Fin n → Ω, ∑ x : Ω,
    ((∏ j : Fin n, P.p (xs j) * keep j.val (xs j)) * P.p x) * w x

theorem stage_factor (keep : ℕ → Ω → ℝ) (n : ℕ) (w : Ω → ℝ) :
    P.stage keep n w = (∏ j : Fin n, P.mean (keep j.val)) * P.mean w := by
  unfold stage mean
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Ω), sum_mul]
  apply sum_congr rfl
  intro xs _
  rw [mul_sum]
  simp only [mul_assoc]

theorem stage_zero (keep : ℕ → Ω → ℝ) (w : Ω → ℝ) :
    P.stage keep 0 w = P.mean w := by
  simp [stage_factor]

end Law

/-- Whether the retry phase has positive entrance probability. -/
def extra (s : ℝ) : ℝ := if s = 0 then 0 else 1

theorem extra_le_one (s : ℝ) : extra s ≤ 1 := by
  unfold extra
  split <;> norm_num

/-- At s = 0 the tail is identically zero, despite a continuation rate of one. -/
theorem tail_sum {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (w : ℝ) :
    HasSum (fun n : ℕ => s * (1 - s) ^ n * w) (extra s * w) := by
  by_cases h : s = 0
  · simpa [h, extra] using (hasSum_zero (α := ℝ) (β := ℕ))
  have hp : 0 < s := lt_of_le_of_ne hs (Ne.symm h)
  have t := hasSum_geometric_of_lt_one (sub_nonneg.mpr hu) (sub_lt_self (1 : ℝ) hp)
  simpa only [sub_sub_cancel, mul_inv_cancel h, extra, if_neg h] using
    (t.mul_left s).mul_right w

/-- The flag is zero (none), positive (some true), or negative (some false). -/
abbrev Flag := Option Bool

def sign : Bool → ℝ
  | true => 1
  | false => -1

/-- The second Boolean is the paid coin result. -/
def coin (θ : ℝ) (b : Bool) (pass : Bool) : ℝ :=
  if pass then (1 + θ * sign b) / 2 else 1 - (1 + θ * sign b) / 2

theorem coin_nonneg {θ : ℝ} (h : |θ| ≤ 1) (b pass : Bool) : 0 ≤ coin θ b pass := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  cases b <;> cases pass <;> simp [coin, sign] <;> linarith

/-- No path means a public miss. A path with no pair means a zero exit.
A pair records the sign and the result of the paid coin. -/
abbrev Draw (Y : Type*) := Option (Y × Option (Bool × Bool))

inductive Action (Y : Type*) where
  | abort
  | emit (y : Y)
  | retry

variable {Y : Type*}

/-- Draw zero is the initial public proposal. Later draws use the cached value. -/
def step : ℕ → Draw Y → Action Y
  | 0, none => .abort
  | 0, some (y, none) => .emit y
  | _ + 1, none => .retry
  | _ + 1, some (_, none) => .retry
  | _, some (y, some (_, true)) => .emit y
  | _, some (_, some (_, false)) => .retry

def keep (n : ℕ) (x : Draw Y) : ℝ :=
  match step n x with
  | .retry => 1
  | _ => 0

def reward (r : Y → ℝ) (n : ℕ) (x : Draw Y) : ℝ :=
  match step n x with
  | .emit y => r y
  | _ => 0

def reads : ℕ → Draw Y → ℕ
  | 0, some (_, some _) => 1
  | _, _ => 0

theorem retry_requires_read (x : Draw Y) (h : step 0 x = .retry) :
    reads 0 x = 1 := by
  match x with
  | none | some (_, none) => contradiction
  | some (_, some _) => rfl

/-- This holds for every tape, including impossible histories. -/
theorem reads_le_one (n : ℕ) (xs : Fin n → Draw Y) :
    ∑ j : Fin n, reads j.val (xs j) ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, reads, sum_const_zero, add_zero]
    match xs 0 with
    | none | some (_, none) | some (_, some _) => simp [reads]

/-- `entrance i y` is the unnormalized measure of the three exits of the
walk on path y. Its total is the public tilt m, its signed flux is g.
The sole capacity constraint is per address and includes public thinning. -/
structure Model (I Y : Type*) [Fintype I] [Fintype Y] where
  μ : Law I
  Q : Law Y
  d : ℝ
  B : ℝ
  hd : 0 ≤ d
  hB : 0 < B
  θ : I → ℝ
  bounded : ∀ i, |θ i| ≤ 1
  m : I → Y → ℝ
  g : I → Y → ℝ
  entrance : I → Y → Flag → ℝ
  positive : ∀ i y j, 0 ≤ entrance i y j
  mass : ∀ i y, ∑ j, entrance i y j = m i y
  flux : ∀ i y, entrance i y (some true) - entrance i y (some false) = g i y
  centered : ∀ i, ∑ y, Q.p y * g i y = 0
  capacity : ∀ i, ∑ y, Q.p y * (d / B) * m i y ≤ 1

namespace Model

variable {I : Type*} [Fintype I] [Fintype Y] (M : Model I Y) (i : I)

def scale (y : Y) := M.Q.p y * (M.d / M.B)
def raw (y : Y) (j : Flag) := M.scale y * M.entrance i y j
def paid (y : Y) (a : Bool) :=
  ∑ b : Bool, M.raw i y (some b) * coin (M.θ i) b a

def miss := 1 - ∑ y, M.scale y * M.m i y

def weight : Draw Y → ℝ
  | none => M.miss i
  | some (y, none) => M.raw i y none
  | some (y, some (b, a)) => M.raw i y (some b) * coin (M.θ i) b a

theorem raw_nonneg (y : Y) (j : Flag) : 0 ≤ M.raw i y j :=
  mul_nonneg (mul_nonneg (M.Q.nonneg y) (div_nonneg M.hd M.hB.le)) (M.positive i y j)

theorem paid_nonneg (y : Y) (a : Bool) : 0 ≤ M.paid i y a :=
  sum_nonneg fun b _ =>
    mul_nonneg (M.raw_nonneg i y (some b)) (coin_nonneg (M.bounded i) b a)

theorem weight_nonneg (x : Draw Y) : 0 ≤ M.weight i x := by
  match x with
  | none => exact sub_nonneg.mpr (M.capacity i)
  | some (y, none) => exact M.raw_nonneg i y none
  | some (y, some (b, a)) =>
    exact mul_nonneg (M.raw_nonneg i y (some b)) (coin_nonneg (M.bounded i) b a)

theorem paid_split (y : Y) :
    M.paid i y true + M.paid i y false =
      M.raw i y (some true) + M.raw i y (some false) := by
  simp only [paid, Fintype.sum_bool, coin, Bool.false_eq_true, if_true, if_false]
  ring

theorem split (y : Y) :
    M.raw i y none + (M.paid i y true + M.paid i y false) = M.scale y * M.m i y := by
  rw [paid_split, ← M.mass i y, Fintype.sum_option, Fintype.sum_bool]
  simp only [raw, mul_add]

theorem net (y : Y) :
    M.paid i y true - M.paid i y false = M.scale y * M.θ i * M.g i y := by
  rw [← M.flux i y]
  simp [paid, Fintype.sum_bool, coin, sign, raw]
  ring

theorem local_density (y : Y) :
    M.raw i y none + M.paid i y true + M.paid i y true =
      M.scale y * (M.m i y + M.θ i * M.g i y) := by
  linarith only [M.split i y, M.net i y]

/-- Integrate only after fixing the address. -/
theorem balance : ∑ y, M.paid i y false = ∑ y, M.paid i y true := by
  symm
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = (M.d / M.B * M.θ i) * ∑ y, M.Q.p y * M.g i y := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      rw [net, scale]
      ring
    _ = 0 := by rw [M.centered i, mul_zero]

/-- Expand a payoff that may distinguish the two signs even after the coin. -/
theorem expand (w : Draw Y → ℝ) :
    ∑ x, M.weight i x * w x =
      M.miss i * w none + ∑ y, (M.raw i y none * w (some (y, none)) +
        ∑ b : Bool, (M.raw i y (some b) * coin (M.θ i) b true * w (some (y, some (b, true))) +
          M.raw i y (some b) * coin (M.θ i) b false * w (some (y, some (b, false))))) := by
  simp only [Draw, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, weight]

theorem weight_total : ∑ x, M.weight i x = 1 := by
  have h := M.expand i (fun _ => 1)
  simp only [mul_one, sum_add_distrib] at h
  have k := congrArg (fun f : Y → ℝ => ∑ y, f y) (funext (M.split i))
  simp only [paid, sum_add_distrib] at k
  rw [h, k]
  exact sub_add_cancel _ _

def draw : Law (Draw Y) := ⟨M.weight i, M.weight_nonneg i, M.weight_total i⟩

def success := ∑ y, M.paid i y true

theorem success_nonneg : 0 ≤ M.success i :=
  sum_nonneg fun y _ => M.paid_nonneg i y true

theorem keep_initial : (M.draw i).mean (keep 0) = M.success i := by
  unfold Law.mean draw
  rw [expand]
  simpa only [keep, step, mul_zero, mul_one, zero_add, paid, success] using M.balance i

theorem keep_retry (n : ℕ) : (M.draw i).mean (keep (n + 1)) = 1 - M.success i := by
  suffices h : 1 - (M.draw i).mean (keep (n+1)) = M.success i by linarith
  rw [← Law.mean_complement]
  unfold Law.mean draw
  rw [expand]
  simp only [keep, step, sub_self, sub_zero, mul_zero, mul_one, zero_add, add_zero, paid, success]

theorem success_le_one : M.success i ≤ 1 := by
  apply sub_nonneg.mp
  rw [← keep_retry _ _ 0]
  apply Law.mean_nonneg
  intro x
  unfold keep
  split <;> norm_num

theorem no_paid_when_zero (h : M.success i = 0) (y : Y) (a : Bool) :
    M.paid i y a = 0 := by
  have t : ∑ z, M.paid i z a = 0 := by
    cases a
    · rw [balance]; exact h
    · exact h
  exact (sum_eq_zero_iff_of_nonneg (fun z _ => M.paid_nonneg i z a)).mp t y (mem_univ _)

/-- The stage index n+1 denotes the (n+1)-st retry, after the initial draw. -/
theorem stage_retry (n : ℕ) (w : Draw Y → ℝ) :
    (M.draw i).stage keep (n + 1) w =
      M.success i * (1 - M.success i) ^ n * (M.draw i).mean w := by
  rw [Law.stage_factor, Fin.prod_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, keep_initial, keep_retry, prod_const, card_univ,
    Fintype.card_fin]

/-- An arbitrary payoff on the current draw. It may be correlated with stopping.
Only the preceding draws need to be fresh relative to the current one. -/
theorem stage_sum (w₀ w : Draw Y → ℝ) :
    HasSum (fun n => (M.draw i).stage keep n (if n = 0 then w₀ else w))
      ((M.draw i).mean w₀ + extra (M.success i) * (M.draw i).mean w) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [stage_retry, Law.stage_zero] using
    (tail_sum (M.success_nonneg i) (M.success_le_one i) ((M.draw i).mean w))

theorem attempts :
    HasSum (fun n => (M.draw i).stage keep n (fun _ => 1)) (1 + extra (M.success i)) := by
  simpa only [ite_self, Law.mean_one, mul_one] using
    M.stage_sum i (fun _ => 1) (fun _ => 1)

theorem attempts_le_two : (∑' n, (M.draw i).stage keep n (fun _ => 1)) ≤ 2 := by
  rw [(M.attempts i).tsum_eq]
  linarith only [extra_le_one (M.success i)]

theorem work_le_twice (w : Draw Y → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑' n, (M.draw i).stage keep n w) ≤ 2 * (M.draw i).mean w := by
  have h := M.stage_sum i w w
  simp only [ite_self] at h
  rw [h.tsum_eq, two_mul]
  exact add_le_add_left (mul_le_of_le_one_left (Law.mean_nonneg _ hw) (extra_le_one _)) _

theorem reward_initial (r : Y → ℝ) :
    (M.draw i).mean (reward r 0) =
      ∑ y, (M.raw i y none + M.paid i y true) * r y := by
  unfold Law.mean draw
  rw [expand]
  simp only [reward, step, mul_zero, add_zero, zero_add, paid, add_mul, sum_mul]

theorem reward_retry (r : Y → ℝ) (n : ℕ) :
    (M.draw i).mean (reward r (n+1)) = ∑ y, M.paid i y true * r y := by
  unfold Law.mean draw
  rw [expand]
  simp only [reward, step, mul_zero, add_zero, zero_add, paid, sum_mul]

/-- The full tail returns exactly one further copy of the charged acceptance law. -/
theorem retry_copy (r : Y → ℝ) :
    HasSum (fun n => (M.draw i).stage keep (n+1) (reward r (n+1)))
      (∑ y, M.paid i y true * r y) := by
  have h := tail_sum (M.success_nonneg i) (M.success_le_one i)
    (∑ y, M.paid i y true * r y)
  by_cases hs : M.success i = 0
  · simpa [stage_retry, reward_retry, hs, M.no_paid_when_zero i hs, extra] using h
  · simpa [stage_retry, reward_retry, extra, hs] using h

/-- An equality against every test function, before multiplication by B. -/
theorem output (r : Y → ℝ) :
    HasSum (fun n => (M.draw i).stage keep n (reward r n))
      (∑ y, M.scale y * (M.m i y + M.θ i * M.g i y) * r y) := by
  have h := (hasSum_nat_add_iff (f := fun n => (M.draw i).stage keep n (reward r n))
    1).mp (M.retry_copy i r)
  simp only [sum_range_one, Law.stage_zero, reward_initial, ← sum_add_distrib] at h
  convert h using 1
  apply sum_congr rfl
  intro y _
  rw [← local_density]
  ring

theorem output_at [DecidableEq Y] (y : Y) :
    HasSum (fun n => (M.draw i).stage keep n (reward (fun z => if y = z then 1 else 0) n))
      (M.scale y * (M.m i y + M.θ i * M.g i y)) := by
  simpa [mul_ite] using M.output i (fun z => if y = z then 1 else 0)



end Model

/-- A discrete tail-sum identity. Row k counts paths lasting at least k+1 draws.
Column n counts every path stopping at n+1 exactly n+1 times. -/
theorem count_by_tails {stop reach : ℕ → ℝ} {e : ℝ}
    (hn : ∀ n, 0 ≤ stop n)
    (tails : ∀ k, HasSum (fun n => stop (n + k)) (reach k))
    (ht : HasSum reach e) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * stop n) e := by
  let f : ℕ × ℕ → ℝ := fun p => if p.1 ≤ p.2 then stop p.2 else 0
  have rows : ∀ k, HasSum (fun n => f (k, n)) (reach k) := by
    intro k
    rw [← hasSum_nat_add_iff' k]
    have hz : ∑ n ∈ range k, f (k, n) = 0 := by
      apply sum_eq_zero
      intro n h
      exact if_neg (not_le.mpr (mem_range.mp h))
    rw [hz, sub_zero]
    simpa [f, Nat.le_add_left] using tails k
  have fn : 0 ≤ f := by
    intro p
    change 0 ≤ if p.1 ≤ p.2 then stop p.2 else 0
    split
    · exact hn _
    · exact le_rfl
  have fs : Summable f := by
    apply (summable_prod_of_nonneg fn).mpr
    refine ⟨fun k => (rows k).summable, ?_⟩
    simp_rw [fun k => (rows k).tsum_eq]
    exact ht.summable
  have hf : HasSum f e := by
    rw [← (fs.hasSum.prod_fiberwise rows).unique ht]
    exact fs.hasSum
  have swap := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hf
  apply swap.prod_fiberwise
  intro n
  change HasSum (fun k => f (k, n)) _
  have cols : HasSum (fun k => f (k, n)) (∑ k ∈ range (n + 1), f (k, n)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    exact if_neg (fun h => hk (mem_range.mpr (Nat.lt_succ_of_le h)))
  have hc : ∑ k ∈ range (n + 1), f (k, n) = ((n : ℝ) + 1) * stop n := by
    calc
      _ = ∑ _k ∈ range (n + 1), stop n := by
        apply sum_congr rfl
        intro k hk
        exact if_pos (Nat.le_of_lt_succ (mem_range.mp hk))
      _ = _ := by simp
  rwa [hc] at cols

namespace Model

variable {I : Type*} [Fintype I] [Fintype Y] (M : Model I Y) (i : I)

/-- Probability of reaching the draw with zero-based index n. -/
def reach (n : ℕ) := (M.draw i).stage keep n (fun _ => 1)

/-- Probability of stopping there, either emitting a path or aborting. -/
def stop (n : ℕ) := (M.draw i).stage keep n (fun x => 1 - keep n x)

theorem stop_drop (n : ℕ) : M.stop i n = M.reach i n - M.reach i (n + 1) := by
  unfold stop reach
  simp only [Law.stage_factor, Law.mean_complement, Law.mean_one, mul_one]
  rw [Fin.prod_univ_castSucc, mul_sub, mul_one]
  rfl

theorem stop_nonneg (n : ℕ) : 0 ≤ M.stop i n := by
  unfold stop
  rw [Law.stage_factor]
  apply mul_nonneg
  · apply prod_nonneg
    intro j _
    apply Law.mean_nonneg
    intro x
    unfold keep
    split <;> norm_num
  · apply Law.mean_nonneg
    intro x
    unfold keep
    split <;> norm_num

theorem stop_tail (k : ℕ) : HasSum (fun n => M.stop i (n + k)) (M.reach i k) := by
  have h : HasSum (M.reach i) (1 + extra (M.success i)) := M.attempts i
  have diff := ((hasSum_nat_add_iff' k).mpr h).sub ((hasSum_nat_add_iff' (k+1)).mpr h)
  rw [sum_range_succ] at diff
  simp only [stop_drop, Nat.add_assoc]
  convert diff using 1
  ring

theorem terminates : HasSum (M.stop i) 1 := by
  simpa [reach, Law.stage_zero, Law.mean_one] using M.stop_tail i 0

/-- Mean computed from the law of the actual stopping time, including aborts. -/
theorem terminal_mean :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * M.stop i n) (1 + extra (M.success i)) :=
  count_by_tails (M.stop_nonneg i) (M.stop_tail i) (M.attempts i)

theorem mixed_mean :
    HasSum (fun n : ℕ => ∑ j, M.μ.p j * (((n : ℝ) + 1) * M.stop j n))
      (∑ j, M.μ.p j * (1 + extra (M.success j))) :=
  hasSum_sum fun j _ => (M.terminal_mean j).mul_left (M.μ.p j)

theorem mixed_mean_le_two :
    (∑' n : ℕ, ∑ j, M.μ.p j * (((n : ℝ) + 1) * M.stop j n)) ≤ 2 := by
  rw [M.mixed_mean.tsum_eq]
  calc
    _ ≤ ∑ j, M.μ.p j * 2 := by
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (M.μ.nonneg j)
      linarith only [extra_le_one (M.success j)]
    _ = 2 := by rw [← sum_mul, M.μ.total, one_mul]

/-- Undo the branch normalization, even for zero reference mass or zero tilt. -/
theorem unscale (y : Y) : M.B * M.scale y = M.Q.p y * M.d := by
  unfold scale
  rw [mul_left_comm, mul_div_cancel₀ _ M.hB.ne']

/-- The reference-relative coefficients R and T of the linear branch. -/
def R (y : Y) := M.d * ∑ j, M.μ.p j * M.m j y
def T (y : Y) := M.d * ∑ j, M.μ.p j * (M.θ j * M.g j y)

/-- Mix only after running the entire retry process at the chosen address. -/
theorem linear_density [DecidableEq Y] (y : Y) :
    HasSum (fun n => M.B * ∑ j, M.μ.p j *
      (M.draw j).stage keep n (reward (fun z => if y = z then 1 else 0) n))
      (M.Q.p y * (M.R y + M.T y)) := by
  have mix : HasSum (fun n => ∑ j, M.μ.p j *
      (M.draw j).stage keep n (reward (fun z => if y = z then 1 else 0) n))
      (∑ j, M.μ.p j * (M.scale y * (M.m j y + M.θ j * M.g j y))) :=
    hasSum_sum fun j _ => (M.output_at j y).mul_left (M.μ.p j)
  convert mix.mul_left M.B using 1
  unfold R T
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm M.B, ← mul_assoc M.B, unscale]
  ring

/-- First proposal failure terminates this branch with no path. -/
def abort (n : ℕ) (x : Draw Y) : ℝ :=
  match step n x with
  | .abort => 1
  | _ => 0

theorem abort_mass : HasSum (fun n => (M.draw i).stage keep n (abort n)) (M.miss i) := by
  apply (hasSum_ite_eq 0 (M.miss i)).congr_fun
  intro n
  cases n with
  | zero =>
    rw [Law.stage_zero]
    unfold Law.mean draw
    rw [expand]
    simp [abort, step, Fintype.sum_bool]
  | succ n =>
    rw [stage_retry]
    unfold Law.mean draw
    rw [expand]
    simp [abort, step, Fintype.sum_bool]

/-- This is the integrated transmission mass, in the units of the walk. -/
def transmission (y : Y) := M.entrance i y (some true) + M.entrance i y (some false)

theorem flux_lower (y : Y) : |M.g i y| ≤ M.transmission i y := by
  rw [← M.flux i y, transmission]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (M.positive i y _),
    abs_of_nonneg (M.positive i y _)])

def readStage (n : ℕ) := (M.draw i).stage keep n (fun x => (reads n x : ℝ))

theorem read_initial : M.readStage i 0 = ∑ y, M.scale y * M.transmission i y := by
  unfold readStage
  rw [Law.stage_zero]
  unfold Law.mean draw
  rw [expand]
  simp only [reads, Nat.cast_one, Nat.cast_zero, mul_zero, mul_one, zero_add]
  apply sum_congr rfl
  intro y _
  rw [sum_add_distrib]
  change M.paid i y true + M.paid i y false = _
  rw [paid_split, raw, raw, transmission, mul_add]

/-- A paid rejection consumes a read too. All later draws consume zero. -/
theorem read_sum :
    HasSum (fun n => M.B * M.readStage i n) (M.d * M.Q.mean (M.transmission i)) := by
  apply (hasSum_ite_eq 0 _).congr_fun
  intro n
  cases n with
  | zero =>
    rw [if_pos rfl, read_initial, Law.mean, mul_sum, mul_sum]
    apply sum_congr rfl
    intro y _
    rw [← mul_assoc, unscale]
    ring
  | succ n =>
    simp [readStage, reads, Law.stage_factor, Law.mean]

/-- A is an arbitrary subset of addresses. These masses precede the outer restart. -/
def groupStage (A : Finset I) (n : ℕ) := ∑ j ∈ A, M.μ.p j * (M.B * M.readStage j n)

def L (A : Finset I) :=
  M.d * ∑ j ∈ A, M.μ.p j * M.Q.mean (fun y => |M.g j y|)

theorem group_sum (A : Finset I) :
    HasSum (M.groupStage A)
      (M.d * ∑ j ∈ A, M.μ.p j * M.Q.mean (M.transmission j)) := by
  unfold groupStage
  rw [mul_sum]
  apply hasSum_sum
  intro j _
  rw [mul_left_comm M.d]
  exact (M.read_sum j).mul_left (M.μ.p j)

/-- The lower bound needs only net flux. -/
theorem group_lower (A : Finset I) : M.L A ≤ ∑' n, M.groupStage A n := by
  rw [(M.group_sum A).tsum_eq]
  apply mul_le_mul_of_nonneg_left _ M.hd
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (M.μ.nonneg j)
  apply sum_le_sum
  intro y _
  exact mul_le_mul_of_nonneg_left (M.flux_lower j y) (M.Q.nonneg y)

/-- Supply the excess from a separate walk estimate. This works with either
coefficient in the two manuscripts, and also with zero excess. -/
theorem group_upper (A : Finset I) (excess : ℝ)
    (walk : ∀ j ∈ A, ∀ y, M.transmission j y ≤ |M.g j y| + excess) :
    (∑' n, M.groupStage A n) ≤ M.L A + (∑ j ∈ A, M.μ.p j) * M.d * excess := by
  rw [(M.group_sum A).tsum_eq]
  calc
    _ ≤ M.d * ∑ j ∈ A, M.μ.p j * (M.Q.mean (fun y => |M.g j y|) + excess) := by
      apply mul_le_mul_of_nonneg_left _ M.hd
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (M.μ.nonneg j)
      calc
        _ ≤ ∑ y, M.Q.p y * (|M.g j y| + excess) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (walk j hj y) (M.Q.nonneg y)
        _ = _ := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, M.Q.total, one_mul, Law.mean]
    _ = _ := by
      unfold L
      simp only [mul_add, sum_add_distrib, ← sum_mul]
      ring

/-- Integrate any nonnegative workload conditional on the public path and flag.
There is no entrance walk on a public miss. -/
def load (c : Y → Flag → ℝ) : Draw Y → ℝ
  | none => 0
  | some (y, none) => c y none
  | some (y, some (b, _)) => c y (some b)

theorem load_mass (c : Y → Flag → ℝ) :
    M.B * (M.draw i).mean (load c) =
      M.d * M.Q.mean (fun y => ∑ j, M.entrance i y j * c y j) := by
  unfold Law.mean draw
  rw [expand]
  simp only [load, mul_zero, zero_add]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [Fintype.sum_option]
  simp only [Fintype.sum_bool, raw, coin, Bool.false_eq_true, if_true, if_false]
  calc
    _ = M.B * M.scale y * (M.entrance i y none * c y none +
        M.entrance i y (some true) * c y (some true) +
        M.entrance i y (some false) * c y (some false)) := by ring
    _ = _ := by rw [unscale]; ring

/-- Each additional jump uses n replies. Only the integrated occupation
estimate is imported from the walk. The multiplier two includes all retries. -/
theorem continuation (c : Y → Flag → ℝ) (hc : ∀ y j, 0 ≤ c y j)
    (n l : ℝ) (hn : 0 ≤ n) (occupation : ∀ y, ∑ j, M.entrance i y j * c y j ≤ l) :
    M.B * n * (∑' k, (M.draw i).stage keep k (load c)) ≤ 2 * M.d * n * l := by
  have hw : ∀ x : Draw Y, 0 ≤ load c x := by
    intro x
    match x with
    | none => exact le_rfl
    | some (y, none) => exact hc y none
    | some (y, some (b, _)) => exact hc y (some b)
  have bound : M.Q.mean (fun y => ∑ j, M.entrance i y j * c y j) ≤ l := by
    calc
      _ ≤ ∑ y, M.Q.p y * l :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (occupation y) (M.Q.nonneg y)
      _ = l := by rw [← sum_mul, M.Q.total, one_mul]
  calc
    _ ≤ M.B * n * (2 * (M.draw i).mean (load c)) :=
      mul_le_mul_of_nonneg_left (M.work_le_twice i _ hw) (mul_nonneg M.hB.le hn)
    _ = 2 * n * (M.B * (M.draw i).mean (load c)) := by ring
    _ ≤ 2 * n * (M.d * l) := by
      rw [M.load_mass]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound M.hd)
        (mul_nonneg (by norm_num) hn)
    _ = _ := by ring

end Model

/-! ## An incorrect variant

Releasing a zero exit also on retries can overfill an atom by the second
draw. No accounting of the remaining nonnegative masses can repair it.
-/

namespace ReleaseZero

def again : ℕ → Draw Y → ℝ
  | 0, x => keep 0 x
  | _ + 1, some (_, none) => 0
  | n + 1, x => keep (n+1) x

variable {I : Type*} [Fintype I] [Fintype Y] [DecidableEq Y] (M : Model I Y) (i : I)

def wrong (y : Y) (n : ℕ) :=
  (M.draw i).stage again n (reward (fun z => if y = z then 1 else 0) 0)

theorem wrong_nonneg (y : Y) (n : ℕ) : 0 ≤ wrong M i y n := by
  unfold wrong
  rw [Law.stage_factor]
  apply mul_nonneg
  · apply prod_nonneg
    intro j _
    apply Law.mean_nonneg
    intro x
    unfold again
    split <;> first | exact le_rfl | (unfold keep; split <;> norm_num)
  · apply Law.mean_nonneg
    intro x
    unfold reward
    split
    · dsimp only
      split <;> norm_num
    · exact le_rfl

theorem wrong_pair (y : Y) :
    ∑ n ∈ range 2, wrong M i y n =
      (1 + M.success i) * (M.raw i y none + M.paid i y true) := by
  have ha : (M.draw i).mean (again 0) = M.success i := M.keep_initial i
  rw [sum_range_succ, sum_range_one]
  simp only [wrong, Law.stage_zero, Law.stage_factor, Fin.prod_univ_succ, Fin.val_zero,
    Fintype.prod_empty, mul_one, ha, Model.reward_initial, mul_ite, mul_zero,
    Fintype.sum_ite_eq]
  ring

theorem overfill (y : Y)
    (gap : M.paid i y true < M.success i * (M.raw i y none + M.paid i y true)) :
    ¬ HasSum (wrong M i y) (M.scale y * (M.m i y + M.θ i * M.g i y)) := by
  intro h
  have b := sum_le_hasSum (range 2) (fun n _ => wrong_nonneg M i y n) h
  rw [wrong_pair, ← M.local_density i y] at b
  linarith only [gap, b]

/-- Two equally likely paths with opposite flux and positive mass on all three
flags. The initial public proposal misses with probability one half. -/
def witness : Model Unit Bool where
  μ := ⟨fun _ => 1, fun _ => by norm_num, by simp⟩
  Q := ⟨fun _ => 1/2, fun _ => by norm_num, by norm_num [Fintype.sum_bool]⟩
  d := 1/2
  B := 1
  hd := by norm_num
  hB := by norm_num
  θ := fun _ => 1
  bounded := by simp
  m := fun _ _ => 1
  g := fun _ y => if y then -1/2 else 1/2
  entrance := fun _ y j =>
    match j with
    | none => 24/52
    | some b => if b = y then 1/52 else 27/52
  positive := by
    intro _ y j
    cases j with
    | none => norm_num
    | some b => cases b <;> cases y <;> norm_num
  mass := by intro _ y; cases y <;> norm_num [Fintype.sum_option, Fintype.sum_bool]
  flux := by intro _ y; cases y <;> norm_num
  centered := by intro _; norm_num [Fintype.sum_bool]
  capacity := by intro _; norm_num [Fintype.sum_bool]

theorem counterexample :
    HasSum (fun n => (witness.draw ()).stage keep n
      (reward (fun z => if true = z then 1 else 0) n)) (1/8) ∧
    (∑ n ∈ range 2, wrong witness () true n) = 1475/10816 ∧
    (1/8 : ℝ) < 1475/10816 ∧ ¬ HasSum (wrong witness () true) (1/8) := by
  have ht : witness.scale true * (witness.m () true + witness.θ () * witness.g () true)
      = 1/8 := by norm_num [Model.scale, witness]
  refine ⟨ht ▸ witness.output_at () true, ?_, by norm_num, ?_⟩
  · rw [wrong_pair]
    norm_num [Model.success, Model.paid, Model.raw, Model.scale, witness,
      Fintype.sum_bool, coin, sign]
  · rw [← ht]
    apply overfill
    norm_num [Model.success, Model.paid, Model.raw, Model.scale, witness,
      Fintype.sum_bool, coin, sign]

end ReleaseZero

end RealRetry

#print axioms RealRetry.retry_requires_read
#print axioms RealRetry.reads_le_one
#print axioms RealRetry.Law.stage_factor
#print axioms RealRetry.Model.weight_total
#print axioms RealRetry.Model.balance
#print axioms RealRetry.Model.no_paid_when_zero
#print axioms RealRetry.Model.stage_retry
#print axioms RealRetry.Model.stage_sum
#print axioms RealRetry.Model.work_le_twice
#print axioms RealRetry.Model.attempts_le_two
#print axioms RealRetry.Model.retry_copy
#print axioms RealRetry.Model.output_at
#print axioms RealRetry.Model.linear_density
#print axioms RealRetry.Model.abort_mass
#print axioms RealRetry.Model.terminates
#print axioms RealRetry.Model.terminal_mean
#print axioms RealRetry.Model.mixed_mean_le_two
#print axioms RealRetry.Model.read_sum
#print axioms RealRetry.Model.group_sum
#print axioms RealRetry.Model.group_lower
#print axioms RealRetry.Model.group_upper
#print axioms RealRetry.Model.load_mass
#print axioms RealRetry.Model.continuation
#print axioms RealRetry.ReleaseZero.overfill
#print axioms RealRetry.ReleaseZero.counterexample
