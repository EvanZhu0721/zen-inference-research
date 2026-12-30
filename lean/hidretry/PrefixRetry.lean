import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Prefix retry with history-dependent observations

Fix the row and permutation, or the latent observation vector. A path carries its
entire past through the state H if needed. Only the next mark marginal is fixed.
All sums over paths below are unordered real sums with proofs of convergence.
-/

noncomputable section
open Finset
namespace PrefixRetry

/-- Assemble a sum over paths from nonnegative sums over its disjoint fibers. -/
theorem sum_paths {I : Type} {J : I → Type} {f : (Σ i, J i) → ℝ}
    {g : I → ℝ} {a : ℝ} (nn : ∀ p, 0 ≤ f p)
    (each : ∀ i, HasSum (fun j => f ⟨i, j⟩) (g i)) (outer : HasSum g a) :
    HasSum f a := by
  apply HasSum.sigma_of_hasSum outer each
  apply (summable_sigma_of_nonneg nn).2
  refine ⟨fun i => (each i).summable, ?_⟩
  simp_rw [(fun i => (each i).tsum_eq)]
  exact outer.summable

/-- A family of weighted paths, retaining the end state of each path.
Distinct paths may end in the same state. -/
structure Paths (H : Type) where
  Index : Type
  weight : Index → ℝ
  state : Index → H
  nn : ∀ u, 0 ≤ weight u

namespace Paths
variable {H : Type}

def Mass (F : Paths H) (p : ℝ) : Prop := HasSum F.weight p

def start (h : H) : Paths H := ⟨Unit, fun _ => 1, fun _ => h, fun _ => zero_le_one⟩

theorem mass_start (h : H) : (start h).Mass 1 := by
  simp [Mass, start]

def extend (F : Paths H) (next : H → Paths H) : Paths H where
  Index := Σ u, (next (F.state u)).Index
  weight z := F.weight z.1 * (next (F.state z.1)).weight z.2
  state z := (next (F.state z.1)).state z.2
  nn z := mul_nonneg (F.nn z.1) ((next (F.state z.1)).nn z.2)

/-- Multiply only after checking the conditional branch mass at every state. -/
theorem mass_extend {F : Paths H} {next : H → Paths H} {p b : ℝ}
    (hp : F.Mass p) (hb : ∀ h, (next h).Mass b) :
    (F.extend next).Mass (p * b) := by
  apply sum_paths (F.extend next).nn _ (HasSum.mul_right b hp)
  intro u
  exact HasSum.mul_left (F.weight u) (hb (F.state u))

def collect {I : Type} (F : I → Paths H) : Paths H where
  Index := Σ i, (F i).Index
  weight z := (F z.1).weight z.2
  state z := (F z.1).state z.2
  nn z := (F z.1).nn z.2

theorem mass_collect {I : Type} {F : I → Paths H} {p : I → ℝ} {a : ℝ}
    (hp : ∀ i, (F i).Mass (p i)) (ha : HasSum p a) : (collect F).Mass a :=
  sum_paths (collect F).nn hp ha

end Paths

variable {C H : Type} [Fintype C] [DecidableEq C]

/-- Level i goes from eligible i to eligible (i+1). A finite schedule can be
extended constantly beyond its last cutoff. -/
structure Plan (C : Type) [Fintype C] where
  w : C → ℝ
  wn : ∀ c, 0 ≤ w c
  bound : ∑ c, w c ≤ 1
  q : ℝ
  qn : 0 ≤ q
  lt : q < 1
  eligible : ℕ → Finset C
  initial : eligible 0 = ∅
  nested : ∀ i, eligible i ⊆ eligible (i+1)

namespace Plan
variable (P : Plan C)

def quota (i : ℕ) (c : C) : ℝ := if c ∈ P.eligible i then P.q * P.w c else 0

def seen (i : ℕ) : ℝ := ∑ c, P.quota i c

def left (i : ℕ) : ℝ := 1 - P.seen i

theorem quota_nn (i : ℕ) (c : C) : 0 ≤ P.quota i c := by
  unfold quota
  split
  · exact mul_nonneg P.qn (P.wn c)
  · exact le_rfl

theorem seen_eq (i : ℕ) : P.seen i = P.q * ∑ c ∈ P.eligible i, P.w c := by
  rw [Finset.mul_sum]
  unfold seen quota
  rw [← Finset.sum_filter]
  simp

theorem seen_nn (i : ℕ) : 0 ≤ P.seen i :=
  Finset.sum_nonneg (fun c _ => P.quota_nn i c)

theorem seen_lt (i : ℕ) : P.seen i < 1 := by
  calc
    P.seen i ≤ ∑ c, P.q * P.w c := by
      apply Finset.sum_le_sum
      intro c _
      unfold quota
      split
      · exact le_rfl
      · exact mul_nonneg P.qn (P.wn c)
    _ = P.q * ∑ c, P.w c := (Finset.mul_sum ..).symm
    _ ≤ P.q * 1 := mul_le_mul_of_nonneg_left P.bound P.qn
    _ < 1 := by simpa using P.lt

theorem left_pos (i : ℕ) : 0 < P.left i := sub_pos.mpr (P.seen_lt i)

@[simp] theorem left_zero : P.left 0 = 1 := by simp [left, seen, quota, P.initial]

end Plan


/-- A discrete joint law of the next mark and the next history. The history
can contain cached bits, past marks, trial counts and other side information. -/
structure Kernel (C H : Type) [Fintype C] where
  prob : ℕ → H → Option C → H → ℝ
  nn : ∀ i s m t, 0 ≤ prob i s m t
  summable : ∀ i s m, Summable (prob i s m)
  total : ∀ i s, ∑ m, ∑' t, prob i s m t = 1

namespace Kernel
variable (K : Kernel C H)

def marginal (i : ℕ) (s : H) (m : Option C) : ℝ := ∑' t, K.prob i s m t

/-- The sole calibration hypothesis concerns a single invocation at a fixed
history. The kernel need not sample the next state independently of the mark. -/
def Fresh (P : Plan C) : Prop :=
  ∀ i s c, K.marginal i s (some c) = P.quota (i+1) c

open scoped Classical

/-- A witness for every plan, even if the history update records each mark.
This only realizes the probability law, with no claim about its query cost. -/
def direct (P : Plan C) (update : ℕ → H → Option C → H) : Kernel C H where
  prob i h m t := if t = update i h m then
    (match m with
    | none => P.left (i+1)
    | some c => P.quota (i+1) c) else 0
  nn i h m t := by
    dsimp
    split
    · cases m with
      | none => exact (P.left_pos _).le
      | some c => exact P.quota_nn _ _
    · exact le_rfl
  summable i h m := (hasSum_ite_eq (update i h m) _).summable
  total i h := by
    simp only [tsum_ite_eq, Fintype.sum_option, Plan.left, Plan.seen, sub_add_cancel]

theorem direct_fresh (P : Plan C) (update : ℕ → H → Option C → H) :
    (direct P update).Fresh P := by
  intro i s c
  simp [marginal, direct]

/-- Keep paths satisfying a predicate on the current mark, masking others by
zero. We use the same index type for all events of this round. -/
def draw (i : ℕ) (A : Option C → Prop) (s : H) : Paths H where
  Index := Σ _ : Option C, H
  weight z := if A z.1 then K.prob i s z.1 z.2 else 0
  state z := z.2
  nn z := by
    dsimp
    split
    · exact K.nn ..
    · exact le_rfl

def chance (i : ℕ) (s : H) (A : Option C → Prop) : ℝ :=
  ∑ m, if A m then K.marginal i s m else 0

theorem mass_draw (i : ℕ) (s : H) (A : Option C → Prop) :
    (K.draw i A s).Mass (K.chance i s A) := by
  apply sum_paths (K.draw i A s).nn _ (hasSum_fintype _)
  intro m
  by_cases hm : A m
  · simpa [draw, hm, marginal] using (K.summable i s m).hasSum
  · simp [draw, hm]
    exact hasSum_zero

theorem chance_not (i : ℕ) (s : H) (A : Option C → Prop) :
    K.chance i s (fun m => ¬A m) = 1 - K.chance i s A := by
  apply eq_sub_iff_add_eq.mpr
  unfold chance
  rw [← Finset.sum_add_distrib, ← K.total i s]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : A m <;> simp [hm, marginal]

end Kernel

namespace Plan
variable (P : Plan C)

/-- An old mark retries. A non-old mark exits this level, advancing exactly
when the mark is none. Ineligible marks have zero probability by Fresh. -/
def old (i : ℕ) : Option C → Prop
  | none => False
  | some c => c ∈ P.eligible i

def stop (i : ℕ) (m : Option C) : Prop := ¬ P.old i m

def exits (i : ℕ) (o m : Option C) : Prop := m = o ∧ P.stop i m

end Plan

namespace Kernel
open scoped Classical
variable {P : Plan C} {K : Kernel C H} (fresh : K.Fresh P)

theorem blank (i : ℕ) (s : H) : K.marginal i s none = P.left (i+1) := by
  have hn : ∑ m, K.marginal i s m = 1 := K.total i s
  rw [Fintype.sum_option] at hn
  simp_rw [fresh i s] at hn
  exact eq_sub_iff_add_eq.mpr hn

theorem repeat_chance (i : ℕ) (s : H) : K.chance i s (P.old i) = P.seen i := by
  rw [chance, Fintype.sum_option]
  simp only [Plan.old, if_false, zero_add]
  apply Finset.sum_congr rfl
  intro c _
  rw [fresh]
  by_cases hc : c ∈ P.eligible i
  · simp [Plan.quota, hc, P.nested i hc]
  · simp [Plan.quota, hc]

theorem stop_chance (i : ℕ) (s : H) : K.chance i s (P.stop i) = P.left i := by
  unfold Plan.stop
  rw [chance_not, repeat_chance fresh]
  rfl

theorem exit_chance (i : ℕ) (s : H) (o : Option C) :
    K.chance i s (P.exits i o) =
      if P.stop i o then K.marginal i s o else 0 := by
  unfold chance
  rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ _)]
  · simp [Plan.exits]
  · intro m _ h
    simp [Plan.exits, h]

theorem advance_chance (i : ℕ) (s : H) :
    K.chance i s (P.exits i none) = P.left (i+1) := by
  rw [exit_chance, if_pos, blank fresh]
  simp [Plan.stop, Plan.old]

theorem new_chance (i : ℕ) (s : H) (c : C) :
    K.chance i s (P.exits i (some c)) = P.quota (i+1) c - P.quota i c := by
  rw [exit_chance, fresh]
  by_cases hc : c ∈ P.eligible i
  · simp [Plan.stop, Plan.old, Plan.quota, hc, P.nested i hc]
  · simp [Plan.stop, Plan.old, Plan.quota, hc]

end Kernel


namespace Kernel
variable (K : Kernel C H) (P : Plan C)

/-- The prefixes about to draw for the (r+1)-st time, starting at F.
Each recursive step appends an actual old mark and a history transition. -/
def attempts (K : Kernel C H) (P : Plan C) (i : ℕ) (F : Paths H) : ℕ → Paths H
  | 0 => F
  | r+1 => (K.attempts P i F r).extend (K.draw i (P.old i))

/-- Observe A on the next draw following exactly r retries. -/
def onDraw (i : ℕ) (F : Paths H) (A : Option C → Prop) (r : ℕ) : Paths H :=
  (K.attempts P i F r).extend (K.draw i A)

/-- For A contained in stop, the disjoint paths exiting through A. -/
def through (i : ℕ) (F : Paths H) (A : Option C → Prop) : Paths H :=
  Paths.collect (K.onDraw P i F A)

/-- The sole transition to the next level is a blank after finitely many
retries. Nesting this construction preserves all previous retry counts. -/
def reach (K : Kernel C H) (P : Plan C) (s : H) : ℕ → Paths H
  | 0 => Paths.start s
  | i+1 => K.through P i (K.reach P s i) (P.exits i none)

variable {K : Kernel C H} {P : Plan C} (fresh : K.Fresh P)

theorem mass_attempts (i : ℕ) {F : Paths H} {p : ℝ} (hp : F.Mass p) (r : ℕ) :
    (K.attempts P i F r).Mass (p * P.seen i ^ r) := by
  induction r with
  | zero => simpa [attempts] using hp
  | succ r ih =>
    rw [attempts, pow_succ, ← mul_assoc]
    apply Paths.mass_extend ih
    intro h
    rw [← repeat_chance fresh i h]
    exact K.mass_draw i h _

theorem mass_onDraw (i : ℕ) {F : Paths H} {p : ℝ} (hp : F.Mass p)
    {A : Option C → Prop} {b : ℝ} (hb : ∀ h, K.chance i h A = b) (r : ℕ) :
    (K.onDraw P i F A r).Mass (p * P.seen i ^ r * b) := by
  apply Paths.mass_extend (mass_attempts fresh i hp r)
  intro h
  rw [← hb h]
  exact K.mass_draw i h _

theorem mass_through (i : ℕ) {F : Paths H} {p : ℝ} (hp : F.Mass p)
    {A : Option C → Prop} {b : ℝ} (hb : ∀ h, K.chance i h A = b) :
    (K.through P i F A).Mass (p * (P.left i)⁻¹ * b) := by
  apply Paths.mass_collect (mass_onDraw fresh i hp hb)
  exact ((hasSum_geometric_of_lt_one (P.seen_nn i) (P.seen_lt i)).mul_left p).mul_right b

/-- Conditional on starting this level at any history. -/
theorem conditional_advance (i : ℕ) (h : H) :
    (K.through P i (Paths.start h) (P.exits i none)).Mass (P.left (i+1) / P.left i) := by
  simpa only [one_mul, div_eq_mul_inv, mul_comm] using
    mass_through fresh i (Paths.mass_start h) (advance_chance fresh i)

theorem cancel_reach (i : ℕ) {F : Paths H} (hp : F.Mass (P.left i))
    {A : Option C → Prop} {b : ℝ} (hb : ∀ h, K.chance i h A = b) :
    (K.through P i F A).Mass b := by
  simpa only [mul_inv_cancel (P.left_pos i).ne', one_mul] using
    mass_through fresh i hp hb

theorem reach_mass (s : H) (i : ℕ) : (K.reach P s i).Mass (P.left i) := by
  induction i with
  | zero => rw [reach, P.left_zero]; exact Paths.mass_start s
  | succ i ih => exact cancel_reach fresh i ih (advance_chance fresh i)

/-- The stop paths carry the entire incoming mass, including at empty bands. -/
theorem exit_mass (s : H) (i : ℕ) :
    (K.through P i (K.reach P s i) (P.stop i)).Mass (P.left i) :=
  cancel_reach fresh i (reach_mass fresh s i) (stop_chance fresh i)

theorem returned_mass (s : H) (i : ℕ) (c : C) :
    (K.through P i (K.reach P s i) (P.exits i (some c))).Mass
      (P.quota (i+1) c - P.quota i c) :=
  cancel_reach fresh i (reach_mass fresh s i) (fun h => new_chance fresh i h c)

theorem first_eligible (s : H) (i : ℕ) (c : C)
    (prev : c ∉ P.eligible i) (now : c ∈ P.eligible (i+1)) :
    (K.through P i (K.reach P s i) (P.exits i (some c))).Mass (P.q * P.w c) := by
  simpa [Plan.quota, prev, now] using returned_mass fresh s i c

end Kernel


namespace Kernel
variable {K : Kernel C H} {P : Plan C} (fresh : K.Fresh P)

/-- Count all actual draw prefixes. A run that visits the level n times
contributes one prefix to each of the first n fibers. -/
theorem visit_mass (s : H) (i : ℕ) :
    (Paths.collect (K.attempts P i (K.reach P s i))).Mass 1 := by
  apply Paths.mass_collect (mass_attempts fresh i (reach_mass fresh s i))
  have g := (hasSum_geometric_of_lt_one (P.seen_nn i) (P.seen_lt i)).mul_left (P.left i)
  rw [← Plan.left, mul_inv_cancel (P.left_pos i).ne'] at g
  exact g

/-- Independent first-moment computation on *exit* paths. -/
theorem geometric_moment (P : Plan C) (i : ℕ) (p : ℝ) :
    HasSum (fun r : ℕ => ((r : ℝ) + 1) * (p * P.seen i ^ r * P.left i))
      (p / P.left i) := by
  have h := P.seen_lt i
  have hn : ‖P.seen i‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (P.seen_nn i)]
    exact h
  have g := ((hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    (hasSum_geometric_of_lt_one (P.seen_nn i) h)).mul_right (p * P.left i)
  convert g using 1
  · funext r
    ring
  · have ne := (P.left_pos i).ne'
    unfold Plan.left at *
    field_simp [ne]
    ring

/-- Sum of (number of draws) times path probability for all finite exits.
The zeroth coordinate is the number of old draws before the stopping draw. -/
theorem draw_moment (i : ℕ) {F : Paths H} {p : ℝ} (hp : F.Mass p) :
    HasSum (fun z : (K.through P i F (P.stop i)).Index =>
      ((z.1 : ℝ) + 1) * (K.through P i F (P.stop i)).weight z) (p / P.left i) := by
  refine sum_paths ?_ ?_ (geometric_moment P i p)
  · intro z
    exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      ((K.through P i F (P.stop i)).nn z)
  · intro r
    exact HasSum.mul_left ((r : ℝ) + 1) (mass_onDraw fresh i hp (stop_chance fresh i) r)

/-- Reaching this level with certainty gives the conditional mean. -/
theorem conditional_mean (s : H) (i : ℕ) :
    HasSum (fun z : (K.through P i (Paths.start s) (P.stop i)).Index =>
      ((z.1 : ℝ) + 1) * (K.through P i (Paths.start s) (P.stop i)).weight z)
      (1 / P.left i) :=
  draw_moment fresh i (Paths.mass_start s)

/-- Unconditional mean for a fixed input, including zero on all earlier exits.
The level is arbitrary, with all earlier retry counts still part of each path. -/
theorem expected_one (s : H) (i : ℕ) :
    HasSum (fun z : (K.through P i (K.reach P s i) (P.stop i)).Index =>
      ((z.1 : ℝ) + 1) * (K.through P i (K.reach P s i) (P.stop i)).weight z) 1 := by
  simpa only [div_self (P.left_pos i).ne'] using draw_moment fresh i (reach_mass fresh s i)

end Kernel


namespace Plan
variable (P : Plan C)

/-- At the final boundary, none is the target's unreserved mass. -/
def target : Option C → ℝ
  | none => 1 - ∑ c, P.w c
  | some c => P.w c

def paid (n : ℕ) : Option C → ℝ
  | none => 0
  | some c => P.quota n c

def residual (n : ℕ) (o : Option C) : ℝ := P.target o - P.paid n o

def fallback (n : ℕ) (o : Option C) : ℝ := P.residual n o / P.left n

theorem target_sum : ∑ o, P.target o = 1 := by
  rw [Fintype.sum_option]
  simp [target]

theorem residual_some (n : ℕ) (c : C) :
    P.residual n (some c) = if c ∈ P.eligible n then (1 - P.q) * P.w c else P.w c := by
  by_cases hc : c ∈ P.eligible n <;> simp [residual, paid, target, quota, hc, sub_mul]

theorem fallback_nn (n : ℕ) (o : Option C) : 0 ≤ P.fallback n o := by
  apply div_nonneg _ (P.left_pos n).le
  cases o with
  | none => simpa [residual, target, paid] using sub_nonneg.mpr P.bound
  | some c =>
    rw [residual_some]
    split
    · exact mul_nonneg (sub_nonneg.mpr P.lt.le) (P.wn c)
    · exact P.wn c

theorem fallback_sum (n : ℕ) : ∑ o, P.fallback n o = 1 := by
  have h : ∑ o, P.paid n o = P.seen n := by
    rw [Fintype.sum_option]
    simp [paid, seen]
  unfold fallback residual
  rw [← Finset.sum_div, Finset.sum_sub_distrib, h, target_sum]
  exact div_self (P.left_pos n).ne'

/-- Early return is always a genuine label. A blank only advances. -/
def hit (i : ℕ) : Option C → Option C → Prop
  | none => fun _ => False
  | some c => P.exits i (some c)

def fallbackDraw (n : ℕ) (o : Option C) (s : H) : Paths H where
  Index := Unit
  weight _ := P.fallback n o
  state _ := s
  nn _ := P.fallback_nn n o

theorem fallback_mass (n : ℕ) (o : Option C) (s : H) :
    (P.fallbackDraw n o s).Mass (P.fallback n o) := by
  simp [Paths.Mass, fallbackDraw]

end Plan

namespace Kernel
variable (K : Kernel C H) (P : Plan C)

/-- Return o during one of the first n levels. -/
def early (s : H) (n : ℕ) (o : Option C) : Paths H :=
  Paths.collect (fun i : Fin n => K.through P i (K.reach P s i) (P.hit i o))

/-- Output o either at fallback (none) or by an early return (some ()). -/
def output (s : H) (n : ℕ) (o : Option C) : Paths H :=
  Paths.collect (fun branch : Option Unit =>
    match branch with
    | none => (K.reach P s n).extend (P.fallbackDraw n o)
    | some _ => K.early P s n o)

variable {K : Kernel C H} {P : Plan C} (fresh : K.Fresh P)

theorem hit_mass (s : H) (i : ℕ) (o : Option C) :
    (K.through P i (K.reach P s i) (P.hit i o)).Mass (P.paid (i+1) o - P.paid i o) := by
  cases o with
  | none =>
    apply cancel_reach fresh i (reach_mass fresh s i)
    intro h
    simp [chance, Plan.hit, Plan.paid]
  | some c => exact returned_mass fresh s i c

private theorem finite_sum {I : Type} [Fintype I] {f : I → ℝ} {x : ℝ}
    (eq : ∑ j, f j = x) : HasSum f x := eq ▸ hasSum_fintype f

theorem early_mass (s : H) (n : ℕ) (o : Option C) :
    (K.early P s n o).Mass (P.paid n o) := by
  apply Paths.mass_collect (fun i : Fin n => hit_mass fresh s i o)
  have h0 : P.paid 0 o = 0 := by cases o <;> simp [Plan.paid, Plan.quota, P.initial]
  apply finite_sum
  rw [Fin.sum_univ_eq_sum_range (fun i => P.paid (i+1) o - P.paid i o),
    Finset.sum_range_sub (fun i => P.paid i o), h0, sub_zero]

/-- Bin the actual prefixes by the number of draws at level i. The zero
bin is precisely the family of paths returning at a strictly earlier level. -/
def countMass (K : Kernel C H) (P : Plan C) (s : H) (i : ℕ) : ℕ → ℝ
  | 0 => ∑' z, (Paths.collect (K.early P s i)).weight z
  | r+1 => ∑' z, (K.onDraw P i (K.reach P s i) (P.stop i) r).weight z

theorem count_zero (s : H) (i : ℕ) : K.countMass P s i 0 = P.seen i := by
  have h : (Paths.collect (K.early P s i)).Mass (P.seen i) := by
    apply Paths.mass_collect (early_mass fresh s i)
    apply finite_sum
    rw [Fintype.sum_option]
    simp [Plan.paid, Plan.seen]
  exact HasSum.tsum_eq h

theorem count_succ (s : H) (i r : ℕ) :
    K.countMass P s i (r+1) = P.left i * P.seen i ^ r * P.left i :=
  HasSum.tsum_eq (mass_onDraw fresh i (reach_mass fresh s i) (stop_chance fresh i) r)

/-- The complete count distribution, explicitly including skipped runs. -/
theorem count_law (s : H) (i : ℕ) :
    HasSum (K.countMass P s i) 1 ∧
    HasSum (fun n : ℕ => (n : ℝ) * K.countMass P s i n) 1 := by
  have fibers (r : ℕ) :
      (K.onDraw P i (K.reach P s i) (P.stop i) r).Mass (K.countMass P s i (r+1)) := by
    rw [count_succ fresh]
    exact mass_onDraw fresh i (reach_mass fresh s i) (stop_chance fresh i) r
  constructor
  · rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, count_zero fresh]
    exact HasSum.sigma (exit_mass fresh s i) fibers
  · rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine HasSum.sigma (expected_one fresh s i) (fun r => ?_)
    rw [Nat.cast_add, Nat.cast_one]
    exact HasSum.mul_left ((r : ℝ) + 1) (fibers r)

theorem output_mass (s : H) (n : ℕ) (o : Option C) :
    (K.output P s n o).Mass (P.target o) := by
  let p : Option Unit → ℝ := fun b => match b with
    | none => P.left n * P.fallback n o
    | some _ => P.paid n o
  apply Paths.mass_collect (p := p)
  · intro b
    cases b with
    | none => exact Paths.mass_extend (reach_mass fresh s n) (P.fallback_mass n o)
    | some _ => exact early_mass fresh s n o
  · apply finite_sum
    rw [Fintype.sum_option]
    simp [p, Plan.fallback, Plan.residual, mul_div_cancel₀ _ (P.left_pos n).ne']

/-- Complete finite executions have total probability one for any finite n. -/
theorem termination (s : H) (n : ℕ) :
    (Paths.collect (K.output P s n)).Mass 1 := by
  apply Paths.mass_collect (output_mass fresh s n)
  exact finite_sum P.target_sum

end Kernel


/-!
## A terminating counterexample to calibration by marginals alone

Two equally weighted labels enter one at a time. Draw independent seeds for
the two levels. At the second level use the seed as the first proposal and
swap the labels of the same seed for a retry. Both proposals have the correct
preassigned distribution even given entry into the level.
-/
namespace Correlated

structure Example where
  a : ℝ
  pos : 0 < a
  small : 2 * a < 1

namespace Example
variable (X : Example)

def plan : Plan Bool where
  w _ := 1 / 2
  wn _ := by norm_num
  bound := by rw [Fintype.sum_bool]; norm_num
  q := 2 * X.a
  qn := mul_nonneg (by norm_num) X.pos.le
  lt := X.small
  eligible
    | 0 => ∅
    | 1 => {false}
    | _ + 2 => univ
  initial := rfl
  nested i := by
    match i with
    | 0 => exact empty_subset _
    | 1 => exact subset_univ _
    | _ + 2 => exact subset_univ _

/-- Expectation over one three-point seed. -/
def avg (f : Option Bool → ℝ) : ℝ :=
  X.a * f (some false) + X.a * f (some true) + (1 - 2 * X.a) * f none

def cap : Option Bool → Option Bool
  | some false => some false
  | _ => none

def swap : Option Bool → Option Bool := Option.map Bool.not

def ideal (i : ℕ) (f : Option Bool → ℝ) : ℝ :=
  X.plan.left (i+1) * f none + ∑ c, X.plan.quota (i+1) c * f (some c)

/-- Equality against every test function checks all three one-draw laws. -/
theorem marginals (f : Option Bool → ℝ) :
    X.avg (fun u => f (cap u)) = X.ideal 0 f ∧
    X.avg f = X.ideal 1 f ∧ X.avg (fun v => f (swap v)) = X.ideal 1 f := by
  simp [ideal, avg, cap, swap, Plan.left, Plan.seen, Fintype.sum_bool, Plan.quota, plan]
  constructor
  · ring
  · constructor <;> ring

theorem retry_is_new (v : Option Bool) (old : X.plan.old 1 v) :
    swap v = some true ∧ X.plan.stop 1 (swap v) := by
  cases v with
  | none => exact False.elim old
  | some c =>
    have hc : c = false := by simpa [Plan.old, plan] using old
    simp [hc, swap, Plan.stop, Plan.old, plan]

/-- A terminal proposal at the second level, with the very same fallback
law as in the positive result. The test sees output and second-level count. -/
def settle (f : Option Bool → ℕ → ℝ) (m : Option Bool) (n : ℕ) : ℝ :=
  match m with
  | some c => f (some c) n
  | none => ∑ o, X.plan.fallback 2 o * f o n

open scoped Classical

def run (f : Option Bool → ℕ → ℝ) : ℝ :=
  X.avg fun u =>
    match cap u with
    | some c => f (some c) 0
    | none => X.avg fun v =>
      if X.plan.old 1 v then X.settle f (swap v) 2 else X.settle f v 1

theorem fallback_half (c : Bool) : X.plan.fallback 2 (some c) = 1 / 2 := by
  have h := (X.plan.left_pos 2).ne'
  rw [Plan.fallback, div_eq_iff h]
  simp [Plan.residual_some, Plan.left, Plan.seen, Fintype.sum_bool, Plan.quota, plan]
  ring

theorem fallback_none : X.plan.fallback 2 none = 0 := by
  unfold Plan.fallback Plan.residual
  rw [Plan.target, Fintype.sum_bool, Plan.paid]
  norm_num [plan]

theorem run_law (f : Option Bool → ℕ → ℝ) :
    X.run f = X.a * f (some false) 0 + (1 - X.a) *
      (X.a * f (some true) 2 + X.a * f (some true) 1 +
        (1 - 2 * X.a) * (f (some true) 1 + f (some false) 1) / 2) := by
  have ho : X.plan.old 1 (some false) := by simp [Plan.old, plan]
  have hn : ¬X.plan.old 1 (some true) := by simp [Plan.old, plan]
  have hb : ¬X.plan.old 1 none := by simp [Plan.old]
  simp [run, avg, cap, ho, hn, hb, swap, settle, Fintype.sum_option, Fintype.sum_bool,
    fallback_half, fallback_none]
  ring

theorem cost_bias :
    X.run (fun _ n => (n : ℝ)) = 1 - X.a ^ 2 ∧ X.run (fun _ n => (n : ℝ)) < 1 := by
  rw [run_law]
  norm_num
  constructor
  · ring
  · nlinarith [sq_pos_of_pos X.pos]

def isNew (o : Option Bool) (_ : ℕ) : ℝ := if o = some true then 1 else 0

theorem output_bias :
    X.run isNew = 1 / 2 + X.a * (1 - 2 * X.a) / 2 ∧
    X.plan.target (some true) < X.run isNew := by
  rw [run_law]
  simp [isNew, Plan.target, plan]
  constructor
  · ring
  · nlinarith [mul_pos X.pos (sub_pos.mpr X.small)]

theorem quarter :
    ∃ Y : Example, Y.run (fun _ n => (n : ℝ)) = 15 / 16 ∧ Y.run isNew = 9 / 16 := by
  let Y : Example := ⟨1 / 4, by norm_num, by norm_num⟩
  refine ⟨Y, ?_⟩
  rw [Y.cost_bias.1, Y.output_bias.1]
  norm_num [Y]

end Example
end Correlated

end PrefixRetry


#print axioms PrefixRetry.Kernel.direct_fresh
#print axioms PrefixRetry.Kernel.repeat_chance
#print axioms PrefixRetry.Kernel.conditional_advance
#print axioms PrefixRetry.Kernel.reach_mass
#print axioms PrefixRetry.Kernel.first_eligible
#print axioms PrefixRetry.Kernel.exit_mass
#print axioms PrefixRetry.Kernel.visit_mass
#print axioms PrefixRetry.Kernel.conditional_mean
#print axioms PrefixRetry.Kernel.expected_one
#print axioms PrefixRetry.Kernel.early_mass
#print axioms PrefixRetry.Kernel.count_law
#print axioms PrefixRetry.Plan.fallback_nn
#print axioms PrefixRetry.Plan.fallback_sum
#print axioms PrefixRetry.Kernel.output_mass
#print axioms PrefixRetry.Kernel.termination
#print axioms PrefixRetry.Correlated.Example.marginals
#print axioms PrefixRetry.Correlated.Example.retry_is_new
#print axioms PrefixRetry.Correlated.Example.cost_bias
#print axioms PrefixRetry.Correlated.Example.output_bias
#print axioms PrefixRetry.Correlated.Example.quarter
