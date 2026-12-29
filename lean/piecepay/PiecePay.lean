import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paying for attempts in a finite nonnegative decomposition

The sample points are complete *stopped histories*. Each failed choice of a
piece is recorded, as are the final choice and its output. All expectations
are unconditional sums over this same space, with convergence proved by HasSum.
-/

noncomputable section
open Finset

namespace PiecePay

universe u v

/-- Sum a nonnegative renewal recurrence. The bound on finite partial sums
comes before the fixed point calculation, so finiteness is not assumed. -/
theorem renewal {e w : ℕ → ℝ} {a q : ℝ}
    (he : ∀ n, 0 ≤ e n) (hw : ∀ n, 0 ≤ w n) (hw1 : HasSum w 1)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hlt : q < 1)
    (step : ∀ n, e (n + 1) = a * w n + q * e n) :
    HasSum e ((e 0 + a) / (1 - q)) := by
  let C := (e 0 + a) / (1 - q)
  have hd := sub_pos.mpr hlt
  have hC : C * (1 - q) = e 0 + a := div_mul_cancel₀ _ hd.ne'
  have hs : Summable e := by
    apply summable_of_sum_range_le he (c := C)
    intro n
    induction n with
    | zero =>
      rw [sum_range_zero]
      exact div_nonneg (add_nonneg (he 0) ha) hd.le
    | succ n ih =>
      rw [sum_range_succ']
      simp only [step, sum_add_distrib, ← mul_sum]
      have hwle : (∑ k ∈ range n, w k) ≤ 1 := by
        rw [← hw1.tsum_eq]
        exact sum_le_tsum _ (fun i _ => hw i) hw1.summable
      linarith only [hC, mul_le_mul_of_nonneg_left hwle ha,
        mul_le_mul_of_nonneg_left ih hq]
  have ht : HasSum (fun n => e (n + 1)) (a * 1 + q * ∑' n, e n) := by
    simp_rw [step]
    exact (hw1.mul_left a).add (hs.hasSum.mul_left q)
  have hid := hs.hasSum.unique ((hasSum_nat_add_iff 1).mp ht)
  rw [sum_range_one] at hid
  have hval : (∑' n, e n) = C := by
    apply (eq_div_iff hd.ne').mpr
    linarith only [hid]
  change HasSum e C
  rw [← hval]
  exact hs.hasSum

/-- Exactly n failed choices followed by one successful choice and output. -/
def Path (J : Type u) (Y : Type v) : ℕ → Type (max u v) :=
  Nat.rec (J × Y) (fun _ rest => J × rest)

variable {J : Type u} {Y : Type v}

instance pathFintype [Fintype J] [Fintype Y] (n : ℕ) : Fintype (Path J Y n) :=
  Nat.rec (motive := fun k => Fintype (Path J Y k))
    (inferInstanceAs (Fintype (J × Y)))
    (fun k ih => @instFintypeProd J (Path J Y k) _ ih) n

abbrev Trace (J : Type u) (Y : Type v) := Σ n, Path J Y n

namespace Trace

def stop (j : J) (y : Y) : Trace J Y := ⟨0, (j, y)⟩

def retry (j : J) (t : Trace J Y) : Trace J Y := ⟨t.1 + 1, (j, t.2)⟩

def fold {B : Type*} (last : J → Y → B) (more : J → B → B) (t : Trace J Y) : B :=
  Nat.rec (motive := fun k => Path J Y k → B)
    (fun p => last p.1 p.2) (fun _ tail p => more p.1 (tail p.2)) t.1 t.2

@[simp] theorem fold_stop {B : Type*} (last : J → Y → B) (more : J → B → B)
    (j : J) (y : Y) : fold last more (stop j y) = last j y := rfl

@[simp] theorem fold_retry {B : Type*} (last : J → Y → B) (more : J → B → B)
    (j : J) (t : Trace J Y) : fold last more (retry j t) = more j (fold last more t) := rfl

@[elab_as_elim] theorem inductionOn {C : Trace J Y → Prop} (t : Trace J Y)
    (base : ∀ j y, C (stop j y)) (next : ∀ j t, C t → C (retry j t)) : C t := by
  obtain ⟨n, p⟩ := t
  induction n with
  | zero => exact base p.1 p.2
  | succ n ih => exact next p.1 ⟨n, p.2⟩ (ih p.2)

/-- Attach a specified sequence of failed draws to any suffix. -/
def prepend (js : List J) (t : Trace J Y) := js.foldr retry t

def dropFirst (t : Trace J Y) : Trace J Y :=
  Nat.casesOn (motive := fun k => Path J Y k → Trace J Y) t.1
    (fun p => ⟨0, p⟩) (fun n p => ⟨n, p.2⟩) t.2

theorem prepend_injective (js : List J) :
    Function.Injective (prepend (Y := Y) js) := by
  induction js with
  | nil => exact fun _ _ h => h
  | cons j js ih =>
    intro t t' h
    exact ih (congrArg dropFirst h)

variable [Fintype J] [Fintype Y]

/-- A finite sum grouped by the exact number of failures. -/
def layer (f : Trace J Y → ℝ) (n : ℕ) : ℝ := ∑ p : Path J Y n, f ⟨n, p⟩

theorem layer_zero (f : Trace J Y → ℝ) :
    layer f 0 = ∑ j, ∑ y, f (stop j y) :=
  Fintype.sum_prod_type (f := fun p : J × Y => f ⟨0, p⟩)

theorem layer_succ (f : Trace J Y → ℝ) (n : ℕ) :
    layer f (n + 1) = ∑ j, ∑ p : Path J Y n, f (retry j ⟨n, p⟩) :=
  Fintype.sum_prod_type (f := fun p : J × Path J Y n => f ⟨n+1, p⟩)

theorem of_layers {f : Trace J Y → ℝ} {b : ℝ} (hf : ∀ t, 0 ≤ f t)
    (h : HasSum (layer f) b) : HasSum f b := by
  refine h.sigma_of_hasSum (fun n => hasSum_fintype _) ?_
  refine (summable_sigma_of_nonneg hf).mpr ⟨fun n => (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype]
  exact h.summable

end Trace

open Trace

/-- A one-step distribution. The only stopping hypothesis is a strictly
positive chance of success in *one* attempt. -/
structure Trial (J : Type u) (Y : Type v) [Fintype J] [Fintype Y] where
  joint : J → Option Y → ℝ
  nonneg : ∀ j o, 0 ≤ joint j o
  total : (∑ j, ∑ o, joint j o) = 1
  transient : (∑ j, joint j none) < 1

variable [Fintype J] [Fintype Y]

namespace Trial

variable (T : Trial J Y)

def failure := ∑ j, T.joint j none
def marginal (j : J) := ∑ o, T.joint j o

theorem failure_nonneg : 0 ≤ T.failure :=
  sum_nonneg fun j _ => T.nonneg j none

theorem success : (∑ j, ∑ y, T.joint j (some y)) = 1 - T.failure := by
  have h := T.total
  simp only [Fintype.sum_option, sum_add_distrib] at h
  exact eq_sub_of_add_eq' h

/-- Fresh copies of the one-step distribution. The probability of a trace
is the product of its failed draws and its final joint success mass. -/
def weight : Trace J Y → ℝ :=
  fold (fun j y => T.joint j (some y)) (fun j rest => T.joint j none * rest)

@[simp] theorem weight_stop (j : J) (y : Y) :
    T.weight (stop j y) = T.joint j (some y) := rfl

@[simp] theorem weight_retry (j : J) (t : Trace J Y) :
    T.weight (retry j t) = T.joint j none * T.weight t := rfl

theorem weight_nonneg (t) : 0 ≤ T.weight t := by
  induction t using Trace.inductionOn with
  | base j y => exact T.nonneg _ _
  | next j t ih => exact mul_nonneg (T.nonneg _ _) ih

/-- Finite-layer calculation for any statistic of the last draw. -/
theorem terminal_layer (f : Trace J Y → ℝ) (hm : ∀ j t, f (retry j t) = f t) (n : ℕ) :
    layer (fun t => T.weight t * f t) n =
    T.failure ^ n * ∑ j, ∑ y, T.joint j (some y) * f (stop j y) := by
  induction n with
  | zero => simp only [layer_zero, weight_stop, pow_zero, one_mul]
  | succ n ih =>
    rw [layer_succ, pow_succ', mul_assoc, ← ih]
    simp only [weight_retry, hm, mul_assoc, ← mul_sum, ← sum_mul, failure, layer]

theorem length_law (n : ℕ) :
    layer T.weight n = T.failure ^ n * (1 - T.failure) := by
  simpa only [mul_one, T.success] using T.terminal_layer (fun _ => 1) (fun _ _ => rfl) n

theorem survival (n : ℕ) :
    1 - ∑ k ∈ range n, layer T.weight k = T.failure ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← sub_sub, ih, length_law, pow_succ]
    ring

theorem survival_tends_to_zero :
    Filter.Tendsto (fun n => 1 - ∑ k ∈ range n, layer T.weight k)
      Filter.atTop (nhds 0) := by
  simp_rw [T.survival]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one T.failure_nonneg T.transient

theorem lengths_sum : HasSum (layer T.weight) 1 := by
  have h := (hasSum_geometric_of_lt_one T.failure_nonneg T.transient).mul_right
    (1 - T.failure)
  have hd : 0 < 1 - T.failure := sub_pos.mpr T.transient
  rw [inv_mul_cancel hd.ne'] at h
  simpa only [funext T.length_law] using h

theorem normalized : HasSum T.weight 1 :=
  of_layers T.weight_nonneg T.lengths_sum

/-- A cylinder of failed choices has exactly its fresh-draw probability.
The suffix indexing is injective by Trace.prepend_injective. -/
theorem prefix_law (js : List J) :
    HasSum (fun t => T.weight (prepend js t)) (js.map (fun j => T.joint j none)).prod := by
  induction js with
  | nil => exact T.normalized
  | cons j js ih =>
    rw [List.map_cons, List.prod_cons]
    exact ih.mul_left (T.joint j none)

theorem terminal (f : Trace J Y → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hm : ∀ j t, f (retry j t) = f t) :
    HasSum (fun t => T.weight t * f t)
      ((∑ j, ∑ y, T.joint j (some y) * f (stop j y)) / (1 - T.failure)) := by
  apply of_layers (fun t => mul_nonneg (T.weight_nonneg t) (hf t))
  rw [funext (T.terminal_layer f hm)]
  rw [div_eq_inv_mul]
  exact (hasSum_geometric_of_lt_one T.failure_nonneg T.transient).mul_right _

/-- Continue past a failure with multiplier d. With d = 1 this counts
every attempt. With d = 0 on marked pieces it counts only the first hit. -/
theorem reward (r : Trace J Y → ℝ) (fee d : J → ℝ)
    (hr : ∀ t, 0 ≤ r t) (hf : ∀ j, 0 ≤ fee j)
    (hd : ∀ j, 0 ≤ d j) (hd1 : ∀ j, d j ≤ 1)
    (last : ∀ j y, r (stop j y) = fee j)
    (more : ∀ j t, r (retry j t) = fee j + d j * r t) :
    HasSum (fun t => T.weight t * r t)
      ((∑ j, T.marginal j * fee j) / (1 - ∑ j, T.joint j none * d j)) := by
  let a := ∑ j, T.joint j none * fee j
  let q := ∑ j, T.joint j none * d j
  let e := layer (fun t => T.weight t * r t)
  have hpos (t) := mul_nonneg (T.weight_nonneg t) (hr t)
  have hq : q ≤ T.failure := by
    apply sum_le_sum
    intro j _
    exact mul_le_of_le_one_right (T.nonneg j none) (hd1 j)
  have hstep (n : ℕ) : e (n+1) = a * layer T.weight n + q * e n := by
    dsimp only [e]
    rw [layer_succ]
    simp only [weight_retry, more, mul_add, sum_add_distrib]
    dsimp only [a, q]
    rw [sum_mul, sum_mul]
    congr 1
    · apply sum_congr rfl
      intro j _
      rw [layer, mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    · apply sum_congr rfl
      intro j _
      rw [layer, mul_sum]
      apply sum_congr rfl
      intro p _
      ring
  have hb : (∑ j, T.marginal j * fee j) = e 0 + a := by
    dsimp only [e, a]
    rw [layer_zero, add_comm, ← sum_add_distrib]
    simp only [marginal, Fintype.sum_option, add_mul, sum_mul, weight_stop, last]
  apply of_layers hpos
  rw [hb]
  exact renewal (fun n => sum_nonneg fun p _ => hpos _)
    (fun n => sum_nonneg fun p _ => T.weight_nonneg _) T.lengths_sum
    (sum_nonneg fun j _ => mul_nonneg (T.nonneg j none) (hf j))
    (sum_nonneg fun j _ => mul_nonneg (T.nonneg j none) (hd j))
    (hq.trans_lt T.transient) hstep

end Trial

/-- Public data and promises. The only input-dependent oracle is read.
V may vary by address. The capacities m are upper bounds, with no tightness
requirement. No finiteness assumption on the realized input space X. -/
structure Wheel (X : Type*) (Y : Type v) (J : Type u) (I : Type*) (V : I → Type*)
    [Fintype J] [Fintype Y] where
  read : X → (i : I) → V i
  S : J → Finset I
  F : J → X → Y → ℝ
  m : J → ℝ
  P : X → Y → ℝ
  nonneg : ∀ j x y, 0 ≤ F j x y
  cap : ∀ j x, (∑ y, F j x y) ≤ m j
  agree : ∀ j x x', (∀ i ∈ S j, read x i = read x' i) → ∀ y, F j x y = F j x' y
  assemble : ∀ x y, (∑ j, F j x y) = P x y
  unit_mass : ∀ x, (∑ y, P x y) = 1

namespace Wheel

variable {X I : Type*} {V : I → Type*} (W : Wheel X Y J I V)

def Z := ∑ j, W.m j
def slack (j : J) (x : X) := W.m j - ∑ y, W.F j x y
def choose (j : J) := W.m j / W.Z

theorem target_nonneg (x : X) (y : Y) : 0 ≤ W.P x y := by
  rw [← W.assemble]
  exact sum_nonneg fun j _ => W.nonneg j x y

theorem mass_nonneg (x : X) (j : J) : 0 ≤ W.m j :=
  (sum_nonneg fun y _ => W.nonneg j x y).trans (W.cap j x)

theorem slack_nonneg (j : J) (x : X) : 0 ≤ W.slack j x :=
  sub_nonneg.mpr (W.cap j x)

theorem slack_sum (x : X) : (∑ j, W.slack j x) = W.Z - 1 := by
  simp only [slack, sum_sub_distrib]
  rw [sum_comm (f := fun j y => W.F j x y)]
  simp only [W.assemble, W.unit_mass, Z]

theorem one_le_Z (x : X) : 1 ≤ W.Z := by
  apply sub_nonneg.mp
  rw [← W.slack_sum x]
  exact sum_nonneg fun j _ => W.slack_nonneg j x

theorem Z_pos (x : X) : 0 < W.Z := lt_of_lt_of_le zero_lt_one (W.one_le_Z x)

theorem choose_nonneg (x : X) (j : J) : 0 ≤ W.choose j :=
  div_nonneg (W.mass_nonneg x j) (W.Z_pos x).le

theorem choose_total (x : X) : (∑ j, W.choose j) = 1 := by
  unfold choose
  rw [← sum_div]
  exact div_self (W.Z_pos x).ne'

theorem zero_piece (j : J) (h : W.m j = 0) (x : X) (y : Y) : W.F j x y = 0 := by
  have hb := single_le_sum (f := W.F j x) (fun z _ => W.nonneg j x z) (mem_univ y)
  exact le_antisymm ((hb.trans (W.cap j x)).trans h.le) (W.nonneg j x y)

theorem skipped (j : J) (h : W.m j = 0) : W.choose j = 0 := by simp [choose, h]

/-- A complete response for a fixed set of queries. -/
abbrev View (j : J) := (i : {i // i ∈ W.S j}) → V i.val

def view (j : J) (x : X) : W.View j := fun i => W.read x i.val

theorem factors (j : J) {x x' : X} (h : W.view j x = W.view j x') :
    W.F j x = W.F j x' := by
  funext y
  exact W.agree j x x' (fun i hi => congrFun h ⟨i, hi⟩) y

/-- Unused mass means retry. Also used as the default distribution on
impossible views and on choices of probability zero. -/
def reject : Option Y → ℝ
  | none => 1
  | some _ => 0

def given (j : J) (x : X) (o : Option Y) : ℝ :=
  if W.m j = 0 then reject o
  else match o with
    | none => W.slack j x / W.m j
    | some y => W.F j x y / W.m j

/-- A public lookup on the *view*. A representative is chosen from the
known model, and need not be the input that actually answered the queries. -/
def kernel (j : J) (v : W.View j) : Option Y → ℝ := by
  classical
  exact if h : ∃ x, W.view j x = v then W.given j h.choose else reject

theorem kernel_view (j : J) (x : X) : W.kernel j (W.view j x) = W.given j x := by
  classical
  have h : ∃ x', W.view j x' = W.view j x := ⟨x, rfl⟩
  rw [kernel, dif_pos h]
  funext o
  simp only [given, slack, W.factors j h.choose_spec]

theorem reject_total : (∑ o : Option Y, reject o) = 1 := by
  simp [Fintype.sum_option, reject]

theorem given_law (j : J) (x : X) :
    (∀ o, 0 ≤ W.given j x o) ∧ (∑ o, W.given j x o) = 1 := by
  by_cases h : W.m j = 0
  · constructor
    · intro o
      cases o <;> simp [given, h, reject]
    · simpa only [given, if_pos h] using (reject_total (Y := Y))
  constructor
  · intro o
    cases o with
    | none => simpa [given, h] using div_nonneg (W.slack_nonneg j x) (W.mass_nonneg x j)
    | some y => simpa [given, h] using div_nonneg (W.nonneg j x y) (W.mass_nonneg x j)
  · rw [Fintype.sum_option]
    simp only [given, if_neg h, ← sum_div, ← add_div, slack, sub_add_cancel]
    exact div_self h

theorem kernel_law (j : J) (v : W.View j) :
    (∀ o, 0 ≤ W.kernel j v o) ∧ (∑ o, W.kernel j v o) = 1 := by
  classical
  by_cases h : ∃ x, W.view j x = v
  · rw [kernel, dif_pos h]
    exact W.given_law j h.choose
  · rw [kernel, dif_neg h]
    refine ⟨?_, reject_total⟩
    intro o
    cases o <;> simp [reject]

/-- Choose before reading. The second random draw uses only the chosen view. -/
def joint (x : X) (j : J) (o : Option Y) :=
  W.choose j * W.kernel j (W.view j x) o

theorem joint_nonneg (x : X) (j : J) (o : Option Y) : 0 ≤ W.joint x j o :=
  mul_nonneg (W.choose_nonneg x j) ((W.kernel_law j _).1 o)

theorem marginal (x : X) (j : J) : (∑ o, W.joint x j o) = W.choose j := by
  unfold joint
  rw [← mul_sum, (W.kernel_law j _).2, mul_one]

theorem joint_total (x : X) : (∑ j, ∑ o, W.joint x j o) = 1 := by
  simp_rw [W.marginal]
  exact W.choose_total x

theorem joint_success (x : X) (j : J) (y : Y) :
    W.joint x j (some y) = W.F j x y / W.Z := by
  rw [joint, W.kernel_view]
  by_cases h : W.m j = 0
  · simp [W.skipped j h, W.zero_piece j h]
  · simp only [given, if_neg h, choose]
    rw [div_mul_div_comm, mul_comm W.Z, mul_div_mul_left _ _ h]

theorem joint_failure (x : X) (j : J) :
    W.joint x j none = W.slack j x / W.Z := by
  rw [joint, W.kernel_view]
  by_cases h : W.m j = 0
  · simp [W.skipped j h, slack, W.zero_piece j h, h]
  · simp only [given, if_neg h, choose]
    rw [div_mul_div_comm, mul_comm W.Z, mul_div_mul_left _ _ h]

theorem single_output (x : X) (y : Y) :
    (∑ j, W.joint x j (some y)) = W.P x y / W.Z := by
  simp only [W.joint_success, ← sum_div, W.assemble]

theorem single_failure (x : X) : (∑ j, W.joint x j none) = 1 - 1 / W.Z := by
  simp only [W.joint_failure, ← sum_div, W.slack_sum, sub_div, div_self (W.Z_pos x).ne']

def trial (x : X) : Trial J Y where
  joint := W.joint x
  nonneg := W.joint_nonneg x
  total := W.joint_total x
  transient := by
    rw [W.single_failure]
    exact sub_lt_self _ (one_div_pos.mpr (W.Z_pos x))

theorem retry_rate (x : X) : (W.trial x).failure = 1 - 1 / W.Z := W.single_failure x

theorem stopped (x : X) : HasSum (W.trial x).weight 1 :=
  (W.trial x).normalized

theorem tail (x : X) (n : ℕ) :
    1 - ∑ k ∈ range n, layer (W.trial x).weight k = (1 - 1 / W.Z) ^ n := by
  rw [Trial.survival, W.retry_rate]

/-- Every terminal reward has the desired law on (last piece, output).
This identity also allows the user to keep the identity of the last piece. -/
theorem final_law (x : X) (f : J → Y → ℝ) (hf : ∀ j y, 0 ≤ f j y) :
    HasSum (fun t => (W.trial x).weight t * Trace.fold f (fun _ z => z) t)
      (∑ j, ∑ y, W.F j x y * f j y) := by
  have h : ∀ t : Trace J Y, 0 ≤ Trace.fold f (fun _ z => z) t := by
    intro t
    induction t using Trace.inductionOn with
    | base j y => exact hf j y
    | next _ _ ih => exact ih
  have hh := (W.trial x).terminal _ h (fun _ _ => rfl)
  rw [W.retry_rate, sub_sub_cancel] at hh
  have hs (j : J) (y : Y) :
      (W.trial x).joint j (some y) * f j y = (W.F j x y * f j y) / W.Z := by
    rw [← div_mul_eq_mul_div]
    exact congrArg (· * f j y) (W.joint_success x j y)
  simpa only [fold_stop, hs, ← sum_div, div_div_div_cancel_right _ (W.Z_pos x).ne',
    div_one] using hh

def output : Trace J Y → Y := fold (fun _ y => y) (fun _ y => y)

theorem output_law [DecidableEq Y] (x : X) (y : Y) :
    HasSum (fun t => if output t = y then (W.trial x).weight t else 0) (W.P x y) := by
  let f := fun (_ : J) (z : Y) => if z = y then (1 : ℝ) else 0
  have he (t : Trace J Y) :
      Trace.fold f (fun _ z => z) t = if output t = y then (1 : ℝ) else 0 := by
    induction t using Trace.inductionOn with
    | base j z => rfl
    | next _ _ ih => exact ih
  have h := W.final_law x f (by intro j z; dsimp [f]; split <;> simp)
  simp_rw [he] at h
  simpa [f, mul_ite, W.assemble] using h

/-- A shared accounting identity for full bills and first hits. -/
theorem discounted (x : X) (r : Trace J Y → ℝ) (fee d : J → ℝ)
    (hr : ∀ t, 0 ≤ r t) (hf : ∀ j, 0 ≤ fee j)
    (hd : ∀ j, 0 ≤ d j) (hd1 : ∀ j, d j ≤ 1)
    (last : ∀ j y, r (stop j y) = fee j)
    (more : ∀ j t, r (retry j t) = fee j + d j * r t) :
    HasSum (fun t => (W.trial x).weight t * r t)
      ((∑ j, W.m j * fee j) / (1 + ∑ j, W.slack j x * (1 - d j))) := by
  have h := (W.trial x).reward r fee d hr hf hd hd1 last more
  have hm (j : J) : (W.trial x).marginal j * fee j = W.m j * fee j / W.Z := by
    rw [← div_mul_eq_mul_div]
    exact congrArg (· * fee j) (W.marginal x j)
  have hj (j : J) :
      (W.trial x).joint j none * d j = W.slack j x * d j / W.Z := by
    rw [← div_mul_eq_mul_div]
    exact congrArg (· * d j) (W.joint_failure x j)
  have hden : 1 - (∑ j, W.slack j x * d j) / W.Z =
      (1 + ∑ j, W.slack j x * (1 - d j)) / W.Z := by
    simp only [mul_sub, mul_one, sum_sub_distrib, W.slack_sum]
    rw [← add_sub_assoc, add_sub_cancel, sub_div, div_self (W.Z_pos x).ne']
  simpa only [hm, hj, ← sum_div, hden, div_div_div_cancel_right _ (W.Z_pos x).ne'] using h

end Wheel

namespace Trace

/-- Sum of fees over the actual list of choices, including failures. -/
def bill (fee : J → ℝ) : Trace J Y → ℝ :=
  fold (fun j _ => fee j) (fun j z => fee j + z)

theorem bill_nonneg {fee : J → ℝ} (hf : ∀ j, 0 ≤ fee j) (t : Trace J Y) :
    0 ≤ bill fee t := by
  induction t using Trace.inductionOn with
  | base j _ => exact hf j
  | next j t ih => exact add_nonneg (hf j) ih

theorem attempts (t : Trace J Y) : bill (fun _ => 1) t = (t.1 : ℝ) + 1 := by
  induction t using Trace.inductionOn with
  | base _ _ => simp [bill, stop, fold]
  | next _ t ih =>
    change 1 + bill (fun _ => 1) t = ((t.1 + 1 : ℕ) : ℝ) + 1
    rw [ih, Nat.cast_add, Nat.cast_one, add_comm 1]

end Trace

namespace Wheel

variable {X I : Type*} {V : I → Type*} (W : Wheel X Y J I V)

theorem expected_bill (x : X) (fee : J → ℝ) (hf : ∀ j, 0 ≤ fee j) :
    HasSum (fun t => (W.trial x).weight t * bill fee t) (∑ j, W.m j * fee j) := by
  simpa using W.discounted x (bill fee) fee (fun _ => 1) (bill_nonneg hf) hf
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ _ => rfl)
    (fun j t => by simp [bill])

theorem expected_attempts (x : X) :
    HasSum (fun t => (W.trial x).weight t * ((t.1 : ℝ) + 1)) W.Z := by
  simpa only [attempts, mul_one, Z] using
    W.expected_bill x (fun _ => 1) (fun _ => zero_le_one)

/-- The same distribution for every choice of price, including nonadditive
prices, empty supports and different pieces with identical supports. -/
theorem expected_price (x : X) (price : Finset I → ℝ) (hp : ∀ s, 0 ≤ price s) :
    HasSum (fun t => (W.trial x).weight t * bill (fun j => price (W.S j)) t)
      (∑ j, W.m j * price (W.S j)) :=
  W.expected_bill x _ (fun j => hp (W.S j))

end Wheel

section Cache

variable {I : Type*} [DecidableEq I]

/-- The union of supports read on a trace. With an initially empty cache
and no eviction, each address here is fetched exactly once. -/
def Trace.addresses (S : J → Finset I) : Trace J Y → Finset I :=
  Trace.fold (fun j _ => S j) (fun j later => S j ∪ later)

theorem Trace.union_le_bill (S : J → Finset I) (price : Finset I → ℝ)
    (subadd : ∀ a b, price (a ∪ b) ≤ price a + price b) (t : Trace J Y) :
    price (addresses S t) ≤ bill (fun j => price (S j)) t := by
  induction t using Trace.inductionOn with
  | base _ _ => exact le_rfl
  | next j t ih =>
    exact (subadd (S j) (addresses S t)).trans (add_le_add_left ih _)

/-- Online cache, charged once per attempt on its set of misses. -/
def Trace.fetchCost (S : J → Finset I) (price : Finset I → ℝ) (t : Trace J Y) :
    Finset I → ℝ :=
  Trace.fold (fun j _ seen => price (S j \ seen))
    (fun j later seen => price (S j \ seen) + later (seen ∪ S j)) t

theorem Trace.fetch_nonneg (S : J → Finset I) {price : Finset I → ℝ}
    (hp : ∀ s, 0 ≤ price s) (t : Trace J Y) (seen : Finset I) :
    0 ≤ fetchCost S price t seen := by
  induction t using Trace.inductionOn generalizing seen with
  | base j _ => exact hp (S j \ seen)
  | next j _ ih => exact add_nonneg (hp _) (ih (seen ∪ S j))

theorem Trace.fetch_le_bill (S : J → Finset I) {price : Finset I → ℝ}
    (hp : Monotone price) (t : Trace J Y) (seen : Finset I) :
    fetchCost S price t seen ≤ bill (fun j => price (S j)) t := by
  induction t using Trace.inductionOn generalizing seen with
  | base j _ => exact hp (show S j \ seen ⊆ S j from sdiff_subset)
  | next j _ ih =>
    exact add_le_add (hp (show S j \ seen ⊆ S j from sdiff_subset)) (ih (seen ∪ S j))

/-- Multiplicity within an attempt is one per address. -/
def count (A s : Finset I) : ℝ := (A ∩ s).card

def hit (A s : Finset I) : ℝ := if (A ∩ s).Nonempty then 1 else 0

theorem count_nonneg (A s : Finset I) : 0 ≤ count A s := Nat.cast_nonneg _

theorem count_subadd (A a b : Finset I) :
    count A (a ∪ b) ≤ count A a + count A b := by
  unfold count
  rw [inter_union_distrib_left, ← Nat.cast_add]
  exact Nat.cast_le.mpr (card_union_le _ _)

/-- For address counts the online miss bill equals the size of the final
union restricted to the group and excluding any initially cached addresses. -/
theorem fetch_count (S : J → Finset I) (A : Finset I) (t : Trace J Y) (seen : Finset I) :
    fetchCost S (count A) t seen = count A (addresses S t \ seen) := by
  induction t using Trace.inductionOn generalizing seen with
  | base _ _ => rfl
  | next j t ih =>
    change count A (S j \ seen) + fetchCost S (count A) t (seen ∪ S j) =
      count A ((S j ∪ addresses S t) \ seen)
    rw [ih]
    have hu : (S j ∪ addresses S t) \ seen =
        (S j \ seen) ∪ (addresses S t \ (seen ∪ S j)) := by
      ext i
      by_cases h : i ∈ S j <;> simp [h]
    have hd : Disjoint (A ∩ (S j \ seen)) (A ∩ (addresses S t \ (seen ∪ S j))) := by
      apply disjoint_left.mpr
      intro i ha hb
      exact (mem_sdiff.mp (mem_inter.mp hb).2).2
        (mem_union_right _ (mem_sdiff.mp (mem_inter.mp ha).2).1)
    unfold count
    rw [hu, inter_union_distrib_left, card_union_of_disjoint hd, Nat.cast_add]

theorem hit_nonneg (A s : Finset I) : 0 ≤ hit A s := by
  unfold hit
  split <;> simp

theorem hit_le_one (A s : Finset I) : hit A s ≤ 1 := by
  unfold hit
  split <;> simp

theorem hit_le_count (A s : Finset I) : hit A s ≤ count A s := by
  unfold hit count
  split
  · rename_i h
    exact_mod_cast (show 1 ≤ (A ∩ s).card from card_pos.mpr h)
  · exact Nat.cast_nonneg _

theorem hit_union (A a b : Finset I) :
    hit A (a ∪ b) = hit A a + (1 - hit A a) * hit A b := by
  by_cases h : (A ∩ a).Nonempty
  · have hu : (A ∩ a ∪ A ∩ b).Nonempty := by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, mem_union_left _ hi⟩
    simp [hit, inter_union_distrib_left, h, hu]
  · simp [hit, inter_union_distrib_left, not_nonempty_iff_eq_empty.mp h]

theorem count_singletons (A s : Finset I) :
    count A s = ∑ i ∈ A, hit {i} s := by
  have he (i : I) : hit {i} s = if i ∈ s then 1 else 0 := by
    simp [hit, Finset.Nonempty]
  simp only [he, sum_ite_mem A s (fun _ => (1 : ℝ)), count, sum_const, nsmul_eq_mul, mul_one]

/-- N_A includes all unsuccessful attempts. -/
def reads (S : J → Finset I) (A : Finset I) : Trace J Y → ℝ :=
  bill (fun j => count A (S j))

theorem read_event (S : J → Finset I) (A : Finset I) (t : Trace J Y) :
    (A ∩ addresses S t).Nonempty ↔ 0 < reads S A t := by
  induction t using Trace.inductionOn with
  | base j _ =>
    change (A ∩ S j).Nonempty ↔ 0 < count A (S j)
    simp [count, card_pos]
  | next j t ih =>
    change (A ∩ (S j ∪ addresses S t)).Nonempty ↔ 0 < count A (S j) + reads S A t
    have ha : 0 ≤ reads S A t := bill_nonneg (fun _ => count_nonneg _ _) t
    rw [inter_union_distrib_left]
    have hu : (A ∩ S j ∪ A ∩ addresses S t).Nonempty ↔
        (A ∩ S j).Nonempty ∨ (A ∩ addresses S t).Nonempty := by
      simp only [Finset.Nonempty, mem_union, exists_or]
    have hc : (A ∩ S j).Nonempty ↔ 0 < count A (S j) := by simp [count, card_pos]
    rw [hu, ih, hc]
    constructor
    · rintro (h | h)
      · exact add_pos_of_pos_of_nonneg h ha
      · exact add_pos_of_nonneg_of_pos (count_nonneg _ _) h
    · intro h
      by_cases hp : 0 < count A (S j)
      · exact Or.inl hp
      · exact Or.inr (by linarith)

namespace Wheel

variable {X : Type*} {V : I → Type*} (W : Wheel X Y J I V)

/-- The probability that at least one draw touches A. The denominator
charges only slack in pieces that touch A. -/
def hitProb (x : X) (A : Finset I) : ℝ :=
  (∑ j, W.m j * hit A (W.S j)) / (1 + ∑ j, W.slack j x * hit A (W.S j))

theorem hit_law (x : X) (A : Finset I) :
    HasSum (fun t => (W.trial x).weight t * hit A (addresses W.S t)) (W.hitProb x A) := by
  have h := W.discounted x (fun t => hit A (addresses W.S t)) (fun j => hit A (W.S j))
    (fun j => 1 - hit A (W.S j)) (fun _ => hit_nonneg _ _) (fun _ => hit_nonneg _ _)
    (fun _ => sub_nonneg.mpr (hit_le_one _ _)) (fun _ => sub_le_self _ (hit_nonneg _ _))
    (fun _ _ => rfl) (fun j t => hit_union A (W.S j) (addresses W.S t))
  simpa only [sub_sub_cancel, hitProb] using h

theorem positive_read_law (x : X) (A : Finset I) :
    HasSum (fun t => if 0 < reads W.S A t then (W.trial x).weight t else 0)
      (W.hitProb x A) := by
  simpa [hit, read_event, mul_ite] using W.hit_law x A

theorem hit_le_one (x : X) (A : Finset I) : W.hitProb x A ≤ 1 :=
  hasSum_le (fun t => mul_le_of_le_one_right ((W.trial x).weight_nonneg t)
    (PiecePay.hit_le_one _ _)) (W.hit_law x A) (W.stopped x)

theorem dominated_price (x : X) (price : Finset I → ℝ) (hp : ∀ s, 0 ≤ price s)
    (cost : Trace J Y → ℝ) (hc : ∀ t, 0 ≤ cost t)
    (hle : ∀ t, cost t ≤ bill (fun j => price (W.S j)) t) :
    ∃ c, HasSum (fun t => (W.trial x).weight t * cost t) c ∧
      c ≤ ∑ j, W.m j * price (W.S j) := by
  have hall := W.expected_price x price hp
  have hb (t) := mul_le_mul_of_nonneg_left (hle t) ((W.trial x).weight_nonneg t)
  have h := Summable.of_nonneg_of_le
    (fun t => mul_nonneg ((W.trial x).weight_nonneg t) (hc t)) hb hall.summable
  exact ⟨_, h.hasSum, hasSum_le hb h.hasSum hall⟩

/-- A subadditive fee on the final union is bounded in expectation. -/
theorem union_price_le (x : X) (price : Finset I → ℝ) (hp : ∀ s, 0 ≤ price s)
    (subadd : ∀ a b, price (a ∪ b) ≤ price a + price b) :
    ∃ c, HasSum (fun t => (W.trial x).weight t * price (addresses W.S t)) c ∧
      c ≤ ∑ j, W.m j * price (W.S j) :=
  W.dominated_price x price hp _ (fun _ => hp _) (union_le_bill W.S price subadd)

/-- When charging each attempt on its misses, monotonicity suffices. -/
theorem fetch_price_le (x : X) (price : Finset I → ℝ) (hp : ∀ s, 0 ≤ price s)
    (mono : Monotone price) (seen : Finset I) :
    ∃ c, HasSum (fun t => (W.trial x).weight t * fetchCost W.S price t seen) c ∧
      c ≤ ∑ j, W.m j * price (W.S j) :=
  W.dominated_price x price hp _ (fun t => fetch_nonneg W.S hp t seen)
    (fun t => fetch_le_bill W.S mono t seen)

theorem read_law (x : X) (A : Finset I) :
    HasSum (fun t => (W.trial x).weight t * reads W.S A t)
      (∑ j, W.m j * ((A ∩ W.S j).card : ℝ)) :=
  W.expected_price x (count A) (count_nonneg A)

/-- Exact expected number of distinct addresses in A. No independence
between the events of touching different addresses is required. -/
theorem cache_law (x : X) (A : Finset I) :
    HasSum (fun t => (W.trial x).weight t * count A (addresses W.S t))
      (∑ i ∈ A, W.hitProb x {i}) := by
  simp_rw [count_singletons, mul_sum]
  exact hasSum_sum (fun i _ => W.hit_law x {i})

theorem miss_law (x : X) (A : Finset I) :
    HasSum (fun t => (W.trial x).weight t * fetchCost W.S (count A) t ∅)
      (∑ i ∈ A, W.hitProb x {i}) := by
  simp_rw [fetch_count, sdiff_empty]
  exact W.cache_law x A

theorem group_bounds (x : X) (A : Finset I) :
    W.hitProb x A ≤ ∑ i ∈ A, W.hitProb x {i} ∧
    (∑ i ∈ A, W.hitProb x {i}) ≤ ∑ j, W.m j * ((A ∩ W.S j).card : ℝ) := by
  have hc := W.cache_law x A
  constructor
  · exact hasSum_le (fun t => mul_le_mul_of_nonneg_left (hit_le_count _ _)
      ((W.trial x).weight_nonneg t)) (W.hit_law x A) hc
  · exact hasSum_le (fun t => mul_le_mul_of_nonneg_left
      (union_le_bill W.S (count A) (count_subadd A) t)
      ((W.trial x).weight_nonneg t)) hc (W.read_law x A)

end Wheel
end Cache

/-- Section 1, right side of (1). The empty support is the public baseline,
the left summand indexes singletons, the right summand indexes corrections. -/
theorem Wheel.section_one {X I E : Type*} {V : I → Type*}
    [Fintype I] [Fintype E] [DecidableEq I]
    (W : Wheel X Y (Option (I ⊕ E)) I V)
    (base : W.S none = ∅) (single : ∀ i, W.S (some (.inl i)) = {i})
    (x : X) (A : Finset I) :
    HasSum (fun t => (W.trial x).weight t * reads W.S A t)
      ((∑ i ∈ A, W.m (some (.inl i))) +
        ∑ e, ((A ∩ W.S (some (.inr e))).card : ℝ) * W.m (some (.inr e))) ∧
    W.hitProb x A ≤ (∑ i ∈ A, W.m (some (.inl i))) +
      ∑ e, ((A ∩ W.S (some (.inr e))).card : ℝ) * W.m (some (.inr e)) := by
  have h : (∑ j, W.m j * ((A ∩ W.S j).card : ℝ)) =
      (∑ i ∈ A, W.m (some (.inl i))) +
      ∑ e, ((A ∩ W.S (some (.inr e))).card : ℝ) * W.m (some (.inr e)) := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp only [base, inter_empty, card_empty, Nat.cast_zero, mul_zero, zero_add, single]
    congr 1
    · have hs (i : I) :
          W.m (some (.inl i)) * ((A ∩ {i}).card : ℝ) =
          if i ∈ A then W.m (some (.inl i)) else 0 := by
        by_cases hi : i ∈ A
        · simp [inter_singleton_of_mem hi, hi]
        · simp [inter_singleton_of_not_mem hi, hi]
      simp only [hs, sum_ite_mem univ A (fun i => W.m (some (.inl i))), univ_inter]
    · exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [← h]
  exact ⟨W.read_law x A, (W.group_bounds x A).1.trans (W.group_bounds x A).2⟩

namespace Counterexample

/-!
Two pieces share a selector address. Each piece reads its own data bit and
the selector, and succeeds precisely when selected by that bit. Both capacities
are tight. A price charging only sets that contain *both* data addresses is
monotone but fails subadditivity.
-/

abbrev Address := Option Bool
abbrev Input := Address → Bool

def support (j : Bool) : Finset Address := {none, some j}

def exampleWheel : Wheel Input Bool Bool Address (fun _ => Bool) where
  read x i := x i
  S := support
  m _ := 1
  F j x y := if j = x none then if y = x (some j) then 1 else 0 else 0
  P x y := if y = x (some (x none)) then 1 else 0
  nonneg := by
    intro j x y
    dsimp only
    split
    · split <;> simp
    · exact le_rfl
  cap := by
    intro j x
    by_cases h : j = x none <;> simp [h]
  agree := by
    intro j x z he y
    dsimp only at he ⊢
    rw [he none (by simp [support]), he (some j) (by simp [support])]
  assemble := by
    intro x y
    exact Fintype.sum_ite_eq' (x none)
      (fun j => if y = x (some j) then (1 : ℝ) else 0)
  unit_mass := by
    intro x
    simp

theorem tight (j : Bool) : ∃ x, (∑ y, exampleWheel.F j x y) = exampleWheel.m j := by
  exact ⟨fun _ => j, by simp [exampleWheel]⟩

def price (s : Finset Address) : ℝ :=
  if some false ∈ s ∧ some true ∈ s then 1 else 0

theorem price_nonneg (s) : 0 ≤ price s := by
  unfold price
  split <;> simp

theorem price_mono : Monotone price := by
  intro a b hab
  by_cases h : some false ∈ a ∧ some true ∈ a
  · have hb : some false ∈ b ∧ some true ∈ b := ⟨hab h.1, hab h.2⟩
    simp [price, h, hb]
  · simpa [price, h] using price_nonneg b

theorem full_bill (x : Input) :
    HasSum (fun t => (exampleWheel.trial x).weight t *
      bill (fun j => price (exampleWheel.S j)) t) 0 := by
  have hz (j : Bool) : price (exampleWheel.S j) = 0 := by
    cases j <;> simp [exampleWheel, support, price]
  simpa only [hz, mul_zero, sum_const_zero] using
    exampleWheel.expected_price x price price_nonneg

theorem price_as_hits (s : Finset Address) :
    price s = hit {some false} s + hit {some true} s - hit {some false, some true} s := by
  by_cases hf : some false ∈ s <;> by_cases ht : some true ∈ s <;>
    simp [hit, price, Finset.Nonempty, hf, ht, or_and_right, exists_or]

/-- The union bill has strictly larger expectation than the repeated bill
even under a monotone, nonnegative price with price of the empty set zero. -/
theorem union_bill :
    HasSum (fun t => (exampleWheel.trial (fun _ => true)).weight t *
      price (addresses exampleWheel.S t)) (1 / 2) := by
  let x : Input := fun _ => true
  have h := ((exampleWheel.hit_law x {some false}).add
    (exampleWheel.hit_law x {some true})).sub
    (exampleWheel.hit_law x {some false, some true})
  have hp : exampleWheel.hitProb x {some false} + exampleWheel.hitProb x {some true} -
      exampleWheel.hitProb x {some false, some true} = 1 / 2 := by
    norm_num [Wheel.hitProb, Wheel.slack, exampleWheel, support, Fintype.sum_bool, x,
      hit, Finset.Nonempty, or_and_right, exists_or]
  rw [hp] at h
  simp_rw [price_as_hits, mul_sub, mul_add]
  exact h

end Counterexample

end PiecePay

#print axioms PiecePay.renewal
#print axioms PiecePay.Trial.normalized
#print axioms PiecePay.Trial.prefix_law
#print axioms PiecePay.Trial.survival_tends_to_zero
#print axioms PiecePay.Trial.reward
#print axioms PiecePay.Wheel.kernel_law
#print axioms PiecePay.Wheel.kernel_view
#print axioms PiecePay.Wheel.joint_success
#print axioms PiecePay.Wheel.joint_failure
#print axioms PiecePay.Wheel.single_output
#print axioms PiecePay.Wheel.single_failure
#print axioms PiecePay.Wheel.stopped
#print axioms PiecePay.Wheel.tail
#print axioms PiecePay.Wheel.final_law
#print axioms PiecePay.Wheel.output_law
#print axioms PiecePay.Wheel.expected_attempts
#print axioms PiecePay.Wheel.expected_price
#print axioms PiecePay.Wheel.positive_read_law
#print axioms PiecePay.Wheel.union_price_le
#print axioms PiecePay.Wheel.fetch_price_le
#print axioms PiecePay.Wheel.cache_law
#print axioms PiecePay.Wheel.miss_law
#print axioms PiecePay.Wheel.group_bounds
#print axioms PiecePay.Wheel.section_one
#print axioms PiecePay.Counterexample.full_bill
#print axioms PiecePay.Counterexample.union_bill
