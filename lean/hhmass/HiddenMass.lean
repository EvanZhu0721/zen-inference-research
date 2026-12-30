import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Common hidden mass in one adaptive block

A history remembers both the proposed queries and their answers. Each legal
query must have its own binary split of the *same* incoming mass. There is
no distribution over queries. The first `n` queries are below the price.
-/

noncomputable section
namespace HiddenMass

inductive History (Q : Type*) where
  | root
  | step (u : History Q) (q : Q) (v : Bool)

variable {Q : Type*}

def History.depth : History Q → ℕ
  | .root => 0
  | .step u _ _ => u.depth + 1

abbrev Menu (Q : Type*) := History Q → Q → Prop
abbrev Mass (Q : Type*) := History Q → ℝ
abbrev Labels (Q : Type*) := Bool → Mass Q

/-- Syntactic history, including cylinders of mass zero. -/
inductive Live (ask : Menu Q) (n : ℕ) : History Q → Prop where
  | root : Live ask n .root
  | step {u : History Q} {q : Q} (prev : Live ask n u)
      (lt : u.depth < n) (ok : ask u q) (v : Bool) :
      Live ask n (.step u q v)

variable {ask : Menu Q} {n : ℕ} {p : Labels Q} {x h : Mass Q} {u : History Q}

theorem Live.depth_le (hu : Live ask n u) : u.depth ≤ n := by
  cases hu with
  | root => exact Nat.zero_le _
  | step _ lt _ _ => exact lt

theorem Live.change {m : ℕ} (hu : Live ask n u) (d : u.depth ≤ m) :
    Live ask m u := by
  induction hu with
  | root => exact .root
  | step _ _ ok v ih =>
    exact .step (ih (Nat.le_of_lt d)) d ok v

/-- Conservation is per query, not across different proposed queries. -/
structure Flow (ask : Menu Q) (n : ℕ) (x : Mass Q) : Prop where
  nn : ∀ {u}, Live ask n u → 0 ≤ x u
  split : ∀ {u q}, Live ask n u → u.depth < n → ask u q →
    x u = x (.step u q false) + x (.step u q true)

/-- Local requirements on a capacity. They contain no chosen split. -/
structure Feasible (ask : Menu Q) (n : ℕ) (p : Labels Q) (h : Mass Q) : Prop where
  nn : ∀ {u}, Live ask n u → 0 ≤ h u
  bound : ∀ {u}, Live ask n u → ∀ b, h u ≤ p b u
  cover : ∀ {u q}, Live ask n u → u.depth < n → ask u q →
    h u ≤ h (.step u q false) + h (.step u q true)

/-! ## The capacity from deterministic prediction error -/

/-- An adaptive predictor can stop early. Its subtrees may be unrelated. -/
inductive Test (ask : Menu Q) (n : ℕ) : History Q → Type _ where
  | guess {u} (b : Bool) : Test ask n u
  | query {u} (q : Q) (lt : u.depth < n) (ok : ask u q)
      (left : Test ask n (.step u q false))
      (right : Test ask n (.step u q true)) : Test ask n u

/-- A wrong terminal guess costs the entire opposite-label cylinder. -/
def error (p : Labels Q) : {u : History Q} → Test ask n u → ℝ
  | u, .guess b => p (!b) u
  | _, .query _ _ _ left right => error p left + error p right

/-- Infima also allow infinite menus. There is always a constant guess. -/
def best (ask : Menu Q) (n : ℕ) (p : Labels Q) (u : History Q) : ℝ :=
  sInf (Set.range fun t : Test ask n u => error p t)

theorem errors_nonempty (ask : Menu Q) (n : ℕ) (p : Labels Q) (u : History Q) :
    (Set.range fun t : Test ask n u => error p t).Nonempty :=
  ⟨_, .guess false, rfl⟩

theorem error_nonneg (hp : ∀ b, Flow ask n (p b)) (hu : Live ask n u)
    (t : Test ask n u) : 0 ≤ error p t := by
  induction t with
  | guess b => exact (hp (!b)).nn hu
  | query _ lt ok _ _ ih₀ ih₁ =>
    exact add_nonneg (ih₀ (.step hu lt ok false)) (ih₁ (.step hu lt ok true))

theorem best_le_error (hp : ∀ b, Flow ask n (p b)) (hu : Live ask n u)
    (t : Test ask n u) : best ask n p u ≤ error p t := by
  apply csInf_le _ (Set.mem_range_self t)
  refine ⟨0, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact error_nonneg hp hu s

theorem le_best (a : ℝ) (bound : ∀ t : Test ask n u, a ≤ error p t) :
    a ≤ best ask n p u := by
  apply le_csInf (errors_nonempty ..)
  rintro _ ⟨s, rfl⟩
  exact bound s

/-- Grafting any two tests proves the recursive inequality even if neither
subproblem attains its infimum. -/
theorem best_feasible (hp : ∀ b, Flow ask n (p b)) :
    Feasible ask n p (best ask n p) where
  nn hu := le_best 0 (error_nonneg hp hu)
  bound := by
    intro u hu b
    cases b
    · exact best_le_error hp hu (.guess true)
    · exact best_le_error hp hu (.guess false)
  cover := by
    intro u q hu lt ok
    apply sub_le_iff_le_add.mp
    apply le_best
    intro l
    apply sub_le_comm.mp
    apply le_best
    intro r
    exact sub_le_iff_le_add'.mpr (best_le_error hp hu (.query q lt ok l r))

/-- Every capacity is bounded by every adaptive predictor's error. -/
theorem Feasible.le_error (fh : Feasible ask n p h) (hu : Live ask n u)
    (t : Test ask n u) : h u ≤ error p t := by
  induction t with
  | guess b => exact fh.bound hu (!b)
  | query _ lt ok _ _ ih₀ ih₁ =>
    exact (fh.cover hu lt ok).trans
      (add_le_add (ih₀ (.step hu lt ok false)) (ih₁ (.step hu lt ok true)))

theorem Feasible.le_best (fh : Feasible ask n p h) (hu : Live ask n u) :
    h u ≤ best ask n p u :=
  HiddenMass.le_best _ (fh.le_error hu)

/-! ## A single allocation for all legal queries -/

/-- Fill the false child up to its capacity. The true child gets the rest. -/
def allocate (h : Mass Q) (A : ℝ) : Mass Q
  | .root => A
  | .step u q v =>
    let a := allocate h A u
    let z := min a (h (.step u q false))
    if v then a - z else z

variable {A : ℝ}

theorem allocation_bounds (fh : Feasible ask n p h)
    (ha : 0 ≤ A) (cap : A ≤ h .root) (hu : Live ask n u) :
    0 ≤ allocate h A u ∧ allocate h A u ≤ h u := by
  induction hu with
  | root => exact ⟨ha, cap⟩
  | @step u q prev lt ok v ih =>
    have h₀ := fh.nn (.step prev lt ok false)
    have h₁ := fh.nn (.step prev lt ok true)
    cases v with
    | false => exact ⟨le_min ih.1 h₀, min_le_right _ _⟩
    | true =>
      refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
      change allocate h A u - min (allocate h A u) (h (.step u q false)) ≤ _
      rw [sub_le_comm]
      exact le_min (sub_le_self _ h₁) (sub_le_iff_le_add.mpr (ih.2.trans (fh.cover prev lt ok)))

theorem allocation_flow (fh : Feasible ask n p h) (ha : 0 ≤ A) (cap : A ≤ h .root) :
    Flow ask n (allocate h A) where
  nn hu := (allocation_bounds fh ha cap hu).1
  split := by
    intro u q _ _ _
    simp only [allocate, Bool.false_eq_true, ↓reduceIte, add_sub_cancel]

theorem allocation_dominated (fh : Feasible ask n p h) (ha : 0 ≤ A) (cap : A ≤ h .root)
    (hu : Live ask n u) (b : Bool) : allocate h A u ≤ p b u :=
  (allocation_bounds fh ha cap hu).2.trans (fh.bound hu b)

/-- The exact unnormalized common-flow criterion. Domination is required
simultaneously for both labels, at every legal prefix. -/
theorem common_iff (hp : ∀ b, Flow ask n (p b)) (ha : 0 ≤ A) :
    (∃ a : Mass Q, a .root = A ∧ Flow ask n a ∧
      ∀ {u}, Live ask n u → ∀ b, a u ≤ p b u) ↔ A ≤ best ask n p .root := by
  constructor
  · rintro ⟨a, rfl, fa, dom⟩
    have fh : Feasible ask n p a := ⟨fa.nn, dom, fun hu lt ok => (fa.split hu lt ok).le⟩
    exact fh.le_best .root
  · intro cap
    have fh := best_feasible hp
    exact ⟨allocate _ A, rfl, allocation_flow fh ha cap, allocation_dominated fh ha cap⟩

/-! ## From mass conservation to probability on paths -/

abbrev Rule (Q : Type*) := History Q → Q → Bool → ℝ

/-- A binary answer distribution at every allowed query. -/
def Kernel (ask : Menu Q) (n : ℕ) (k : Rule Q) : Prop :=
  ∀ {u q}, Live ask n u → u.depth < n → ask u q →
    (∀ v, 0 ≤ k u q v) ∧ k u q false + k u q true = 1

/-- Deterministically answer false at a zero denominator. -/
def coin (x : Mass Q) (u : History Q) (q : Q) (v : Bool) : ℝ :=
  if x u = 0 then (if v then 0 else 1) else x (.step u q v) / x u

/-- The product of answer probabilities along the actual ordered history. -/
def path (k : Rule Q) : Mass Q
  | .root => 1
  | .step u q v => path k u * k u q v

variable {q : Q} {k : Rule Q}

theorem Flow.coin_kernel (fx : Flow ask n x) : Kernel ask n (coin x) := by
  intro u q hu lt ok
  by_cases z : x u = 0
  · constructor
    · intro v
      cases v <;> simp [coin, z]
    · simp [coin, z]
  · constructor
    · intro v
      simpa only [coin, if_neg z] using
        div_nonneg (fx.nn (.step hu lt ok v)) (fx.nn hu)
    · simp only [coin, if_neg z, ← add_div, ← fx.split hu lt ok, div_self z]

theorem Flow.mul_coin (fx : Flow ask n x) (hu : Live ask n u) (lt : u.depth < n)
    (ok : ask u q) (v : Bool) : x u * coin x u q v = x (.step u q v) := by
  by_cases z : x u = 0
  · have sp := fx.split hu lt ok
    have h₀ := fx.nn (.step hu lt ok false)
    have h₁ := fx.nn (.step hu lt ok true)
    rw [z, zero_mul]
    cases v <;> linarith only [sp, z, h₀, h₁]
  · rw [coin, if_neg z, mul_div_cancel₀ _ z]

theorem Flow.mul_path (fx : Flow ask n x) (hu : Live ask n u) :
    x .root * path (coin x) u = x u := by
  induction hu with
  | root => exact mul_one _
  | step prev lt ok v ih => rw [path, ← mul_assoc, ih, fx.mul_coin prev lt ok v]

theorem Kernel.path_flow (hk : Kernel ask n k) : Flow ask n (path k) where
  nn := by
    intro u hu
    induction hu with
    | root => exact zero_le_one
    | step prev lt ok v ih => exact mul_nonneg ih ((hk prev lt ok).1 v)
  split := by
    intro u q hu lt ok
    simp only [path, ← mul_add, (hk hu lt ok).2, mul_one]

/-! ## A common hiding probability, including for unequal label priors -/

variable {r : ℝ} {a : Mass Q}

def gamma (p : Labels Q) (r A : ℝ) (b : Bool) : ℝ :=
  r * p b .root / A

def visible (p : Labels Q) (r A : ℝ) (a : Mass Q) (b : Bool) : Mass Q :=
  fun u => p b u - gamma p r A b * a u

/-- At zero budget the numerator must vanish as well. -/
theorem gamma_spec (hp : 0 < p b .root) (hr : 0 ≤ r) (ha : r * p b .root ≤ A) :
    0 ≤ gamma p r A b ∧ gamma p r A b ≤ 1 ∧
      gamma p r A b * A = r * p b .root := by
  have nn := mul_nonneg hr hp.le
  rcases (nn.trans ha).eq_or_lt with z | pos
  · have hz := le_antisymm (ha.trans_eq z.symm) nn
    simp [gamma, hz]
  · exact ⟨div_nonneg nn pos.le, (div_le_one pos).mpr ha, div_mul_cancel₀ _ pos.ne'⟩

theorem visible_flow (hp : Flow ask n (p b)) (fa : Flow ask n a)
    (dom : ∀ {u}, Live ask n u → a u ≤ p b u) (hg : gamma p r A b ≤ 1) :
    Flow ask n (visible p r A a b) where
  nn hu := sub_nonneg.mpr ((mul_le_of_le_one_left (fa.nn hu) hg).trans (dom hu))
  split := by
    intro u q hu lt ok
    simp only [visible, hp.split hu lt ok, fa.split hu lt ok, mul_add]
    exact sub_add_sub_comm .. |>.symm

/-- The two kernels are run separately. The hidden rule cannot inspect b.
Only the mixture, with the same weight r for each b, must be exact. -/
structure Simulates (ask : Menu Q) (n : ℕ) (p : Labels Q) (r : ℝ)
    (hidden : Rule Q) (shown : Bool → Rule Q) : Prop where
  rate : 0 ≤ r ∧ r ≤ 1
  hidden_kernel : Kernel ask n hidden
  visible_kernel : ∀ b, Kernel ask n (shown b)
  recover : ∀ {u}, Live ask n u → ∀ b,
    r * path hidden u + (1 - r) * path (shown b) u = p b u / p b .root

/-- All terms in the cylinder identity, with one simultaneous allocation. -/
structure Calibrated (ask : Menu Q) (n : ℕ) (p : Labels Q)
    (h : Mass Q) (r A : ℝ) (a : Mass Q) : Prop where
  start : a .root = A
  common : Flow ask n a
  fits : ∀ {u}, Live ask n u → a u ≤ h u
  scales : ∀ b, 0 ≤ gamma p r A b ∧ gamma p r A b ≤ 1 ∧
    gamma p r A b * A = r * p b .root
  remainder : ∀ b, Flow ask n (visible p r A a b)
  hidden_part : ∀ {u}, Live ask n u → ∀ b,
    r * path (coin a) u = gamma p r A b * a u / p b .root
  visible_part : ∀ {u}, Live ask n u → ∀ b,
    (1 - r) * path (coin (visible p r A a b)) u = visible p r A a b u / p b .root
  simulation : Simulates ask n p r (coin a) (fun b => coin (visible p r A a b))

/-- No sampling oracle or prior allocation is assumed. The root needs room
for both r-scaled labels. A larger initial budget is allowed up to h. -/
theorem calibrate (hp : ∀ b, Flow ask n (p b)) (pos : ∀ b, 0 < p b .root)
    (fh : Feasible ask n p h) (hr : 0 ≤ r) (need : ∀ b, r * p b .root ≤ A)
    (cap : A ≤ h .root) :
    Calibrated ask n p h r A (allocate h A) := by
  have ha := (mul_nonneg hr (pos false).le).trans (need false)
  have hr₁ : r ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pos false)
    rw [one_mul]
    exact (need false).trans (cap.trans (fh.bound .root false))
  have fa := allocation_flow fh ha cap
  have sg := fun b => gamma_spec (pos b) hr (need b)
  have fv := fun b => visible_flow (hp b) fa
    (fun hu => allocation_dominated fh ha cap hu b) (sg b).2.1
  have hid : ∀ {u}, Live ask n u → ∀ b,
      r * path (coin (allocate h A)) u = gamma p r A b * allocate h A u / p b .root := by
    intro u hu b
    rw [eq_div_iff (pos b).ne', mul_right_comm, ← (sg b).2.2, mul_assoc]
    exact congrArg (gamma p r A b * ·) (fa.mul_path hu)
  have vis : ∀ {u}, Live ask n u → ∀ b,
      (1 - r) * path (coin (visible p r A (allocate h A) b)) u =
      visible p r A (allocate h A) b u / p b .root := by
    intro u hu b
    have root : (1 - r) * p b .root = visible p r A (allocate h A) b .root := by
      rw [sub_mul, one_mul, ← (sg b).2.2]
      rfl
    rw [eq_div_iff (pos b).ne', mul_right_comm, root]
    exact (fv b).mul_path hu
  refine ⟨rfl, fa, fun hu => (allocation_bounds fh ha cap hu).2, sg, fv, hid, vis,
    ⟨hr, hr₁⟩, fa.coin_kernel, fun b => (fv b).coin_kernel, ?_⟩
  intro u hu b
  rw [hid hu b, vis hu b, ← add_div, visible, add_sub_cancel]

def budget (p : Labels Q) (r : ℝ) : ℝ :=
  r * max (p false .root) (p true .root)

/-- The root choice in the manuscript. -/
theorem simulate (hp : ∀ b, Flow ask n (p b)) (pos : ∀ b, 0 < p b .root)
    (fh : Feasible ask n p h) (hr : 0 ≤ r) (cap : budget p r ≤ h .root) :
    Calibrated ask n p h r (budget p r) (allocate h (budget p r)) := by
  apply calibrate hp pos fh hr _ cap
  intro b
  apply mul_le_mul_of_nonneg_left _ hr
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Even the weak error bound supplies positive priors and strict slack.
The depth n is w - 1, including the case w = 1. -/
theorem four_fifths (hp : ∀ b, Flow ask n (p b))
    (total : p false .root + p true .root = 1)
    (hard : (9 : ℝ) / 20 ≤ best ask n p .root) :
    budget p (4 / 5) < best ask n p .root ∧
    Calibrated ask n p (best ask n p) (4 / 5) (budget p (4 / 5))
      (allocate (best ask n p) (budget p (4 / 5))) := by
  have fh := best_feasible hp
  have lb := fun b => hard.trans (fh.bound .root b)
  have pos : ∀ b, 0 < p b .root := fun b => by linarith only [lb b]
  have cap : budget p (4 / 5) < best ask n p .root := by
    unfold budget
    rcases le_total (p false .root) (p true .root) with hft | htf
    · rw [max_eq_right hft]
      linarith only [hard, total, lb false]
    · rw [max_eq_left htf]
      linarith only [hard, total, lb true]
  exact ⟨cap, simulate hp pos fh (by linarith) cap.le⟩

/-! ## The first paid query and every later answer -/

variable {m : ℕ} {shown : Bool → Rule Q}

theorem Flow.restrict (fx : Flow ask m x) (le : n ≤ m) : Flow ask n x where
  nn hu := fx.nn (hu.change (hu.depth_le.trans le))
  split hu lt ok := fx.split (hu.change (hu.depth_le.trans le)) (lt.trans_le le) ok

/-- Before query n+1 use the unpaid rule. Then switch to the law of the
actual label conditioned on the entire history. -/
def handoff (n : ℕ) (before after : Rule Q) : Rule Q :=
  fun u => if u.depth < n then before u else after u

theorem handoff_kernel (hk : Kernel ask n k) (hl : Kernel ask m l) :
    Kernel ask m (handoff n k l) := by
  intro u q hu lt ok
  by_cases unpaid : u.depth < n
  · simpa only [handoff, if_pos unpaid] using hk (hu.change unpaid.le) unpaid ok
  · simpa only [handoff, if_neg unpaid] using hl hu lt ok

theorem handoff_prefix (k l : Rule Q) (d : u.depth ≤ n) :
    path (handoff n k l) u = path k u := by
  induction u with
  | root => rfl
  | step u q v ih =>
    have unpaid : u.depth < n := d
    rw [path, ih unpaid.le, path, handoff, if_pos unpaid]

/-- Both statuses use the same label-specific continuation at the price.
The conclusion holds at *every* prefix through any finite horizon m. -/
theorem Simulates.extend (s : Simulates ask n p r k shown)
    (hp : ∀ b, Flow ask m (p b)) (b : Bool) :
    Kernel ask m (handoff n k (coin (p b))) ∧
    Kernel ask m (handoff n (shown b) (coin (p b))) ∧
    ∀ {u}, Live ask m u →
      r * path (handoff n k (coin (p b))) u +
        (1 - r) * path (handoff n (shown b) (coin (p b))) u = p b u / p b .root := by
  refine ⟨handoff_kernel s.hidden_kernel (hp b).coin_kernel,
    handoff_kernel (s.visible_kernel b) (hp b).coin_kernel, ?_⟩
  intro u hu
  induction hu with
  | root => exact s.recover .root b
  | @step u q prev lt ok v ih =>
    by_cases unpaid : u.depth < n
    · have d : (u.step q v).depth ≤ n := unpaid
      rw [handoff_prefix _ _ d, handoff_prefix _ _ d]
      exact s.recover (.step (prev.change unpaid.le) unpaid ok v) b
    · have sw : ∀ before, handoff n before (coin (p b)) u = coin (p b) u := by
        intro before
        exact if_neg unpaid
      simp only [path, sw, ← mul_assoc, ← add_mul, ih, div_mul_eq_mul_div,
        (hp b).mul_coin prev lt ok v]

/-! ## Which hiding rates are possible?

The paper uses a sufficient budget test on raw joint masses. For an exact
criterion, run the same error calculation on the two conditional laws.
-/

def conditional (p : Labels Q) : Labels Q :=
  fun b u => p b u / p b .root

theorem conditional_flow (hp : ∀ b, Flow ask n (p b)) (b : Bool) :
    Flow ask n (conditional p b) where
  nn hu := div_nonneg ((hp b).nn hu) ((hp b).nn .root)
  split := by
    intro u q hu lt ok
    simp only [conditional, ← add_div, ← (hp b).split hu lt ok]

theorem conditional_root (pos : ∀ b, 0 < p b .root) (b : Bool) :
    conditional p b .root = 1 := div_self (pos b).ne'

/-- Necessity uses just the hidden path product of any proposed simulation.
Sufficiency uses the recursive allocation on the normalized instance. -/
theorem simulation_iff (hp : ∀ b, Flow ask n (p b)) (pos : ∀ b, 0 < p b .root)
    (hr : 0 ≤ r) :
    (∃ k shown, Simulates ask n p r k shown) ↔ r ≤ best ask n (conditional p) .root := by
  have hc := conditional_flow hp
  constructor
  · rintro ⟨k, shown, s⟩
    apply (common_iff hc hr).mp
    refine ⟨fun u => r * path k u, mul_one _, ?_, ?_⟩
    · have fk := Kernel.path_flow s.hidden_kernel
      exact ⟨fun hu => mul_nonneg hr (fk.nn hu), fun hu lt ok => by
        rw [fk.split hu lt ok, mul_add]⟩
    · intro u hu b
      rw [conditional, ← s.recover hu b]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr s.rate.2)
        ((Kernel.path_flow (s.visible_kernel b)).nn hu))
  · intro cap
    have one := conditional_root pos
    have cp : ∀ b, 0 < conditional p b .root := fun b => (one b).symm ▸ zero_lt_one
    have need : ∀ b, r * conditional p b .root ≤ r := by
      intro b
      rw [one, mul_one]
    have s := (calibrate hc cp (best_feasible hc) hr need cap).simulation
    refine ⟨_, _, s.rate, s.hidden_kernel, s.visible_kernel, ?_⟩
    intro u hu b
    rw [s.recover hu b, one b, div_one]
    rfl

/-- The supremal rate is attained, even with infinite query menus. -/
theorem optimal_rate (hp : ∀ b, Flow ask n (p b)) (pos : ∀ b, 0 < p b .root) :
    IsGreatest {r : ℝ | ∃ k shown, Simulates ask n p r k shown}
      (best ask n (conditional p) .root) := by
  constructor
  · have nn := (best_feasible (conditional_flow hp)).nn .root
    exact (simulation_iff hp pos nn).mpr le_rfl
  · rintro r ⟨k, shown, s⟩
    exact (simulation_iff hp pos s.rate.1).mp ⟨k, shown, s⟩

/-- If the conditional laws agree before payment but the priors differ,
hiding always is valid, although the paper's raw budget test rejects it. -/
theorem raw_test_gap (hp : ∀ b, Flow ask n (p b)) (pos : ∀ b, 0 < p b .root)
    (unequal : p false .root < p true .root)
    (same : ∀ {u}, Live ask n u → conditional p false u = conditional p true u) :
    (∃ k shown, Simulates ask n p 1 k shown) ∧ best ask n p .root < budget p 1 := by
  constructor
  · apply (simulation_iff hp pos zero_le_one).mpr
    apply (common_iff (conditional_flow hp) zero_le_one).mp
    refine ⟨conditional p false, conditional_root pos false, conditional_flow hp false, ?_⟩
    intro u hu b
    cases b
    · exact le_rfl
    · exact (same hu).le
  · rw [budget, one_mul, max_eq_right unequal.le]
    exact ((best_feasible hp).bound .root false).trans_lt unequal

/-- A fixed hidden status cannot preserve two distinct conditional laws. -/
theorem fixed_hidden_obstruction (different : conditional p false u ≠ conditional p true u)
    (k : Rule Q) : ¬ ∀ b, path k u = conditional p b u := by
  intro both
  exact different ((both false).symm.trans (both true))

/-! ## Realization on a finite physical block -/

namespace Block

variable {X : Type*} [Fintype X] (read : Q → X → Bool) (label : X → Bool) (μ : X → ℝ)

/-- Repeated queries are checked against the same input x. -/
def agrees : History Q → X → Bool
  | .root, _ => true
  | .step u q v, x => agrees u x && (read q x == v)

def atom (b : Bool) (u : History Q) (x : X) : ℝ :=
  if label x = b ∧ agrees read u x then μ x else 0

def law : Labels Q :=
  fun b u => ∑ x, atom read label μ b u x

theorem root_total :
    law read label μ false .root + law read label μ true .root = ∑ x, μ x := by
  rw [law, law, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases hx : label x <;> simp [atom, agrees, hx]

theorem law_flow (ask : Menu Q) (n : ℕ) (nn : ∀ x, 0 ≤ μ x) (b : Bool) :
    Flow ask n (law read label μ b) where
  nn := by
    intro u _
    apply Finset.sum_nonneg
    intro x _
    exact ite_nonneg (nn x) le_rfl
  split := by
    intro u q _ _ _
    simp only [law, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases hx : read q x <;> simp [atom, agrees, hx]

def predict : {u : History Q} → Test ask n u → X → Bool
  | _, .guess b, _ => b
  | _, .query q _ _ left right, x =>
    if read q x then predict right x else predict left x

/-- The error used by best is the ordinary mass of mistakes on this
cylinder, with no renormalization at internal nodes. -/
theorem error_eq (t : Test ask n u) :
    error (law read label μ) t =
      ∑ x, if label x ≠ predict read t x ∧ agrees read u x then μ x else 0 := by
  induction t with
  | guess b =>
    rw [error, law]
    apply Finset.sum_congr rfl
    intro x _
    cases hx : label x <;> cases b <;> simp [atom, predict, hx]
  | query q _ _ _ _ ih₀ ih₁ =>
    rw [error, ih₀, ih₁, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases hx : read q x <;> simp [predict, agrees, hx]

/-- Direct entry point for a hard input distribution. Only the mass of
mistakes of ordinary deterministic predictors occurs in the premise. -/
theorem from_predictors (nn : ∀ x, 0 ≤ μ x) (total : ∑ x, μ x = 1)
    (hard : ∀ t : Test ask n .root, (9 : ℝ) / 20 ≤
      ∑ x, if label x ≠ predict read t x then μ x else 0) :
    let p := law read label μ
    let h := best ask n p
    Calibrated ask n p h (4 / 5) (budget p (4 / 5)) (allocate h (budget p (4 / 5))) := by
  have hp := law_flow read label μ ask n nn
  have ht := (root_total read label μ).trans total
  have he : (9 : ℝ) / 20 ≤ best ask n (law read label μ) .root := by
    apply le_best
    intro t
    rw [error_eq]
    simpa only [agrees, and_true] using hard t
  exact (four_fifths hp ht he).2

/-- A transcript extending u can include any number of further queries. -/
inductive Extends (u : History Q) : History Q → Prop where
  | refl : Extends u u
  | step {t} (prev : Extends u t) (q : Q) (v : Bool) : Extends u (.step t q v)

variable {t : History Q} {b : Bool}

theorem agrees_prefix (ext : Extends u t) (x : X)
    (yes : agrees read t x = true) : agrees read u x = true := by
  induction ext with
  | refl => exact yes
  | step _ _ _ ih => exact ih (Bool.and_eq_true _ _ |>.mp yes).1

/-- Conditional distribution used for drawing one whole input at payment. -/
def posterior (b : Bool) (u : History Q) (x : X) : ℝ :=
  atom read label μ b u x / law read label μ b u

theorem posterior_law (nn : ∀ x, 0 ≤ μ x) (pos : 0 < law read label μ b u) :
    (∀ x, 0 ≤ posterior read label μ b u x) ∧
    (∑ x, posterior read label μ b u x) = 1 := by
  constructor
  · intro x
    exact div_nonneg (ite_nonneg (nn x) le_rfl) pos.le
  · simp only [posterior, ← Finset.sum_div]
    exact div_self pos.ne'

theorem posterior_event (ext : Extends u t) (b : Bool) :
    (∑ x, if agrees read t x then posterior read label μ b u x else 0) =
      law read label μ b t / law read label μ b u := by
  rw [show law read label μ b t = ∑ x, atom read label μ b t x from rfl, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  cases hx : agrees read t x with
  | false => simp [posterior, atom, hx]
  | true => simp [posterior, atom, hx, agrees_prefix read ext x hx]

/-- At a positive-mass payment history the original rule of drawing a
single input gives the desired law on every full extension. -/
theorem paid_path (s : Simulates ask n (law read label μ) r k shown)
    (hu : Live ask n u) (pos : 0 < law read label μ b u) (ext : Extends u t) :
    (r * path k u + (1 - r) * path (shown b) u) *
        (∑ x, if agrees read t x then posterior read label μ b u x else 0) =
      law read label μ b t / law read label μ b .root := by
  rw [s.recover hu b, posterior_event read label μ ext b,
    div_mul_eq_mul_div, mul_div_cancel₀ _ pos.ne']

end Block

/-! ## A physical counterexample to necessity of the raw budget test -/

namespace Parity

def bit (q : Bool) (x : Bool × Bool) := if q then x.1 else x.2
def label (x : Bool × Bool) := xor x.1 x.2
def weight (x : Bool × Bool) : ℝ := if label x then 13 / 50 else 12 / 50
def joint := Block.law bit label weight
def anyBit : Menu Bool := fun _ _ => True

theorem priors : joint false .root = 12 / 25 ∧ joint true .root = 13 / 25 := by
  norm_num [joint, Block.law, Block.atom, Block.agrees, Fintype.sum_prod_type,
    Fintype.sum_bool, weight, label]

theorem one_bit (q v : Bool) :
    joint false (.step .root q v) = 12 / 50 ∧ joint true (.step .root q v) = 13 / 50 := by
  cases q <;> cases v <;>
    norm_num [joint, Block.law, Block.atom, Block.agrees, Fintype.sum_prod_type,
      Fintype.sum_bool, weight, label, bit]

/-- Both possible first queries leave parity completely hidden. The
example lies strictly above the error threshold used in the manuscript. -/
theorem gap :
    (∀ x, 0 ≤ weight x) ∧ (∑ x, weight x) = 1 ∧
    best anyBit 1 joint .root = 12 / 25 ∧
    9 / 20 < best anyBit 1 joint .root ∧
    (∃ k shown, Simulates anyBit 1 joint 1 k shown) ∧
    best anyBit 1 joint .root < budget joint 1 := by
  have nn : ∀ x, 0 ≤ weight x := by
    intro x
    unfold weight
    split <;> norm_num
  have hp : ∀ b, Flow anyBit 1 (joint b) := Block.law_flow bit label weight anyBit 1 nn
  have pos : ∀ b, 0 < joint b .root := by
    intro b
    cases b <;> norm_num [priors.1, priors.2]
  have unequal : joint false .root < joint true .root := by
    norm_num [priors.1, priors.2]
  have cells : ∀ {u}, Live anyBit 1 u →
      joint false u ≤ joint true u ∧ conditional joint false u = conditional joint true u := by
    intro u hu
    cases hu with
    | root => exact ⟨unequal.le, (conditional_root pos false).trans (conditional_root pos true).symm⟩
    | @step u q _ lt _ v =>
      cases u with
      | root =>
        norm_num [conditional, (one_bit q v).1, (one_bit q v).2, priors.1, priors.2]
      | step => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ lt))
  have fh : Feasible anyBit 1 joint (joint false) := by
    refine ⟨(hp false).nn, ?_, fun hu lt ok => ((hp false).split hu lt ok).le⟩
    intro u hu b
    cases b
    · exact le_rfl
    · exact (cells hu).1
  have he : best anyBit 1 joint .root = 12 / 25 := by
    rw [← priors.1]
    exact le_antisymm ((best_feasible hp).bound .root false) (fh.le_best .root)
  refine ⟨nn, ?_, he, ?_, raw_test_gap hp pos unequal (fun hu => (cells hu).2)⟩
  · rw [← Block.root_total bit label weight]
    change joint false .root + joint true .root = 1
    norm_num [priors.1, priors.2]
  · rw [he]
    norm_num

end Parity

end HiddenMass

#print axioms HiddenMass.best_feasible
#print axioms HiddenMass.common_iff
#print axioms HiddenMass.calibrate
#print axioms HiddenMass.simulate
#print axioms HiddenMass.four_fifths
#print axioms HiddenMass.Simulates.extend
#print axioms HiddenMass.simulation_iff
#print axioms HiddenMass.optimal_rate
#print axioms HiddenMass.raw_test_gap
#print axioms HiddenMass.fixed_hidden_obstruction
#print axioms HiddenMass.Block.from_predictors
#print axioms HiddenMass.Block.posterior_law
#print axioms HiddenMass.Block.paid_path
#print axioms HiddenMass.Parity.gap
