import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Finite feedback experiments. A row is a probability distribution. All quantities
before normalization are joint masses, even on reports of probability zero.
-/
noncomputable section
open scoped BigOperators Classical

namespace Zen.Feedback

variable {X S I Y Z V A : Type} [Fintype X] [Fintype S] [Fintype I]
  [Fintype Y] [Fintype Z] [Fintype V] [Fintype A]

structure Row (X : Type) [Fintype X] where
  val : X → ℝ
  nn : ∀ x, 0 ≤ val x
  total : ∑ x, val x = 1

instance : CoeFun (Row X) (fun _ => X → ℝ) := ⟨Row.val⟩

def point (x : X) : Row X where
  val y := if y = x then 1 else 0
  nn y := by
    dsimp only
    split <;> simp
  total := by simp

theorem total_nn {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ ∑ x, f x :=
  Finset.sum_nonneg fun x _ => h x

theorem zero_entry {f : X → ℝ} (h : ∀ x, 0 ≤ f x) (e : ∑ x, f x = 0) (x : X) :
    f x = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => h a)).mp e x (Finset.mem_univ x)

/-- A fixed point mass is used only on an unreachable branch. -/
def normRow [Nonempty X] (f : X → ℝ) (h : ∀ x, 0 ≤ f x) : Row X :=
  if e : ∑ x, f x = 0 then point (Classical.arbitrary X)
  else
    { val := fun x => f x / ∑ a, f a
      nn := fun x => div_nonneg (h x) (total_nn h)
      total := by rw [← Finset.sum_div, div_self e] }

theorem norm_mass [Nonempty X] {f : X → ℝ} (h : ∀ x, 0 ≤ f x) (x : X) :
    (∑ a, f a) * normRow f h x = f x := by
  by_cases e : ∑ a, f a = 0
  · rw [e, zero_mul, zero_entry h e x]
  · simp only [normRow, dif_neg e]
    exact mul_div_cancel₀ _ e

section Minimum
variable [Nonempty X]

def best (f : X → ℝ) : X :=
  (Finset.exists_min_image Finset.univ f Finset.univ_nonempty).choose

def low (f : X → ℝ) := f (best f)

theorem low_le (f : X → ℝ) (x : X) : low f ≤ f x :=
  (Finset.exists_min_image Finset.univ f Finset.univ_nonempty).choose_spec.2 x
    (Finset.mem_univ x)

theorem le_low {f : X → ℝ} {b : ℝ} (h : ∀ a, b ≤ f a) : b ≤ low f :=
  h (best f)
end Minimum

def dot (u p : S → ℝ) := ∑ s, u s * p s

theorem dot_nn {u p : S → ℝ} (hu : ∀ s, 0 ≤ u s) (hp : ∀ s, 0 ≤ p s) :
    0 ≤ dot u p := total_nn fun s => mul_nonneg (hu s) (hp s)

theorem dot_mono {u v p : S → ℝ} (hu : ∀ s, u s ≤ v s) (hp : ∀ s, 0 ≤ p s) :
    dot u p ≤ dot v p :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hu s) (hp s)

abbrev Experiment (S Z : Type) [Fintype Z] := S → Row Z

def col (E : Experiment S Z) (z : Z) : S → ℝ := fun s => E s z

theorem sum_cols (E : Experiment S Z) (u : S → ℝ) :
    ∑ z, dot u (col E z) = ∑ s, u s := by
  unfold dot col
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Row.total, mul_one]

structure Task (S I Y : Type) [Fintype S] [Fintype Y] where
  m : I → Row S
  c : S → ℝ
  c_nn : ∀ s, 0 ≤ c s
  cap : ∀ i s, c s ≤ m i s
  q : I → Row Y

namespace Task
variable (T : Task S I Y)

def C := ∑ s, T.c s

def old (i : I) (s : S) := T.m i s - T.c s

theorem old_nn (i : I) (s : S) : 0 ≤ T.old i s := sub_nonneg.mpr (T.cap i s)

theorem old_total (i : I) : ∑ s, T.old i s = 1 - T.C := by
  simp only [old, Finset.sum_sub_distrib, Row.total, C]

theorem old_dot (i : I) (p : S → ℝ) :
    dot (T.old i) p = dot (T.m i) p - dot T.c p := by
  simp only [dot, old, sub_mul, Finset.sum_sub_distrib]

theorem C_bounds [Nonempty I] : 0 ≤ T.C ∧ T.C ≤ 1 := by
  have h := total_nn (T.old_nn (Classical.arbitrary I))
  rw [T.old_total] at h
  exact ⟨total_nn T.c_nn, sub_nonneg.mp h⟩

/-- Toss a coin of parameter C before any input access. Conditional on its
outcome use the indicated row, reading the input only on the second branch. -/
theorem upstream [Nonempty S] (i : I) (s : S) :
    T.C * normRow T.c T.c_nn s = T.c s ∧
    (1 - T.C) * normRow (T.old i) (T.old_nn i) s = T.old i s := by
  rw [← T.old_total i]
  exact ⟨norm_mass T.c_nn s, norm_mass (T.old_nn i) s⟩

def demand (p : S → ℝ) (i : I) (y : Y) := dot (T.m i) p * T.q i y

theorem demand_total (p : S → ℝ) (i : I) :
    ∑ y, T.demand p i y = dot (T.m i) p := by
  rw [show (∑ y, T.demand p i y) = dot (T.m i) p * ∑ y, T.q i y from
    (Finset.mul_sum _ _ _).symm, Row.total, mul_one]

variable [Nonempty I]

def common (p : S → ℝ) (y : Y) := low (fun i => T.demand p i y)

def F (p : S → ℝ) := min (dot T.c p) (∑ y, T.common p y)

def survival (E : Experiment S Z) := ∑ z, T.F (col E z)

def price (E : Experiment S Z) := T.C - T.survival E

theorem common_le (p : S → ℝ) (i : I) (y : Y) :
    T.common p y ≤ T.demand p i y := low_le _ i

theorem common_nn {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (y : Y) :
    0 ≤ T.common p y :=
  le_low fun i => mul_nonneg (dot_nn (T.m i).nn hp) ((T.q i).nn y)

theorem F_nn {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) : 0 ≤ T.F p :=
  le_min (dot_nn T.c_nn hp) (total_nn (T.common_nn hp))

/-- In particular, no new read is needed iff the common demand covers
all unread mass separately on every report, including null columns. -/
theorem no_new_read_iff (E : Experiment S Z) :
    T.price E = 0 ↔ ∀ z, dot T.c (col E z) ≤ ∑ y, T.common (col E z) y := by
  have h (z : Z) : 0 ≤ dot T.c (col E z) - T.F (col E z) :=
    sub_nonneg.mpr (min_le_left _ _)
  have he : T.price E = ∑ z, (dot T.c (col E z) - T.F (col E z)) := by
    rw [Finset.sum_sub_distrib, sum_cols]
    rfl
  rw [he, Finset.sum_eq_zero_iff_of_nonneg (fun z _ => h z)]
  constructor
  · intro hc z
    exact (sub_eq_zero.mp (hc z (Finset.mem_univ z))).le.trans (min_le_right _ _)
  · intro hc z _
    rw [F, min_eq_left (hc z), sub_self]

def silent (S : Type) : Experiment S Unit := fun _ => point ()

theorem silent_price :
    T.price (silent S) = max 0 (T.C - ∑ y, low (fun i => T.q i y)) := by
  have h (u : S → ℝ) : dot u (col (silent S) ()) = ∑ s, u s := by
    simp [dot, col, silent, point]
  simp only [price, survival, F, common, demand, Fintype.sum_unique, h, Row.total,
    one_mul, C]
  rcases le_total (∑ s, T.c s) (∑ y, low (fun i => T.q i y)) with hle | hle
  · rw [min_eq_left hle, sub_self, max_eq_left (sub_nonpos.mpr hle)]
  · rw [min_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]

end Task

/-- The unread kernel sees state and report, but no input. Its outcome
none triggers a read. The two informed kernels may differ. -/
structure Policy (S I Y Z : Type) [Fintype Y] where
  first : S → Z → Row (Option Y)
  fresh : I → S → Z → Row Y
  priorRead : I → S → Z → Row Y

namespace Policy
variable (D : Policy S I Y Z) (T : Task S I Y) (E : Experiment S Z)

def branch (z : Z) (r : Option Y) :=
  ∑ s, T.c s * E s z * D.first s z r

def informed (i : I) (z : Z) (y : Y) :=
  ∑ s, (T.c s * E s z * D.first s z none * D.fresh i s z y +
    T.old i s * E s z * D.priorRead i s z y)

def joint (i : I) (z : Z) (y : Y) :=
  D.branch T E z (some y) + D.informed T E i z y

def Exact := ∀ i z y, D.joint T E i z y = T.demand (col E z) i y

def saved := ∑ z, ∑ y, D.branch T E z (some y)

def reads := ∑ z, D.branch T E z none

theorem branch_nn (z : Z) (r : Option Y) : 0 ≤ D.branch T E z r :=
  total_nn fun s => mul_nonneg (mul_nonneg (T.c_nn s) ((E s).nn z)) ((D.first s z).nn r)

theorem branch_sum (z : Z) :
    D.branch T E z none + ∑ y, D.branch T E z (some y) = dot T.c (col E z) := by
  rw [← Fintype.sum_option (D.branch T E z)]
  unfold branch
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Row.total, mul_one, dot, col]

theorem informed_nn (i : I) (z : Z) (y : Y) : 0 ≤ D.informed T E i z y := by
  apply total_nn
  intro s
  have he := (E s).nn z
  exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (T.c_nn s) he)
    ((D.first s z).nn none)) ((D.fresh i s z).nn y))
    (mul_nonneg (mul_nonneg (T.old_nn i s) he) ((D.priorRead i s z).nn y))

theorem informed_sum (i : I) (z : Z) :
    ∑ y, D.informed T E i z y = D.branch T E z none + dot (T.old i) (col E z) := by
  unfold informed
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Row.total, mul_one, branch, dot, col]

theorem joint_sum (i : I) (z : Z) : ∑ y, D.joint T E i z y = dot (T.m i) (col E z) := by
  unfold joint
  rw [Finset.sum_add_distrib, D.informed_sum]
  rw [T.old_dot]
  linarith only [D.branch_sum T E z]

theorem joint_law (i : I) :
    (∀ z y, 0 ≤ D.joint T E i z y) ∧ ∑ z, ∑ y, D.joint T E i z y = 1 := by
  refine ⟨fun z y => add_nonneg (D.branch_nn T E z _) (D.informed_nn T E i z y), ?_⟩
  simp only [D.joint_sum, sum_cols, Row.total]

theorem accounting : D.reads T E + D.saved T E = T.C := by
  unfold reads saved
  rw [← Finset.sum_add_distrib]
  simp only [D.branch_sum, sum_cols, Task.C]

theorem output_law (h : D.Exact T E) (i : I) (y : Y) :
    ∑ z, D.joint T E i z y = T.q i y := by
  simp only [h i, Task.demand, ← Finset.sum_mul, sum_cols, Row.total, one_mul]

theorem total_read_rate (i : I) :
    (∑ s, T.old i s) + D.reads T E = 1 - D.saved T E := by
  rw [T.old_total]
  linarith only [D.accounting T E]

variable [Nonempty I]

theorem upper_column (h : D.Exact T E) (z : Z) :
    ∑ y, D.branch T E z (some y) ≤ T.F (col E z) := by
  apply le_min
  · linarith only [D.branch_sum T E z, D.branch_nn T E z none]
  · apply Finset.sum_le_sum
    intro y _
    apply le_low
    intro i
    change D.branch T E z (some y) ≤ T.demand (col E z) i y
    rw [← h]
    exact le_add_of_nonneg_right (D.informed_nn T E i z y)

theorem upper (h : D.Exact T E) : D.saved T E ≤ T.survival E :=
  Finset.sum_le_sum fun z _ => D.upper_column T E h z

end Policy

namespace Task
variable [Nonempty I] [Nonempty Y] (T : Task S I Y)

/-- Allocate the attainable mass proportionally across common demands. -/
def give (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (y : Y) :=
  T.F p * normRow (T.common p) (T.common_nn hp) y

theorem give_total {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) :
    ∑ y, T.give p hp y = T.F p := by
  unfold give
  rw [← Finset.mul_sum, Row.total, mul_one]

theorem give_le {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (i : I) (y : Y) :
    T.give p hp y ≤ T.demand p i y := by
  calc
    _ ≤ (∑ a, T.common p a) * normRow (T.common p) (T.common_nn hp) y :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Row.nn _ y)
    _ = T.common p y := norm_mass _ y
    _ ≤ _ := T.common_le p i y

def allocation (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) : Option Y → ℝ
  | none => dot T.c p - T.F p
  | some y => T.give p hp y

theorem allocation_nn {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) :
    ∀ r, 0 ≤ T.allocation p hp r
  | none => sub_nonneg.mpr (min_le_left _ _)
  | some y => mul_nonneg (T.F_nn hp) (Row.nn _ y)

theorem allocation_sum {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) :
    ∑ r, T.allocation p hp r = dot T.c p := by
  rw [Fintype.sum_option]
  simp only [allocation, T.give_total, sub_add_cancel]

def residual (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (i : I) (y : Y) :=
  T.demand p i y - T.give p hp y

theorem residual_nn {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (i : I) (y : Y) :
    0 ≤ T.residual p hp i y := sub_nonneg.mpr (T.give_le hp i y)

theorem residual_sum {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (i : I) :
    ∑ y, T.residual p hp i y = dot (T.m i) p - T.F p := by
  simp only [residual, Finset.sum_sub_distrib, T.demand_total, T.give_total]

variable (E : Experiment S Z)

def answer (i : I) (z : Z) :=
  normRow _ (T.residual_nn (p := col E z) (fun s => (E s).nn z) i)

/-- Both informed branches use the same actual report. No kernel needs
the state after the report has been drawn. -/
def canonical : Policy S I Y Z where
  first _ z := normRow _ (T.allocation_nn (p := col E z) (fun s => (E s).nn z))
  fresh i _ z := T.answer E i z
  priorRead i _ z := T.answer E i z

theorem canonical_branch (z : Z) (r : Option Y) :
    (T.canonical E).branch T E z r =
    T.allocation (col E z) (fun s => (E s).nn z) r := by
  have h := norm_mass (T.allocation_nn (p := col E z) (fun s => (E s).nn z)) r
  rw [T.allocation_sum] at h
  unfold Policy.branch
  simp only [canonical, ← Finset.sum_mul]
  exact h

theorem canonical_informed (i : I) (z : Z) (y : Y) :
    (T.canonical E).informed T E i z y =
    T.residual (col E z) (fun s => (E s).nn z) i y := by
  have h := norm_mass (T.residual_nn (p := col E z) (fun s => (E s).nn z) i) y
  rw [T.residual_sum] at h
  calc
    _ = ((T.canonical E).branch T E z none + dot (T.old i) (col E z)) *
        T.answer E i z y := by
          simp only [Policy.informed, Policy.branch, canonical, dot, col,
            Finset.sum_add_distrib, add_mul, Finset.sum_mul]
    _ = (dot (T.m i) (col E z) - T.F (col E z)) * T.answer E i z y := by
          rw [T.canonical_branch, T.old_dot]
          simp only [allocation]
          ring
    _ = _ := h

theorem canonical_exact : (T.canonical E).Exact T E := by
  intro i z y
  rw [Policy.joint, T.canonical_branch, T.canonical_informed]
  simp only [allocation, residual, add_sub_cancel]

theorem canonical_saved : (T.canonical E).saved T E = T.survival E := by
  simp only [Policy.saved, T.canonical_branch, allocation, T.give_total, survival]

theorem survival_opt :
    IsGreatest {x : ℝ | ∃ D : Policy S I Y Z, D.Exact T E ∧ D.saved T E = x}
      (T.survival E) := by
  refine ⟨⟨T.canonical E, T.canonical_exact E, T.canonical_saved E⟩, ?_⟩
  rintro _ ⟨D, h, rfl⟩
  exact D.upper T E h

theorem price_opt :
    IsLeast {x : ℝ | ∃ D : Policy S I Y Z, D.Exact T E ∧ D.reads T E = x}
      (T.price E) := by
  refine ⟨⟨T.canonical E, T.canonical_exact E, ?_⟩, ?_⟩
  · unfold price
    linarith only [(T.canonical E).accounting T E, T.canonical_saved E]
  · rintro _ ⟨D, h, rfl⟩
    unfold price
    linarith only [D.accounting T E, D.upper T E h]

theorem price_bounds : 0 ≤ T.price E ∧ T.price E ≤ T.C := by
  have hn : 0 ≤ (T.canonical E).reads T E :=
    total_nn fun z => (T.canonical E).branch_nn T E z none
  have hs : 0 ≤ T.survival E := total_nn fun z => T.F_nn (fun s => (E s).nn z)
  unfold price
  constructor <;> linarith only [hs, hn, (T.canonical E).accounting T E, T.canonical_saved E]

end Task

/-! A finite matrix and its decision interpretation. -/

def envelope [Nonempty A] (b : A → S → ℝ) (p : S → ℝ) :=
  low (fun a => dot (b a) p)

def bayes [Nonempty A] (b : A → S → ℝ) (E : Experiment S Z) :=
  ∑ z, envelope b (col E z)

theorem sum_by_report (pi : Row S) (u : A → S → ℝ)
    (E : Experiment S Z) (D : Experiment Z A) :
    (∑ s, pi s * ∑ z, E s z * ∑ a, D z a * u a s) =
    ∑ z, ∑ a, D z a * dot (fun s => pi s * u a s) (col E z) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_comm]
  simp only [dot, Finset.mul_sum, col]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro s _
  ring

structure Decision (S A : Type) [Fintype S] where
  pi : Row S
  loss : A → S → ℝ
  nn : ∀ a s, 0 ≤ loss a s
  bound : ∀ a s, loss a s ≤ 1

namespace Decision
variable (B : Decision S A)

def b (a : A) (s : S) := B.pi s * B.loss a s

theorem b_nn (a : A) (s : S) : 0 ≤ B.b a s :=
  mul_nonneg (B.pi.nn s) (B.nn a s)

theorem b_le (a : A) (s : S) : B.b a s ≤ B.pi s := by
  simpa only [b, mul_one] using mul_le_mul_of_nonneg_left (B.bound a s) (B.pi.nn s)

def t (a : A) := ∑ s, B.b a s

theorem t_nn (a : A) : 0 ≤ B.t a := total_nn (B.b_nn a)

theorem t_le (a : A) : B.t a ≤ 1 := by
  rw [← B.pi.total]
  exact Finset.sum_le_sum fun s _ => B.b_le a s

/-- Actual mean loss, in sampling order, allowing randomized decisions. -/
def mean (E : Experiment S Z) (D : Experiment Z A) :=
  ∑ s, B.pi s * ∑ z, E s z * ∑ a, D z a * B.loss a s

theorem mean_by_report (E : Experiment S Z) (D : Experiment Z A) :
    B.mean E D = ∑ z, ∑ a, D z a * dot (B.b a) (col E z) := by
  exact sum_by_report B.pi B.loss E D

variable [Nonempty A]

def risk (E : Experiment S Z) := bayes B.b E

def rule (E : Experiment S Z) : Experiment Z A :=
  fun z => point (best fun a => dot (B.b a) (col E z))

theorem risk_opt (E : Experiment S Z) :
    IsLeast {r : ℝ | ∃ D : Experiment Z A, B.mean E D = r} (B.risk E) := by
  refine ⟨⟨B.rule E, ?_⟩, ?_⟩
  · rw [B.mean_by_report]
    simp [rule, point, risk, bayes, envelope, low]
  · rintro _ ⟨D, rfl⟩
    rw [B.mean_by_report]
    apply Finset.sum_le_sum
    intro z _
    calc
      envelope B.b (col E z) = ∑ a, D z a * envelope B.b (col E z) := by
        rw [← Finset.sum_mul, Row.total, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (low_le _ a) ((D z).nn a)

end Decision

/-- A second report is obtained by a stochastic map applied to the first. -/
def Garbles (W : Experiment S Z) (V' : Experiment S V) (K : Experiment Z V) :=
  ∀ s v, V' s v = ∑ z, W s z * K z v

theorem bayes_garble [Nonempty A] (b : A → S → ℝ)
    {W : Experiment S Z} {V' : Experiment S V} {K : Experiment Z V}
    (h : Garbles W V' K) : bayes b W ≤ bayes b V' := by
  unfold Garbles at h
  calc
    _ = ∑ v, ∑ z, envelope b (col W z) * K z v := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, Row.total, mul_one, bayes]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v _
      apply le_low
      intro a
      calc
        _ ≤ ∑ z, dot (b a) (col W z) * K z v :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (low_le _ a) ((K z).nn v)
        _ = dot (b a) (col V' v) := by
          simp only [dot, col, h, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]

namespace Task
variable [Nonempty I] (T : Task S I Y)

/-- The cap competes with all choices of one input per output. -/
def coeff : Option (Y → I) → S → ℝ
  | none => T.c
  | some d => fun s => ∑ y, T.q (d y) y * T.m (d y) s

theorem choice_dot (d : Y → I) (p : S → ℝ) :
    dot (T.coeff (some d)) p = ∑ y, T.demand p (d y) y := by
  simp only [dot, coeff, Finset.sum_mul, demand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem F_envelope (p : S → ℝ) : T.F p = envelope T.coeff p := by
  apply le_antisymm
  · apply le_low
    intro o
    cases o with
    | none => exact min_le_left _ _
    | some d =>
      rw [T.choice_dot]
      exact le_trans (min_le_right _ _) (Finset.sum_le_sum fun y _ => T.common_le p (d y) y)
  · apply le_min
    · exact low_le (fun o => dot (T.coeff o) p) none
    · let d (y : Y) := best fun i => T.demand p i y
      have h := low_le (fun o => dot (T.coeff o) p) (some d)
      rw [T.choice_dot] at h
      exact h

theorem superadditive (p q : S → ℝ) :
    T.F p + T.F q ≤ T.F (fun s => p s + q s) := by
  rw [T.F_envelope, T.F_envelope, T.F_envelope]
  apply le_low
  intro i
  have h : dot (T.coeff i) (fun s => p s + q s) =
      dot (T.coeff i) p + dot (T.coeff i) q := by
    simp only [dot, mul_add, Finset.sum_add_distrib]
  rw [h]
  exact add_le_add (low_le _ i) (low_le _ i)

theorem homogeneous (p : S → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    T.F (fun s => r * p s) = r * T.F p := by
  rw [T.F_envelope, T.F_envelope]
  have h (i : Option (Y → I)) :
      dot (T.coeff i) (fun s => r * p s) = r * dot (T.coeff i) p := by
    simp only [dot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  apply le_antisymm
  · let i := best fun j => dot (T.coeff j) p
    exact (low_le (fun j => dot (T.coeff j) (fun s => r * p s)) i).trans_eq (h i)
  · apply le_low
    intro i
    rw [h]
    exact mul_le_mul_of_nonneg_left (low_le _ i) hr

theorem survival_bayes (E : Experiment S Z) : T.survival E = bayes T.coeff E := by
  simp only [survival, T.F_envelope, bayes]

theorem price_garble {W : Experiment S Z} {V' : Experiment S V} {K : Experiment Z V}
    (h : Garbles W V' K) : T.price V' ≤ T.price W := by
  unfold price
  rw [T.survival_bayes, T.survival_bayes]
  exact sub_le_sub_left (bayes_garble _ h) _

end Task

/-! Binary calibration with one input per action. -/

def coin (u : ℝ) (h : 0 ≤ u ∧ u ≤ 1) : Row Bool where
  val y := if y then u else 1 - u
  nn y := by
    cases y
    · exact sub_nonneg.mpr h.2
    · exact h.1
  total := by rw [Fintype.sum_bool]; simp

namespace Decision
variable (B : Decision S A) (d : A) (e : ℝ)

def alt (a : A) : Row S where
  val s := (B.pi s + B.b a s) / (1 + B.t a)
  nn s := div_nonneg (add_nonneg (B.pi.nn s) (B.b_nn a s))
    (add_nonneg zero_le_one (B.t_nn a))
  total := by
    have ht : 0 < 1 + B.t a := by linarith only [B.t_nn a]
    rw [← Finset.sum_div, Finset.sum_add_distrib, B.pi.total]
    exact div_self ht.ne'

def states (a : A) : Row S := if a = d then B.pi else B.alt a

def cut (s : S) := e * B.pi s + (B.pi s + B.b d s) / 4

def yes (a : A) := if a = d then 1 - e else (1 + B.t a) / 4

structure Valid : Prop where
  nn : 0 ≤ e
  small : e ≤ 1 / 4
  fits : ∀ a s, B.cut d e s ≤ B.states d a s

theorem alt_half (a : A) (s : S) : B.pi s / 2 ≤ B.alt a s := by
  have ht : 0 < 1 + B.t a := by linarith only [B.t_nn a]
  apply (le_div_iff ht).mpr
  linarith only [B.b_nn a s, mul_le_mul_of_nonneg_left (B.t_le a) (B.pi.nn s)]

theorem states_half (a : A) (s : S) : B.pi s / 2 ≤ B.states d a s := by
  by_cases h : a = d
  · rw [states, if_pos h]
    linarith only [B.pi.nn s]
  · rw [states, if_neg h]
    exact B.alt_half a s

theorem valid_zero : B.Valid d 0 := by
  refine ⟨le_rfl, by norm_num, fun a s => ?_⟩
  unfold cut
  linarith only [B.states_half d a s, B.b_le d s]

/-- On supported coordinates the cap inequality is exactly the ratio
bound. Unsupported coordinates and the default row impose no extra test. -/
theorem valid_iff :
    B.Valid d e ↔ 0 ≤ e ∧ e ≤ 1 / 4 ∧
      ∀ a s, a ≠ d → 0 < B.pi s →
        e ≤ B.alt a s / B.pi s - (1 + B.loss d s) / 4 := by
  have hratio (a : A) (s : S) (ha : a ≠ d) (hs : 0 < B.pi s) :
      B.cut d e s ≤ B.states d a s ↔
      e ≤ B.alt a s / B.pi s - (1 + B.loss d s) / 4 := by
    rw [states, if_neg ha, le_sub_iff_add_le, le_div_iff hs]
    unfold cut b
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h
    exact ⟨h.nn, h.small, fun a s ha hs => (hratio a s ha hs).mp (h.fits a s)⟩
  · rintro ⟨h0, h1, hr⟩
    refine ⟨h0, h1, fun a s => ?_⟩
    by_cases ha : a = d
    · rw [states, if_pos ha, cut]
      linarith only [B.b_le d s, B.pi.nn s, mul_le_mul_of_nonneg_right h1 (B.pi.nn s)]
    rcases (B.pi.nn s).eq_or_lt with hs | hs
    · have hcut : B.cut d e s = B.cut d 0 s := by simp [cut, ← hs]
      rw [hcut]
      exact (B.valid_zero d).fits a s
    · exact (hratio a s ha hs).mpr (hr a s ha hs)

theorem yes_bounds (h : B.Valid d e) (a : A) :
    0 ≤ B.yes d e a ∧ B.yes d e a ≤ 1 := by
  unfold yes
  split <;> constructor <;> linarith only [h.nn, h.small, B.t_nn a, B.t_le a]

def embed (h : B.Valid d e) : Task S A Bool where
  m := B.states d
  c := B.cut d e
  c_nn s := add_nonneg (mul_nonneg h.nn (B.pi.nn s))
    (div_nonneg (add_nonneg (B.pi.nn s) (B.b_nn d s)) (by norm_num))
  cap := h.fits
  q a := coin _ (B.yes_bounds d e h a)

theorem embed_C (h : B.Valid d e) :
    (B.embed d e h).C = e + (1 + B.t d) / 4 := by
  simp only [Task.C, embed, cut, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, B.pi.total, mul_one, t]

theorem cut_dot (p : S → ℝ) :
    dot (B.cut d e) p =
      e * dot B.pi p + (dot B.pi p + dot (B.b d) p) / 4 := by
  simp only [dot, cut, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem embed_cap (h : B.Valid d e) (p : S → ℝ) :
    dot (B.embed d e h).c p =
      e * dot B.pi p + (dot B.pi p + dot (B.b d) p) / 4 := B.cut_dot d e p

theorem default_true (h : B.Valid d e) (p : S → ℝ) :
    (B.embed d e h).demand p d true = dot B.pi p * (1 - e) := by
  simp [Task.demand, embed, states, coin, yes]

theorem default_false (h : B.Valid d e) (p : S → ℝ) :
    (B.embed d e h).demand p d false = e * dot B.pi p := by
  simp [Task.demand, embed, states, coin, yes, mul_comm]

theorem other_true (h : B.Valid d e) (p : S → ℝ) {a : A} (ha : a ≠ d) :
    (B.embed d e h).demand p a true = (dot B.pi p + dot (B.b a) p) / 4 := by
  have ht : 1 + B.t a ≠ 0 := by linarith only [B.t_nn a]
  simp only [Task.demand, embed, states, if_neg ha, coin, if_true, yes, alt,
    dot, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  field_simp
  ring

theorem common_false [Nonempty A] (h : B.Valid d e) {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) :
    (B.embed d e h).common p false = e * dot B.pi p := by
  apply le_antisymm
  · exact (Task.common_le _ _ d _).trans_eq (B.default_false d e h p)
  apply le_low
  intro a
  by_cases ha : a = d
  · rw [ha, B.default_false]
  have hq : 1 / 2 ≤ (B.embed d e h).q a false := by
    simp only [embed, coin, Bool.false_eq_true, if_false, yes, if_neg ha]
    linarith only [B.t_le a]
  have hm : dot B.pi p / 2 ≤ dot ((B.embed d e h).m a) p := by
    unfold dot
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro s _
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (B.states_half d a s) (hp s)
  have hn := dot_nn B.pi.nn hp
  unfold Task.demand
  linarith only [mul_le_mul_of_nonneg_right h.small hn,
    mul_le_mul_of_nonneg_left hq (dot_nn ((B.embed d e h).m a).nn hp), hm]

theorem true_lower (h : B.Valid d e) {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (a : A) :
    (dot B.pi p + dot (B.b a) p) / 4 ≤ (B.embed d e h).demand p a true := by
  by_cases ha : a = d
  · subst a
    rw [B.default_true]
    have hn := dot_nn B.pi.nn hp
    linarith only [hn, dot_mono (B.b_le d) hp, mul_le_mul_of_nonneg_right h.small hn]
  · exact (B.other_true d e h p ha).symm.le

variable [Nonempty A]

/-- The default action enters through the cap, including for a singleton
action set. Every other action can compete on the true answer. -/
theorem embed_F (h : B.Valid d e) {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) :
    (B.embed d e h).F p =
      e * dot B.pi p + (dot B.pi p + envelope B.b p) / 4 := by
  unfold Task.F
  rw [Fintype.sum_bool, B.common_false d e h hp, B.embed_cap]
  apply le_antisymm
  · let a := best fun j => dot (B.b j) p
    change _ ≤ e * dot B.pi p + (dot B.pi p + dot (B.b a) p) / 4
    by_cases ha : a = d
    · rw [ha]
      exact min_le_left _ _
    · apply le_trans (min_le_right _ _)
      have hc := (B.embed d e h).common_le p a true
      rw [B.other_true d e h p ha] at hc
      linarith only [hc]
  · apply le_min
    · have hb : envelope B.b p ≤ dot (B.b d) p := low_le _ d
      linarith only [hb]
    · rw [add_comm (Task.common _ _ true)]
      apply add_le_add_left
      apply le_low
      intro a
      have hb : envelope B.b p ≤ dot (B.b a) p := low_le _ a
      linarith only [hb, B.true_lower d e h hp a]

theorem embed_survival (h : B.Valid d e) (E : Experiment S Z) :
    (B.embed d e h).survival E = e + (1 + B.risk E) / 4 := by
  have hf (z : Z) := B.embed_F d e h (p := col E z) (fun s => (E s).nn z)
  simp only [Task.survival, hf, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, sum_cols, B.pi.total, mul_one, risk, bayes]

theorem fourfold (h : B.Valid d e) (E : Experiment S Z) :
    (B.embed d e h).price E = (B.t d - B.risk E) / 4 := by
  rw [Task.price, B.embed_C, B.embed_survival]
  ring

theorem fourfold_gap (h : B.Valid d e) (W : Experiment S Z) (V' : Experiment S V) :
    4 * ((B.embed d e h).price V' - (B.embed d e h).price W) = B.risk W - B.risk V' := by
  rw [B.fourfold, B.fourfold]
  ring

/-- One binary task works for every reporting experiment. The objective
here is four times the actual new-read mass of a policy. -/
theorem operational :
    ∃ T : Task S A Bool, ∀ (R : Type) [Fintype R] (E : Experiment S R),
      IsLeast {x : ℝ | ∃ D : Policy S A Bool R,
        (∀ i z y, D.joint T E i z y = dot (T.m i) (col E z) * T.q i y) ∧
        4 * D.reads T E = x} (B.t d - B.risk E) := by
  let T := B.embed d 0 (B.valid_zero d)
  refine ⟨T, ?_⟩
  intro R _ E
  have he : T.price E = (B.t d - B.risk E) / 4 := B.fourfold d 0 _ E
  obtain ⟨⟨D, hd, hr⟩, lower⟩ := T.price_opt E
  refine ⟨⟨D, hd, ?_⟩, ?_⟩
  · linarith only [he, hr]
  · rintro _ ⟨P, hp, rfl⟩
    have hlo : T.price E ≤ P.reads T E := lower ⟨P, hp, rfl⟩
    linarith only [he, hlo]

theorem value_of_information (E : Experiment S Z) :
    4 * (B.embed (best B.t) 0 (B.valid_zero _)).price E = low B.t - B.risk E := by
  rw [B.fourfold, low]
  ring

end Decision

namespace Decision
variable [Nonempty A] (B : Decision S A) (d : A)

/-- Equality in the crude half bound cannot occur on the support.
A strict coordinate deficit forces a strict deficit in the total. -/
theorem alt_strict (a : A) {s : S} (hs : 0 < B.pi s) :
    B.pi s / 2 < B.alt a s := by
  have ht : 0 < 1 + B.t a := by linarith only [B.t_nn a]
  apply (lt_div_iff ht).mpr
  rcases (B.b_le a s).lt_or_eq with h | h
  · have ht' : B.t a < 1 := by
      rw [← B.pi.total]
      exact Finset.sum_lt_sum (fun t _ => B.b_le a t) ⟨s, Finset.mem_univ s, h⟩
    linarith only [mul_lt_mul_of_pos_left ht' hs, B.b_nn a s]
  · linarith only [h, hs, mul_le_mul_of_nonneg_left (B.t_le a) hs.le]

theorem states_strict (a : A) {s : S} (hs : 0 < B.pi s) :
    B.cut d 0 s < B.states d a s := by
  have h : B.pi s / 2 < B.states d a s := by
    unfold states
    split
    · linarith only [hs]
    · exact B.alt_strict a hs
  unfold cut
  linarith only [h, B.b_le d s]

variable [Nonempty S]

/-- Choose one positive perturbation across all actions and supported
states. Zero prior coordinates do not need strict slack. -/
theorem positive_e :
    ∃ e : ℝ, 0 < e ∧ B.Valid d e ∧
      ∀ a s, 0 < B.pi s → B.cut d e s < B.states d a s := by
  let slack (x : A × S) :=
    if 0 < B.pi x.2 then B.states d x.1 x.2 - B.cut d 0 x.2 else 1
  have hs (x : A × S) : 0 < slack x := by
    dsimp only [slack]
    split
    next hx => exact sub_pos.mpr (B.states_strict d x.1 hx)
    next => exact zero_lt_one
  let e := min (1 / 4 : ℝ) (low slack / 2)
  have hl : 0 < low slack := hs _
  have he : 0 < e := lt_min (by norm_num) (by linarith only [hl])
  have hlt (a : A) (s : S) (hp : 0 < B.pi s) : B.cut d e s < B.states d a s := by
    have hb : low slack ≤ B.states d a s - B.cut d 0 s :=
      (low_le slack (a, s)).trans_eq (if_pos hp)
    have hpi : B.pi s ≤ 1 := by
      rw [← B.pi.total]
      exact Finset.single_le_sum (fun t _ => B.pi.nn t) (Finset.mem_univ s)
    have hsmall : e ≤ low slack / 2 := min_le_right _ _
    unfold cut at hb ⊢
    linarith only [hb, hl, hsmall, mul_le_mul_of_nonneg_left hpi he.le]
  refine ⟨e, he, ⟨he.le, min_le_left _ _, ?_⟩, hlt⟩
  intro a s
  rcases (B.pi.nn s).lt_or_eq with hp | hp
  · exact (hlt a s hp).le
  · have h0 : B.cut d e s = B.cut d 0 s := by simp [cut, ← hp]
    rw [h0]
    exact (B.valid_zero d).fits a s

theorem full_support (hp : ∀ s, 0 < B.pi s) :
    ∃ e : ℝ, ∃ h : B.Valid d e, 0 < e ∧
      (∀ s, 0 < (B.embed d e h).c s) ∧
      (∀ a s, 0 < (B.embed d e h).old a s) ∧
      (∀ a y, 0 < (B.embed d e h).q a y) := by
  obtain ⟨e, he, h, hlt⟩ := B.positive_e d
  refine ⟨e, h, he, ?_, ?_, ?_⟩
  · intro s
    change 0 < B.cut d e s
    unfold cut
    linarith only [hp s, mul_pos he (hp s), B.b_nn d s]
  · intro a s
    exact sub_pos.mpr (hlt a s (hp s))
  · intro a y
    cases y <;> simp only [embed, coin, yes, Bool.false_eq_true, if_false, if_true]
    all_goals split <;> linarith only [he, h.small, B.t_nn a, B.t_le a]

end Decision

/-! Columnwise affine normalization of unrestricted finite real tables.
The identity survives both zero widths and zero total width. -/

def high [Nonempty X] (f : X → ℝ) : ℝ := -low (fun x => -f x)

theorem le_high [Nonempty X] (f : X → ℝ) (x : X) : f x ≤ high f := by
  unfold high
  linarith only [low_le (fun i => -f i) x]

theorem high_le [Nonempty X] {f : X → ℝ} {b : ℝ} (h : ∀ x, f x ≤ b) : high f ≤ b := by
  have he := h (best fun x => -f x)
  simpa only [high, low, neg_neg] using he

namespace Table
variable [Nonempty A] (b : A → S → ℝ)

def base (s : S) := low (fun a => b a s)

def spanAt (s : S) := high (fun a => b a s) - base b s

def width := ∑ s, spanAt b s

theorem base_le (a : A) (s : S) : base b s ≤ b a s := low_le _ a

theorem offset_le (a : A) (s : S) : b a s - base b s ≤ spanAt b s :=
  sub_le_sub_right (le_high (fun j => b j s) a) (base b s)

theorem span_nn (s : S) : 0 ≤ spanAt b s :=
  (sub_nonneg.mpr (base_le b (Classical.arbitrary A) s)).trans (offset_le _ _ _)

theorem width_nn : 0 ≤ width b := total_nn (span_nn b)

def unitLoss (a : A) (s : S) := (b a s - base b s) / spanAt b s

theorem loss_bound (a : A) (s : S) : unitLoss b a s ≤ 1 := by
  rcases (span_nn b s).eq_or_lt with h | h
  · simp [unitLoss, ← h]
  · exact (div_le_iff h).mpr (by rw [one_mul]; exact offset_le b a s)

theorem offset (a : A) (s : S) : spanAt b s * unitLoss b a s = b a s - base b s := by
  by_cases h : spanAt b s = 0
  · rw [h, zero_mul]
    exact le_antisymm (sub_nonneg.mpr (base_le b a s)) ((offset_le b a s).trans_eq h)
  · exact mul_div_cancel₀ _ h

variable [Nonempty S]

def normalized : Decision S A where
  pi := normRow _ (span_nn b)
  loss := unitLoss b
  nn a s := div_nonneg (sub_nonneg.mpr (base_le b a s)) (span_nn b s)
  bound := loss_bound b

theorem factor (a : A) (s : S) :
    b a s = base b s + width b * (normalized b).b a s := by
  unfold Decision.b
  rw [← mul_assoc]
  have h : width b * (normalized b).pi s = spanAt b s := norm_mass (span_nn b) s
  rw [h]
  change b a s = base b s + spanAt b s * unitLoss b a s
  rw [offset]
  ring

theorem factor_dot (a : A) (p : S → ℝ) :
    dot (b a) p = dot (base b) p + width b * dot ((normalized b).b a) p := by
  simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [factor b a s]
  ring

theorem factor_envelope (p : S → ℝ) :
    envelope b p = dot (base b) p + width b * envelope (normalized b).b p := by
  apply le_antisymm
  · let a := best fun j => dot ((normalized b).b j) p
    exact (low_le (fun j => dot (b j) p) a).trans_eq (factor_dot b a p)
  · apply le_low
    intro a
    rw [factor_dot b a p]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (low_le _ a) (width_nn b)) _

theorem factor_bayes (E : Experiment S Z) :
    bayes b E = (∑ s, base b s) + width b * (normalized b).risk E := by
  simp only [Decision.risk, bayes, factor_envelope b, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_cols]

theorem zero_width (h : width b = 0) (E : Experiment S Z) :
    bayes b E = ∑ s, base b s := by
  rw [factor_bayes, h, zero_mul, add_zero]

/-- Keep the same default index when normalizing the original matrix. -/
def test (d : A) : Task S A Bool :=
  (normalized b).embed d 0 ((normalized b).valid_zero d)

theorem test_price (d : A) (E : Experiment S Z) :
    4 * width b * (test b d).price E = (∑ s, b d s) - bayes b E := by
  have h : ∑ s, b d s = (∑ s, base b s) + width b * (normalized b).t d := by
    rw [Decision.t, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => factor b d s
  rw [h, factor_bayes, test, Decision.fourfold]
  ring

theorem test_gap (d : A) (W : Experiment S Z) (V' : Experiment S V) :
    4 * width b * ((test b d).price V' - (test b d).price W) =
      bayes b W - bayes b V' := by
  rw [mul_sub, test_price, test_price]
  ring

end Table

namespace Task

variable [Nonempty I] [Nonempty S] [Nonempty A] (T : Task S I Y)

/-- The representing family can be redundant. This identity does not
assert that every representation has the least possible width. -/
theorem represented_gap (b : A → S → ℝ)
    (h : ∀ p : S → ℝ, (∀ s, 0 ≤ p s) → T.F p = envelope b p)
    (W : Experiment S Z) (V' : Experiment S V) :
    T.price V' - T.price W = Table.width b *
      ((Table.normalized b).risk W - (Table.normalized b).risk V') := by
  have hs {R : Type} [Fintype R] (E : Experiment S R) :
      T.survival E = bayes b E :=
    Finset.sum_congr rfl fun z _ => h _ (fun s => (E s).nn z)
  rw [price, price, hs, hs, Table.factor_bayes, Table.factor_bayes]
  ring

theorem price_gap (W : Experiment S Z) (V' : Experiment S V) :
    T.price V' - T.price W = Table.width T.coeff *
      ((Table.normalized T.coeff).risk W - (Table.normalized T.coeff).risk V') :=
  T.represented_gap T.coeff (fun p _ => T.F_envelope p) W V'

end Task

/-! Signed rewards, including a rule-level check of the sign convention. -/

namespace Payoff
variable [Nonempty A] (pi : Row S) (U : A → S → ℝ)

def weighted (a : A) (s : S) := pi s * U a s

def cost (a : A) (s : S) := -weighted pi U a s

def value (E : Experiment S Z) :=
  ∑ z, high (fun a => dot (weighted pi U a) (col E z))

def expected (E : Experiment S Z) (D : Experiment Z A) :=
  ∑ s, pi s * ∑ z, E s z * ∑ a, D z a * U a s

theorem expected_by_report (E : Experiment S Z) (D : Experiment Z A) :
    expected pi U E D = ∑ z, ∑ a, D z a * dot (weighted pi U a) (col E z) := by
  exact sum_by_report pi U E D

theorem value_opt (E : Experiment S Z) :
    IsGreatest {r : ℝ | ∃ D : Experiment Z A, expected pi U E D = r} (value pi U E) := by
  let D : Experiment Z A :=
    fun z => point (best fun a => -dot (weighted pi U a) (col E z))
  refine ⟨⟨D, ?_⟩, ?_⟩
  · rw [expected_by_report]
    simp [D, point, value, high, low]
  · rintro _ ⟨D', rfl⟩
    rw [expected_by_report]
    apply Finset.sum_le_sum
    intro z _
    let f := fun a => dot (weighted pi U a) (col E z)
    calc
      _ ≤ ∑ a, D' z a * high f :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le_high f a) ((D' z).nn a)
      _ = high f := by rw [← Finset.sum_mul, Row.total, one_mul]

theorem value_cost (E : Experiment S Z) :
    value pi U E = -bayes (cost pi U) E := by
  simp only [value, high, bayes, envelope, cost, dot, neg_mul, Finset.sum_neg_distrib]

variable [Nonempty S]

theorem gain (d : A) (E : Experiment S Z) :
    4 * Table.width (cost pi U) * (Table.test (cost pi U) d).price E =
    value pi U E - ∑ s, pi s * U d s := by
  rw [Table.test_price, value_cost]
  simp only [cost, weighted, Finset.sum_neg_distrib]
  ring

theorem gain_opt (E : Experiment S Z) :
    ∃ d : A, 4 * Table.width (cost pi U) * (Table.test (cost pi U) d).price E =
      value pi U E - high (fun a => ∑ s, pi s * U a s) := by
  refine ⟨best (fun a => -(∑ s, pi s * U a s)), ?_⟩
  rw [gain]
  simp only [high, low, neg_neg]

end Payoff

/-! Quantifier order. One test is fixed before either channel is chosen. -/

def RiskOrder (W : Experiment S Z) (V' : Experiment S V) : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (B : Decision S A), B.risk W ≤ B.risk V'

def PriceOrder (W : Experiment S Z) (V' : Experiment S V) : Prop :=
  ∀ (I Y : Type) [Fintype I] [Fintype Y] [Nonempty I] [Nonempty Y]
    (T : Task S I Y), T.price V' ≤ T.price W

def BinaryOrder (W : Experiment S Z) (V' : Experiment S V) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (T : Task S I Bool), T.price V' ≤ T.price W

theorem binary_to_risk {W : Experiment S Z} {V' : Experiment S V}
    (h : BinaryOrder W V') : RiskOrder W V' := by
  intro A _ _ B
  let d := Classical.arbitrary A
  have hp := h A (B.embed d 0 (B.valid_zero d))
  rw [B.fourfold, B.fourfold] at hp
  linarith only [hp]

theorem risk_to_price [Nonempty S] {W : Experiment S Z} {V' : Experiment S V}
    (h : RiskOrder W V') : PriceOrder W V' := by
  intro I Y _ _ _ _ T
  apply sub_nonpos.mp
  rw [T.price_gap]
  exact mul_nonpos_of_nonneg_of_nonpos (Table.width_nn _)
    (sub_nonpos.mpr (h _ (Table.normalized T.coeff)))

theorem price_iff_binary [Nonempty S] (W : Experiment S Z) (V' : Experiment S V) :
    PriceOrder W V' ↔ BinaryOrder W V' := by
  constructor
  · intro h I _ _ T
    exact h I Bool T
  · exact fun h => risk_to_price (binary_to_risk h)

theorem price_iff_risk [Nonempty S] (W : Experiment S Z) (V' : Experiment S V) :
    PriceOrder W V' ↔ RiskOrder W V' :=
  ⟨fun h => binary_to_risk ((price_iff_binary W V').mp h), risk_to_price⟩

/-! Recovering the effective slopes without a generic-position assumption. -/

namespace Table
variable [Nonempty A] (b : A → S → ℝ)

def move (p q : S → ℝ) (t : ℝ) : S → ℝ := fun s => p s + t * q s

theorem dot_move (u p q : S → ℝ) (t : ℝ) :
    dot u (move p q t) = dot u p + t * dot u q := by
  simp only [dot, move, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem small_step [Nonempty X] (u v : X → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ x, 0 < u x → 0 < u x + t * v x := by
  let radius (x : X) := if 0 < u x ∧ v x < 0 then u x / (-v x) else 1
  have hr (x : X) : 0 < radius x := by
    dsimp only [radius]
    split
    next h => exact div_pos h.1 (neg_pos.mpr h.2)
    next => exact zero_lt_one
  have h : 0 < low radius := hr _
  refine ⟨low radius / 2, by linarith only [h], ?_⟩
  intro x hx
  rcases lt_or_ge (v x) 0 with hv | hv
  · have hb : low radius ≤ u x / (-v x) := (low_le radius x).trans_eq (if_pos ⟨hx, hv⟩)
    have ht : low radius / 2 < u x / (-v x) := by linarith only [h, hb]
    linarith only [(lt_div_iff (neg_pos.mpr hv)).mp ht]
  · exact add_pos_of_pos_of_nonneg hx (mul_nonneg (by linarith only [h]) hv)

def Preserves (p q : S → ℝ) : Prop :=
  ∀ i j, dot (b i) p < dot (b j) p → dot (b i) q < dot (b j) q

theorem step (p q : S → ℝ) : ∃ t : ℝ, 0 < t ∧ Preserves b p (move p q t) := by
  let diff (r : S → ℝ) (x : A × A) := dot (b x.2) r - dot (b x.1) r
  obtain ⟨t, ht, h⟩ := small_step (diff p) (diff q)
  refine ⟨t, ht, ?_⟩
  intro i j hij
  have hf := h (i, j) (sub_pos.mpr hij)
  simp only [diff] at hf
  rw [dot_move, dot_move]
  linarith only [hf]

theorem Preserves.ne {b : A → S → ℝ} {p q : S → ℝ} (h : Preserves b p q)
    {i j : A} (hne : dot (b i) p ≠ dot (b j) p) : dot (b i) q ≠ dot (b j) q := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (h i j hlt).ne
  · exact (h j i hgt).ne'

/-- Break ties one pair at a time, keeping every previous strict comparison.
An equal pair of vectors is deliberately exempt from separation. -/
theorem separate (pairs : Finset (A × A)) :
    ∃ p : S → ℝ, (∀ s, 0 < p s) ∧
      ∀ x ∈ pairs, b x.1 ≠ b x.2 → dot (b x.1) p ≠ dot (b x.2) p := by
  induction pairs using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => zero_lt_one, by simp⟩
  | @insert x pairs _ ih =>
    obtain ⟨p, hp, hold⟩ := ih
    by_cases h : b x.1 ≠ b x.2 ∧ dot (b x.1) p = dot (b x.2) p
    · obtain ⟨s, hs⟩ := Function.ne_iff.mp h.1
      obtain ⟨t, ht, hk⟩ := step b p (point s)
      refine ⟨move p (point s) t, fun r =>
        add_pos_of_pos_of_nonneg (hp r) (mul_nonneg ht.le ((point s).nn r)), ?_⟩
      intro y hy hne
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [dot_move, dot_move, h.2]
        intro he
        have heq := mul_left_cancel₀ ht.ne' (add_left_cancel he)
        exact hs (by simpa [dot, point] using heq)
      · exact hk.ne (hold y hy hne)
    · refine ⟨p, hp, ?_⟩
      intro y hy hne
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact fun he => h ⟨hne, he⟩
      · exact hold y hy hne

def Separates (p : S → ℝ) : Prop :=
  ∀ i j, b i ≠ b j → dot (b i) p ≠ dot (b j) p

theorem perturb {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) :
    ∃ r : S → ℝ, (∀ s, 0 < r s) ∧ Preserves b p r ∧ Separates b r := by
  obtain ⟨q, hq, hs⟩ := separate b Finset.univ
  obtain ⟨t, ht, hk⟩ := step b p q
  refine ⟨move p q t, fun s => add_pos_of_nonneg_of_pos (hp s) (mul_pos ht (hq s)), hk, ?_⟩
  intro i j hne
  by_cases he : dot (b i) p = dot (b j) p
  · rw [dot_move, dot_move, he]
    exact fun hh => hs (i, j) (Finset.mem_univ _) hne
      (mul_left_cancel₀ ht.ne' (add_left_cancel hh))
  · exact hk.ne he

/-- A row is kept exactly if its vector is uniquely minimal somewhere in
the positive orthant. Duplicate indices need not be physically removed. -/
def Active (i : A) : Prop :=
  ∃ p : S → ℝ, (∀ s, 0 < p s) ∧ ∀ j, b i ≠ b j → dot (b i) p < dot (b j) p

theorem active_min {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) :
    ∃ i, Active b i ∧ dot (b i) p = envelope b p := by
  obtain ⟨r, hr, hk, hs⟩ := perturb b hp
  let i := best fun a => dot (b a) r
  have hmin (j : A) : dot (b i) r ≤ dot (b j) r := low_le (fun a => dot (b a) r) j
  refine ⟨i, ⟨r, hr, fun j h => (hmin j).lt_of_ne (hs i j h)⟩, ?_⟩
  refine le_antisymm ?_ (low_le (fun a => dot (b a) p) i)
  exact le_low fun j => le_of_not_gt fun h => (hmin j).not_lt (hk j i h)

instance activeNonempty : Nonempty {i // Active b i} := by
  obtain ⟨i, h, _⟩ := active_min b (p := fun _ => 0) (fun _ => le_rfl)
  exact ⟨⟨i, h⟩⟩

def core (i : {j // Active b j}) := b i.val

theorem core_envelope {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) :
    envelope (core b) p = envelope b p := by
  obtain ⟨i, hi, he⟩ := active_min b hp
  exact le_antisymm ((low_le (fun j => dot (core b j) p) ⟨i, hi⟩).trans_eq he)
    (le_low fun j => low_le (fun a => dot (b a) p) j.val)

end Table

namespace Table
variable [Nonempty A] [Nonempty X] (b : A → S → ℝ) (c : X → S → ℝ)

/-- A vector exposed on a positive column must occur in every other
finite representation. Break ties in the union of the two tables. -/
theorem active_in (same : ∀ p : S → ℝ, (∀ s, 0 ≤ p s) → envelope b p = envelope c p)
    {i : A} (hi : Active b i) : ∃ j, b i = c j := by
  obtain ⟨p, hp, hmin⟩ := hi
  let both : A ⊕ X → S → ℝ := Sum.elim b c
  obtain ⟨r, hr, hk, hs⟩ := perturb both (p := p) (fun s => (hp s).le)
  have he : dot (b i) r = envelope b r := by
    refine le_antisymm ?_ (low_le (fun a => dot (b a) r) i)
    apply le_low
    intro j
    by_cases h : b i = b j
    · rw [h]
    · exact (hk (Sum.inl i) (Sum.inl j) (hmin j h)).le
  let j := best fun x => dot (c x) r
  exact ⟨j, Classical.byContradiction fun h => hs (Sum.inl i) (Sum.inr j) h
    (he.trans (same r (fun s => (hr s).le)))⟩

theorem core_width_le
    (same : ∀ p : S → ℝ, (∀ s, 0 ≤ p s) → envelope b p = envelope c p) :
    width (core b) ≤ width c := by
  apply Finset.sum_le_sum
  intro s _
  apply sub_le_sub
  · apply high_le
    intro i
    obtain ⟨j, hj⟩ := active_in b c same i.property
    change b i.val s ≤ high (fun j => c j s)
    rw [hj]
    exact le_high (fun j => c j s) j
  · apply le_low
    intro i
    obtain ⟨j, hj⟩ := active_in b c same i.property
    change base c s ≤ b i.val s
    rw [hj]
    exact base_le c j s

end Table

namespace Task
variable [Nonempty I] (T : Task S I Y)

def scale := Table.width (Table.core T.coeff)

theorem scale_nn : 0 ≤ T.scale := Table.width_nn _

theorem scale_le [Nonempty A] (b : A → S → ℝ)
    (h : ∀ p : S → ℝ, (∀ s, 0 ≤ p s) → T.F p = envelope b p) :
    T.scale ≤ Table.width b :=
  Table.core_width_le T.coeff b fun p hp => (T.F_envelope p).symm.trans (h p hp)

variable [Nonempty S]

theorem reduced_gap (W : Experiment S Z) (V' : Experiment S V) :
    T.price V' - T.price W = T.scale *
      ((Table.normalized (Table.core T.coeff)).risk W -
        (Table.normalized (Table.core T.coeff)).risk V') :=
  T.represented_gap (Table.core T.coeff)
    (fun p hp => (T.F_envelope p).trans (Table.core_envelope T.coeff hp).symm) W V'

theorem scale_zero (h : T.scale = 0) (W : Experiment S Z) (V' : Experiment S V) :
    T.price V' = T.price W := by
  apply sub_eq_zero.mp
  rw [T.reduced_gap, h, zero_mul]

end Task

namespace Decision
variable [Nonempty A] (B : Decision S A) (d : A) (e : ℝ)

/-- A compact alternative representation, one vector per action. -/
theorem cut_envelope (p : S → ℝ) :
    envelope (fun a => B.cut a e) p =
      e * dot B.pi p + (dot B.pi p + envelope B.b p) / 4 := by
  have h (a : A) : dot (B.cut a e) p =
      e * dot B.pi p + (dot B.pi p + dot (B.b a) p) / 4 := B.cut_dot a e p
  apply le_antisymm
  · let i := best fun a => dot (B.b a) p
    exact (low_le (fun a => dot (B.cut a e) p) i).trans_eq (h i)
  · apply le_low
    intro a
    have hb : envelope B.b p ≤ dot (B.b a) p := low_le _ a
    rw [h]
    linarith only [hb]

theorem embed_scale (h : B.Valid d e) : (B.embed d e h).scale ≤ 1 / 4 := by
  apply le_trans ((B.embed d e h).scale_le (fun a => B.cut a e)
    (fun p hp => (B.embed_F d e h hp).trans (B.cut_envelope e p).symm))
  have hsum : ∑ s, B.pi s / 4 = 1 / 4 := by rw [← Finset.sum_div, B.pi.total]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro s _
  have htop : high (fun a => B.cut a e s) ≤ e * B.pi s + B.pi s / 2 := by
    apply high_le
    intro a
    unfold cut
    linarith only [B.b_le a s]
  have hbot : e * B.pi s + B.pi s / 4 ≤ low (fun a => B.cut a e s) := by
    apply le_low
    intro a
    unfold cut
    linarith only [B.b_nn a s]
  change high (fun a => B.cut a e s) - low (fun a => B.cut a e s) ≤ B.pi s / 4
  linarith only [htop, hbot]

end Decision

/-- The two families have exactly the same nonnegative upper bounds
after normalization. The statement needs no minimax or attainment input. -/
theorem bound_iff [Nonempty S] (W : Experiment S Z) (V' : Experiment S V)
    {r : ℝ} (hr : 0 ≤ r) :
    (∀ (A : Type) [Fintype A] [Nonempty A] (B : Decision S A),
        B.risk W - B.risk V' ≤ r) ↔
    (∀ (I Y : Type) [Fintype I] [Fintype Y] [Nonempty I] [Nonempty Y]
        (T : Task S I Y), T.price V' - T.price W ≤ T.scale * r) := by
  constructor
  · intro h I Y _ _ _ _ T
    rw [T.reduced_gap]
    exact mul_le_mul_of_nonneg_left (h _ _) T.scale_nn
  · intro h A _ _ B
    let d := Classical.arbitrary A
    have hp := h A Bool (B.embed d 0 (B.valid_zero d))
    have hq := mul_le_mul_of_nonneg_right (B.embed_scale d 0 (B.valid_zero d)) hr
    rw [← B.fourfold_gap d 0 (B.valid_zero d)]
    linarith only [hp, hq]

/-- If a strictly positive decision bound is attained, every admissible
calibration of this decision has the exact effective width one quarter. -/
theorem scale_of_extremizer [Nonempty S] [Nonempty A] (B : Decision S A)
    (d : A) (e : ℝ) (h : B.Valid d e) (W : Experiment S Z) (V' : Experiment S V)
    (pos : 0 < B.risk W - B.risk V')
    (top : ∀ (X : Type) [Fintype X] [Nonempty X] (D : Decision S X),
      D.risk W - D.risk V' ≤ B.risk W - B.risk V') :
    (B.embed d e h).scale = 1 / 4 := by
  have hp := (bound_iff W V' pos.le).mp top A Bool (B.embed d e h)
  apply le_antisymm (B.embed_scale d e h)
  apply le_of_mul_le_mul_right _ pos
  linarith only [B.fourfold_gap d e h W V', hp]

/-! Stress test for the old reader's access to the actual report.
Only the old kernel is restricted. The new reader can still use the report. -/

theorem Row.le_one (r : Row X) (x : X) : r x ≤ 1 := by
  rw [← r.total]
  exact Finset.single_le_sum (fun a _ => r.nn a) (Finset.mem_univ x)

namespace Policy
variable (D : Policy S I Y Z) (T : Task S I Y) (E : Experiment S Z)

def OldBlind : Prop := ∀ i s z z', D.priorRead i s z = D.priorRead i s z'

def legacy (i : I) (z : Z) (y : Y) :=
  ∑ s, T.old i s * E s z * D.priorRead i s z y

/-- An answer-probability discrepancy after subtracting old answers can
only be supplied by newly read mass. -/
theorem discrepancy (h : D.Exact T E) (i j : I) (z : Z) (y : Y) :
    T.demand (col E z) i y - T.demand (col E z) j y ≤
      D.branch T E z none + (D.legacy T E i z y - D.legacy T E j z y) := by
  let f (k : I) := ∑ s, T.c s * E s z * D.first s z none * D.fresh k s z y
  have he (k : I) : T.demand (col E z) k y =
      D.branch T E z (some y) + (f k + D.legacy T E k z y) := by
    rw [← h, joint, informed, Finset.sum_add_distrib]
    rfl
  have hn (s : S) : 0 ≤ T.c s * E s z * D.first s z none :=
    mul_nonneg (mul_nonneg (T.c_nn s) ((E s).nn z)) ((D.first s z).nn none)
  have hj : 0 ≤ f j := total_nn fun s => mul_nonneg (hn s) ((D.fresh j s z).nn y)
  have hi : f i ≤ D.branch T E z none := by
    apply Finset.sum_le_sum
    intro s _
    exact mul_le_of_le_one_right (hn s) ((D.fresh i s z).le_one y)
  linarith only [he i, he j, hi, hj]

end Policy

namespace OneSided

/-- Two states and reports, with true indexing the first coordinate. -/
def noisy : Experiment Bool Bool := fun s =>
  coin (if s then 3 / 4 else 1 / 4) (by cases s <;> norm_num)

def exampleTask : Task Bool Bool Bool where
  m _ := coin (1 / 2) (by norm_num)
  c s := if s then 1 / 8 else 3 / 8
  c_nn s := by cases s <;> norm_num
  cap i s := by cases s <;> norm_num [coin]
  q := noisy

theorem low_bool (f : Bool → ℝ) : low f = min (f true) (f false) := by
  apply le_antisymm (le_min (low_le _ _) (low_le _ _))
  apply le_low
  intro x
  cases x
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem full_price : exampleTask.price noisy = 1 / 16 := by
  norm_num [Task.price, Task.C, Task.survival, Task.F, Task.common, low_bool,
    Task.demand, dot, col, Fintype.sum_bool, exampleTask, noisy, coin, min_def]

theorem blind_lower (D : Policy Bool Bool Bool Bool)
    (h : D.Exact exampleTask noisy) (hb : D.OldBlind) :
    1 / 12 ≤ D.reads exampleTask noisy := by
  have h₁ := D.discrepancy exampleTask noisy h false true true true
  have h₂ := D.discrepancy exampleTask noisy h true false false true
  have hr := D.branch_nn exampleTask noisy true none
  have hi := (D.priorRead true false true).le_one true
  have hj := (D.priorRead false false true).nn true
  rw [Policy.reads, Fintype.sum_bool]
  have he (i s : Bool) := hb i s false true
  norm_num only [Policy.legacy, Task.old, Task.demand, dot, col, Fintype.sum_bool,
    exampleTask, noisy, coin, he, Bool.false_eq_true, if_false, if_true] at h₁ h₂ hr ⊢
  linarith only [h₁, h₂, hr, hi, hj]

/-- Spend 4/15 of the unread mass on the second report and none on
the first. The old kernel never uses its report argument. -/
def restricted : Policy Bool Bool Bool Bool where
  first _ z :=
    { val := fun r => match r with
        | none => if z then 0 else 4 / 15
        | some _ => if z then 1 / 2 else 11 / 30
      nn := by intro r; cases r <;> cases z <;> norm_num
      total := by cases z <;> norm_num [Fintype.sum_option, Fintype.sum_bool] }
  fresh i _ _ := point i
  priorRead i s _ := if s then
    coin (if i then 8 / 9 else 1 / 9) (by cases i <;> norm_num)
    else point i

theorem restricted_exact : restricted.Exact exampleTask noisy := by
  intro i z y
  cases i <;> cases z <;> cases y <;>
    norm_num [Policy.joint, Policy.branch, Policy.informed, Task.old, Task.demand,
      dot, col, Fintype.sum_bool, restricted, exampleTask, noisy, coin, point]

theorem blind_opt :
    IsLeast {x : ℝ | ∃ D : Policy Bool Bool Bool Bool, D.Exact exampleTask noisy ∧
      D.OldBlind ∧ D.reads exampleTask noisy = x} (1 / 12) := by
  refine ⟨⟨restricted, restricted_exact, fun _ _ _ _ => rfl, ?_⟩, ?_⟩
  · norm_num [Policy.reads, Policy.branch, Fintype.sum_bool, restricted,
      exampleTask, noisy, coin]
  · rintro _ ⟨D, h, hb, rfl⟩
    exact blind_lower D h hb

end OneSided

/-! Kernel dependency audit for the public results. -/

#print axioms norm_mass
#print axioms Task.C_bounds
#print axioms Task.upstream
#print axioms Task.no_new_read_iff
#print axioms Task.silent_price
#print axioms Policy.joint_law
#print axioms Policy.accounting
#print axioms Policy.total_read_rate
#print axioms Policy.output_law
#print axioms Policy.upper_column
#print axioms Task.canonical_branch
#print axioms Task.canonical_informed
#print axioms Task.canonical_exact
#print axioms Task.canonical_saved
#print axioms Task.survival_opt
#print axioms Task.price_opt
#print axioms Task.price_bounds
#print axioms Decision.risk_opt
#print axioms bayes_garble
#print axioms Task.F_envelope
#print axioms Task.homogeneous
#print axioms Task.superadditive
#print axioms Task.price_garble
#print axioms Decision.valid_zero
#print axioms Decision.valid_iff
#print axioms Decision.embed_C
#print axioms Decision.common_false
#print axioms Decision.embed_F
#print axioms Decision.embed_survival
#print axioms Decision.fourfold
#print axioms Decision.fourfold_gap
#print axioms Decision.value_of_information
#print axioms Decision.operational
#print axioms Decision.positive_e
#print axioms Decision.full_support
#print axioms Table.factor
#print axioms Table.factor_bayes
#print axioms Table.zero_width
#print axioms Table.test_price
#print axioms Table.test_gap
#print axioms Task.represented_gap
#print axioms Task.price_gap
#print axioms Payoff.value_opt
#print axioms Payoff.value_cost
#print axioms Payoff.gain
#print axioms Payoff.gain_opt
#print axioms binary_to_risk
#print axioms risk_to_price
#print axioms price_iff_binary
#print axioms price_iff_risk
#print axioms Table.perturb
#print axioms Table.core_envelope
#print axioms Table.active_in
#print axioms Table.core_width_le
#print axioms Task.scale_le
#print axioms Task.reduced_gap
#print axioms Task.scale_zero
#print axioms Decision.embed_scale
#print axioms bound_iff
#print axioms scale_of_extremizer
#print axioms Policy.discrepancy
#print axioms OneSided.full_price
#print axioms OneSided.blind_lower
#print axioms OneSided.restricted_exact
#print axioms OneSided.blind_opt

end Zen.Feedback
end
