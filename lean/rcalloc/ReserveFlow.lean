import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite boundary algebra for rcsharp, equations (4)–(7).
Rows X, observed states U and column labels C are distinct types.
The success signature is a vector on *all* rows. Transport uses one
reference row, while its correctness is checked on each row.
-/

noncomputable section
open Finset
namespace ReserveFlow

variable {X U C : Type*} [Fintype U]

def mix (H : X → U → ℝ) (A : U → ℝ) (a : X) : ℝ :=
  ∑ u, H a u * A u

/-- Positive boundary channel, continuation probabilities and demands.
There is deliberately no unit capacity condition on G. -/
structure Boundary (X U C : Type*) [Fintype U] where
  H : X → U → ℝ
  p : C → X → ℝ
  G : C → U → ℝ
  positive : ∀ a u, 0 < H a u
  stochastic : ∀ a, ∑ u, H a u = 1
  separates : Function.Injective (mix H)
  prob_pos : ∀ c a, 0 < p c a
  prob_le : ∀ c a, p c a ≤ 1
  demand : ∀ c u, 0 ≤ G c u

namespace Boundary

variable (B : Boundary X U C)

def sig (c : C) (A : U → ℝ) (a : X) : ℝ :=
  B.p c a * mix B.H A a

/-- Equality of success signatures identifies even signed coefficients. -/
theorem sig_iff (c : C) (A D : U → ℝ) :
    (∀ a, B.sig c A a = B.sig c D a) ↔ A = D := by
  constructor
  · intro h
    apply B.separates
    funext a
    exact mul_left_cancel₀ (B.prob_pos c a).ne' (h a)
  · rintro rfl a
    rfl

theorem sig_scale (c : C) (q : ℝ) (A : U → ℝ) (a : X) :
    B.sig c (fun u => q * A u) a = q * B.sig c A a := by
  unfold sig mix
  rw [mul_left_comm q, mul_sum _ _ q]
  simp_rw [mul_left_comm (B.H a _) q]

theorem sig_sum {ι : Type*} (s : Finset ι) (c : C) (A : ι → U → ℝ) (a : X) :
    B.sig c (fun u => ∑ j ∈ s, A j u) a = ∑ j ∈ s, B.sig c (A j) a := by
  unfold sig mix
  simp_rw [← mul_sum, mul_sum _ _ (B.H a _)]
  rw [sum_comm]

/-- A representation specifies the target externally, by column and row. -/
def Represents (M : C → X → ℝ) : Prop :=
  ∀ c a, B.sig c (B.G c) a = M c a

def Finished : Prop := ∀ c a, B.p c a = 1

/-- At the last boundary, normalization by row implies saturation by state. -/
theorem final_fill [Fintype C] {M : C → X → ℝ} (h : B.Represents M)
    (done : B.Finished) (norm : ∀ a, ∑ c, M c a = 1) (u : U) :
    ∑ c, B.G c u = 1 := by
  suffices (fun v => ∑ c, B.G c v) = (fun _ : U => (1 : ℝ)) from congrFun this u
  apply B.separates
  funext a
  unfold mix
  simp_rw [mul_one, mul_sum]
  rw [B.stochastic, sum_comm, ← norm a]
  apply sum_congr rfl
  intro c _
  simpa only [sig, mix, done c a, one_mul] using h c a

end Boundary

/-- full includes cancellations and padding. live is the subkernel
of paths retaining a particular reservation, including virtual completions.
The continuation equation is only needed on the support of the demand. -/
structure Step (B D : Boundary X U C) where
  ref : X
  full : X → U → U → ℝ
  live : C → X → U → U → ℝ
  full_nonneg : ∀ a u v, 0 ≤ full a u v
  full_row : ∀ a u, ∑ v, full a u v = 1
  marginal : ∀ a v, ∑ u, B.H a u * full a u v = D.H a v
  live_nonneg : ∀ c a u v, 0 ≤ live c a u v
  dominated : ∀ c a u v, live c a u v ≤ full a u v
  balance : ∀ c a u v, D.H a v * (B.H ref u * live c ref u v) =
    D.H ref v * (B.H a u * live c a u v)
  continuation : ∀ c a u, B.G c u ≠ 0 →
    (∑ v, live c a u v) * D.p c a = B.p c a

namespace Step

variable {B D : Boundary X U C} (S : Step B D)

/-- Reweight the surviving mass under the reference row. -/
def move (c : C) (A : U → ℝ) (v : U) : ℝ :=
  (∑ u, B.H S.ref u * S.live c S.ref u v * A u) / D.H S.ref v

theorem joint (c : C) (A : U → ℝ) (a : X) (v : U) :
    D.H a v * S.move c A v = ∑ u, B.H a u * S.live c a u v * A u := by
  unfold move
  rw [← mul_div_assoc, div_eq_iff (D.positive S.ref v).ne', mul_sum, sum_mul]
  apply sum_congr rfl
  intro u _
  rw [← mul_assoc, S.balance, mul_comm _ (D.H S.ref v), mul_assoc]

theorem move_scale (c : C) (q : ℝ) (A : U → ℝ) (v : U) :
    S.move c (fun u => q * A u) v = q * S.move c A v := by
  unfold move
  rw [← mul_div_assoc, mul_sum]
  simp_rw [mul_left_comm (B.H S.ref _ * _) q]

theorem move_sum {ι : Type*} (s : Finset ι) (c : C) (A : ι → U → ℝ) (v : U) :
    S.move c (fun u => ∑ j ∈ s, A j u) v = ∑ j ∈ s, S.move c (A j) v := by
  unfold move
  simp_rw [← sum_div, mul_sum]
  rw [sum_comm]

theorem move_nonneg (c : C) {A : U → ℝ} (h : ∀ u, 0 ≤ A u) (v : U) :
    0 ≤ S.move c A v :=
  div_nonneg (sum_nonneg fun u _ => mul_nonneg
    (mul_nonneg (B.positive S.ref u).le (S.live_nonneg c S.ref u v)) (h u))
    (D.positive S.ref v).le

theorem move_mono (c : C) {A A' : U → ℝ} (h : ∀ u, A u ≤ A' u) (v : U) :
    S.move c A v ≤ S.move c A' v :=
  div_le_div_of_nonneg_right (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u)
    (mul_nonneg (B.positive S.ref u).le (S.live_nonneg c S.ref u v)))
    (D.positive S.ref v).le

/-- Preservation of eventual success for every supported submass.
No capacity hypothesis is used here. -/
theorem sig_move (c : C) (A : U → ℝ) (support : ∀ u, B.G c u = 0 → A u = 0)
    (a : X) : D.sig c (S.move c A) a = B.sig c A a := by
  unfold Boundary.sig mix
  simp_rw [S.joint]
  rw [sum_comm, mul_sum, mul_sum _ _ (B.p c a)]
  apply sum_congr rfl
  intro u _
  by_cases hu : B.G c u = 0
  · simp [support u hu]
  · rw [← sum_mul, ← mul_sum, ← S.continuation c a u hu]
    ring

/-- Equation (5) follows from the two representations (4). -/
theorem move_demand {M : C → X → ℝ} (hB : B.Represents M) (hD : D.Represents M)
    (c : C) : S.move c (B.G c) = D.G c := by
  apply (D.sig_iff c _ _).mp
  intro a
  rw [S.sig_move c _ (fun _ h => h), hB c a, hD c a]

/-- All columns compete for the same full transition, even on cancellations. -/
theorem capacity [Fintype C] (A : C → U → ℝ) (pos : ∀ c u, 0 ≤ A c u)
    (cap : ∀ u, ∑ c, A c u ≤ 1) (v : U) : ∑ c, S.move c (A c) v ≤ 1 := by
  unfold move
  rw [← sum_div, div_le_one (D.positive S.ref v), ← S.marginal S.ref v, sum_comm]
  apply sum_le_sum
  intro u _
  have hp := (B.positive S.ref u).le
  calc
    _ ≤ ∑ c, B.H S.ref u * S.full S.ref u v * A c u := by
      exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (S.dominated c S.ref u v) hp) (pos c u)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg hp (S.full_nonneg S.ref u v)) (cap u)

end Step


section Allocation
variable [Fintype C]

/-- The two vectors at one observed state, before and after allocation. -/
structure Raise (old new : C → ℝ) : Prop where
  nonneg : ∀ c, 0 ≤ old c
  increases : ∀ c, old c ≤ new c
  fits : ∑ c, new c ≤ 1

def free (A : C → ℝ) : ℝ := 1 - ∑ c, A c

/-- At zero free mass the unused choice has probability one. -/
def choose (old new : C → ℝ) (c : C) : ℝ :=
  if 0 < free old then (new c - old c) / free old else 0

def idle (old new : C → ℝ) : ℝ := 1 - ∑ c, choose old new c

namespace Raise
variable {old new : C → ℝ} (h : Raise old new)


theorem free_bounds : 0 ≤ free new ∧ free new ≤ free old :=
  ⟨sub_nonneg.mpr h.fits, sub_le_sub_left (sum_le_sum fun c _ => h.increases c) _⟩

theorem gap : ∑ c, (new c - old c) ≤ free old := by
  rw [sum_sub_distrib]
  exact sub_le_sub_right h.fits _

theorem saturated (hz : free old = 0) : new = old := by
  funext c
  have h₁ : new c - old c ≤ ∑ d, (new d - old d) :=
    single_le_sum (f := fun d => new d - old d)
      (fun d _ => sub_nonneg.mpr (h.increases d)) (mem_univ c)
  exact le_antisymm (sub_nonpos.mp (h₁.trans (h.gap.trans hz.le))) (h.increases c)

theorem choices (c : C) : 0 ≤ choose old new c := by
  unfold choose
  split
  · exact div_nonneg (sub_nonneg.mpr (h.increases c)) (le_of_lt ‹_›)
  · exact le_rfl

theorem substochastic : ∑ c, choose old new c ≤ 1 := by
  by_cases hp : 0 < free old
  · simp only [choose, if_pos hp, ← sum_div]
    exact (div_le_one hp).mpr h.gap
  · simp [choose, hp]

theorem distribution :
    (∀ c, 0 ≤ choose old new c ∧ choose old new c ≤ 1) ∧
    0 ≤ idle old new ∧ idle old new + ∑ c, choose old new c = 1 := by
  exact ⟨fun c => ⟨h.choices c, (single_le_sum (f := choose old new)
    (fun d _ => h.choices d) (mem_univ c)).trans h.substochastic⟩,
    sub_nonneg.mpr h.substochastic, sub_add_cancel _ _⟩

theorem realize (c : C) : free old * choose old new c = new c - old c := by
  by_cases hp : 0 < free old
  · rw [choose, if_pos hp, mul_div_cancel₀ _ hp.ne']
  · have hz := le_antisymm (le_of_not_gt hp) (h.free_bounds.1.trans h.free_bounds.2)
    rw [hz, zero_mul, h.saturated hz, sub_self]

theorem remaining : free old * idle old new = free new := by
  unfold idle
  rw [mul_sub, mul_one, mul_sum]
  simp_rw [h.realize]
  rw [sum_sub_distrib]
  unfold free
  ring

end Raise

/-- Equation (6), including nonnegative incoming coefficients. -/
structure Legal (B : Boundary X U C) (old new : C → U → ℝ) : Prop where
  raise : ∀ u, Raise (fun c => old c u) (fun c => new c u)
  bounded : ∀ c u, new c u ≤ B.G c u

namespace Legal
variable {B D : Boundary X U C} {old new : C → U → ℝ}

theorem pos (h : Legal B old new) (c : C) (u : U) : 0 ≤ new c u :=
  ((h.raise u).nonneg c).trans ((h.raise u).increases c)

/-- Feasibility of the next incoming allocation, proved independently
of which admissible update supplied the current occupancy. -/
theorem transport (h : Legal B old new) (S : Step B D) {M : C → X → ℝ}
    (hB : B.Represents M) (hD : D.Represents M) :
    let next := fun c => S.move c (new c)
    (∀ c v, 0 ≤ next c v ∧ next c v ≤ D.G c v) ∧ (∀ v, ∑ c, next c v ≤ 1) := by
  refine ⟨fun c v => ⟨S.move_nonneg c (h.pos c) v, ?_⟩,
    S.capacity new h.pos (fun u => (h.raise u).fits)⟩
  change S.move c (new c) v ≤ D.G c v
  rw [← S.move_demand hB hD c]
  exact S.move_mono c (h.bounded c) v

theorem last {M : C → X → ℝ} (h : B.Represents M) (done : B.Finished)
    (norm : ∀ a, ∑ c, M c a = 1)
    (incoming : ∀ c u, 0 ≤ old c u ∧ old c u ≤ B.G c u) : Legal B old B.G :=
  ⟨fun u => ⟨fun c => (incoming c u).1, fun c => (incoming c u).2,
    (B.final_fill h done norm u).le⟩, fun _ _ => le_rfl⟩

end Legal
end Allocation


/-- Only the prefix through N is observed. Indices start at 0.
A finite list can repeat its last level with the identity transition. -/
structure Run (X U C : Type*) [Fintype U] where
  level : ℕ → Boundary X U C
  step : ∀ t, Step (level t) (level (t + 1))
  post : ℕ → C → U → ℝ

namespace Run
variable (R : Run X U C)

def before : ℕ → C → U → ℝ
  | 0 => fun _ _ => 0
  | t + 1 => fun c => (R.step t).move c (R.post t c)

def Matches (N : ℕ) (M : C → X → ℝ) : Prop :=
  ∀ t, t ≤ N → (R.level t).Represents M

variable [Fintype C]

def Valid (N : ℕ) : Prop :=
  ∀ t, t ≤ N → Legal (R.level t) (R.before t) (R.post t)

/-- A separate fraction per column is allowed. Only the preterminal
capacity check is supplied. The last one follows from normalization. -/
structure Proportional (N : ℕ) (q : ℕ → C → ℝ) : Prop where
  rule : ∀ t, t ≤ N → ∀ c, R.post t c = (fun v => q t c * (R.level t).G c v)
  lower : ∀ t, t ≤ N → ∀ c, 0 ≤ q t c
  upper : ∀ t, t ≤ N → ∀ c, q t c ≤ 1
  increasing : ∀ t, t < N → ∀ c, q t c ≤ q (t+1) c
  fits : ∀ t, t < N → ∀ u, ∑ c, q t c * (R.level t).G c u ≤ 1
  last : ∀ c, q N c = 1

variable {R} {N : ℕ} {M : C → X → ℝ} {q : ℕ → C → ℝ}

theorem Proportional.incoming (pol : R.Proportional N q) (rep : R.Matches N M)
    (t : ℕ) (ht : t < N) (c : C) (u : U) :
    R.before (t+1) c u = q t c * (R.level (t+1)).G c u := by
  change (R.step t).move c (R.post t c) u = _
  rw [pol.rule t ht.le c, Step.move_scale,
    (R.step t).move_demand (rep t ht.le) (rep (t+1) ht) c]

theorem Proportional.fill (pol : R.Proportional N q) : R.post N = (R.level N).G := by
  funext c u
  simp only [pol.rule N le_rfl c, pol.last, one_mul]

theorem Proportional.valid (pol : R.Proportional N q) (rep : R.Matches N M)
    (done : (R.level N).Finished) (norm : ∀ a, ∑ c, M c a = 1) : R.Valid N := by
  intro t ht
  have inc (c : C) (u : U) : 0 ≤ R.before t c u ∧ R.before t c u ≤ R.post t c u := by
    rw [pol.rule t ht c]
    cases t with
    | zero => exact ⟨le_rfl, mul_nonneg (pol.lower 0 ht c) ((R.level 0).demand c u)⟩
    | succ t =>
      rw [pol.incoming rep t ht c u]
      have hg := (R.level (t+1)).demand c u
      exact ⟨mul_nonneg (pol.lower t (Nat.le_of_succ_le ht) c) hg,
        mul_le_mul_of_nonneg_right (pol.increasing t ht c) hg⟩
  refine ⟨fun u => ⟨fun c => (inc c u).1, fun c => (inc c u).2, ?_⟩, ?_⟩
  · rcases Nat.lt_or_eq_of_le ht with hl | rfl
    · simp_rw [pol.rule t ht]
      exact pol.fits t hl u
    · rw [pol.fill]
      exact ((R.level t).final_fill (rep t ht) done norm u).le
  · intro c u
    rw [pol.rule t ht c]
    exact mul_le_of_le_one_left ((R.level t).demand c u) (pol.upper t ht c)

variable (R)

/-- Newly occupied coefficients are constructed from the actual
randomization on free paths, including the zero denominator case. -/
def birth (t : ℕ) (c : C) (u : U) : ℝ :=
  free (fun d => R.before t d u) *
    choose (fun d => R.before t d u) (fun d => R.post t d u) c

/-- Track a single starting layer j until observation time t. A cancelled
reservation contributes no further mass to its original cohort. -/
def cohort (j : ℕ) : ℕ → C → U → ℝ
  | 0 => if j = 0 then R.birth 0 else fun _ _ => 0
  | t + 1 => if j = t + 1 then R.birth (t+1)
      else fun c => (R.step t).move c (cohort j t c)

/-- Terminal marginal on the pair (start, column), summed over final signs.
This uses neither continuation probabilities nor the target law. -/
def mass (N j : ℕ) (c : C) (a : X) : ℝ :=
  mix (R.level N).H (R.cohort j N c) a

variable {R}

theorem birth_eq (h : R.Valid N) (t : ℕ) (ht : t ≤ N) (c : C) (u : U) :
    R.birth t c u = R.post t c u - R.before t c u :=
  ((h t ht).raise u).realize c

theorem cohort_start (j : ℕ) : R.cohort j j = R.birth j := by
  cases j <;> simp [cohort]

theorem cohort_step {j t : ℕ} (hj : j ≤ t) (c : C) :
    R.cohort j (t+1) c = (R.step t).move c (R.cohort j t c) := by
  simp only [cohort, if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le hj))]

/-- A partition at every boundary, before any success weighting. -/
theorem partition (h : R.Valid N) (t : ℕ) (ht : t ≤ N) (c : C) (u : U) :
    ∑ j ∈ range (t+1), R.cohort j t c u = R.post t c u := by
  induction t generalizing u with
  | zero =>
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, cohort_start,
      birth_eq h 0 ht, before, sub_zero]
  | succ t ih =>
    rw [sum_range_succ, cohort_start, birth_eq h _ ht]
    have old : ∑ j ∈ range (t+1), R.cohort j (t+1) c u = R.before (t+1) c u := by
      simp only [before]
      rw [← show (fun v => ∑ j ∈ range (t+1), R.cohort j t c v) = R.post t c
        from funext (ih (Nat.le_of_succ_le ht)), Step.move_sum]
      apply sum_congr rfl
      intro j hj
      rw [cohort_step (Nat.le_of_lt_succ (mem_range.mp hj))]
    rw [old, add_sub_cancel]

theorem cohort_nonneg (h : R.Valid N) {j t : ℕ} (hj : j ≤ t) (ht : t ≤ N)
    (c : C) (u : U) : 0 ≤ R.cohort j t c u := by
  induction t, hj using Nat.le_induction generalizing u with
  | base =>
    rw [cohort_start, birth_eq h j ht]
    exact sub_nonneg.mpr (((h j ht).raise u).increases c)
  | succ t hj ih =>
    rw [cohort_step hj]
    exact (R.step t).move_nonneg c (ih (Nat.le_of_succ_le ht)) u

theorem cohort_le (h : R.Valid N) {j t : ℕ} (hj : j ≤ t) (ht : t ≤ N)
    (c : C) (u : U) : R.cohort j t c u ≤ (R.level t).G c u := by
  calc
    _ ≤ ∑ i ∈ range (t+1), R.cohort i t c u :=
      single_le_sum (f := fun i => R.cohort i t c u)
        (fun _ hi => cohort_nonneg h (Nat.le_of_lt_succ (mem_range.mp hi)) ht c u)
        (mem_range.mpr (Nat.lt_succ_of_le hj))
    _ ≤ _ := by rw [partition h t ht]; exact (h t ht).bounded c u

theorem mass_nonneg (h : R.Valid N) {j : ℕ} (hj : j ≤ N) (c : C) (a : X) :
    0 ≤ R.mass N j c a :=
  sum_nonneg fun u _ => mul_nonneg ((R.level N).positive a u).le
    (cohort_nonneg h hj le_rfl c u)


/-- A fixed starting layer keeps its success signature at every later level. -/
theorem cohort_success (h : R.Valid N) {j t k : ℕ} (hj : j ≤ t) (ht : t ≤ k)
    (hk : k ≤ N) (c : C) (a : X) :
    (R.level k).sig c (R.cohort j k c) a =
      (R.level t).sig c (R.cohort j t c) a := by
  induction k, ht using Nat.le_induction with
  | base => rfl
  | succ k ht ih =>
    have hk' := Nat.le_of_succ_le hk
    have hj' := hj.trans ht
    have support (u : U) (hu : (R.level k).G c u = 0) : R.cohort j k c u = 0 :=
      le_antisymm ((cohort_le h hj' hk' c u).trans hu.le) (cohort_nonneg h hj' hk' c u)
    rw [cohort_step hj', (R.step k).sig_move c _ support, ih hk']

/-- Equation (7) for arbitrary legal allocations. -/
theorem prefix_mass (h : R.Valid N) (done : (R.level N).Finished)
    (t : ℕ) (ht : t ≤ N) (c : C) (a : X) :
    ∑ j ∈ range (t+1), R.mass N j c a = (R.level t).sig c (R.post t c) a := by
  rw [← show (fun u => ∑ j ∈ range (t+1), R.cohort j t c u) = R.post t c
    from funext (partition h t ht c), Boundary.sig_sum]
  apply sum_congr rfl
  intro j hj
  have same := cohort_success h (Nat.le_of_lt_succ (mem_range.mp hj)) ht le_rfl c a
  rw [Boundary.sig, done c a, one_mul] at same
  exact same

theorem marginal (h : R.Valid N) (done : (R.level N).Finished)
    (fill : R.post N = (R.level N).G) (rep : (R.level N).Represents M) (c : C) (a : X) :
    ∑ j ∈ range (N+1), R.mass N j c a = M c a := by
  rw [prefix_mass h done N le_rfl, fill, rep c a]

theorem total (h : R.Valid N) (done : (R.level N).Finished)
    (fill : R.post N = (R.level N).G) (rep : (R.level N).Represents M)
    (norm : ∀ a, ∑ c, M c a = 1) (a : X) :
    ∑ c, ∑ j ∈ range (N+1), R.mass N j c a = 1 := by
  simp_rw [marginal h done fill rep, norm]

theorem Proportional.joint_cdf (pol : R.Proportional N q) (rep : R.Matches N M)
    (done : (R.level N).Finished) (norm : ∀ a, ∑ c, M c a = 1)
    (t : ℕ) (ht : t ≤ N) (c : C) (a : X) :
    ∑ j ∈ range (t+1), R.mass N j c a = q t c * M c a := by
  rw [prefix_mass (pol.valid rep done norm) done t ht, pol.rule t ht,
    Boundary.sig_scale, rep t ht c a]

/-- Divide by the actual terminal column mass, only for a positive column. -/
theorem Proportional.conditional_cdf (pol : R.Proportional N q) (rep : R.Matches N M)
    (done : (R.level N).Finished) (norm : ∀ a, ∑ c, M c a = 1)
    (t : ℕ) (ht : t ≤ N) (c : C) (a : X) (positive : 0 < M c a) :
    (∑ j ∈ range (t+1), R.mass N j c a) /
      (∑ j ∈ range (N+1), R.mass N j c a) = q t c := by
  rw [pol.joint_cdf rep done norm t ht, marginal (pol.valid rep done norm)
    done pol.fill (rep N le_rfl), mul_div_cancel_right₀ _ positive.ne']

end Run

/-- Repeating the last boundary requires no further path assumptions. -/
def Step.stay (B : Boundary X U C) (ref : X) : Step B B := by
  classical
  let K : X → U → U → ℝ := fun _ u v => if u = v then 1 else 0
  have hn (a : X) (u v : U) : 0 ≤ K a u v := by
    dsimp only [K]
    split <;> simp
  refine ⟨ref, K, fun _ => K, hn, ?_, ?_, fun _ => hn,
    fun _ _ _ _ => le_rfl, ?_, ?_⟩
  · intro a u
    simp [K]
  · intro a v
    simp [K, mul_ite]
  · intro c a u v
    by_cases huv : u = v
    · subst u
      simp [K, mul_comm]
    · simp [K, huv]
  · intro c a u _
    simp [K]


/-! ## Binary factors, with r = exp(-ℓh) and s = exp(-ℓk).
The inequalities on r and s also cover a zero goal (s = 1).
A smaller rate corresponds to a larger threshold. -/

namespace Binary

structure Rate (r : ℝ) : Prop where
  pos : 0 < r
  lt : r < 1

variable {r s d : ℝ}

theorem Rate.add (h : Rate r) : 0 < 1 + r := by linarith [h.pos]
theorem Rate.sub (h : Rate r) : 0 < 1 - r := sub_pos.mpr h.lt

def kernel (s : ℝ) (b a : Bool) : ℝ := if a = b then 1 else s

def H (r : ℝ) (a u : Bool) : ℝ := kernel r u a / (1 + r)

def invH (r : ℝ) (u a : Bool) : ℝ := kernel (-r) u a / (1 - r)

def g (r s : ℝ) (b u : Bool) : ℝ :=
  if u = b then
    if r ≤ s then (1 - r*s) / (1-r) else (1+r)*(1-s) / (1-r)
  else max (s-r) 0 / (1-r)

/-- Success to the intermediate goal from a matching sign. -/
def hit (r s : ℝ) (b a : Bool) : ℝ :=
  (if a = b then 1 else s/r) * ((1-r)/(1-s))

def p (r s : ℝ) (b a : Bool) : ℝ :=
  if r ≤ s then 1 else hit r s b a

def fraction (r : ℝ) : ℝ := (1-r)/(1+r)

theorem H_pos (hr : Rate r) (a u : Bool) : 0 < H r a u := by
  apply div_pos _ hr.add
  unfold kernel
  split
  · exact one_pos
  · exact hr.pos

theorem H_row (hr : Rate r) (a : Bool) : ∑ u, H r a u = 1 := by
  cases a <;> simp [Fintype.sum_bool, H, kernel] <;>
    field_simp [hr.add.ne']
  all_goals ring

theorem inverse (hr : Rate r) (u v : Bool) :
    ∑ a, invH r u a * H r a v = if u = v then 1 else 0 := by
  cases u <;> cases v <;> simp [Fintype.sum_bool, H, kernel, invH] <;>
    field_simp [hr.add.ne', hr.sub.ne'] <;> ring

theorem g_nonneg (hr : Rate r) (hs : s ≤ 1) (b u : Bool) : 0 ≤ g r s b u := by
  unfold g
  split
  · split
    · exact div_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_right hr.pos.le hs).trans
        hr.lt.le)) hr.sub.le
    · exact div_nonneg (mul_nonneg hr.add.le (sub_nonneg.mpr hs)) hr.sub.le
  · exact div_nonneg (le_max_right _ _) hr.sub.le

theorem eligible (hrs : s < r) {b u : Bool} (h : g r s b u ≠ 0) : u = b := by
  by_contra hu
  simp [g, hu, max_eq_right (sub_nonpos.mpr hrs.le)] at h

theorem p_pos (hr : Rate r) (hs : 0 < s) (b a : Bool) : 0 < p r s b a := by
  by_cases hrs : r ≤ s
  · simp [p, hrs]
  · rw [p, if_neg hrs, hit]
    have hs' := lt_trans (lt_of_not_ge hrs) hr.lt
    apply mul_pos _ (div_pos hr.sub (sub_pos.mpr hs'))
    split
    · exact one_pos
    · exact div_pos hs hr.pos

theorem p_le (hr : Rate r) (b a : Bool) : p r s b a ≤ 1 := by
  by_cases hrs : r ≤ s
  · simp [p, hrs]
  · rw [p, if_neg hrs, hit]
    have hsr := lt_of_not_ge hrs
    have ht := sub_pos.mpr (hsr.trans hr.lt)
    refine (mul_le_of_le_one_left (div_nonneg hr.sub.le ht.le) ?_).trans
      ((div_le_one ht).mpr (sub_le_sub_left hsr.le _))
    split
    · exact le_rfl
    · exact (div_le_one hr.pos).mpr hsr.le

/-- Per-site identity in (4), on aligned and misaligned rows. -/
theorem factor (hr : Rate r) (s : ℝ) (b a : Bool) :
    p r s b a * (∑ u, H r a u * g r s b u) = kernel s b a := by
  rcases le_or_lt r s with h | h
  · cases a <;> cases b <;>
      simp [p, g, H, kernel, Fintype.sum_bool, h, max_eq_left (sub_nonneg.mpr h)] <;>
      field_simp [hr.add.ne', hr.sub.ne'] <;> ring
  · have ht := sub_pos.mpr (h.trans hr.lt)
    cases a <;> cases b <;>
      simp [p, g, H, kernel, hit, Fintype.sum_bool, not_le.mpr h,
        max_eq_right (sub_nonpos.mpr h.le)] <;>
      field_simp [hr.add.ne', hr.sub.ne', hr.pos.ne', ht.ne'] <;> ring

theorem fraction_pos (hr : Rate r) : 0 < fraction r := div_pos hr.sub hr.add

theorem fraction_le (hr : Rate r) : fraction r ≤ 1 :=
  (div_le_one hr.add).mpr (by linarith [hr.pos])

theorem fraction_mono (hr : Rate r) (hd : Rate d) (hdr : d ≤ r) :
    fraction r ≤ fraction d := by
  rw [fraction, fraction, div_le_div_iff hr.add hd.add]
  linarith

theorem discounted (hr : Rate r) (hs : 0 < s) (b u : Bool) :
    fraction r * g r s b u ≤ kernel s b u := by
  have cancel (x : ℝ) : fraction r * (x / (1-r)) = x / (1+r) := by
    unfold fraction
    field_simp [hr.sub.ne', hr.add.ne']
    ring
  unfold g kernel
  split
  · split
    · rw [cancel, div_le_iff hr.add]
      linarith [mul_pos hr.pos hs, hr.pos]
    · rw [cancel, mul_div_cancel_left₀ _ hr.add.ne']
      linarith
  · rw [cancel, div_le_iff hr.add]
    exact max_le (by linarith [mul_pos hs hr.pos, hr.pos]) (mul_pos hs hr.add).le


/-! ## Finite products of binary channels -/

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Word (I : Type*) := I → Bool

def channel (r : I → ℝ) (a u : Word I) : ℝ := ∏ i, H (r i) (a i) (u i)

def back (r : I → ℝ) (u a : Word I) : ℝ := ∏ i, invH (r i) (u i) (a i)

theorem tensor_sum (f : I → Bool → ℝ) :
    ∑ x : Word I, ∏ i, f i (x i) = ∏ i, ∑ y, f i y :=
  (Fintype.prod_sum (κ := fun _ => Bool) f).symm

theorem channel_pos {r : I → ℝ} (hr : ∀ i, Rate (r i)) (a u : Word I) :
    0 < channel r a u :=
  prod_pos fun i _ => H_pos (hr i) _ _

theorem channel_row {r : I → ℝ} (hr : ∀ i, Rate (r i)) (a : Word I) :
    ∑ u, channel r a u = 1 := by
  unfold channel
  rw [tensor_sum (fun i u => H (r i) (a i) u)]
  exact prod_eq_one fun i _ => H_row (hr i) _

theorem left_inverse {r : I → ℝ} (hr : ∀ i, Rate (r i)) (A : Word I → ℝ) :
    mix (back r) (mix (channel r) A) = A := by
  funext u
  unfold mix
  simp_rw [mul_sum]
  rw [sum_comm, sum_eq_single u]
  · simp_rw [← mul_assoc, ← sum_mul, back, channel, ← prod_mul_distrib]
    rw [tensor_sum (fun i a => invH (r i) (u i) a * H (r i) a (u i))]
    rw [prod_eq_one (fun i _ => by rw [inverse (hr i), if_pos rfl]), one_mul]
  · intro v _ hv
    simp_rw [← mul_assoc, ← sum_mul, back, channel, ← prod_mul_distrib]
    rw [tensor_sum (fun i a => invH (r i) (u i) a * H (r i) a (v i))]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
      by_contra h
      exact hv (funext fun i => (of_not_not fun hn => h ⟨i, hn⟩).symm)
    rw [prod_eq_zero (mem_univ i) (by rw [inverse (hr i), if_neg hi]), zero_mul]
  · simp

/-- One column with parameters shared across all levels. -/
structure Column (I : Type*) where
  α : ℝ
  b : Word I
  s : I → ℝ
  nonneg : 0 ≤ α
  pos : ∀ i, 0 < s i
  upper : ∀ i, s i ≤ 1

def target (L : C → Column I) (c : C) (a : Word I) : ℝ :=
  (L c).α * ∏ i, kernel ((L c).s i) ((L c).b i) (a i)

def demand (r : I → ℝ) (L : C → Column I) (c : C) (u : Word I) : ℝ :=
  (L c).α * ∏ i, g (r i) ((L c).s i) ((L c).b i) (u i)

def success (r : I → ℝ) (L : C → Column I) (c : C) (a : Word I) : ℝ :=
  ∏ i, p (r i) ((L c).s i) ((L c).b i) (a i)

def level (L : C → Column I) {r : I → ℝ} (hr : ∀ i, Rate (r i)) :
    Boundary (Word I) (Word I) C where
  H := channel r
  p := success r L
  G := demand r L
  positive := channel_pos hr
  stochastic := channel_row hr
  separates := Function.LeftInverse.injective (f := mix (channel r))
    (g := mix (back r)) (left_inverse hr)
  prob_pos c a := prod_pos fun i _ => p_pos (hr i) ((L c).pos i) _ _
  prob_le c a := by
    refine (prod_le_prod (s := univ) (g := fun _ => (1 : ℝ))
      (fun i _ => (p_pos (hr i) ((L c).pos i) ((L c).b i) (a i)).le)
      (fun i _ => p_le (hr i) _ _)).trans ?_
    exact prod_const_one.le
  demand c u := mul_nonneg (L c).nonneg
    (prod_nonneg fun i _ => g_nonneg (hr i) ((L c).upper i) _ _)

/-- Equation (4), without a representation or an injectivity premise. -/
theorem represents (L : C → Column I) {r : I → ℝ} (hr : ∀ i, Rate (r i)) :
    (level L hr).Represents (target L) := by
  intro c a
  change success r L c a * (∑ u, channel r a u * demand r L c u) = target L c a
  unfold success channel demand target
  simp_rw [mul_left_comm (∏ i, H (r i) (a i) _) (L c).α, ← mul_sum,
    ← prod_mul_distrib]
  rw [tensor_sum (fun i u => H (r i) (a i) u * g (r i) ((L c).s i) ((L c).b i) u)]
  rw [mul_left_comm _ (L c).α, ← prod_mul_distrib]
  simp_rw [factor (hr _)]

theorem finished (L : C → Column I) {r : I → ℝ} (hr : ∀ i, Rate (r i))
    (goals : ∀ c i, r i ≤ (L c).s i) : (level L hr).Finished := by
  intro c a
  change success r L c a = 1
  exact prod_eq_one fun i _ => if_pos (goals c i)

def discount (r : I → ℝ) : ℝ := ∏ i, fraction (r i)

/-- A feasible common fraction, including the possibility of unused columns. -/
theorem fits [Fintype C] (L : C → Column I) {r : I → ℝ} (hr : ∀ i, Rate (r i))
    (norm : ∀ a, ∑ c, target L c a = 1) (u : Word I) :
    ∑ c, discount r * (level L hr).G c u ≤ 1 := by
  rw [← norm u]
  apply sum_le_sum
  intro c _
  change discount r * demand r L c u ≤ target L c u
  unfold discount demand target
  rw [mul_left_comm _ (L c).α, ← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (L c).nonneg
  exact prod_le_prod (fun i _ => mul_nonneg (fraction_pos (hr i)).le
    (g_nonneg (hr i) ((L c).upper i) _ _))
    (fun i _ => discounted (hr i) ((L c).pos i) _ _)


/-! ## Explicit transition kernels

For a full step from r to d ≤ r, bridge r d u v is the conditional
weight of the earlier sign u given the later sign v. For an unfinished
goal, first hit the nearer of the goal and the new threshold, or cancel.
Conditional on hitting, complete the full step from there.
-/

def bridge (r d : ℝ) (u v : Bool) : ℝ :=
  (if u = v then 1-r*d else r-d) / ((1+r)*(1-d))

def full (r d : ℝ) (a u v : Bool) : ℝ :=
  H d a v * bridge r d u v / H r a u

def live (r d s : ℝ) (b a u v : Bool) : ℝ :=
  if r ≤ s then full r d a u v
  else if u = b then hit r (max d s) b a * full (max d s) d a b v
  else 0

theorem flip_sum (f : Bool → ℝ) (u : Bool) : ∑ v, f v = f u + f (!u) := by
  cases u <;> simp [Fintype.sum_bool, add_comm]

theorem bridge_pos (hr : Rate r) (hd : Rate d) (hdr : d ≤ r) (u v : Bool) :
    0 ≤ bridge r d u v := by
  apply div_nonneg _ (mul_pos hr.add hd.sub).le
  split
  · exact sub_nonneg.mpr ((mul_le_of_le_one_right hr.pos.le hd.lt.le).trans hr.lt.le)
  · exact sub_nonneg.mpr hdr

theorem bridge_col (hr : Rate r) (hd : Rate d) (v : Bool) :
    ∑ u, bridge r d u v = 1 := by
  rw [flip_sum _ v]
  simp [bridge]
  field_simp [hr.add.ne', hd.sub.ne']
  ring

theorem bridge_mix (hr : Rate r) (hd : Rate d) (a u : Bool) :
    ∑ v, H d a v * bridge r d u v = H r a u := by
  rw [flip_sum _ u]
  have two : a = u ∨ a = !u := by cases a <;> cases u <;> simp
  rcases two with rfl | rfl <;>
    simp [H, kernel, bridge] <;>
    (field_simp [hr.add.ne', hd.add.ne', hd.sub.ne']; ring)

theorem full_nonneg (hr : Rate r) (hd : Rate d) (hdr : d ≤ r) (a u v : Bool) :
    0 ≤ full r d a u v := div_nonneg
  (mul_nonneg (H_pos hd _ _).le (bridge_pos hr hd hdr _ _)) (H_pos hr _ _).le

theorem full_row (hr : Rate r) (hd : Rate d) (a u : Bool) :
    ∑ v, full r d a u v = 1 := by
  unfold full
  rw [← sum_div, bridge_mix hr hd, div_self (H_pos hr a u).ne']

theorem full_joint (hr : Rate r) (d : ℝ) (a u v : Bool) :
    H r a u * full r d a u v = H d a v * bridge r d u v :=
  mul_div_cancel₀ _ (H_pos hr a u).ne'

theorem full_marginal (hr : Rate r) (hd : Rate d) (a v : Bool) :
    ∑ u, H r a u * full r d a u v = H d a v := by
  simp_rw [full_joint hr, ← mul_sum, bridge_col hr hd, mul_one]

variable {m : ℝ}

theorem bridge_comp (hr : Rate r) (hm : Rate m) (hd : Rate d) (u v : Bool) :
    ∑ w, bridge r m u w * bridge m d w v = bridge r d u v := by
  rw [flip_sum _ u]
  have two : v = u ∨ v = !u := by cases u <;> cases v <;> simp
  rcases two with rfl | rfl <;> simp [bridge] <;>
    (field_simp [hr.add.ne', hm.sub.ne', hm.add.ne', hd.sub.ne']; ring)

theorem full_comp (hr : Rate r) (hm : Rate m) (hd : Rate d) (a u v : Bool) :
    ∑ w, full r m a u w * full m d a w v = full r d a u v := by
  apply mul_left_cancel₀ (H_pos hr a u).ne'
  rw [mul_sum, full_joint hr, ← bridge_comp hr hm hd, mul_sum]
  apply sum_congr rfl
  intro w _
  rw [← mul_assoc, full_joint hr, mul_right_comm, full_joint hm]
  ring

theorem intermediate (hr : Rate r) (hd : Rate d) (hs : s < r) :
    Rate (max d s) :=
  ⟨hd.pos.trans_le (le_max_left _ _), max_lt (hd.lt) (hs.trans hr.lt)⟩

/-- The likelihood ratio of a successful first leg cancels the row. -/
theorem hit_joint (hr : Rate r) (hm : Rate m) (b a : Bool) :
    H r a b * hit r m b a = H m a b * (fraction r / fraction m) := by
  by_cases ha : a = b <;> simp [H, kernel, hit, ha, fraction] <;>
    field_simp [hr.add.ne', hm.add.ne', hr.pos.ne', hm.sub.ne']
  all_goals ring

theorem hit_le (hr : Rate r) (hm : Rate m) (hmr : m ≤ r) (b a : Bool) :
    hit r m b a ≤ full r m a b b := by
  apply le_of_mul_le_mul_left _ (H_pos hr a b)
  rw [full_joint hr, hit_joint hr hm]
  apply mul_le_mul_of_nonneg_left _ (H_pos hm a b).le
  rw [bridge, if_pos rfl, fraction, fraction, div_eq_mul_inv _ ((1-m)/(1+m)), inv_div,
    div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (mul_pos hr.add hm.sub).le
  linarith

theorem hit_chain (hr : Rate r) (hd : Rate d) (hs : s < r) (b a : Bool) :
    hit r (max d s) b a * p d s b a = p r s b a := by
  rw [p, p, if_neg (not_le.mpr hs)]
  rcases le_or_lt d s with h | h
  · rw [max_eq_right h, if_pos h, mul_one]
  · rw [max_eq_left h.le, if_neg (not_le.mpr h)]
    have h₁ := sub_pos.mpr (hs.trans hr.lt)
    by_cases ha : a = b <;> simp [hit, ha] <;>
      field_simp [hr.pos.ne', hd.pos.ne', hd.sub.ne', h₁.ne']
    all_goals ring


theorem live_bounds (hr : Rate r) (hd : Rate d) (hdr : d ≤ r)
    (s : ℝ) (b a u v : Bool) :
    0 ≤ live r d s b a u v ∧ live r d s b a u v ≤ full r d a u v := by
  have hf := full_nonneg hr hd hdr a u v
  unfold live
  split
  · exact ⟨hf, le_rfl⟩
  next h =>
    have hm := intermediate hr hd (lt_of_not_ge h)
    have hmr := max_le hdr (le_of_not_ge h)
    have hdm : d ≤ max d s := le_max_left _ _
    split
    next hu =>
      subst u
      have hp : 0 ≤ hit r (max d s) b a := by
        unfold hit
        apply mul_nonneg _ (div_nonneg hr.sub.le hm.sub.le)
        split
        · exact zero_le_one
        · exact div_nonneg hm.pos.le hr.pos.le
      have h₂ := full_nonneg hm hd hdm a b v
      refine ⟨mul_nonneg hp h₂, ?_⟩
      rw [← full_comp hr hm hd]
      exact (mul_le_mul_of_nonneg_right (hit_le hr hm hmr b a) h₂).trans
        (single_le_sum (f := fun w => full r (max d s) a b w * full (max d s) d a w v)
          (fun w _ => mul_nonneg (full_nonneg hr hm hmr a b w)
            (full_nonneg hm hd hdm a w v)) (mem_univ b))
    · exact ⟨le_rfl, hf⟩

theorem live_balance (hr : Rate r) (hd : Rate d) (s : ℝ) (b a z u v : Bool) :
    H d a v * (H r z u * live r d s b z u v) =
      H d z v * (H r a u * live r d s b a u v) := by
  by_cases h : r ≤ s
  · simp only [live, if_pos h, full_joint hr]
    ring
  by_cases hu : u = b
  · subst u
    have hm := intermediate hr hd (lt_of_not_ge h)
    have eq (x : Bool) : H r x b * live r d s b x b v =
        (fraction r / fraction (max d s)) * (H d x v * bridge (max d s) d b v) := by
      rw [live, if_neg h, if_pos rfl, ← mul_assoc, hit_joint hr hm, mul_comm (H _ x b),
        mul_assoc, full_joint hm]
    rw [eq z, eq a]
    ring
  · simp [live, h, hu]

theorem live_continuation (hr : Rate r) (hd : Rate d) (hdr : d ≤ r)
    (b a u : Bool) (hg : g r s b u ≠ 0) :
    (∑ v, live r d s b a u v) * p d s b a = p r s b a := by
  by_cases h : r ≤ s
  · simp only [live, if_pos h, full_row hr hd, p, if_pos (hdr.trans h), one_mul]
  · have hs := lt_of_not_ge h
    have hm := intermediate hr hd hs
    have hu := eligible hs hg
    simp only [live, if_neg h, if_pos hu, ← mul_sum, full_row hm hd, mul_one]
    exact hit_chain hr hd hs b a

/-- A product of complete transitions, independent of the column. -/
def advance (r d : I → ℝ) (a u v : Word I) : ℝ :=
  ∏ i, full (r i) (d i) (a i) (u i) (v i)

/-- A product of surviving transitions, including virtual completions. -/
def retain (r d : I → ℝ) (L : C → Column I) (c : C) (a u v : Word I) : ℝ :=
  ∏ i, live (r i) (d i) ((L c).s i) ((L c).b i) (a i) (u i) (v i)

def step (L : C → Column I) {r d : I → ℝ}
    (hr : ∀ i, Rate (r i)) (hd : ∀ i, Rate (d i)) (hdr : ∀ i, d i ≤ r i) :
    Step (level L hr) (level L hd) where
  ref := fun _ => false
  full := advance r d
  live := retain r d L
  full_nonneg a u v := prod_nonneg fun i _ => full_nonneg (hr i) (hd i) (hdr i) _ _ _
  full_row a u := by
    unfold advance
    rw [tensor_sum (fun i v => full (r i) (d i) (a i) (u i) v)]
    exact prod_eq_one fun i _ => full_row (hr i) (hd i) _ _
  marginal a v := by
    change ∑ u, channel r a u * advance r d a u v = channel d a v
    unfold channel advance
    simp_rw [← prod_mul_distrib]
    rw [tensor_sum (fun i u => H (r i) (a i) u * full (r i) (d i) (a i) u (v i))]
    exact prod_congr rfl fun i _ => full_marginal (hr i) (hd i) _ _
  live_nonneg c a u v := prod_nonneg fun i _ =>
    (live_bounds (hr i) (hd i) (hdr i) ((L c).s i) ((L c).b i) (a i) (u i) (v i)).1
  dominated c a u v := by
    have bound (i : I) :=
      live_bounds (hr i) (hd i) (hdr i) ((L c).s i) ((L c).b i) (a i) (u i) (v i)
    exact prod_le_prod (fun i _ => (bound i).1) (fun i _ => (bound i).2)
  balance c a u v := by
    dsimp only [level, channel, retain]
    simp_rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => live_balance (hr i) (hd i) _ _ _ _ _ _
  continuation c a u hg := by
    change demand r L c u ≠ 0 at hg
    change (∑ v, retain r d L c a u v) * success d L c a = success r L c a
    unfold retain success
    rw [tensor_sum (fun i v =>
      live (r i) (d i) ((L c).s i) ((L c).b i) (a i) (u i) v), ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    apply live_continuation (hr i) (hd i) (hdr i)
    intro hz
    apply hg
    unfold demand
    rw [prod_eq_zero (mem_univ i) hz, mul_zero]


/-! ## End-to-end finite schedule -/

/-- Exactly N+1 boundary vectors. The ordering is coordinatewise. -/
structure Grid (I : Type*) (N : ℕ) where
  rate : Fin (N+1) → I → ℝ
  good : ∀ t i, Rate (rate t i)
  decreasing : ∀ i, Antitone (fun t => rate t i)

namespace Grid
variable {N : ℕ} (D : Grid I N) (L : C → Column I)

/-- Extend by the last vector outside the finite prefix. -/
def atTime (t : ℕ) : I → ℝ :=
  D.rate ⟨min t N, Nat.lt_succ_of_le (min_le_right t N)⟩

theorem rate_ok (t : ℕ) (i : I) : Rate (D.atTime t i) := D.good _ _

theorem next_le (t : ℕ) (i : I) : D.atTime (t+1) i ≤ D.atTime t i := by
  apply D.decreasing i
  exact min_le_min (Nat.le_succ t) le_rfl

def share (t : ℕ) : ℝ := if t < N then discount (D.atTime t) else 1

theorem share_pos (t : ℕ) : 0 < D.share t := by
  unfold share
  split
  · exact prod_pos fun i _ => fraction_pos (D.rate_ok t i)
  · exact one_pos

theorem share_le (t : ℕ) : D.share t ≤ 1 := by
  unfold share
  split
  · exact (prod_le_prod (s := univ) (fun i _ => (fraction_pos (D.rate_ok t i)).le)
      (fun i _ => fraction_le (D.rate_ok t i))).trans prod_const_one.le
  · exact le_rfl

theorem share_increases (t : ℕ) (ht : t < N) : D.share t ≤ D.share (t+1) := by
  by_cases hn : t+1 < N
  · simp only [share, if_pos ht, if_pos hn, discount]
    exact prod_le_prod (fun i _ => (fraction_pos (D.rate_ok t i)).le)
      (fun i _ => fraction_mono (D.rate_ok t i) (D.rate_ok (t+1) i) (D.next_le t i))
  · exact (D.share_le t).trans_eq (if_neg hn).symm

def run : Run (Word I) (Word I) C where
  level t := level L (D.rate_ok t)
  step t := step L (D.rate_ok t) (D.rate_ok (t+1)) (D.next_le t)
  post t c u := D.share t * demand (D.atTime t) L c u

theorem matches_target : (D.run L).Matches N (target L) :=
  fun t _ => represents L (D.rate_ok t)

def Covers : Prop := ∀ c i, D.atTime N i ≤ (L c).s i

theorem done (cover : D.Covers L) : ((D.run L).level N).Finished :=
  finished L (D.rate_ok N) cover

variable [Fintype C]

theorem policy (norm : ∀ a, ∑ c, target L c a = 1) :
    (D.run L).Proportional N (fun t _ => D.share t) where
  rule _ _ _ := rfl
  lower t _ _ := (D.share_pos t).le
  upper t _ _ := D.share_le t
  increasing t h _ := D.share_increases t h
  fits t h u := by
    simp only [share, if_pos h]
    exact fits L (D.rate_ok t) norm u
  last _ := if_neg (Nat.lt_irrefl N)

theorem valid (norm : ∀ a, ∑ c, target L c a = 1) (cover : D.Covers L) :
    (D.run L).Valid N :=
  (D.policy L norm).valid (D.matches_target L) (D.done L cover) norm

/-- This includes every zero-mass column and a schedule of just one level. -/
theorem exact_law (norm : ∀ a, ∑ c, target L c a = 1) (cover : D.Covers L)
    (c : C) (a : Word I) :
    ∑ j ∈ range (N+1), (D.run L).mass N j c a = target L c a :=
  Run.marginal (D.valid L norm cover) (D.done L cover)
    (D.policy L norm).fill (D.matches_target L N le_rfl) c a

theorem conditional_cdf (norm : ∀ a, ∑ c, target L c a = 1) (cover : D.Covers L)
    (t : ℕ) (ht : t ≤ N) (c : C) (a : Word I) (positive : 0 < target L c a) :
    (∑ j ∈ range (t+1), (D.run L).mass N j c a) /
      (∑ j ∈ range (N+1), (D.run L).mass N j c a) = D.share t :=
  (D.policy L norm).conditional_cdf (D.matches_target L) (D.done L cover) norm t ht c a positive

end Grid
end Binary


/-! ## Direct row-by-row experiment

This second description propagates joint probabilities, without using
the reference row, a success signature, or a terminal target to update
the mass. A free path can be left idle or booked. An occupied path
survives with the live subkernel and is released on the remainder.
-/

variable [Fintype C]

/-- released is the incoming free mass at the next level. -/
def Step.released {B D : Boundary X U C} (S : Step B D) (a : X)
    (loose : U → ℝ) (booked : C → U → ℝ) (v : U) : ℝ :=
  ∑ u, (loose u * S.full a u v +
    ∑ c, booked c u * (S.full a u v - S.live c a u v))

theorem Step.free_flow {B D : Boundary X U C} (S : Step B D) (a : X)
    (A : C → U → ℝ) (v : U) :
    S.released a (fun u => B.H a u * free (fun c => A c u))
      (fun c u => B.H a u * A c u) v =
      D.H a v * free (fun c => S.move c (A c) v) := by
  unfold Step.released free
  simp only [mul_sub, mul_one, sum_sub_distrib, mul_sum, sum_mul]
  have piece (u : U) :
      (B.H a u - ∑ c, B.H a u * A c u) * S.full a u v +
        ((∑ c, B.H a u * A c u * S.full a u v) -
        ∑ c, B.H a u * A c u * S.live c a u v) =
      B.H a u * S.full a u v - ∑ c, B.H a u * S.live c a u v * A c u := by
    rw [sub_mul, sum_mul]
    simp_rw [mul_right_comm (B.H a u) (A _ u) (S.live _ a u v)]
    ring
  simp_rw [piece, sum_sub_distrib, S.marginal, S.joint]
  rw [sum_comm]

structure State (U C : Type*) where
  loose : U → ℝ
  held : ℕ → C → U → ℝ

def Step.push {B D : Boundary X U C} (S : Step B D) (a : X)
    (t : ℕ) (x : State U C) : State U C where
  loose := S.released a x.loose (fun c u => ∑ j ∈ range (t+1), x.held j c u)
  held j c v := ∑ u, x.held j c u * S.live c a u v

namespace Run
variable (R : Run X U C)

def allocate (t : ℕ) (x : State U C) : State U C where
  loose u := x.loose u * idle (fun d => R.before t d u) (fun d => R.post t d u)
  held j c u :=
    if j = t then x.loose u * choose (fun d => R.before t d u) (fun d => R.post t d u) c
    else x.held j c u

def actual (a : X) : ℕ → State U C
  | 0 => R.allocate 0 ⟨(R.level 0).H a, fun _ _ _ => 0⟩
  | t + 1 => R.allocate (t+1) ((R.step t).push a t (actual a t))

/-- Actual output mass of a particular cohort in the finite experiment. -/
def output (N j : ℕ) (c : C) (a : X) : ℝ := ∑ u, (R.actual a N).held j c u

structure Agrees (t : ℕ) (a : X) (x : State U C) : Prop where
  loose : ∀ u, x.loose u = (R.level t).H a u * free (fun c => R.post t c u)
  held : ∀ j, j ≤ t → ∀ c u, x.held j c u = (R.level t).H a u * R.cohort j t c u

variable {R} {N : ℕ}

theorem allocate_agrees (h : R.Valid N) (t : ℕ) (ht : t ≤ N) (a : X) (x : State U C)
    (loose : ∀ u, x.loose u = (R.level t).H a u * free (fun c => R.before t c u))
    (held : ∀ j, j < t → ∀ c u, x.held j c u = (R.level t).H a u * R.cohort j t c u) :
    R.Agrees t a (R.allocate t x) := by
  constructor
  · intro u
    dsimp only [allocate]
    rw [loose, mul_assoc, ((h t ht).raise u).remaining]
  · intro j hj c u
    dsimp only [allocate]
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · rw [if_pos rfl, loose, cohort_start, mul_assoc]
      rfl
    · rw [if_neg (Nat.ne_of_lt hj), held j hj]

theorem actual_agrees (h : R.Valid N) (t : ℕ) (ht : t ≤ N) (a : X) :
    R.Agrees t a (R.actual a t) := by
  induction t with
  | zero =>
    rw [actual]
    apply allocate_agrees h 0 ht
    · intro u
      simp [free, before]
    · intro j hj
      exact (Nat.not_lt_zero j hj).elim
  | succ t ih =>
    have ht' := Nat.le_of_succ_le ht
    have prev := ih ht'
    rw [actual]
    apply allocate_agrees h _ ht
    · intro v
      have total (c : C) (u : U) : (∑ j ∈ range (t+1), (R.actual a t).held j c u) =
          (R.level t).H a u * R.post t c u := by
        rw [← partition h t ht' c u, mul_sum]
        exact sum_congr rfl fun j hj =>
          prev.held j (Nat.le_of_lt_succ (mem_range.mp hj)) c u
      dsimp only [Step.push]
      rw [funext prev.loose]
      simp_rw [total]
      exact (R.step t).free_flow a (R.post t) v
    · intro j hj c v
      have hj' := Nat.le_of_lt_succ hj
      dsimp only [Step.push]
      rw [cohort_step hj', Step.joint]
      apply sum_congr rfl
      intro u _
      rw [prev.held j hj', mul_right_comm]

theorem output_eq (h : R.Valid N) {j : ℕ} (hj : j ≤ N) (c : C) (a : X) :
    R.output N j c a = R.mass N j c a :=
  sum_congr rfl fun u _ => (actual_agrees h N le_rfl a).held j hj c u

theorem output_prefix (h : R.Valid N) (done : (R.level N).Finished)
    (t : ℕ) (ht : t ≤ N) (c : C) (a : X) :
    ∑ j ∈ range (t+1), R.output N j c a = (R.level t).sig c (R.post t c) a := by
  rw [← prefix_mass h done t ht]
  exact sum_congr rfl fun j hj =>
    output_eq h ((Nat.le_of_lt_succ (mem_range.mp hj)).trans ht) c a

end Run


namespace Binary
variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ}

/-- The direct experiment has no free terminal path. Its output masses
are nonnegative, with the prescribed marginal and conditional CDF.
No channel, transport or allocation property is assumed. -/
theorem Grid.experiment (D : Grid I N) (L : C → Column I)
    (norm : ∀ a, ∑ c, target L c a = 1) (cover : D.Covers L) (a : Word I) :
    let R := D.run L
    (∀ u, (R.actual a N).loose u = 0) ∧
    (∀ c j, j ≤ N → 0 ≤ R.output N j c a) ∧
    (∀ c, ∑ j ∈ range (N+1), R.output N j c a = target L c a) ∧
    (∀ c, 0 < target L c a → ∀ t, t ≤ N →
      (∑ j ∈ range (t+1), R.output N j c a) /
        (∑ j ∈ range (N+1), R.output N j c a) = D.share t) := by
  have h := D.valid L norm cover
  have eq (t : ℕ) (ht : t ≤ N) (c : C) :
      (∑ j ∈ range (t+1), (D.run L).output N j c a) =
        ∑ j ∈ range (t+1), (D.run L).mass N j c a :=
    sum_congr rfl fun j hj => Run.output_eq h ((Nat.le_of_lt_succ (mem_range.mp hj)).trans ht) c a
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    have fill := ((D.run L).level N).final_fill (D.matches_target L N le_rfl)
      (D.done L cover) norm u
    rw [(Run.actual_agrees h N le_rfl a).loose, free, (D.policy L norm).fill,
      fill, sub_self, mul_zero]
  · intro c j hj
    rw [Run.output_eq h hj]
    exact Run.mass_nonneg h hj c a
  · intro c
    rw [eq N le_rfl, D.exact_law L norm cover]
  · intro c hp t ht
    rw [eq t ht, eq N le_rfl]
    exact D.conditional_cdf L norm cover t ht c a hp

/-- A sharp one-site obstruction. Any larger common fraction overloads
both signs for some strictly positive, normalized two-column law.
Use equal goal rates and weights 1/(1+s) on opposite signs. -/
theorem overload {r q : ℝ} (hr : Rate r) (hq : fraction r < q) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧
      (∀ a : Bool, ∑ b, (1/(1+s)) * kernel s b a = 1) ∧
      (∀ u : Bool, 1 < ∑ b, q * ((1/(1+s)) * g r s b u)) := by
  have hf := fraction_pos hr
  have hplus := add_pos (hf.trans hq) hf
  let z := (q - fraction r) / (q + fraction r)
  have hz : 0 < z := div_pos (sub_pos.mpr hq) hplus
  obtain ⟨s, hs, hmin⟩ := exists_between (lt_min hr.pos hz)
  have hsr := hmin.trans_le (min_le_left _ _)
  have hsz := hmin.trans_le (min_le_right _ _)
  have hs1 : 0 < 1+s := add_pos one_pos hs
  have hs2 := (lt_div_iff hplus).mp hsz
  have bound : fraction r * (1+s) < q * (1-s) := by linarith
  rw [fraction, div_mul_eq_mul_div, div_lt_iff hr.add] at bound
  refine ⟨s, hs, hsr, ?_, ?_⟩
  · intro a
    rw [flip_sum _ a]
    simp [kernel]
    field_simp [hs1.ne']
  · intro u
    rw [flip_sum _ u]
    simp [g, not_le.mpr hsr, max_eq_right (sub_nonpos.mpr hsr.le)]
    field_simp [hs1, hr.sub]
    rw [lt_div_iff (mul_pos hs1 hr.sub), one_mul]
    linarith only [bound]

end Binary

/-- Even a strictly positive stochastic channel can fail to identify
a legal reservation from all its success masses when p is identically one. -/
theorem flat_counterexample :
    ∃ (H : Bool → Bool → ℝ) (A D : Bool → ℝ),
      (∀ a u, 0 < H a u) ∧ (∀ a, ∑ u, H a u = 1) ∧
      (∀ u, 0 ≤ A u ∧ A u ≤ 1 ∧ 0 ≤ D u ∧ D u ≤ 1) ∧
      (∀ a, mix H A a = mix H D a) ∧ A ≠ D := by
  refine ⟨fun _ _ => 1/2, fun u => if u then 1 else 0, fun u => if u then 0 else 1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    exact div_pos one_pos (by norm_num)
  · intro a
    rw [Fintype.sum_bool]
    ring
  · intro u
    cases u <;> simp
  · intro a
    simp [mix, Fintype.sum_bool]
  · intro h
    have he := congrFun h true
    simp at he

end ReserveFlow


#print axioms ReserveFlow.Boundary.sig_iff
#print axioms ReserveFlow.Boundary.final_fill
#print axioms ReserveFlow.Step.joint
#print axioms ReserveFlow.Step.sig_move
#print axioms ReserveFlow.Step.move_demand
#print axioms ReserveFlow.Step.capacity
#print axioms ReserveFlow.Raise.saturated
#print axioms ReserveFlow.Raise.distribution
#print axioms ReserveFlow.Raise.realize
#print axioms ReserveFlow.Raise.remaining
#print axioms ReserveFlow.Legal.transport
#print axioms ReserveFlow.Legal.last
#print axioms ReserveFlow.Run.Proportional.valid
#print axioms ReserveFlow.Run.partition
#print axioms ReserveFlow.Run.prefix_mass
#print axioms ReserveFlow.Run.marginal
#print axioms ReserveFlow.Run.total
#print axioms ReserveFlow.Run.Proportional.conditional_cdf
#print axioms ReserveFlow.Step.free_flow
#print axioms ReserveFlow.Run.actual_agrees
#print axioms ReserveFlow.Run.output_prefix
#print axioms ReserveFlow.Binary.left_inverse
#print axioms ReserveFlow.Binary.represents
#print axioms ReserveFlow.Binary.fits
#print axioms ReserveFlow.Binary.step
#print axioms ReserveFlow.Binary.Grid.experiment
#print axioms ReserveFlow.Binary.overload
#print axioms ReserveFlow.flat_counterexample
