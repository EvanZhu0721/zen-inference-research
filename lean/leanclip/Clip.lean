import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Lattice
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

/-!
Finite real mass accounting for the clipped unread policy.
All rows are finite. Only subtree masses and the global residual mass must
be positive. No step divides by the probability of a report or a history.
-/

noncomputable section
namespace LeanClip

variable {I V Z H : Type} [Fintype I] [Nonempty I]

def low (f : I → ℝ) := univ.inf' univ_nonempty f
def high (f : I → ℝ) := univ.sup' univ_nonempty f

theorem low_le (f : I → ℝ) (i : I) : low f ≤ f i :=
  inf'_le f (mem_univ i)

theorem le_low {f : I → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ low f :=
  le_inf' _ _ fun i _ => h i

theorem low_at (f : I → ℝ) : ∃ i, low f = f i := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty f
  exact ⟨i, hi⟩

theorem le_high (f : I → ℝ) (i : I) : f i ≤ high f :=
  le_sup' f (mem_univ i)

theorem high_le {f : I → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : high f ≤ a :=
  sup'_le _ _ fun i _ => h i

theorem high_at (f : I → ℝ) : ∃ i, high f = f i := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty f
  exact ⟨i, hi⟩

/-- A vertex stores the summed leaf overlap R and the true input masses P. -/
structure Mass (I : Type) where
  R : ℝ
  P : I → ℝ
  pos : 0 < R
  base : ∀ i, R ≤ P i

def Mass.C (u : Mass I) := low u.P
def Mass.e (u : Mass I) (q : ℝ) (i : I) := (u.P i - u.R) / q
def Mass.c (u : Mass I) (q : ℝ) := low (u.e q)

theorem Mass.positive (u : Mass I) (i : I) : 0 < u.P i := u.pos.trans_le (u.base i)
theorem Mass.Cpos (u : Mass I) : 0 < u.C := u.pos.trans_le (le_low u.base)
theorem Mass.Cle (u : Mass I) (i : I) : u.C ≤ u.P i := low_le _ i

variable {q : ℝ}

theorem Mass.e_nonneg (u : Mass I) (hq : 0 < q) (i : I) : 0 ≤ u.e q i :=
  div_nonneg (sub_nonneg.mpr (u.base i)) hq.le

theorem Mass.expandP (u : Mass I) (hq : 0 < q) (i : I) :
    u.P i = u.R + q * u.e q i := by
  rw [Mass.e, mul_div_cancel₀ _ hq.ne']
  ring

theorem Mass.expandC (u : Mass I) (hq : 0 < q) :
    u.C = u.R + q * u.c q := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := low_at (u.e q)
    rw [Mass.c, hi, ← u.expandP hq i]
    exact u.Cle i
  · apply le_low
    intro i
    rw [u.expandP hq i]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (low_le (u.e q) i) hq.le) _

/-- Leaf constructor and local mass conservation at a fork. -/
def leafMass (p : I → ℝ) (hp : ∀ i, 0 < p i) : Mass I where
  R := low p
  P := p
  pos := by obtain ⟨i, hi⟩ := low_at p; rw [hi]; exact hp i
  base := low_le p

variable [Fintype V]

structure Fork (u : Mass I) (V : Type) [Fintype V] where
  child : V → Mass I
  sumR : ∑ v, (child v).R = u.R
  sumP : ∀ i, ∑ v, (child v).P i = u.P i

variable {u : Mass I}

theorem Fork.sumC (f : Fork u V) : ∑ v, (f.child v).C ≤ u.C := by
  apply le_low
  intro i
  rw [← f.sumP i]
  exact sum_le_sum fun v _ => (f.child v).Cle i

theorem Fork.sumE (f : Fork u V) (q : ℝ) (i : I) :
    ∑ v, (f.child v).e q i = u.e q i := by
  simp only [Mass.e, ← sum_div, sum_sub_distrib, f.sumR, f.sumP]

def Fork.rho (f : Fork u V) (v : V) := (f.child v).R / u.R

theorem Fork.sumRho (f : Fork u V) : ∑ v, f.rho v = 1 := by
  simp only [Fork.rho, ← sum_div, f.sumR, div_self u.pos.ne']

structure Letter where
  α : ℝ
  β : ℝ
  ha : 0 ≤ α
  hb : 0 ≤ β

structure Channel (Z : Type) [Fintype Z] where
  w : Z → Letter
  sumA : ∑ z, (w z).α = 1
  sumB : ∑ z, (w z).β = 1

/-- x is a density for a single prior record. The upper bound follows from
    normalization across records, and is unnecessary for clipping. -/
structure State (I : Type) where
  x : I → ℝ
  b : ℝ
  nonneg : 0 ≤ b
  bound : ∀ i, b ≤ x i

def start : State I := ⟨fun _ => 1, 1, zero_le_one, fun _ => le_rfl⟩

def joint (u : Mass I) (s : State I) (i : I) := u.P i * s.x i
def unread (u : Mass I) (s : State I) := u.C * s.b
/-- For a general unread amount a, (2) divided by the positive child mass. -/
def nextDensity (u : Mass I) (x : I → ℝ) (a : ℝ) (w : Letter) (i : I) :=
  w.β * x i + (w.α - w.β) * a / u.P i

def post (u : Mass I) (s : State I) (w : Letter) (i : I) :=
  nextDensity u s.x (unread u s) w i

theorem unread_bounds (u : Mass I) (s : State I) (i : I) :
    0 ≤ unread u s ∧ unread u s ≤ joint u s i :=
  ⟨mul_nonneg u.Cpos.le s.nonneg,
   mul_le_mul (u.Cle i) (s.bound i) s.nonneg (u.positive i).le⟩

theorem post_mass (u : Mass I) (s : State I) (w : Letter) (i : I) :
    post u s w i * u.P i =
      w.β * (joint u s i - unread u s) + w.α * unread u s := by
  rw [post, nextDensity, add_mul, div_mul_cancel₀ _ (u.positive i).ne', joint]
  ring

theorem post_nonneg (u : Mass I) (s : State I) (w : Letter) (i : I) :
    0 ≤ post u s w i := by
  apply nonneg_of_mul_nonneg_left _ (u.positive i)
  rw [post_mass]
  obtain ⟨h, h'⟩ := unread_bounds u s i
  exact add_nonneg (mul_nonneg w.hb (sub_nonneg.mpr h')) (mul_nonneg w.ha h)

def step (u : Mass I) (s : State I) (w : Letter) : State I where
  x := post u s w
  b := min (w.α * s.b) (low (post u s w))
  nonneg := le_min (mul_nonneg w.ha s.nonneg) (le_low (post_nonneg u s w))
  bound i := (min_le_right _ _).trans (low_le _ i)

theorem cap (u : Mass I) (s : State I) (w : Letter) :
    (step u s w).b ≤ w.α * s.b := min_le_left _ _

theorem density_transition (u v : Mass I) (x : I → ℝ) (a : ℝ) (w : Letter) (i : I) :
    v.P i * nextDensity u x a w i =
      (w.β * (u.P i * x i) + (w.α - w.β) * a) * (v.P i / u.P i) := by
  rw [← mul_div_assoc, eq_div_iff (u.positive i).ne', mul_assoc,
    nextDensity, add_mul, div_mul_cancel₀ _ (u.positive i).ne']
  ring

/-- Equations (2) and (3) including nonnegativity, for every report. -/
theorem feasible (f : Fork u V) (s : State I) (w : Letter) :
    (∀ v i, joint (f.child v) (step u s w) i =
      (w.β * joint u s i + (w.α - w.β) * unread u s) *
        ((f.child v).P i / u.P i)) ∧
    (∀ v i, 0 ≤ unread (f.child v) (step u s w) ∧
            unread (f.child v) (step u s w) ≤ joint (f.child v) (step u s w) i) ∧
    (∑ v, unread (f.child v) (step u s w)) ≤ w.α * unread u s := by
  refine ⟨?_, fun v i => unread_bounds _ _ i, ?_⟩
  · exact fun v i => density_transition u (f.child v) s.x (unread u s) w i
  · simp only [unread, ← sum_mul]
    calc
      _ ≤ u.C * (w.α * s.b) :=
        mul_le_mul f.sumC (cap u s w) (step u s w).nonneg u.Cpos.le
      _ = _ := by ring

variable [Fintype Z]

theorem density_sum (u : Mass I) (x : I → ℝ) (a : ℝ) (r : Channel Z) (i : I) :
    ∑ z, nextDensity u x a (r.w z) i = x i := by
  simp only [nextDensity, sum_add_distrib, ← sum_div, ← sum_mul, sum_sub_distrib,
    r.sumA, r.sumB, sub_self, zero_mul, zero_div, add_zero, one_mul]

theorem sum_post (u : Mass I) (s : State I) (r : Channel Z) (i : I) :
    ∑ z, (step u s (r.w z)).x i = s.x i := by
  exact density_sum u s.x (unread u s) r i

theorem post_le (u : Mass I) (s : State I) (r : Channel Z) (z : Z) (i : I) :
    (step u s (r.w z)).x i ≤ s.x i := by
  rw [← sum_post u s r i]
  exact single_le_sum (fun a _ => post_nonneg u s (r.w a) i) (mem_univ z)

theorem records [Fintype H] (u : Mass I) (s : H → State I) (r : Channel Z)
    (h : ∀ i, ∑ a, (s a).x i = 1) (i : I) :
    ∑ p : H × Z, (step u (s p.1) (r.w p.2)).x i = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [sum_post, h]

/-- With Lean's 0/0 = 0, this also propagates the zero-product convention. -/
theorem theta (u : Mass I) (s : State I) (w : Letter) {A : ℝ} (h : s.b ≤ A) :
    (step u s w).b ≤ w.α * A ∧
    (step u s w).b / (w.α * A) ≤ s.b / A ∧ s.b / A ≤ 1 ∧
    (w.α * A = 0 → (step u s w).b = 0) := by
  have hA := s.nonneg.trans h
  have h' := (cap u s w).trans (mul_le_mul_of_nonneg_left h w.ha)
  refine ⟨h', ?_, ?_, fun hz => le_antisymm (h'.trans_eq hz) (step u s w).nonneg⟩
  · rcases (mul_nonneg w.ha hA).eq_or_lt with hz | hp
    · rw [← hz, div_zero]; exact div_nonneg s.nonneg hA
    · have hpos : 0 < A := lt_of_le_of_ne hA (by
        intro he; rw [← he, mul_zero] at hp; exact lt_irrefl _ hp)
      rw [div_le_div_iff hp hpos, ← mul_assoc, mul_comm s.b]
      exact mul_le_mul_of_nonneg_right (cap u s w) hA
  · rcases hA.eq_or_lt with hz | hp
    · rw [← hz, div_zero]; exact zero_le_one
    · rw [div_le_iff hp, one_mul]; exact h

/-! Reflection. The source can have either sign. -/

def gap (q : ℝ) (u : Mass I) (s : State I) (i : I) :=
  u.R / q * (s.x i - s.b)

def source (q : ℝ) (u : Mass I) (s : State I) (w : Letter) (i : I) :=
  s.b * (w.α - w.β) * ((u.e q i - u.c q) / (1 + q / u.R * u.e q i))

def dropMass (q : ℝ) (u : Mass I) (s : State I) (w : Letter) :=
  u.R / q * (w.α * s.b - (step u s w).b)

theorem gap_nonneg (hq : 0 < q) (u : Mass I) (s : State I) (i : I) :
    0 ≤ gap q u s i :=
  mul_nonneg (div_pos u.pos hq).le (sub_nonneg.mpr (s.bound i))

theorem drop_nonneg (hq : 0 < q) (u : Mass I) (s : State I) (w : Letter) :
    0 ≤ dropMass q u s w :=
  mul_nonneg (div_pos u.pos hq).le (sub_nonneg.mpr (cap u s w))

theorem denominator (hq : 0 < q) (u : Mass I) (i : I) :
    1 + q / u.R * u.e q i = u.P i / u.R := by
  rw [u.expandP hq i, add_div, div_self u.pos.ne', div_mul_eq_mul_div]

theorem residual_fraction (hq : 0 < q) (u : Mass I) (i : I) :
    (u.e q i - u.c q) / (1 + q / u.R * u.e q i) =
      u.R / q * ((u.P i - u.C) / u.P i) := by
  have he : u.P i - u.C = q * (u.e q i - u.c q) := by
    rw [u.expandP hq i, u.expandC hq]; ring
  rw [denominator hq, he, div_div_eq_mul_div, ← mul_div_assoc, ← mul_assoc,
    div_mul_cancel₀ _ hq.ne', mul_comm u.R]

theorem defect (hq : 0 < q) (u : Mass I) (s : State I) (w : Letter) (i : I) :
    u.R / q * (w.α * s.b - post u s w i) =
      source q u s w i - w.β * gap q u s i := by
  rw [source, residual_fraction hq, gap, post, nextDensity, unread, sub_div, div_self (u.positive i).ne']
  simp only [div_eq_mul_inv]
  ring

def penalty (q : ℝ) (u : Mass I) (s : State I) (w : Letter) (i : I) :=
  source q u s w i - w.β * gap q u s i

/-- Tight clipping, including ties and clipping at the unread supply. -/
theorem drop_eq (hq : 0 < q) (u : Mass I) (s : State I) (w : Letter) :
    dropMass q u s w = max 0 (high (penalty q u s w)) := by
  apply le_antisymm
  · rcases min_choice (w.α * s.b) (low (post u s w)) with h | h
    · change (step u s w).b = _ at h
      rw [dropMass, h, sub_self, mul_zero]
      exact le_max_left _ _
    · obtain ⟨i, hi⟩ := low_at (post u s w)
      have hb : (step u s w).b = post u s w i := h.trans hi
      rw [dropMass, hb, defect hq]
      exact (le_high (penalty q u s w) i).trans (le_max_right _ _)
  · refine max_le (drop_nonneg hq u s w) (high_le fun i => ?_)
    rw [penalty, ← defect hq, dropMass]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left ((step u s w).bound i) _)
      (div_pos u.pos hq).le

/-- The same state goes to every child, but the gap scale changes. -/
theorem gap_step (hq : 0 < q) (u v : Mass I) (s : State I) (w : Letter) (i : I) :
    gap q v (step u s w) i = v.R / u.R *
      (w.β * gap q u s i + dropMass q u s w - source q u s w i) := by
  rw [show w.β * gap q u s i + dropMass q u s w - source q u s w i =
      dropMass q u s w - (source q u s w i - w.β * gap q u s i) by ring,
    ← defect hq, dropMass, ← mul_sub, sub_sub_sub_cancel_left, ← mul_assoc,
    ← mul_div_assoc, div_mul_cancel₀ _ u.pos.ne']
  rfl

structure Frame (I : Type) where
  G : ℝ
  g : I → ℝ

def initial : Frame I := ⟨0, fun _ => 0⟩

def score (B : Frame I) (β : ℝ) (z : I → ℝ) (i : I) := β * B.g i + z i

def push (B : Frame I) (ρ β : ℝ) (z : I → ℝ) : Frame I where
  G := ρ * max (β * B.G) (high (score B β z))
  g i := ρ * score B β z i

def tracks (q : ℝ) (u : Mass I) (s : State I) (B : Frame I) :=
  ∀ i, B.G - B.g i = gap q u s i

theorem start_tracks (q : ℝ) (u : Mass I) : tracks q u start initial := by
  intro _
  simp [initial, gap, start]

variable {s : State I} {B : Frame I}

theorem reflected_step (hq : 0 < q) (h : tracks q u s B) (w : Letter) (ρ : ℝ) :
    (push B ρ w.β (source q u s w)).G = ρ * (w.β * B.G + dropMass q u s w) := by
  have hs (i : I) : score B w.β (source q u s w) i = w.β * B.G + penalty q u s w i := by
    rw [score, penalty, ← h i]; ring
  have he : high (score B w.β (source q u s w)) = w.β * B.G + high (penalty q u s w) := by
    apply le_antisymm
    · apply high_le
      intro i
      rw [hs i]
      exact add_le_add_left (le_high _ i) _
    · obtain ⟨i, hi⟩ := high_at (penalty q u s w)
      rw [hi, ← hs i]
      exact le_high _ _
  have translate (a b : ℝ) : max a (a + b) = a + max 0 b := by
    rcases le_total b 0 with hb | hb
    · rw [max_eq_left hb, add_zero, max_eq_left (add_le_of_nonpos_right hb)]
    · rw [max_eq_right hb, max_eq_right (le_add_of_nonneg_right hb)]
  simp only [push, he, drop_eq hq, translate]

theorem tracks_step (hq : 0 < q) (h : tracks q u s B) (v : Mass I) (w : Letter) :
    tracks q v (step u s w) (push B (v.R / u.R) w.β (source q u s w)) := by
  intro i
  rw [reflected_step hq h, gap_step hq, ← h i]
  simp only [push, score]
  ring

/-! Probability flow. New reads are the unused part of the unread supply.
    They need not coincide locally with the scaled drops. -/

def fresh (f : Fork u V) (s : State I) (w : Letter) :=
  w.α * unread u s - ∑ v, unread (f.child v) (step u s w)

theorem fresh_nonneg (f : Fork u V) (s : State I) (w : Letter) :
    0 ≤ fresh f s w := sub_nonneg.mpr (feasible f s w).2.2

/-- The informed part of the child row uses exactly the old read mass
    for this report plus the newly read mass. -/
theorem residual_row (f : Fork u V) (s : State I) (w : Letter) (i : I) :
    ∑ v, (joint (f.child v) (step u s w) i - unread (f.child v) (step u s w)) =
      w.β * (joint u s i - unread u s) + fresh f s w := by
  rw [sum_sub_distrib, fresh, ← add_sub_assoc]
  congr 1
  simp only [joint, ← sum_mul, f.sumP]
  rw [mul_comm]
  exact post_mass u s w i

/-- Normalized rows, with an explicit fallback for a zero supply. -/
def Stochastic (p : V → ℝ) := (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1

theorem normalize_row {p : V → ℝ} {a : ℝ} (hp : ∀ v, 0 ≤ p v)
    (ha : ∑ v, p v = a) {fallback : V → ℝ} (hf : Stochastic fallback) :
    ∃ k : V → ℝ, Stochastic k ∧ ∀ v, a * k v = p v := by
  have hn : 0 ≤ a := ha ▸ sum_nonneg (fun v _ => hp v)
  rcases hn.eq_or_lt with h | h
  · refine ⟨fallback, hf, fun v => ?_⟩
    rw [← h, zero_mul]
    have hv : p v ≤ ∑ w, p w := single_le_sum (fun w _ => hp w) (mem_univ v)
    exact le_antisymm (hp v) (hv.trans_eq (ha.trans h.symm))
  · refine ⟨fun v => p v / a, ⟨fun v => div_nonneg (hp v) h.le, ?_⟩, ?_⟩
    · rw [← sum_div, ha, div_self h.ne']
    · exact fun v => mul_div_cancel₀ _ h.ne'

/-- Before knowing i, choose a child or read (none). After reading, route
    both old and new informed runs through the same input-specific row. -/
theorem policy_kernels (f : Fork u V) (s : State I) (w : Letter) :
    ∃ k : Option V → ℝ, Stochastic k ∧
      w.α * unread u s * k none = fresh f s w ∧
      (∀ v, w.α * unread u s * k (some v) = unread (f.child v) (step u s w)) ∧
      ∀ i, ∃ l : V → ℝ, Stochastic l ∧ ∀ v,
        w.α * unread u s * k (some v) +
          (w.β * (joint u s i - unread u s) + fresh f s w) * l v =
          joint (f.child v) (step u s w) i := by
  let m : Option V → ℝ
    | none => fresh f s w
    | some v => unread (f.child v) (step u s w)
  let fallback : Option V → ℝ
    | none => 1
    | some _ => 0
  have hf : Stochastic fallback := by
    constructor
    · intro v; cases v <;> simp [fallback]
    · simp [Fintype.sum_option, fallback]
  have hn : ∀ v, 0 ≤ m v := by
    intro v
    cases v with
    | none => exact fresh_nonneg f s w
    | some v => exact mul_nonneg (f.child v).Cpos.le (step u s w).nonneg
  have ht : ∑ v, m v = w.α * unread u s := by
    simp [Fintype.sum_option, m, fresh]
  obtain ⟨k, hk, he⟩ := normalize_row hn ht hf
  refine ⟨k, hk, he none, fun v => he (some v), ?_⟩
  intro i
  have hr : Stochastic f.rho :=
    ⟨fun v => (div_pos (f.child v).pos u.pos).le, f.sumRho⟩
  obtain ⟨l, hl, he'⟩ := normalize_row (fun v =>
    sub_nonneg.mpr (unread_bounds (f.child v) (step u s w) i).2) (residual_row f s w i) hr
  refine ⟨l, hl, fun v => ?_⟩
  rw [he, he']
  exact add_sub_cancel _ _

theorem joint_flow (f : Fork u V) (s : State I) (r : Channel Z) (i : I) :
    ∑ z, ∑ v, joint (f.child v) (step u s (r.w z)) i = joint u s i := by
  simp only [joint, ← sum_mul, f.sumP, ← mul_sum, sum_post]

theorem survival_step (hq : 0 < q) (f : Fork u V) (s : State I) (w : Letter) :
    (∑ v, (f.child v).R * (step u s w).b) + q * dropMass q u s w = w.α * (u.R * s.b) := by
  rw [← sum_mul, f.sumR, dropMass, ← mul_assoc, mul_div_cancel₀ _ hq.ne']
  ring

theorem frame_flow (hq : 0 < q) (h : tracks q u s B) (f : Fork u V) (r : Channel Z) :
    (∑ z, ∑ v, (push B (f.rho v) (r.w z).β (source q u s (r.w z))).G) =
      B.G + ∑ z, dropMass q u s (r.w z) := by
  simp only [reflected_step hq h, ← sum_mul, f.sumRho, one_mul, sum_add_distrib, r.sumB]

/-- A tree may branch differently at every vertex. Fork conservation and
    the leaf equation force R to be the sum of the leaf minima. -/
inductive Tree (I : Type) [Fintype I] [Nonempty I] : Mass I → Type 1
  | leaf (a : Mass I) (terminal : a.R = a.C) : Tree I a
  | node {a : Mass I} {V Z : Type} [Fintype V] [Fintype Z]
      (f : Fork a V) (r : Channel Z) (sub : ∀ v, Tree I (f.child v)) : Tree I a

structure Totals (I : Type) where
  mass : I → ℝ
  survive : ℝ
  reads : ℝ
  drops : ℝ
  endG : ℝ

def combine (q : ℝ) (f : Fork u V) (s : State I) (r : Channel Z)
    (sub : Z → V → Totals I) : Totals I where
  mass i := ∑ z, ∑ v, (sub z v).mass i
  survive := ∑ z, ∑ v, (sub z v).survive
  reads := ∑ z, (fresh f s (r.w z) + ∑ v, (sub z v).reads)
  drops := ∑ z, (dropMass q u s (r.w z) + ∑ v, (sub z v).drops)
  endG := ∑ z, ∑ v, (sub z v).endG

/-- Each report extends the history before the choice of a child. -/
def totals (q : ℝ) {a : Mass I} (t : Tree I a) (s : State I) (B : Frame I) : Totals I :=
  match t with
  | .leaf a _ => ⟨joint a s, unread a s, 0, 0, B.G⟩
  | @Tree.node _ _ _ a _ _ _fv _fz f r sub => combine q f s r fun z v =>
      totals q (sub v) (step a s (r.w z)) (push B (f.rho v) (r.w z).β (source q a s (r.w z)))

structure Balance (q : ℝ) (u : Mass I) (s : State I) (B : Frame I) (T : Totals I) : Prop where
  joint_eq : ∀ i, T.mass i = joint u s i
  budget : T.survive + T.reads = unread u s
  potential : T.survive + q * T.drops = u.R * s.b
  reflection : T.endG = B.G + T.drops
  survival_nonneg : 0 ≤ T.survive
  drops_nonneg : 0 ≤ T.drops

theorem combine_balance (hq : 0 < q) (h : tracks q u s B) (f : Fork u V) (r : Channel Z)
    (sub : Z → V → Totals I)
    (ih : ∀ z v, Balance q (f.child v) (step u s (r.w z))
        (push B (f.rho v) (r.w z).β (source q u s (r.w z))) (sub z v)) :
    Balance q u s B (combine q f s r sub) := by
  constructor
  · intro i
    simp only [combine, (ih _ _).joint_eq, joint_flow]
  · simp only [combine, ← sum_add_distrib]
    calc
      _ = ∑ z, (r.w z).α * unread u s := by
        apply sum_congr rfl
        intro z _
        rw [← add_assoc, add_right_comm, ← sum_add_distrib]
        simp only [(ih _ _).budget, fresh, add_sub_cancel]
      _ = _ := by rw [← sum_mul, r.sumA, one_mul]
  · simp only [combine, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ z, (r.w z).α * (u.R * s.b) := by
        apply sum_congr rfl
        intro z _
        rw [mul_add, mul_sum, ← add_assoc, add_right_comm, ← sum_add_distrib]
        simp only [(ih _ _).potential, survival_step hq f]
      _ = _ := by rw [← sum_mul, r.sumA, one_mul]
  · simp only [combine, (ih _ _).reflection, sum_add_distrib, frame_flow hq h f, add_assoc]
  · exact sum_nonneg fun z _ => sum_nonneg fun v _ => (ih z v).survival_nonneg
  · exact sum_nonneg fun z _ => add_nonneg (drop_nonneg hq u s (r.w z))
      (sum_nonneg fun v _ => (ih z v).drops_nonneg)

/-- Both telescopings on a full finite tree, for any incoming record. -/
theorem tree_balance (hq : 0 < q) (t : Tree I u) (h : tracks q u s B) :
    Balance q u s B (totals q t s B) := by
  induction t generalizing s B with
  | leaf a terminal =>
    simp only [totals]
    constructor
    · exact fun _ => rfl
    · exact add_zero _
    · simp [unread, terminal]
    · exact (add_zero _).symm
    · exact mul_nonneg a.Cpos.le s.nonneg
    · exact le_rfl
  | node f r sub ih =>
    rw [totals]
    apply combine_balance hq h
    exact fun z v => ih v (tracks_step hq h (f.child v) (r.w z))

/-! Normalization at the root. -/

def dummy : Channel Unit where
  w _ := ⟨1, 1, zero_le_one, zero_le_one⟩
  sumA := by simp
  sumB := by simp

theorem dummy_step (u : Mass I) (s : State I) :
    step u s (dummy.w ()) = s := by
  have hp : post u s (dummy.w ()) = s.x := by
    funext i
    simp [post, nextDensity, dummy]
  have hb : (dummy.w ()).α * s.b = s.b := one_mul _
  unfold step
  simp only [hp, hb, min_eq_left (le_low s.bound)]

theorem dummy_initial (q : ℝ) (u v : Mass I) :
    dropMass q u start (dummy.w ()) = 0 ∧
    push initial (v.R / u.R) (dummy.w ()).β (source q u start (dummy.w ())) = initial := by
  have hz : score initial (dummy.w ()).β (source q u start (dummy.w ())) =
      fun _ => 0 := by
    funext i
    simp [score, initial, dummy, source]
  obtain ⟨_, hi⟩ := high_at (fun _ : I => (0 : ℝ))
  rw [dropMass, dummy_step, push, hz, hi]
  simp [dummy, initial]

structure Root (q : ℝ) (u : Mass I) : Prop where
  norm : ∀ i, u.P i = 1
  residual : q = 1 - u.R
  pos : 0 < q

theorem Root.common (h : Root q u) : u.C = 1 := by
  obtain ⟨i, hi⟩ := low_at u.P
  exact hi.trans (h.norm i)

theorem Root.e_one (h : Root q u) (i : I) : u.e q i = 1 := by
  rw [Mass.e, h.norm i, ← h.residual, div_self h.pos.ne']

def leafSum {u : Mass I} (t : Tree I u) (g : Mass I → ℝ) : ℝ :=
  match t with
  | .leaf a _ => g a
  | @Tree.node _ _ _ _ _ _ _fv _fz _ _ sub => ∑ v, leafSum (sub v) g

theorem residual_mass (t : Tree I u) (q : ℝ) (i : I) :
    leafSum t (fun a => a.e q i) = u.e q i := by
  induction t with
  | leaf _ _ => rfl
  | node f _ sub ih => simp only [leafSum, ih, f.sumE]

theorem residual_law (h : Root q u) (t : Tree I u) (i : I) :
    leafSum t (fun a => a.e q i) = 1 := (residual_mass t q i).trans (h.e_one i)

/-- reads counts actual fresh reads, drops sums the analytic charge d,
    and endG sums the independently propagated reflected coordinate. -/
theorem policy_cost (h : Root q u) (t : Tree I u) :
    let T := totals q t start initial
    (∀ i, T.mass i = 1) ∧
    T.reads = 1 - T.survive ∧ q ≤ T.reads ∧ T.reads ≤ 1 ∧
    (T.reads - q) / q = T.drops ∧ T.drops = T.endG := by
  let T := totals q t start initial
  have b : Balance q u start initial T := tree_balance h.pos t (start_tracks q u)
  have hs : T.survive + T.reads = 1 := by
    rw [b.budget, unread, h.common]; exact one_mul _
  have hp : T.survive + q * T.drops = u.R := by
    rw [b.potential]; exact mul_one _
  have he : T.reads - q = q * T.drops := by linarith only [h.residual, hs, hp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [b.joint_eq, joint, h.norm i]; exact one_mul _
  · change T.reads = 1 - T.survive
    linarith only [hs]
  · exact sub_nonneg.mp (he.symm ▸ mul_nonneg h.pos.le b.drops_nonneg)
  · change T.reads ≤ 1
    linarith only [b.survival_nonneg, hs]
  · rw [div_eq_iff h.pos.ne', mul_comm]
    exact he
  · rw [b.reflection]; exact (zero_add _).symm

/-! Arbitrary finite paths. Step j goes from mass R j to R (j+1).
    A prefix of length k still carries the beta factors up to the endpoint n. -/

section Path

variable (R β : ℕ → ℝ) (z : ℕ → I → ℝ)

def path : ℕ → Frame I
  | 0 => initial
  | n+1 => push (path n) (R (n+1) / R n) (β n) (z n)

def prefixSum (n k : ℕ) (i : I) :=
  ∑ j ∈ range k, R n / R j * z j i * ∏ a ∈ Ico (j+1) n, β a

theorem prefix_extend {n k : ℕ} (hn : 0 < R n) (hk : k ≤ n) (i : I) :
    prefixSum R β z (n+1) k i =
      R (n+1) / R n * (β n * prefixSum R β z n k i) := by
  unfold prefixSum
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjn : j+1 ≤ n := (mem_range.mp hj).trans_le hk
  have hr : R (n+1) / R j = R (n+1) / R n * (R n / R j) := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ hn.ne']
  rw [prod_Ico_succ_top hjn, hr]
  ring

theorem prefix_full (hR : ∀ n, 0 < R n) (n : ℕ) (i : I) :
    prefixSum R β z n n i = (path R β z n).g i := by
  induction n with
  | zero => simp [prefixSum, path, initial]
  | succ n ih =>
    have h := prefix_extend R β z (hR n) (le_refl n) i
    rw [ih] at h
    unfold prefixSum at h ⊢
    rw [sum_range_succ, h, Ico_self, prod_empty, mul_one, path]
    simp only [push, score, mul_add]

def best (n : ℕ) :=
  (Iic n).sup' ⟨n, mem_Iic.mpr le_rfl⟩ fun k => high (prefixSum R β z n k)

theorem prefix_le_best {n k : ℕ} (hk : k ≤ n) (i : I) :
    prefixSum R β z n k i ≤ best R β z n :=
  (le_high _ i).trans (le_sup' (fun l => high (prefixSum R β z n l)) (mem_Iic.mpr hk))

theorem best_at (n : ℕ) :
    ∃ k ≤ n, ∃ i, best R β z n = prefixSum R β z n k i := by
  obtain ⟨k, hk, he⟩ := exists_mem_eq_sup' (s := Iic n) ⟨n, mem_Iic.mpr le_rfl⟩
    (fun k => high (prefixSum R β z n k))
  obtain ⟨i, hi⟩ := high_at (prefixSum R β z n k)
  exact ⟨k, mem_Iic.mp hk, i, he.trans hi⟩

/-- The full prefix inserts the new score. Every shorter prefix is
    propagated by the same nonnegative multiplier, even if it is zero. -/
theorem prefix_max (hR : ∀ n, 0 < R n) (hb : ∀ n, 0 ≤ β n) (n : ℕ) :
    (path R β z n).G = best R β z n := by
  induction n with
  | zero =>
    obtain ⟨k, hk, i, hi⟩ := best_at R β z 0
    rw [hi, Nat.eq_zero_of_le_zero hk]
    simp [prefixSum, path, initial]
  | succ n ih =>
    let ρ := R (n+1) / R n
    let S := score (path R β z n) (β n) (z n)
    have hρ : 0 ≤ ρ := (div_pos (hR (n+1)) (hR n)).le
    have full (i : I) : prefixSum R β z (n+1) (n+1) i = ρ * S i :=
      prefix_full R β z hR (n+1) i
    change ρ * max (β n * (path R β z n).G) (high S) = _
    rw [ih]
    apply le_antisymm
    · rw [mul_max_of_nonneg _ _ hρ]
      apply max_le
      · obtain ⟨k, hk, i, hi⟩ := best_at R β z n
        rw [hi, show ρ = R (n+1) / R n from rfl, ← prefix_extend R β z (hR n) hk]
        exact prefix_le_best R β z (Nat.le_succ_of_le hk) i
      · obtain ⟨i, hi⟩ := high_at S
        rw [hi, ← full i]
        exact prefix_le_best R β z le_rfl i
    · obtain ⟨k, hk, i, hi⟩ := best_at R β z (n+1)
      rw [hi]
      rcases Nat.le_succ_iff.mp hk with h | h
      · rw [prefix_extend R β z (hR n) h]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (prefix_le_best R β z h i) (hb n)).trans
            (le_max_left _ _)) hρ
      · rw [h, full i]
        exact mul_le_mul_of_nonneg_left ((le_high S i).trans (le_max_right _ _)) hρ

end Path

/-! Join the path and tree calculations without identifying a path by
    an extra premise or assuming any formula for its terminal value. -/

theorem path_congr {R R' β β' : ℕ → ℝ} {z z' : ℕ → I → ℝ} (n : ℕ)
    (hr : ∀ j ≤ n, R j = R' j) (hb : ∀ j < n, β j = β' j)
    (hz : ∀ j < n, z j = z' j) : path R β z n = path R' β' z' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (fun j h => hr j (Nat.le_succ_of_le h))
      (fun j h => hb j (Nat.lt_succ_of_lt h)) (fun j h => hz j (Nat.lt_succ_of_lt h))
    conv_rhs => rw [path]
    rw [path, he, hr _ le_rfl, hr n (Nat.le_succ n),
      hb _ (Nat.lt_succ_self n), hz _ (Nat.lt_succ_self n)]

/-- Only entries through R n and the first n steps are used. -/
structure History (I : Type) where
  n : ℕ
  R : ℕ → ℝ
  β : ℕ → ℝ
  z : ℕ → I → ℝ
  pos : ∀ j, 0 < R j
  nonneg : ∀ j, 0 ≤ β j

def emptyHistory (u : Mass I) : History I :=
  ⟨0, fun _ => u.R, fun _ => 1, fun _ _ => 0, fun _ => u.pos, fun _ => zero_le_one⟩

def History.append (a : History I) (v : Mass I) (w : Letter) (z : I → ℝ) : History I where
  n := a.n + 1
  R j := if j ≤ a.n then a.R j else v.R
  β j := if j < a.n then a.β j else w.β
  z j := if j < a.n then a.z j else z
  pos j := by dsimp only; split; exact a.pos j; exact v.pos
  nonneg j := by dsimp only; split; exact a.nonneg j; exact w.hb

def History.frame (a : History I) := path a.R a.β a.z a.n

theorem History.append_last (a : History I) (v : Mass I) (w : Letter) (z : I → ℝ) :
    (a.append v w z).R (a.append v w z).n = v.R := by
  simp [History.append]

theorem History.append_frame (a : History I) (v : Mass I) (w : Letter) (z : I → ℝ) :
    (a.append v w z).frame = push a.frame (v.R / a.R a.n) w.β z := by
  let b := a.append v w z
  have e : path b.R b.β b.z a.n = a.frame :=
    path_congr _ (fun j hj => if_pos hj) (fun j hj => if_pos hj) (fun j hj => if_pos hj)
  change path b.R b.β b.z (a.n + 1) = _
  rw [path, e]
  simp [b, History.append]

/-- Enumerate the leaf-record pairs by the nested finite sums.
    Evaluate the actual maximum of weighted sums at each leaf. -/
def sumBest (q : ℝ) {a : Mass I} (t : Tree I a) (s : State I) (past : History I) : ℝ :=
  match t with
  | .leaf _ _ => best past.R past.β past.z past.n
  | @Tree.node _ _ _ a _ _ _fv _fz f r sub =>
      ∑ z, ∑ v, sumBest q (sub v) (step a s (r.w z))
        (past.append (f.child v) (r.w z) (source q a s (r.w z)))

theorem endG_eq_sumBest (q : ℝ) (t : Tree I u) (s : State I) (past : History I)
    (last : past.R past.n = u.R) :
    (totals q t s past.frame).endG = sumBest q t s past := by
  induction t generalizing s past with
  | leaf a terminal =>
    rw [sumBest, totals]
    exact prefix_max past.R past.β past.z past.pos past.nonneg past.n
  | node f r sub ih =>
    rw [totals, sumBest]
    simp only [combine]
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro v _
    rw [← ih v _ _ (History.append_last _ _ _ _), History.append_frame, last]
    rfl

/-- The dummy root report changes neither state nor frame. A depth-n
    leaf therefore has n-1 real reports and n prefix lengths including 0. -/
theorem tree_prefix_formula (h : Root q u) (f : Fork u V)
    (sub : ∀ v, Tree I (f.child v)) :
    let t := Tree.node f dummy sub
    ((totals q t start initial).reads - q) / q =
      ∑ v, sumBest q (sub v) start (emptyHistory (f.child v)) := by
  have hc := (policy_cost h (Tree.node f dummy sub)).2.2.2.2
  refine hc.1.trans (hc.2.trans ?_)
  rw [totals]
  simp only [combine, Fintype.sum_unique, show (default : Unit) = () from rfl, dummy_step]
  apply sum_congr rfl
  intro v _
  rw [Fork.rho, (dummy_initial q u (f.child v)).2]
  exact endG_eq_sumBest q (sub v) start (emptyHistory (f.child v)) rfl

/-! Comparison with arbitrary feasible mass allocations. No optimality
    or attainment assumption is made for the clipped policy. -/

/-- Arbitrary Chapter 3 flows. Only the incoming density x depends on the
    input. The allocation A and total retained mass D are common to all
    inputs. Recursion is on a new record for each z, even at zero mass. -/
def Keeps {u : Mass I} (t : Tree I u) (x : I → ℝ) (a d : ℝ) : Prop :=
  0 ≤ a ∧ (∀ i, a ≤ u.P i * x i) ∧
  match t with
  | .leaf _ _ => d = a
  | @Tree.node _ _ _ u V Z _fv _fz _f r sub =>
    ∃ A D : Z → V → ℝ,
      (∀ z, ∑ v, A z v ≤ (r.w z).α * a) ∧ d = ∑ z, ∑ v, D z v ∧
      ∀ z v, Keeps (sub v) (nextDensity u x a (r.w z)) (A z v) (D z v)

theorem policy_keeps (q : ℝ) (t : Tree I u) (s : State I) (B : Frame I) :
    Keeps t s.x (unread u s) (totals q t s B).survive := by
  induction t generalizing s B with
  | leaf a terminal =>
    rw [Keeps, totals]
    exact ⟨mul_nonneg a.Cpos.le s.nonneg, fun i => (unread_bounds a s i).2, rfl⟩
  | @node a V Z fv fz f r sub ih =>
    rw [Keeps, totals]
    refine ⟨mul_nonneg a.Cpos.le s.nonneg, fun i => (unread_bounds a s i).2,
      (fun z v => unread (f.child v) (step a s (r.w z))),
      (fun z v => (totals q (sub v) (step a s (r.w z))
        (push B (f.rho v) (r.w z).β (source q a s (r.w z)))).survive),
      (fun z => (feasible f s (r.w z)).2.2), rfl, ?_⟩
    intro z v
    exact ih v (step a s (r.w z)) _

/-- In each leaf choose one minimizing input independently of its record. -/
def minimizer (u : Mass I) : I := Classical.choose (low_at u.P)

theorem minimum_at (u : Mass I) : u.C = u.P (minimizer u) :=
  Classical.choose_spec (low_at u.P)

def envelope {u : Mass I} (t : Tree I u) (x : I → ℝ) : ℝ :=
  match t with
  | .leaf a _ => a.R * x (minimizer a)
  | @Tree.node _ _ _ _ _ _ _fv _fz _ _ sub => ∑ v, envelope (sub v) x

theorem envelope_sum (t : Tree I u) (x : Z → I → ℝ) :
    ∑ z, envelope t (x z) = envelope t (fun i => ∑ z, x z i) := by
  induction t with
  | leaf a terminal => simp only [envelope, mul_sum]
  | node f r sub ih =>
    simp only [envelope]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => ih v

theorem envelope_one (t : Tree I u) : envelope t (fun _ => 1) = u.R := by
  induction t with
  | leaf a _ => simp [envelope]
  | node f _ sub ih => simp only [envelope, ih, f.sumR]

/-- The envelope is linear in the incoming record densities. Consequently
    summing over reports removes the dependence on the chosen allocation. -/
theorem kept_bounds (t : Tree I u) {x : I → ℝ} {a d : ℝ} (h : Keeps t x a d) :
    0 ≤ d ∧ d ≤ envelope t x := by
  induction t generalizing x a d with
  | leaf m terminal =>
    rw [Keeps] at h
    rw [envelope, h.2.2, terminal, minimum_at]
    exact ⟨h.1, h.2.1 _⟩
  | @node m V Z fv fz f r sub ih =>
    rw [Keeps] at h
    obtain ⟨_, _, A, D, _, rfl, ok⟩ := h
    have hb z v := ih v (ok z v)
    refine ⟨sum_nonneg fun z _ => sum_nonneg fun v _ => (hb z v).1, ?_⟩
    calc
      _ ≤ ∑ z, ∑ v, envelope (sub v) (nextDensity m x a (r.w z)) :=
        sum_le_sum fun z _ => sum_le_sum fun v _ => (hb z v).2
      _ = _ := by
        rw [sum_comm, envelope]
        apply sum_congr rfl
        intro v _
        rw [envelope_sum (sub v) (fun z => nextDensity m x a (r.w z))]
        simp only [density_sum]

def costs (t : Tree I u) : Set ℝ :=
  {c | ∃ d, Keeps t (fun _ => 1) 1 d ∧ c = 1 - d}

theorem cost_bounds (h : Root q u) (t : Tree I u) {c : ℝ} (hc : c ∈ costs t) :
    q ≤ c ∧ c ≤ 1 := by
  obtain ⟨d, ok, rfl⟩ := hc
  obtain ⟨hd, hu⟩ := kept_bounds t ok
  rw [envelope_one] at hu
  exact ⟨h.residual.trans_le (sub_le_sub_left hu _), sub_le_self _ hd⟩

theorem policy_mem (h : Root q u) (t : Tree I u) :
    (totals q t start initial).reads ∈ costs t := by
  have hk := policy_keeps q t start initial
  rw [unread, h.common, one_mul] at hk
  exact ⟨_, hk, (policy_cost h t).2.1⟩

/-- Q here is the infimum for the finite mass constraints. -/
def Q (t : Tree I u) := sInf (costs t)

theorem optimal_bounds (h : Root q u) (t : Tree I u) :
    q ≤ Q t ∧ Q t ≤ (totals q t start initial).reads ∧
    (totals q t start initial).reads ≤ 1 := by
  have hp := policy_mem h t
  have hl : ∀ c ∈ costs t, q ≤ c := fun _ hc => (cost_bounds h t hc).1
  exact ⟨le_csInf ⟨_, hp⟩ hl, csInf_le ⟨q, fun _ hc => hl _ hc⟩ hp, (cost_bounds h t hp).2⟩

theorem optimal_ratio (h : Root q u) (f : Fork u V) (sub : ∀ v, Tree I (f.child v)) :
    1 ≤ Q (Tree.node f dummy sub) / q ∧
    Q (Tree.node f dummy sub) / q ≤
      1 + ∑ v, sumBest q (sub v) start (emptyHistory (f.child v)) := by
  have hb := optimal_bounds h (Tree.node f dummy sub)
  rw [← tree_prefix_formula h f sub, sub_div, div_self h.pos.ne']
  constructor
  · rw [le_div_iff h.pos, one_mul]
    exact hb.1
  · rw [add_sub_cancel]
    exact div_le_div_of_nonneg_right hb.2.1 h.pos.le

/-! A three-leaf counterexample to replacing the policy cost by the optimum.
    At the left child, the two input laws have identical conditional rows.
    A perfect report identifies the unread runs there. They can all stay
    unread, even though clipping discards half of their mass. -/

namespace Example

def pair (a b : ℝ) (i : Bool) : ℝ := if i then b else a

theorem low_bool (f : Bool → ℝ) : low f = min (f false) (f true) := by
  apply le_antisymm
  · exact le_min (low_le _ false) (low_le _ true)
  · apply le_low
    intro i
    cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem low_pair (a b : ℝ) : low (pair a b) = min a b := low_bool _

def small : Mass Bool := leafMass (pair (1/4) (1/8)) (by intro i; cases i <;> norm_num [pair])
def right : Mass Bool := leafMass (pair (1/2) (3/4)) (by intro i; cases i <;> norm_num [pair])

def left : Mass Bool where
  R := 1/4
  P := pair (1/2) (1/4)
  pos := by norm_num
  base i := by cases i <;> norm_num [pair]

def root : Mass Bool where
  R := 3/4
  P _ := 1
  pos := by norm_num
  base _ := by norm_num

theorem normalized : Root (1/4) root := ⟨fun _ => rfl, by norm_num [root], by norm_num⟩

def reveal : Channel Bool where
  w := fun z => if z then ⟨1, 0, zero_le_one, le_rfl⟩ else ⟨0, 1, le_rfl, zero_le_one⟩
  sumA := by norm_num [Fintype.sum_bool]
  sumB := by norm_num [Fintype.sum_bool]

def lower : Fork left Bool where
  child _ := small
  sumR := by norm_num [Fintype.sum_bool, small, leafMass, low_pair, left, min_def]
  sumP i := by cases i <;> norm_num [Fintype.sum_bool, small, leafMass, left, pair]

def upper : Fork root Bool where
  child v := if v then left else right
  sumR := by norm_num [Fintype.sum_bool, right, leafMass, low_pair, root, left, min_def]
  sumP i := by cases i <;> norm_num [Fintype.sum_bool, right, leafMass, root, left, pair]

def below : Tree Bool left :=
  .node lower reveal (fun _ => .leaf small rfl)

def branches : ∀ v, Tree Bool (upper.child v)
  | true => below
  | false => .leaf right rfl

def tree := Tree.node upper dummy branches

/-- Keep both small leaves entirely on the unread report. -/
theorem left_kept : Keeps below (fun _ => 1) (1/4) (1/4) := by
  let alloc : Bool → Bool → ℝ := fun z _ => if z then 1/8 else 0
  rw [below, Keeps]
  refine ⟨by norm_num, ?_, alloc, alloc, ?_, ?_, ?_⟩
  · intro i; cases i <;> norm_num [left, pair]
  · intro z; cases z <;> norm_num [Fintype.sum_bool, alloc, reveal]
  · norm_num [Fintype.sum_bool, alloc]
  · intro z v
    change Keeps (Tree.leaf small rfl) (nextDensity left (fun _ => 1) (1/4) (reveal.w z))
      (alloc z v) (alloc z v)
    rw [Keeps]
    refine ⟨?_, ?_, rfl⟩
    · cases z <;> norm_num [alloc]
    · intro i
      cases z <;> cases i <;>
        norm_num [alloc, nextDensity, reveal, lower, small, leafMass, left, pair]

theorem root_kept : Keeps tree (fun _ => 1) 1 (3/4) := by
  let alloc : Unit → Bool → ℝ := fun _ v => if v then 1/4 else 1/2
  rw [tree, Keeps]
  refine ⟨zero_le_one, ?_, alloc, alloc, ?_, ?_, ?_⟩
  · intro _; simp [root]
  · intro z; norm_num [Fintype.sum_bool, alloc, dummy]
  · norm_num [Fintype.sum_bool, alloc]
  · intro z v
    have he : nextDensity root (fun _ => 1) 1 (dummy.w z) = fun _ => 1 := by
      funext i; simp [nextDensity, dummy]
    rw [he]
    cases v
    · change Keeps (Tree.leaf right rfl) (fun _ => 1) (1/2) (1/2)
      rw [Keeps]
      refine ⟨by norm_num [alloc], ?_, rfl⟩
      intro i; cases i <;> norm_num [alloc, right, leafMass, pair]
    · exact left_kept

theorem clipped_left (B : Frame Bool) :
    (totals (1/4) below start B).survive = 1/8 := by
  rw [below, totals]
  simp only [combine, Fintype.sum_bool, totals]
  norm_num [unread, step, low_bool, post, nextDensity, start, lower, Mass.C,
    small, leafMass, left, reveal, min_def, pair]

theorem strict_example :
    Q tree = 1/4 ∧ (totals (1/4) tree start initial).reads = 3/8 ∧
      Q tree < (totals (1/4) tree start initial).reads := by
  have hq : Q tree = 1/4 := by
    apply le_antisymm _ (optimal_bounds normalized tree).1
    have hm : (1/4 : ℝ) ∈ costs tree := ⟨3/4, root_kept, by norm_num⟩
    exact csInf_le ⟨1/4, fun _ hc => (cost_bounds normalized tree hc).1⟩ hm
  have hp : (totals (1/4) tree start initial).reads = 3/8 := by
    have hl (B : Frame Bool) : (totals (1/4) (branches true) start B).survive = 1/8 :=
      clipped_left B
    have hr (B : Frame Bool) : (totals (1/4) (branches false) start B).survive = 1/2 := by
      change unread right start = 1/2
      norm_num [unread, right, leafMass, Mass.C, low_pair, start, min_def]
    rw [(policy_cost normalized tree).2.1, tree, totals]
    simp only [combine, Fintype.sum_unique, show (default : Unit) = () from rfl, dummy_step,
      Fintype.sum_bool, hl, hr]
    norm_num
  exact ⟨hq, hp, by rw [hq, hp]; norm_num⟩

end Example

#print axioms residual_law
#print axioms feasible
#print axioms theta
#print axioms records
#print axioms drop_eq
#print axioms gap_step
#print axioms reflected_step
#print axioms tracks_step
#print axioms residual_row
#print axioms policy_kernels
#print axioms frame_flow
#print axioms tree_balance
#print axioms policy_cost
#print axioms prefix_max
#print axioms tree_prefix_formula
#print axioms policy_keeps
#print axioms kept_bounds
#print axioms optimal_bounds
#print axioms optimal_ratio
#print axioms Example.strict_example

end LeanClip
end
