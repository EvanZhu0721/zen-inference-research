import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Data.Matrix.Basic

/-!
# First step of Proposition 3 in "When can a sampler ignore an opportunity to read?"

Coordinates are real. The normal points outwards, as appropriate for maximization.
The first section works for arbitrary sets in a finite product. The last section
computes the normals and feasible rays for path budgets at a positive bundle.
-/

open Set Filter Matrix
open scoped Topology BigOperators

noncomputable section
namespace Bundling

section Geometry
variable {ι : Type*} [Fintype ι]

/-- The global support inequality, without any assumption about a constraint list. -/
def normal (D : Set (ι → ℝ)) (x : ι → ℝ) : Set (ι → ℝ) :=
  {n | ∀ y ∈ D, n ⬝ᵥ (y - x) ≤ 0}

/-- Feasibility of every sufficiently short positive step. -/
def ray (D : Set (ι → ℝ)) (x v : ι → ℝ) : Prop :=
  ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ D

theorem normal_on_ray {D : Set (ι → ℝ)} {x n v : ι → ℝ}
    (hn : n ∈ normal D x) (hv : ray D x v) : n ⬝ᵥ v ≤ 0 := by
  obtain ⟨t, ht, hy⟩ := (eventually_mem_nhdsWithin.and hv).exists
  have h := hn _ hy
  rw [add_sub_cancel_left, dotProduct_smul, smul_eq_mul] at h
  exact nonpos_of_mul_nonpos_right h (show 0 < t from ht)

private theorem dot_linear (v : ι → ℝ) :
    IsLinearMap ℝ (fun n : ι → ℝ => n ⬝ᵥ v) :=
  ⟨fun a b => add_dotProduct a b v, fun t a => smul_dotProduct t a v⟩

theorem normal_convex (D : Set (ι → ℝ)) (x : ι → ℝ) : Convex ℝ (normal D x) := by
  simp only [normal, setOf_forall]
  exact convex_iInter fun y => convex_iInter fun _ => convex_halfspace_le (dot_linear (y - x)) 0

theorem normal_closed (D : Set (ι → ℝ)) (x : ι → ℝ) : IsClosed (normal D x) := by
  simp only [normal, setOf_forall]
  refine isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const

/-- Represent the separating functional using the actual coordinate dot product. -/
private theorem represent (f : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ v : ι → ℝ, ∀ g, f g = g ⬝ᵥ v := by
  classical
  refine ⟨fun i => f (Pi.single i 1), fun g => ?_⟩
  calc
    f g = f (∑ i, Pi.single i (g i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, g i * f (Pi.single i 1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_eq_mul, ← f.map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]

/-- A strict alternative for finitely many gradients. The vector on the right
is in the negative polar of the normal. Its realizability is a separate issue. -/
theorem separate {S : Set (ι → ℝ)} (hS : S.Finite) (D : Set (ι → ℝ)) (x : ι → ℝ) :
    Disjoint (convexHull ℝ S) (normal D x) ↔
      ∃ v, (∀ n ∈ normal D x, n ⬝ᵥ v ≤ 0) ∧ ∀ g ∈ S, 0 < g ⬝ᵥ v := by
  constructor
  · intro h
    obtain ⟨f, a, b, hn, hab, hg⟩ :=
      geometric_hahn_banach_closed_compact (normal_convex D x) (normal_closed D x)
        (convex_convexHull ℝ S) hS.isCompact_convexHull h.symm
    have ha : 0 < a := by simpa using hn 0 (by intro y _; simp)
    obtain ⟨v, hv⟩ := represent f
    refine ⟨v, ?_, fun g hgs => ?_⟩
    · intro n hns
      rw [← hv]
      by_contra! hp
      -- A positive value on a normal could be rescaled to hit the strict bound.
      have hn' : (a / f n) • n ∈ normal D x := by
        intro y hy
        rw [smul_dotProduct, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (div_pos ha hp).le (hns y hy)
      have hlt := hn _ hn'
      rw [f.map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne'] at hlt
      exact (lt_irrefl _) hlt
    · rw [← hv]
      exact ha.trans (hab.trans (hg _ (subset_convexHull ℝ S hgs)))
  · rintro ⟨v, hn, hg⟩
    have hpos : convexHull ℝ S ⊆ {g | 0 < g ⬝ᵥ v} :=
      convexHull_min (fun g h => hg g h) (convex_halfspace_gt (dot_linear v) 0)
    exact Set.disjoint_left.mpr fun g hgc hgn => (hn g hgn).not_lt (hpos hgc)

end Geometry

/-- Strict slack at zero persists along any pair of affine lines. -/
private theorem slack {a b : ℝ} (h : a < b) (c d : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a + t * c < b + t * d := by
  apply eventually_nhdsWithin_of_eventually_nhds
  exact ContinuousAt.eventually_lt
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by simpa using h)

/-- A finite lower envelope is specified by its rows, including the intercepts. -/
structure Family (I ι : Type*) where
  offset : I → ℝ
  grad : I → ι → ℝ

namespace Family
variable {I ι : Type*} [Fintype ι] (F : Family I ι)

def form (i : I) (x : ι → ℝ) : ℝ := F.offset i + F.grad i ⬝ᵥ x

theorem form_step (i : I) (x v : ι → ℝ) (t : ℝ) :
    F.form i (x + t • v) = F.form i x + t * (F.grad i ⬝ᵥ v) := by
  rw [form, form, dotProduct_add, dotProduct_smul, smul_eq_mul, add_assoc]

variable [Fintype I] [Nonempty I]

def value (x : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => F.form i x)

def active (x : ι → ℝ) : Set (ι → ℝ) := F.grad '' {i | F.form i x = F.value x}

theorem active_finite (x : ι → ℝ) : (F.active x).Finite :=
  (Set.toFinite _).image F.grad

theorem value_le (x : ι → ℝ) (i : I) : F.value x ≤ F.form i x :=
  Finset.inf'_le (fun j => F.form j x) (Finset.mem_univ i)

/-- Every convex combination of active gradients gives a global affine upper bound. -/
theorem support (x y : ι → ℝ) {g : ι → ℝ} (hg : g ∈ convexHull ℝ (F.active x)) :
    F.value y - F.value x ≤ g ⬝ᵥ (y - x) := by
  have rows : F.active x ⊆ {a | F.value y - F.value x ≤ a ⬝ᵥ (y - x)} := by
    rintro _ ⟨i, hi, rfl⟩
    calc
      F.value y - F.value x ≤ F.form i y - F.form i x :=
        sub_le_sub (F.value_le y i) (le_of_eq hi)
      _ = F.grad i ⬝ᵥ (y - x) := by rw [form, form, add_sub_add_left_eq_sub, dotProduct_sub]
  exact convexHull_min rows (convex_halfspace_ge (dot_linear _) _) hg

theorem gain_slopes {x y : ι → ℝ} (h : F.value x < F.value y) :
    ∀ g ∈ F.active x, 0 < g ⬝ᵥ (y - x) := by
  intro g hg
  exact (sub_pos.mpr h).trans_le (F.support x y (subset_convexHull ℝ _ hg))

/-- One common step size works for all rows, including inactive ones. -/
theorem slopes_iff_gain (x v : ι → ℝ) :
    (∀ g ∈ F.active x, 0 < g ⬝ᵥ v) ↔
      ∀ᶠ t : ℝ in 𝓝[>] 0, F.value x < F.value (x + t • v) := by
  constructor
  · intro h
    have allRows : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, F.value x < F.form i (x + t • v) := by
      apply eventually_all.mpr
      intro i
      simp only [form_step]
      rcases (F.value_le x i).eq_or_lt with hi | hi
      · have hg := h _ ⟨i, hi.symm, rfl⟩
        exact eventually_mem_nhdsWithin.mono fun t ht =>
          hi.trans_lt (lt_add_of_pos_right _ (mul_pos ht hg))
      · simpa only [mul_zero, add_zero] using slack hi 0 (F.grad i ⬝ᵥ v)
    exact allRows.mono fun _ ht => (Finset.lt_inf'_iff _).mpr fun i _ => ht i
  · intro h g hg
    obtain ⟨t, ht, hgain⟩ := (eventually_mem_nhdsWithin.and h).exists
    have hpos := F.gain_slopes hgain g hg
    rw [add_sub_cancel_left, dotProduct_smul, smul_eq_mul] at hpos
    exact (mul_pos_iff_of_pos_left (show 0 < t from ht)).mp hpos

/-- Any strict gain rules out a supporting convex combination of active rows. -/
theorem gain_disjoint {D : Set (ι → ℝ)} {x y : ι → ℝ} (hy : y ∈ D)
    (h : F.value x < F.value y) : Disjoint (convexHull ℝ (F.active x)) (normal D x) :=
  Set.disjoint_left.mpr fun _ hg hn =>
    (sub_pos.mpr h).not_le ((F.support x y hg).trans (hn y hy))

/-- For a domain where all polar directions are feasible rays, separation is exact. -/
theorem gain_iff_disjoint (D : Set (ι → ℝ)) (x : ι → ℝ)
    (realize : ∀ v, (∀ n ∈ normal D x, n ⬝ᵥ v ≤ 0) → ray D x v) :
    (∃ y ∈ D, F.value x < F.value y) ↔ Disjoint (convexHull ℝ (F.active x)) (normal D x) := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact F.gain_disjoint hy h
  · intro h
    obtain ⟨v, hv, hg⟩ := (separate (F.active_finite x) D x).mp h
    obtain ⟨t, ht, hgain⟩ := ((realize v hv).and ((F.slopes_iff_gain x v).mp hg)).exists
    exact ⟨x + t • v, ht, hgain⟩

end Family

section Paths
variable {H : Type*}

/-- The initial reservation is coordinate none. Each prefix h has its own
coordinate some h, shared by all records passing through that prefix. -/
abbrev State (H : Type*) := Option H → ℝ

def bundle (u : ℝ) : State H
  | none => u
  | some _ => 0

/-- Each record is represented by the finite set of prefixes on its path.
A is the union of the enabled gaps' prefixes. -/
def feasible (P : Set (Finset H)) (A : Set H) (U : ℝ) : Set (State H) :=
  {x | 0 ≤ x none ∧ x none ≤ U ∧
    (∀ h, 0 ≤ x (some h)) ∧ (∀ h ∉ A, x (some h) = 0) ∧
    ∀ p ∈ P, ∑ h ∈ p, x (some h) ≤ x none}

/-- Candidate directions obtained by keeping the binding coordinate constraints. -/
def inward (A : Set H) (U u : ℝ) : Set (State H) :=
  {v | (u = U → v none ≤ 0) ∧ (∀ h, 0 ≤ v (some h)) ∧
    ∀ h ∉ A, v (some h) = 0}

/-- The candidate outward normal cone in the paper. Disabled components are free. -/
def signs (A : Set H) (U u : ℝ) : Set (State H) :=
  {n | 0 ≤ n none ∧ (u < U → n none = 0) ∧ ∀ h ∈ A, n (some h) ≤ 0}

variable {P : Set (Finset H)} {A : Set H} {U u : ℝ} {y v n : State H}

theorem bundle_feasible (h0 : 0 ≤ u) (hu : u ≤ U) : bundle u ∈ feasible P A U := by
  simp [feasible, bundle, h0, hu]

theorem displacement_inward (hy : y ∈ feasible P A U) (u : ℝ) :
    y - bundle u ∈ inward A U u := by
  refine ⟨fun he => ?_, fun h => ?_, fun h hh => ?_⟩
  · simpa [bundle, he] using hy.2.1
  · simpa [bundle] using hy.2.2.1 h
  · simpa [bundle] using hy.2.2.2.1 h hh

variable [Fintype H]

/-- All paths have the same initial slack u. The neighborhood is chosen jointly
over the distinct path sets, without a bound on the number of records. -/
theorem inward_ray (h0 : 0 < u) (hu : u ≤ U) (hv : v ∈ inward A U u) :
    ray (feasible P A U) (bundle u) v := by
  classical
  have lower : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < u + t * v none := by
    simpa only [mul_zero, add_zero] using slack h0 0 (v none)
  have upper : ∀ᶠ t : ℝ in 𝓝[>] 0, u + t * v none ≤ U := by
    rcases hu.eq_or_lt with he | hl
    · exact eventually_mem_nhdsWithin.mono fun t ht =>
        (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
          (show 0 < t from ht).le (hv.1 he))).trans hu
    · exact (slack hl (v none) 0).mono fun t ht => by simpa using ht.le
  have budgets : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ p ∈ P,
      ∑ h ∈ p, t * v (some h) < u + t * v none := by
    apply (eventually_all_finite P.toFinite).mpr
    intro p _
    simpa only [zero_add, Finset.mul_sum] using
      slack h0 (∑ h ∈ p, v (some h)) (v none)
  unfold ray
  filter_upwards [eventually_mem_nhdsWithin, lower, upper, budgets] with t ht hl hu' hp
  refine ⟨hl.le, hu', fun h => ?_, fun h hh => ?_, fun p hpp => ?_⟩
  · simpa [bundle] using mul_nonneg (show 0 < t from ht).le (hv.2.1 h)
  · simp [bundle, hv.2.2 h hh]
  · simpa [bundle] using (hp p hpp).le

theorem signs_dot_inward (hu : u ≤ U) (hn : n ∈ signs A U u) (hv : v ∈ inward A U u) :
    n ⬝ᵥ v ≤ 0 := by
  rw [dotProduct, Fintype.sum_option]
  apply add_nonpos
  · rcases hu.eq_or_lt with he | hl
    · exact mul_nonpos_of_nonneg_of_nonpos hn.1 (hv.1 he)
    · simp [hn.2.1 hl]
  · apply Finset.sum_nonpos
    intro h _
    by_cases ha : h ∈ A
    · exact mul_nonpos_of_nonpos_of_nonneg (hn.2.2 h ha) (hv.2.1 h)
    · simp [hv.2.2 h ha]

private theorem read_direction [DecidableEq H] {h : H} (ha : h ∈ A) :
    Pi.single (some h) (1 : ℝ) ∈ inward A U u := by
  refine ⟨by simp, fun i => ?_, fun i hi => ?_⟩
  · simp [Pi.single_apply]
    split <;> simp
  · simp [Pi.single_apply, show i ≠ h from fun e => hi (e.symm ▸ ha)]

/-- Compute the actual normal cone, including the boundary case u = U. -/
theorem normal_eq_signs (P : Set (Finset H)) (A : Set H) (h0 : 0 < u) (hu : u ≤ U) :
    normal (feasible P A U) (bundle u) = signs A U u := by
  classical
  ext n
  constructor
  · intro hn
    have test : ∀ v ∈ inward A U u, n ⬝ᵥ v ≤ 0 :=
      fun _ hv => normal_on_ray hn (inward_ray h0 hu hv)
    have hnonneg : 0 ≤ n none := by
      simpa using test (Pi.single none (-1)) (by simp [inward])
    refine ⟨hnonneg, fun hl => ?_, fun h ha => ?_⟩
    · apply le_antisymm _ hnonneg
      simpa using test (Pi.single none 1) (by simp [inward, hl.ne])
    · simpa using test _ (read_direction ha)
  · intro hn y hy
    exact signs_dot_inward hu hn (displacement_inward hy u)

/-- Test both signs on a disabled coordinate. Testing only one would lose the
equality constraint on the associated feasible direction. -/
theorem polar_iff_inward (P : Set (Finset H)) (A : Set H) (h0 : 0 < u) (hu : u ≤ U)
    (v : State H) :
    (∀ n ∈ normal (feasible P A U) (bundle u), n ⬝ᵥ v ≤ 0) ↔ v ∈ inward A U u := by
  classical
  rw [normal_eq_signs P A h0 hu]
  refine ⟨fun test => ?_, fun hv _ hn => signs_dot_inward hu hn hv⟩
  have hpos : ∀ h, 0 ≤ v (some h) := by
    intro h
    have neg : Pi.single (some h) (-1 : ℝ) ∈ signs A U u := by
      refine ⟨by simp, by simp, fun i _ => ?_⟩
      simp [Pi.single_apply]
      split <;> simp
    simpa using test _ neg
  refine ⟨fun he => ?_, hpos, fun h ha => ?_⟩
  · simpa using test (Pi.single none 1) (by simp [signs, he])
  · apply le_antisymm _ (hpos h)
    have pos : Pi.single (some h) (1 : ℝ) ∈ signs A U u := by
      refine ⟨by simp, by simp, fun i hi => ?_⟩
      simp [Pi.single_apply, show i ≠ h from fun e => ha (e ▸ hi)]
    simpa using test _ pos

theorem ray_iff_inward (P : Set (Finset H)) (A : Set H) (h0 : 0 < u) (hu : u ≤ U)
    (v : State H) :
    ray (feasible P A U) (bundle u) v ↔ v ∈ inward A U u := by
  refine ⟨fun hr => (polar_iff_inward P A h0 hu v).mp ?_, inward_ray h0 hu⟩
  exact fun _ hn => normal_on_ray hn hr

end Paths

namespace Family
variable {I H : Type*} [Fintype I] [Nonempty I] [Fintype H] (F : Family I (Option H))
variable (P : Set (Finset H)) (A : Set H) {U u : ℝ}

def G (u : ℝ) : Set (State H) := convexHull ℝ (F.active (bundle u))

def K (U u : ℝ) : Set (State H) :=
  F.G u ∩ {g | 0 ≤ g none ∧ (u < U → g none = 0)}

def optimal (U u : ℝ) : Prop :=
  ∀ w ∈ Icc 0 U, F.value (bundle w) ≤ F.value (bundle u)

/-- One feasible allocation beats every bundled allocation. -/
def beatsBundle (P : Set (Finset H)) (A : Set H) (U : ℝ) : Prop :=
  ∃ y ∈ feasible P A U, ∀ w ∈ Icc 0 U, F.value (bundle w) < F.value y

theorem beats_iff_gain (h0 : 0 ≤ u) (hu : u ≤ U) (best : F.optimal U u) :
    F.beatsBundle P A U ↔ ∃ y ∈ feasible P A U, F.value (bundle u) < F.value y := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, h u ⟨h0, hu⟩⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, fun w hw => (best w hw).trans_lt h⟩

theorem beats_iff_disjoint (h0 : 0 < u) (hu : u ≤ U) (best : F.optimal U u) :
    F.beatsBundle P A U ↔ Disjoint (F.G u) (normal (feasible P A U) (bundle u)) := by
  rw [F.beats_iff_gain P A h0.le hu best]
  exact F.gain_iff_disjoint _ _ fun v hv =>
    inward_ray h0 hu ((polar_iff_inward P A h0 hu v).mp hv)

theorem beats_iff_direction (h0 : 0 < u) (hu : u ≤ U) (best : F.optimal U u) :
    F.beatsBundle P A U ↔
      ∃ v ∈ inward A U u, ∀ g ∈ F.active (bundle u), 0 < g ⬝ᵥ v := by
  rw [F.beats_iff_disjoint P A h0 hu best, G, separate (F.active_finite _)]
  simp_rw [polar_iff_inward P A h0 hu]

/-- A direction has a simultaneous strict gain and feasibility interval. -/
theorem beats_iff_ray (h0 : 0 < u) (hu : u ≤ U) (best : F.optimal U u) :
    F.beatsBundle P A U ↔ ∃ v : State H, ∀ᶠ t : ℝ in 𝓝[>] 0,
      bundle u + t • v ∈ feasible P A U ∧
      F.value (bundle u) < F.value (bundle u + t • v) := by
  rw [F.beats_iff_direction P A h0 hu best]
  refine exists_congr fun v => ?_
  rw [← ray_iff_inward P A h0 hu, F.slopes_iff_gain]
  exact ⟨fun h => h.1.and h.2, fun h => ⟨h.mono fun _ ht => ht.1, h.mono fun _ ht => ht.2⟩⟩

/-- Proposition 3, first step, in the paper's failure-certificate formulation. -/
theorem no_gain_iff_certificate (h0 : 0 < u) (hu : u ≤ U) (best : F.optimal U u) :
    ¬ F.beatsBundle P A U ↔ ∃ g ∈ F.K U u, ∀ h ∈ A, g (some h) ≤ 0 := by
  rw [F.beats_iff_disjoint P A h0 hu best, normal_eq_signs P A h0 hu,
    Set.not_disjoint_iff]
  simp only [K, signs, mem_inter_iff, mem_setOf_eq, and_assoc]

/-- Nonemptiness follows by applying the certificate to the empty choice of gaps. -/
theorem K_nonempty (h0 : 0 < u) (hu : u ≤ U) (best : F.optimal U u) :
    (F.K U u).Nonempty := by
  have no : ¬ F.beatsBundle ∅ ∅ U := by
    rintro ⟨y, hy, h⟩
    have heq : bundle (y none) = y := by
      funext i
      cases i with
      | none => rfl
      | some i => exact (hy.2.2.2.1 i (by simp)).symm
    exact (h _ ⟨hy.1, hy.2.1⟩).ne (congrArg F.value heq)
  obtain ⟨g, hg, _⟩ := (F.no_gain_iff_certificate ∅ ∅ h0 hu best).mp no
  exact ⟨g, hg⟩

theorem K_convex (h0 : 0 < u) (hu : u ≤ U) : Convex ℝ (F.K U u) := by
  have heq : F.K U u = F.G u ∩ normal (feasible ∅ ∅ U) (bundle u) := by
    rw [normal_eq_signs _ _ h0 hu]
    simp [K, signs]
  rw [heq]
  exact (convex_convexHull ℝ _).inter (normal_convex _ _)

end Family

/-- At zero, a read-only step passes all the coordinate tests but breaks a
binding path. The one-row envelope U + d_h - u is an abstract stress test. -/
theorem zero_obstruction {H : Type*} [Fintype H] {P : Set (Finset H)} {A : Set H}
    {h : H} {p : Finset H} (hp : p ∈ P) (hh : h ∈ p) (ha : h ∈ A)
    {U : ℝ} (hU : 0 < U) :
    ∃ F : Family Unit (Option H),
      (∀ x, F.value x = U + (x (some h) - x none)) ∧
      F.optimal U 0 ∧ ¬ F.beatsBundle P A U ∧
      Disjoint (F.G 0) {g | g (some h) ≤ 0} ∧
      ∃ v ∈ inward A U 0, v none = 0 ∧ ¬ ray (feasible P A U) (bundle 0) v ∧
        ∀ g ∈ F.active (bundle 0), 0 < g ⬝ᵥ v := by
  classical
  let n : State H := Pi.single (some h) 1 - Pi.single none 1
  let F : Family Unit (Option H) := ⟨fun _ => U, fun _ => n⟩
  have val (x : State H) : F.value x = U + (x (some h) - x none) := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => F.form i x)
    exact hi.trans (by simp [Family.form, F, n, sub_dotProduct])
  have act : ∀ g ∈ F.active (bundle 0), g = n := by
    rintro _ ⟨i, _, rfl⟩
    rfl
  have bound : ∀ y ∈ feasible P A U, F.value y ≤ F.value (bundle 0) := by
    intro y hy
    have hle : y (some h) ≤ y none :=
      (Finset.single_le_sum (f := fun i => y (some i)) (fun i _ => hy.2.2.1 i) hh).trans
        (hy.2.2.2.2 p hp)
    simpa [val, bundle] using hle
  refine ⟨F, val, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simpa [val, bundle] using hw.1
  · rintro ⟨y, hy, better⟩
    exact (bound y hy).not_lt (better 0 ⟨le_rfl, hU.le⟩)
  · have sub : F.G 0 ⊆ {n} :=
      convexHull_min (fun g hg => act g hg) (convex_singleton _)
    refine Set.disjoint_left.mpr fun g hg => ?_
    rw [show g = n from sub hg]
    simp [n]
  · let v : State H := Pi.single (some h) 1
    have positive : ∀ g ∈ F.active (bundle 0), 0 < g ⬝ᵥ v := by
      intro g hg
      rw [act _ hg]
      simp [v, n]
    refine ⟨v, read_direction ha, by simp [v], ?_, positive⟩
    intro hr
    obtain ⟨t, ht, better⟩ := (hr.and ((F.slopes_iff_gain _ _).mp positive)).exists
    exact (bound _ ht).not_lt better

#print axioms separate
#print axioms Family.support
#print axioms Family.slopes_iff_gain
#print axioms Family.gain_iff_disjoint
#print axioms normal_eq_signs
#print axioms polar_iff_inward
#print axioms ray_iff_inward
#print axioms Family.beats_iff_disjoint
#print axioms Family.beats_iff_direction
#print axioms Family.beats_iff_ray
#print axioms Family.no_gain_iff_certificate
#print axioms Family.K_nonempty
#print axioms Family.K_convex
#print axioms zero_obstruction

end Bundling
