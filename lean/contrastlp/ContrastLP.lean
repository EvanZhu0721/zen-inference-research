import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.NormNum

/-!
# The passive experiment

The input, state, answer and report indices are I, S, Y and Z. A task fixes the
upstream state masses m, target q and unread supply c. A plan records the joint
masses B and their common unread part g. A certificate prices residual mass by H
and unread supply by lam. State vectors use the same coordinates on both sides
of the pairing: departures are rows, contrasts are columns.
-/

open Matrix Finset
open scoped BigOperators

noncomputable section
namespace ContrastLP

variable {I S Y Z W : Type*}

structure Task (I S Y : Type*) where
  m : I → S → ℝ
  q : I → Y → ℝ
  c : S → ℝ

structure Plan (I S Y : Type*) where
  B : I → Y → S → ℝ
  g : S → Y → ℝ

structure Cert (I S Y : Type*) where
  H : I → Y → S → ℝ
  lam : S → ℝ

variable [Fintype I] [Fintype S] [Fintype Y] [Fintype Z] [Fintype W]
variable (t : Task I S Y) (E : Matrix S Z ℝ) (b : Y) (p : Plan I S Y) (d : Cert I S Y)

/-- The range of multiplication by E. Coefficients are unrestricted real numbers. -/
def InCol (h : S → ℝ) : Prop := ∃ v : Z → ℝ, E *ᵥ v = h

def departure (i : I) (y : Y) : S → ℝ :=
  fun s => p.B i y s - t.m i s * t.q i y

def Rows : Prop := ∀ i s, ∑ y, p.B i y s = t.m i s
def Reports : Prop := ∀ i y, departure t p i y ᵥ* E = 0
def Contrasts : Prop := ∀ i y, y ≠ b → InCol E (d.H i y - d.H i b)

def spare (s : S) : ℝ := t.c s - ∑ y, p.g s y
def cover (s : S) (y : Y) : ℝ := d.lam s + ∑ i, d.H i y s - 1

/-- Equation (4). Nonnegativity of B follows from the first two inequalities. -/
structure Primal : Prop where
  unread : ∀ s y, 0 ≤ p.g s y
  fits : ∀ i y s, p.g s y ≤ p.B i y s
  supply : ∀ s, ∑ y, p.g s y ≤ t.c s
  rows : Rows t p
  reports : Reports t E p

/-- Equation (5). The last answer in the text can be any distinguished b. -/
structure Dual : Prop where
  residual : ∀ i y s, 0 ≤ d.H i y s
  capacity : ∀ s, 0 ≤ d.lam s
  covers : ∀ s y, 1 ≤ d.lam s + ∑ i, d.H i y s
  contrasts : Contrasts E b d

def saving : ℝ := ∑ s, ∑ y, p.g s y

def bound : ℝ :=
  (∑ i, ∑ y, ∑ s, t.m i s * t.q i y * d.H i y s) + ∑ s, t.c s * d.lam s

def cost : ℝ := (∑ s, t.c s) - saving p
def lowerCost : ℝ := (∑ s, t.c s) - bound t d

variable {t E b p d}

/-- Chapter 5 (1) expressed as an equality of joint masses, including null reports. -/
theorem reports_iff :
    Reports t E p ↔ ∀ i y z,
      (∑ s, p.B i y s * E s z) = (∑ s, t.m i s * E s z) * t.q i y := by
  have point (i : I) (y : Y) (z : Z) :
      (departure t p i y ᵥ* E) z =
      (∑ s, p.B i y s * E s z) - (∑ s, t.m i s * E s z) * t.q i y := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    dsimp [departure]
    rw [sub_mul, mul_right_comm (t.m i s)]
  constructor
  · intro h i y z
    apply sub_eq_zero.mp
    rw [← point, h i y, Pi.zero_apply]
  · intro h i y
    funext z
    rw [point, h i y z, sub_self, Pi.zero_apply]

theorem Contrasts.all (h : Contrasts E b d) (i : I) (y : Y) :
    InCol E (d.H i y - d.H i b) := by
  by_cases he : y = b
  · exact ⟨0, by rw [he, sub_self, mulVec_zero]⟩
  exact h i y he

/-- Free state multipliers plus report multipliers describe exactly these H columns. -/
theorem contrasts_iff_multipliers :
    Contrasts E b d ↔ ∃ (a : I → S → ℝ) (v : I → Y → Z → ℝ),
      ∀ i y, d.H i y = a i + E *ᵥ v i y := by
  constructor
  · intro h
    exact ⟨fun i => d.H i b, fun i y => Classical.choose (h.all i y), fun i y => by
      rw [Classical.choose_spec (h.all i y), add_sub_cancel]⟩
  · rintro ⟨a, v, hv⟩ i y _
    exact ⟨v i y - v i b, by rw [mulVec_sub, hv i y, hv i b, add_sub_add_left_eq_sub]⟩

theorem null_pairing {r h : S → ℝ} (hr : r ᵥ* E = 0) (hh : InCol E h) :
    r ⬝ᵥ h = 0 := by
  obtain ⟨v, rfl⟩ := hh
  rw [dotProduct_mulVec, hr, zero_dotProduct]

/-- The row equation kills the common column only after summing in y. -/
theorem departure_sum (hq : ∀ i, ∑ y, t.q i y = 1) (hr : Rows t p) (i : I) :
    ∑ y, departure t p i y = 0 := by
  funext s
  simp only [Finset.sum_apply, departure, Finset.sum_sub_distrib, hr i s,
    ← Finset.mul_sum, hq i, mul_one, sub_self, Pi.zero_apply]

theorem cancellation (hq : ∀ i, ∑ y, t.q i y = 1) (hr : Rows t p)
    (he : Reports t E p) (hc : Contrasts E b d) (i : I) :
    ∑ y, departure t p i y ⬝ᵥ d.H i y = 0 := by
  calc
    _ = ∑ y, departure t p i y ⬝ᵥ d.H i b := by
      apply Finset.sum_congr rfl
      intro y _
      have hy := null_pairing (he i y) (hc.all i y)
      rwa [dotProduct_sub, sub_eq_zero] at hy
    _ = (∑ y, departure t p i y) ⬝ᵥ d.H i b := by
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = 0 := by rw [departure_sum hq hr, zero_dotProduct]

theorem replace_independent (hq : ∀ i, ∑ y, t.q i y = 1) (hr : Rows t p)
    (he : Reports t E p) (hc : Contrasts E b d) :
    (∑ i, ∑ y, ∑ s, t.m i s * t.q i y * d.H i y s) =
    ∑ i, ∑ y, ∑ s, p.B i y s * d.H i y s := by
  apply Finset.sum_congr rfl
  intro i _
  have hi := cancellation hq hr he hc i
  simp only [dotProduct, departure, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at hi
  exact hi.symm

/-- The three losses in (6), in the order residual, unused supply and overcoverage. -/
def residualLoss (p : Plan I S Y) (d : Cert I S Y) : ℝ :=
  ∑ i, ∑ y, ∑ s, (p.B i y s - p.g s y) * d.H i y s

def supplyLoss (t : Task I S Y) (p : Plan I S Y) (d : Cert I S Y) : ℝ :=
  ∑ s, spare t p s * d.lam s

def coverLoss (p : Plan I S Y) (d : Cert I S Y) : ℝ :=
  ∑ s, ∑ y, p.g s y * cover d s y

private theorem regroup :
    (∑ i, ∑ y, ∑ s, p.g s y * d.H i y s) = ∑ s, ∑ y, p.g s y * ∑ i, d.H i y s := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]

/-- No sign or optimality hypotheses enter the subtraction. -/
theorem gap (hq : ∀ i, ∑ y, t.q i y = 1) (hr : Rows t p)
    (he : Reports t E p) (hc : Contrasts E b d) :
    bound t d - saving p = residualLoss p d + supplyLoss t p d + coverLoss p d := by
  unfold bound saving residualLoss supplyLoss coverLoss spare cover
  rw [replace_independent hq hr he hc]
  simp only [sub_mul, mul_sub, mul_add, mul_one, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [regroup]
  ring1

theorem cost_gap (hq : ∀ i, ∑ y, t.q i y = 1) (hr : Rows t p)
    (he : Reports t E p) (hc : Contrasts E b d) :
    cost t p - lowerCost t d =
      residualLoss p d + supplyLoss t p d + coverLoss p d := by
  rw [cost, lowerCost, sub_sub_sub_cancel_left, gap hq hr he hc]

section Slackness

/-- Coordinate conditions apply simultaneously, even on zero-probability events. -/
def Complementary (t : Task I S Y) (p : Plan I S Y) (d : Cert I S Y) : Prop :=
  (∀ i y s, p.B i y s = p.g s y ∨ d.H i y s = 0) ∧
  (∀ s, t.c s = ∑ y, p.g s y ∨ d.lam s = 0) ∧
  (∀ s y, p.g s y = 0 ∨ d.lam s + ∑ i, d.H i y s = 1)

private theorem add_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h => ⟨le_antisymm ?_ ha, le_antisymm ?_ hb⟩, ?_⟩
  · exact (le_add_of_nonneg_right hb).trans h.le
  · exact (le_add_of_nonneg_left ha).trans h.le
  · rintro ⟨rfl, rfl⟩
    exact zero_add _

private theorem sum_zero {A : Type*} [Fintype A] {f : A → ℝ} (h : ∀ a, 0 ≤ f a) :
    (∑ a, f a) = 0 ↔ ∀ a, f a = 0 := by
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => h a), mem_univ, forall_true_left]

variable (hp : Primal t E p) (hd : Dual E b d)

theorem losses_nonneg :
    0 ≤ residualLoss p d ∧ 0 ≤ supplyLoss t p d ∧ 0 ≤ coverLoss p d := by
  refine ⟨sum_nonneg fun i _ => sum_nonneg fun y _ => sum_nonneg fun s _ => ?_,
    sum_nonneg fun s _ => ?_, sum_nonneg fun s _ => sum_nonneg fun y _ => ?_⟩
  · exact mul_nonneg (sub_nonneg.mpr (hp.fits i y s)) (hd.residual i y s)
  · exact mul_nonneg (sub_nonneg.mpr (hp.supply s)) (hd.capacity s)
  · exact mul_nonneg (hp.unread s y) (sub_nonneg.mpr (hd.covers s y))

theorem weak_duality (hq : ∀ i, ∑ y, t.q i y = 1) : saving p ≤ bound t d := by
  obtain ⟨hu, hl, hw⟩ := losses_nonneg hp hd
  rw [← sub_nonneg, gap hq hp.rows hp.reports hd.contrasts]
  exact add_nonneg (add_nonneg hu hl) hw

/-- Equality characterizes the vanishing of every individual product in (6). -/
theorem tight_iff (hq : ∀ i, ∑ y, t.q i y = 1) :
    saving p = bound t d ↔ Complementary t p d := by
  obtain ⟨hu, hl, hw⟩ := losses_nonneg hp hd
  rw [eq_comm, ← sub_eq_zero, gap hq hp.rows hp.reports hd.contrasts,
    add_zero (add_nonneg hu hl) hw, add_zero hu hl, and_assoc]
  have u := fun i y s => mul_nonneg (sub_nonneg.mpr (hp.fits i y s)) (hd.residual i y s)
  have l := fun s => mul_nonneg (sub_nonneg.mpr (hp.supply s)) (hd.capacity s)
  have w := fun s y => mul_nonneg (hp.unread s y) (sub_nonneg.mpr (hd.covers s y))
  unfold residualLoss supplyLoss coverLoss spare cover Complementary
  rw [sum_zero (fun i => sum_nonneg fun y _ => sum_nonneg fun s _ => u i y s),
    sum_zero l, sum_zero (fun s => sum_nonneg fun y _ => w s y)]
  simp only [sum_zero (fun y => sum_nonneg fun s _ => u _ y s), sum_zero (u _ _),
    sum_zero (w _), mul_eq_zero, sub_eq_zero]

theorem cost_tight_iff (hq : ∀ i, ∑ y, t.q i y = 1) :
    cost t p = lowerCost t d ↔ Complementary t p d := by
  rw [cost, lowerCost, sub_right_inj, tight_iff hp hd hq]

end Slackness

/-!
## Why the two extrema meet

We give a finite elimination argument so that the assertion about *any* two
optima does not require an LP duality hypothesis. A test x is a nonnegative
linear combination of inequalities. To eliminate a direction v, keep tests
with zero slope and pair each positive slope with each negative slope.
-/

namespace FiniteLP

variable {J : Type*} [Fintype J]

private theorem interval {A : Type*} (T : Finset A) (f g : A → ℝ)
    (hz : ∀ x ∈ T, g x = 0 → f x ≤ 0)
    (hp : ∀ x ∈ T, ∀ y ∈ T, 0 < g x → g y < 0 → g x * f y ≤ g y * f x) :
    ∃ a : ℝ, ∀ x ∈ T, f x ≤ a * g x := by
  classical
  by_cases pos : (T.filter fun x => 0 < g x).Nonempty
  · obtain ⟨x, hx, hmax⟩ := exists_max_image _ (fun x => f x / g x) pos
    obtain ⟨hxT, hxg⟩ := mem_filter.mp hx
    refine ⟨f x / g x, fun y hy => ?_⟩
    rcases lt_trichotomy (g y) 0 with hg | hg | hg
    · rw [div_mul_eq_mul_div, le_div_iff hxg, mul_comm (f y), mul_comm (f x)]
      exact hp x hxT y hy hxg hg
    · rw [hg, mul_zero]
      exact hz y hy hg
    · exact (div_le_iff hg).mp (hmax y (mem_filter.mpr ⟨hy, hg⟩))
  have np : ∀ x ∈ T, g x ≤ 0 :=
    fun x hx => le_of_not_gt fun h => pos ⟨x, mem_filter.mpr ⟨hx, h⟩⟩
  by_cases neg : (T.filter fun x => g x < 0).Nonempty
  · obtain ⟨x, _, hmin⟩ := exists_min_image _ (fun x => f x / g x) neg
    refine ⟨f x / g x, fun y hy => ?_⟩
    rcases (np y hy).lt_or_eq with hg | hg
    · exact (le_div_iff_of_neg hg).mp (hmin y (mem_filter.mpr ⟨hy, hg⟩))
    · rw [hg, mul_zero]
      exact hz y hy hg
  refine ⟨0, fun x hx => ?_⟩
  rw [zero_mul]
  exact hz x hx (le_antisymm (np x hx)
    (le_of_not_gt fun h => neg ⟨x, mem_filter.mpr ⟨hx, h⟩⟩))

private def Supported (s : Finset J) (v : J → ℝ) : Prop := ∀ j ∉ s, v j = 0

/-- Finite tests for the existence of a vector in V dominating a demand c. -/
private theorem tests_aux (V : Submodule ℝ (J → ℝ)) (s : Finset J) :
    ∃ T : Finset (J → ℝ),
      (∀ x ∈ T, (∀ j, 0 ≤ x j) ∧ ∀ v ∈ V, Supported s v → x ⬝ᵥ v = 0) ∧
      ∀ c, (∀ x ∈ T, x ⬝ᵥ c ≤ 0) → ∃ v ∈ V, Supported s v ∧ c ≤ v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨univ.image (fun j => (Pi.single j 1 : J → ℝ)), ?_, ?_⟩
    · intro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      refine ⟨fun k => ?_, fun v _ hv => ?_⟩
      · by_cases h : k = j <;> simp [Pi.single_apply, h]
      · rw [single_dotProduct, hv j (by simp), mul_zero]
    · intro c hc
      refine ⟨0, V.zero_mem, fun _ _ => rfl, fun j => ?_⟩
      have hj := hc _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
      rwa [single_dotProduct, one_mul] at hj
  | @insert j s _ ih =>
    obtain ⟨T, hT, solve⟩ := ih
    have extend {u : J → ℝ} (hu : Supported s u) : Supported (insert j s) u :=
      fun k hk => hu k (fun h => hk (mem_insert_of_mem h))
    by_cases pivot : ∃ v ∈ V, Supported (insert j s) v ∧ v j ≠ 0
    · obtain ⟨v, hv, hvS, hvj⟩ := pivot
      let g := fun x => x ⬝ᵥ v
      let pair := fun z : (J → ℝ) × (J → ℝ) => g z.1 • z.2 - g z.2 • z.1
      let pairs := (T.filter fun x => 0 < g x) ×ˢ (T.filter fun x => g x < 0)
      let U := (T.filter fun x => g x = 0) ∪ pairs.image pair
      have valid (x : J → ℝ) (hx : x ∈ U) :
          (∀ k, 0 ≤ x k) ∧ g x = 0 ∧ ∀ u ∈ V, Supported s u → x ⬝ᵥ u = 0 := by
        rcases mem_union.mp hx with hz | hp
        · obtain ⟨h, he⟩ := mem_filter.mp hz
          exact ⟨(hT x h).1, he, (hT x h).2⟩
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hp
        obtain ⟨ha, hb⟩ := mem_product.mp hab
        obtain ⟨haT, hap⟩ := mem_filter.mp ha
        obtain ⟨hbT, hbn⟩ := mem_filter.mp hb
        refine ⟨fun k => ?_, ?_, fun u hu hus => ?_⟩
        · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hbn.le
            ((hT a haT).1 k)).trans (mul_nonneg hap.le ((hT b hbT).1 k)))
        · simp only [pair, g, sub_dotProduct, smul_dotProduct, smul_eq_mul, mul_comm, sub_self]
        · simp only [pair, sub_dotProduct, smul_dotProduct, (hT a haT).2 u hu hus,
            (hT b hbT).2 u hu hus, smul_zero, sub_self]
      refine ⟨U, fun x hx => ⟨(valid x hx).1, ?_⟩, ?_⟩
      · intro u hu hus
        let r := u j / v j
        have hs : Supported s (u - r • v) := by
          intro k hk
          by_cases hkj : k = j
          · rw [hkj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hvj, sub_self]
          have hn : k ∉ insert j s := by simp [hkj, hk]
          rw [Pi.sub_apply, Pi.smul_apply, hus k hn, hvS k hn, smul_zero, sub_self]
        have h := (valid x hx).2.2 _ (V.sub_mem hu (V.smul_mem r hv)) hs
        have h0 : x ⬝ᵥ v = 0 := (valid x hx).2.1
        rwa [dotProduct_sub, dotProduct_smul, h0, smul_zero, sub_zero] at h
      · intro c hc
        have hp (x) (hx : x ∈ T) (y) (hy : y ∈ T) (hxp : 0 < g x) (hyn : g y < 0) :
            g x * (y ⬝ᵥ c) ≤ g y * (x ⬝ᵥ c) := by
          have hxy : (x, y) ∈ pairs := mem_product.mpr
            ⟨mem_filter.mpr ⟨hx, hxp⟩, mem_filter.mpr ⟨hy, hyn⟩⟩
          have h := hc (pair (x, y)) (mem_union_right _ (mem_image_of_mem pair hxy))
          simpa only [pair, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_nonpos] using h
        obtain ⟨r, hr⟩ := interval T (fun x => x ⬝ᵥ c) g
          (fun x hx hz => hc x (mem_union_left _ (mem_filter.mpr ⟨hx, hz⟩))) hp
        obtain ⟨u, hu, hus, hle⟩ := solve (c - r • v) (fun x hx => by
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonpos]
          exact hr x hx)
        refine ⟨u + r • v, V.add_mem hu (V.smul_mem r hv), ?_,
          fun k => sub_le_iff_le_add.mp (hle k)⟩
        intro k hk
        rw [Pi.add_apply, Pi.smul_apply, extend hus k hk, hvS k hk, smul_zero, zero_add]
    · refine ⟨T, fun x hx => ⟨(hT x hx).1, ?_⟩, ?_⟩
      · intro v hv hvs
        apply (hT x hx).2 v hv
        intro k hk
        by_cases hkj : k = j
        · rw [hkj]
          exact of_not_not fun hn => pivot ⟨v, hv, hvs, hn⟩
        exact hvs k (by simp [hkj, hk])
      · intro c hc
        obtain ⟨u, hu, hus, hle⟩ := solve c hc
        exact ⟨u, hu, extend hus, hle⟩

theorem finite_tests (V : Submodule ℝ (J → ℝ)) :
    ∃ T : Finset (J → ℝ),
      (∀ x ∈ T, (∀ j, 0 ≤ x j) ∧ ∀ v ∈ V, x ⬝ᵥ v = 0) ∧
      ∀ c, (∀ x ∈ T, x ⬝ᵥ c ≤ 0) → ∃ v ∈ V, c ≤ v := by
  obtain ⟨T, ht, hs⟩ := tests_aux V univ
  refine ⟨T, fun x hx => ⟨(ht x hx).1, fun v hv => (ht x hx).2 v hv
    (fun j hj => False.elim (hj (mem_univ j)))⟩, ?_⟩
  intro c hc
  obtain ⟨v, hv, _, h⟩ := hs c hc
  exact ⟨v, hv, h⟩

/-- Free variables generate V. Coordinate none records minus the objective,
and some j records the left side of inequality j. An attained upper bound
is matched by nonnegative weights cancelling all the free variables. -/
theorem match_bound (V : Submodule ℝ (Option J → ℝ)) (c : J → ℝ) (M : ℝ)
    (feas : ∃ v ∈ V, ∀ j, c j ≤ v (some j))
    (cap : ∀ v ∈ V, (∀ j, c j ≤ v (some j)) → v none ≤ M) :
    ∃ v ∈ V, (∀ j, c j ≤ v (some j)) ∧
      ∃ x : Option J → ℝ, (∀ j, 0 ≤ x j) ∧ x none = 1 ∧
        (∀ u ∈ V, x ⬝ᵥ u = 0) ∧ (∑ j, x (some j) * c j) = -v none := by
  classical
  obtain ⟨T, ht, hs⟩ := finite_tests V
  let f := fun x : Option J → ℝ => ∑ j, x (some j) * c j
  have hz (x) (hx : x ∈ T) (h : x none = 0) : f x ≤ 0 := by
    obtain ⟨v, hv, hc⟩ := feas
    have he := (ht x hx).2 v hv
    rw [dotProduct, Fintype.sum_option, h, zero_mul, zero_add] at he
    exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j)
      ((ht x hx).1 (some j))).trans he.le
  have solve (r : ℝ) (hr : ∀ x ∈ T, 0 < x none → f x / x none ≤ r) :
      ∃ v ∈ V, (∀ j, c j ≤ v (some j)) ∧ -r ≤ v none := by
    obtain ⟨v, hv, h⟩ := hs (fun j => j.elim (-r) c) (fun x hx => by
      rw [dotProduct, Fintype.sum_option]
      change x none * (-r) + f x ≤ 0
      rw [mul_neg, add_comm, ← sub_eq_add_neg, sub_nonpos, mul_comm]
      rcases ((ht x hx).1 none).eq_or_lt with h | h
      · rw [← h, mul_zero]
        exact hz x hx h.symm
      exact (div_le_iff h).mp (hr x hx h))
    exact ⟨v, hv, fun j => h (some j), h none⟩
  let P := T.filter fun x => 0 < x none
  have pos : P.Nonempty := by
    by_contra hn
    obtain ⟨v, hv, hc, h⟩ := solve (-(M+1)) fun x hx hp =>
      False.elim (hn ⟨x, mem_filter.mpr ⟨hx, hp⟩⟩)
    rw [neg_neg] at h
    exact (lt_add_one M).not_le (h.trans (cap v hv hc))
  obtain ⟨x, hx, hmax⟩ := exists_max_image P (fun x => f x / x none) pos
  obtain ⟨hxt, hxp⟩ := mem_filter.mp hx
  obtain ⟨v, hv, hc, h⟩ := solve (f x / x none)
    fun y hy hp => hmax y (mem_filter.mpr ⟨hy, hp⟩)
  have hxv := (ht x hxt).2 v hv
  rw [dotProduct, Fintype.sum_option] at hxv
  have he : f x / x none = -v none := by
    apply le_antisymm _ (neg_le.mp h)
    rw [add_comm, ← eq_neg_iff_add_eq_zero] at hxv
    rw [div_le_iff hxp, neg_mul, mul_comm, ← hxv]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) ((ht x hxt).1 (some j))
  refine ⟨v, hv, hc, (x none)⁻¹ • x, fun j =>
    mul_nonneg (inv_nonneg.mpr hxp.le) ((ht x hxt).1 j), ?_, ?_, ?_⟩
  · exact inv_mul_cancel hxp.ne'
  · intro u hu
    rw [smul_dotProduct, (ht x hxt).2 u hu, smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [← he, div_eq_inv_mul]

end FiniteLP

/-!
## Instantiate elimination with the passive inequalities

The three kinds of coordinates are indexed by residual mass, supply slack
and common unread mass respectively. The subspace contains all signed H and
lam satisfying the contrast equations. Signs enter through the inequalities.
-/

namespace Encoding

abbrev Index (I S Y : Type*) := (I × Y × S) ⊕ S ⊕ (S × Y)

def rhs : Index I S Y → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr _) => 1

def lhs (d : Cert I S Y) : Index I S Y → ℝ
  | .inl (i, y, s) => d.H i y s
  | .inr (.inl s) => d.lam s
  | .inr (.inr (s, y)) => d.lam s + ∑ i, d.H i y s

def pack (t : Task I S Y) (d : Cert I S Y) (j : Option (Index I S Y)) : ℝ :=
  j.elim (-bound t d) (lhs d)

theorem dual_iff : Dual E b d ↔ Contrasts E b d ∧ ∀ j, rhs j ≤ lhs d j := by
  constructor
  · intro h
    refine ⟨h.contrasts, ?_⟩
    rintro (⟨i,y,s⟩ | s | ⟨s,y⟩)
    · exact h.residual i y s
    · exact h.capacity s
    · exact h.covers s y
  · rintro ⟨hc,h⟩
    exact ⟨fun i y s => h (.inl (i,y,s)), fun s => h (.inr (.inl s)),
      fun s y => h (.inr (.inr (s,y))), hc⟩

def space (t : Task I S Y) (E : Matrix S Z ℝ) (b : Y) :
    Submodule ℝ (Option (Index I S Y) → ℝ) where
  carrier := {v | ∃ d, Contrasts E b d ∧ pack t d = v}
  zero_mem' := by
    refine ⟨⟨0, 0⟩, fun _ _ _ => ⟨0, by simp⟩, ?_⟩
    funext j
    rcases j with _ | (⟨i,y,s⟩ | s | ⟨s,y⟩) <;> simp [pack, lhs, bound]
  add_mem' := by
    rintro _ _ ⟨d, hd, rfl⟩ ⟨e, he, rfl⟩
    refine ⟨⟨d.H + e.H, d.lam + e.lam⟩, ?_, ?_⟩
    · intro i y hy
      obtain ⟨v, hv⟩ := hd i y hy
      obtain ⟨w, hw⟩ := he i y hy
      exact ⟨v+w, by simp only [mulVec_add, hv, hw, Pi.add_apply, add_sub_add_comm]⟩
    · funext j
      rcases j with _ | (⟨i,y,s⟩ | s | ⟨s,y⟩) <;>
        simp [pack, lhs, bound, mul_add, Finset.sum_add_distrib] <;> ring1
  smul_mem' := by
    rintro r _ ⟨d, hd, rfl⟩
    refine ⟨⟨r • d.H, r • d.lam⟩, ?_, ?_⟩
    · intro i y hy
      obtain ⟨v, hv⟩ := hd i y hy
      exact ⟨r • v, by simp only [mulVec_smul, hv, smul_sub, Pi.smul_apply]⟩
    · funext j
      rcases j with _ | (⟨i,y,s⟩ | s | ⟨s,y⟩) <;>
        simp [pack, lhs, bound, mul_add, Finset.mul_sum, mul_left_comm r]

variable {x : Option (Index I S Y) → ℝ}

def unpack (x : Option (Index I S Y) → ℝ) : Plan I S Y where
  B i y s := x (some (.inl (i,y,s))) + x (some (.inr (.inr (s,y))))
  g s y := x (some (.inr (.inr (s,y))))

def supplyTotal (x : Option (Index I S Y) → ℝ) (s : S) : ℝ :=
  x (some (.inr (.inl s))) + ∑ y, (unpack x).g s y

theorem unpack_saving :
    (∑ j, x (some j) * rhs j) = saving (unpack x) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, rhs, saving, unpack]

theorem balance (h1 : x none = 1) (hx : ∀ u ∈ space t E b, x ⬝ᵥ u = 0)
    (hd : Contrasts E b d) :
    (∑ i, ∑ y, ∑ s, departure t (unpack x) i y s * d.H i y s) +
      (∑ s, (supplyTotal x s - t.c s) * d.lam s) = 0 := by
  have he := hx (pack t d) ⟨d, hd, rfl⟩
  simp only [dotProduct, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
    pack, Option.elim, lhs, h1, one_mul, bound, mul_add, Finset.sum_add_distrib] at he
  have hg := regroup (p := unpack x) (d := d)
  unfold unpack at hg
  simp only at hg
  simp only [departure, supplyTotal, unpack, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_mul]
  rw [hg]
  rw [← he]
  ring1

/-- Isolate each original equality by testing the balance on free multipliers. -/
theorem unpack_primal (hq : ∀ i, ∑ y, t.q i y = 1)
    (hn : ∀ j, 0 ≤ x j) (h1 : x none = 1) (hx : ∀ u ∈ space t E b, x ⬝ᵥ u = 0) :
    Primal t E (unpack x) := by
  classical
  refine ⟨fun s y => hn _, fun i y s => le_add_of_nonneg_left (hn _), ?_, ?_, ?_⟩
  · intro s₀
    let d : Cert I S Y := ⟨0, fun s => if s = s₀ then 1 else 0⟩
    have hd : Contrasts E b d := fun _ _ _ => ⟨0, by simp [d]⟩
    have he := balance h1 hx hd
    simp [d, mul_ite, sub_eq_zero] at he
    rw [← he]
    exact le_add_of_nonneg_left (hn _)
  · intro i₀ s₀
    let d : Cert I S Y :=
      ⟨fun i _ s => if s = s₀ then (if i = i₀ then 1 else 0) else 0, 0⟩
    have hd : Contrasts E b d := fun _ _ _ => ⟨0, by simp [d]⟩
    have he := balance h1 hx hd
    simp [d, mul_ite, Finset.sum_ite_irrel] at he
    simpa only [departure, Finset.sum_sub_distrib, ← Finset.mul_sum, hq i₀, mul_one,
      sub_eq_zero] using he
  · intro i₀ y₀
    funext z
    let v : I → Y → Z → ℝ := fun i y =>
      if y = y₀ then (if i = i₀ then Pi.single z 1 else 0) else 0
    let d : Cert I S Y := ⟨fun i y => E *ᵥ v i y, 0⟩
    have hd : Contrasts E b d :=
      contrasts_iff_multipliers.mpr ⟨0, v, by simp [d]⟩
    have he := balance h1 hx hd
    simp [d, v, apply_ite (fun w => E *ᵥ w), Matrix.mulVec_single, ite_apply,
      mul_ite, Finset.sum_ite_irrel] at he
    exact he

end Encoding

/-- Independent allocation witnesses feasibility. No division by a mass occurs. -/
theorem independent_feasible (hm : ∀ i s, 0 ≤ t.m i s) (hc : ∀ s, 0 ≤ t.c s)
    (hn : ∀ i y, 0 ≤ t.q i y) (hq : ∀ i, ∑ y, t.q i y = 1) (E : Matrix S Z ℝ) :
    ∃ p, Primal t E p := by
  refine ⟨⟨fun i y s => t.m i s * t.q i y, 0⟩, fun _ _ => le_rfl,
    fun i y s => mul_nonneg (hm i s) (hn i y), ?_, ?_, ?_⟩
  · intro s
    simpa using hc s
  · intro i s
    simp [← Finset.mul_sum, hq i]
  · intro i y
    unfold departure
    simp only [sub_self]
    exact zero_vecMul E

theorem trivial_dual (E : Matrix S Z ℝ) (b : Y) :
    Dual E b (⟨0, fun _ => 1⟩ : Cert I S Y) := by
  refine ⟨fun _ _ _ => le_rfl, fun _ => zero_le_one, ?_, ?_⟩
  · intro s y
    simp
  · exact fun _ _ _ => ⟨0, by simp⟩

open Encoding in
/-- Attainment and equality for the actual passive programs (4) and (5). -/
theorem strong_duality (hq : ∀ i, ∑ y, t.q i y = 1)
    (feas : ∃ p, Primal t E p) (b : Y) :
    ∃ p d, Primal t E p ∧ Dual E b d ∧ saving p = bound t d := by
  obtain ⟨p₀, hp₀⟩ := feas
  have start : ∃ v ∈ space t E b, ∀ j, rhs j ≤ v (some j) := by
    have hd := dual_iff.mp (trivial_dual (I := I) E b)
    exact ⟨_, ⟨_, hd.1, rfl⟩, hd.2⟩
  have cap : ∀ v ∈ space t E b, (∀ j, rhs j ≤ v (some j)) → v none ≤ -saving p₀ := by
    rintro _ ⟨d, hd, rfl⟩ hf
    exact neg_le_neg (weak_duality hp₀ (dual_iff.mpr ⟨hd, hf⟩) hq)
  obtain ⟨_, ⟨d, hd, rfl⟩, hf, x, hn, h1, hx, he⟩ :=
    FiniteLP.match_bound (space t E b) rhs (-saving p₀) start cap
  refine ⟨unpack x, d, unpack_primal hq hn h1 hx, dual_iff.mpr ⟨hd, hf⟩, ?_⟩
  rw [← unpack_saving, he]
  exact neg_neg _

def Maximizes (t : Task I S Y) (E : Matrix S Z ℝ) (p : Plan I S Y) : Prop :=
  Primal t E p ∧ ∀ p', Primal t E p' → saving p' ≤ saving p

def Minimizes (t : Task I S Y) (E : Matrix S Z ℝ) (b : Y) (d : Cert I S Y) : Prop :=
  Dual E b d ∧ ∀ d', Dual E b d' → bound t d ≤ bound t d'

theorem optimal_of_tight (hq : ∀ i, ∑ y, t.q i y = 1) (hp : Primal t E p)
    (hd : Dual E b d) (he : saving p = bound t d) :
    Maximizes t E p ∧ Minimizes t E b d :=
  ⟨⟨hp, fun _ hp' => (weak_duality hp' hd hq).trans he.ge⟩,
   ⟨hd, fun _ hd' => he.ge.trans (weak_duality hp hd' hq)⟩⟩

theorem optimal_eq (hq : ∀ i, ∑ y, t.q i y = 1) (hp : Maximizes t E p)
    (hd : Minimizes t E b d) : saving p = bound t d := by
  obtain ⟨p', d', hp', hd', he⟩ := strong_duality hq ⟨p, hp.1⟩ b
  exact le_antisymm (weak_duality hp.1 hd.1 hq) ((hd.2 d' hd').trans (he.ge.trans (hp.2 p' hp')))

/-- Optima may be chosen independently. -/
theorem optimal_complementary (hq : ∀ i, ∑ y, t.q i y = 1) (hp : Maximizes t E p)
    (hd : Minimizes t E b d) : Complementary t p d :=
  (tight_iff hp.1 hd.1 hq).mp (optimal_eq hq hp hd)

theorem optimal_iff_complementary (hq : ∀ i, ∑ y, t.q i y = 1) (hp : Primal t E p)
    (hd : Dual E b d) :
    Maximizes t E p ∧ Minimizes t E b d ↔ Complementary t p d :=
  ⟨fun h => optimal_complementary hq h.1 h.2,
   fun h => optimal_of_tight hq hp hd ((tight_iff hp hd hq).mpr h)⟩

section Postprocessing

variable (K : Matrix Z W ℝ)

/-- Only the linear factorization is needed for these implications. -/
theorem Primal.post (hp : Primal t E p) : Primal t (E * K) p := by
  refine ⟨hp.unread, hp.fits, hp.supply, hp.rows, fun i y => ?_⟩
  rw [← vecMul_vecMul, hp.reports i y, zero_vecMul]

theorem InCol.pull (h : S → ℝ) (hh : InCol (E * K) h) : InCol E h := by
  obtain ⟨v, rfl⟩ := hh
  exact ⟨K *ᵥ v, mulVec_mulVec v E K⟩

theorem Dual.pull (hd : Dual (E * K) b d) : Dual E b d :=
  ⟨hd.residual, hd.capacity, hd.covers, fun i y hy => InCol.pull K _ (hd.contrasts i y hy)⟩

theorem Dual.retain (hd : Dual E b d) (hc : Contrasts (E * K) b d) :
    Dual (E * K) b d := ⟨hd.residual, hd.capacity, hd.covers, hc⟩

/-- Retention keeps the original plan and the selected certificate optimal. -/
theorem retain_optima (hq : ∀ i, ∑ y, t.q i y = 1) (hp : Maximizes t E p)
    (hd : Minimizes t E b d) (hc : Contrasts (E * K) b d) :
    Maximizes t (E * K) p ∧ Minimizes t (E * K) b d :=
  optimal_of_tight hq (hp.1.post K) (hd.1.retain K hc) (optimal_eq hq hp hd)

/-- A price is an attained minimum of new-read cost over feasible tables. -/
def IsPrice (t : Task I S Y) (E : Matrix S Z ℝ) (r : ℝ) : Prop :=
  ∃ p, Primal t E p ∧ cost t p = r ∧ ∀ p', Primal t E p' → r ≤ cost t p'

theorem price_iff {r : ℝ} :
    IsPrice t E r ↔ ∃ p, Maximizes t E p ∧ cost t p = r := by
  constructor
  · rintro ⟨p, hp, rfl, hm⟩
    exact ⟨p, ⟨hp, fun p' hp' => (sub_le_sub_iff_left _).mp (hm p' hp')⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp.1, rfl, fun p' hp' => sub_le_sub_left (hp.2 p' hp') _⟩

theorem price_exists (hq : ∀ i, ∑ y, t.q i y = 1) (feas : ∃ p, Primal t E p)
    (b : Y) : ∃ r, IsPrice t E r := by
  obtain ⟨p, d, hp, hd, he⟩ := strong_duality hq feas b
  exact ⟨cost t p, price_iff.mpr ⟨p, (optimal_of_tight hq hp hd he).1, rfl⟩⟩

theorem price_mono {r r' : ℝ} (hr : IsPrice t E r) (hr' : IsPrice t (E * K) r') :
    r' ≤ r := by
  obtain ⟨p, hp, rfl, _⟩ := hr
  obtain ⟨_, _, _, h⟩ := hr'
  exact h p (hp.post K)

/-- The criterion asks for the contrasts of one minimizing dual. -/
theorem price_preserved_iff {r : ℝ} (b : Y) (hq : ∀ i, ∑ y, t.q i y = 1)
    (hr : IsPrice t E r) :
    IsPrice t (E * K) r ↔ ∃ d, Minimizes t E b d ∧ Contrasts (E * K) b d := by
  obtain ⟨p, hp, rfl⟩ := price_iff.mp hr
  constructor
  · intro h
    obtain ⟨_, _, _, hmin⟩ := h
    have hp' : Maximizes t (E * K) p :=
      ⟨hp.1.post K, fun p' hp' => (sub_le_sub_iff_left _).mp (hmin p' hp')⟩
    obtain ⟨q, d, hq', hd, he⟩ := strong_duality hq ⟨p, hp'.1⟩ b
    have eq := optimal_eq hq hp' (optimal_of_tight hq hq' hd he).2
    exact ⟨d, (optimal_of_tight hq hp.1 (hd.pull K) eq).2, hd.contrasts⟩
  · rintro ⟨d, hd, hc⟩
    exact price_iff.mpr ⟨p, (retain_optima K hq hp hd hc).1, rfl⟩

end Postprocessing

section EliminateUnread

variable [Nonempty I] {B : I → Y → S → ℝ}

/-- Chapter 5 (2) involves only B. Neither Rows nor Reports reads g. -/
def Allocation (t : Task I S Y) (E : Matrix S Z ℝ) (B : I → Y → S → ℝ) : Prop :=
  (∀ i y s, 0 ≤ B i y s) ∧ Rows t ⟨B, 0⟩ ∧ Reports t E ⟨B, 0⟩

def common (B : I → Y → S → ℝ) (s : S) (y : Y) : ℝ :=
  univ.inf' univ_nonempty (fun i => B i y s)

def envelope (t : Task I S Y) (B : I → Y → S → ℝ) : ℝ :=
  ∑ s, min (t.c s) (∑ y, common B s y)

theorem saving_le_envelope (hp : Primal t E p) :
    Allocation t E p.B ∧ saving p ≤ envelope t p.B := by
  refine ⟨⟨fun i y s => (hp.unread s y).trans (hp.fits i y s), hp.rows, hp.reports⟩,
    sum_le_sum fun s _ => le_min (hp.supply s) (sum_le_sum fun y _ => ?_)⟩
  exact Finset.le_inf' _ _ fun i _ => hp.fits i y s

/-- Scale the column minima only when their sum strictly exceeds supply. -/
theorem attain_envelope (hc : ∀ s, 0 ≤ t.c s) (hB : Allocation t E B) :
    ∃ g, Primal t E ⟨B, g⟩ ∧ saving (⟨B, g⟩ : Plan I S Y) = envelope t B := by
  let a := fun s => ∑ y, common B s y
  let r := fun s => if t.c s < a s then t.c s / a s else 1
  have h (s) : 0 ≤ r s ∧ r s ≤ 1 ∧ r s * a s = min (t.c s) (a s) := by
    by_cases hs : t.c s < a s
    · have ha := (hc s).trans_lt hs
      simp only [r, if_pos hs, min_eq_left hs.le]
      exact ⟨div_nonneg (hc s) ha.le, (div_le_one ha).mpr hs.le, div_mul_cancel₀ _ ha.ne'⟩
    · simp [r, hs, min_eq_right (le_of_not_gt hs)]
  let g := fun s y => r s * common B s y
  have hg (s) : ∑ y, g s y = min (t.c s) (a s) := by
    dsimp only [g]
    rw [← Finset.mul_sum]
    exact (h s).2.2
  have hn (s y) : 0 ≤ common B s y := Finset.le_inf' _ _ fun i _ => hB.1 i y s
  refine ⟨g, ⟨fun s y => mul_nonneg (h s).1 (hn s y), fun i y s => ?_,
    fun s => (hg s).le.trans (min_le_left _ _), hB.2.1, hB.2.2⟩, ?_⟩
  · exact (mul_le_of_le_one_left (hn s y) (h s).2.1).trans
      (Finset.inf'_le (fun j => B j y s) (mem_univ i))
  · exact Finset.sum_congr rfl fun s _ => hg s

/-- Chapter 5 (3), with the maximum expressed by its witness and universal bound. -/
theorem price_iff_envelope {r : ℝ} (hc : ∀ s, 0 ≤ t.c s) :
    IsPrice t E r ↔ ∃ B, Allocation t E B ∧ (∑ s, t.c s) - envelope t B = r ∧
      ∀ B', Allocation t E B' → envelope t B' ≤ envelope t B := by
  rw [price_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hB, hle⟩ := saving_le_envelope hp.1
    have hm (A) (ha : Allocation t E A) : envelope t A ≤ saving p := by
      obtain ⟨g, hg, he⟩ := attain_envelope hc ha
      exact he.ge.trans (hp.2 _ hg)
    exact ⟨p.B, hB, congrArg ((∑ s, t.c s) - ·) (le_antisymm (hm p.B hB) hle),
      fun A ha => (hm A ha).trans hle⟩
  · rintro ⟨A, ha, rfl, hm⟩
    obtain ⟨g, hg, he⟩ := attain_envelope hc ha
    refine ⟨⟨A, g⟩, ⟨hg, fun p hp => ?_⟩, by rw [cost, he]⟩
    obtain ⟨hb, hle⟩ := saving_le_envelope hp
    exact hle.trans ((hm _ hb).trans he.ge)

end EliminateUnread

/-- Requiring entire columns to lie in the image also bounds allocations
that violate the row equations. This is a strictly different relaxation. -/
theorem full_column_bound (hd : Dual E b d) (hf : ∀ i y, InCol E (d.H i y))
    (he : Reports t E p) (hn : ∀ s y, 0 ≤ p.g s y)
    (hu : ∀ i y s, p.g s y ≤ p.B i y s) (hl : ∀ s, ∑ y, p.g s y ≤ t.c s) :
    saving p ≤ bound t d := by
  calc
    _ ≤ ∑ s, ∑ y, p.g s y * (d.lam s + ∑ i, d.H i y s) :=
      sum_le_sum fun s _ => sum_le_sum fun y _ =>
        le_mul_of_one_le_right (hn s y) (hd.covers s y)
    _ = (∑ i, ∑ y, ∑ s, p.g s y * d.H i y s) +
        ∑ s, (∑ y, p.g s y) * d.lam s := by
      rw [regroup, add_comm]
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ bound t d := by
      refine add_le_add (sum_le_sum fun i _ => sum_le_sum fun y _ => ?_)
        (sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hl s) (hd.capacity s))
      have h := null_pairing (he i y) (hf i y)
      simp only [dotProduct, departure, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at h
      rw [← h]
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hu i y s) (hd.residual i y s)

/-! ## A strictly positive three-state example -/

namespace ThreeStates

abbrev State := Option Bool

/-- In order left, middle, right. -/
def row (l m r : ℝ) : State → ℝ
  | some false => l
  | none => m
  | some true => r

def task : Task Bool State Bool where
  m _ := row (24/60) (24/60) (12/60)
  q i y := if i = y then 1/3 else 2/3
  c := row (23/60) (2/60) (11/60)

def monitor : Matrix State Bool ℝ := Matrix.of fun s z =>
  if z then row (1/4) (1/2) (3/4) s else row (3/4) (1/2) (1/4) s

def plan : Plan Bool State Bool where
  B i y := if i = y then row (11/60) (2/60) (7/60) else row (13/60) (22/60) (5/60)
  g s _ := row (11/60) (1/60) (5/60) s

def cert : Cert Bool State Bool where
  H i y := if i = y then row 1 0 0 else row 0 0 1
  lam := row 0 1 0

/-- Add the same null row to every answer column. The new row sums are wrong. -/
def relaxed : Plan Bool State Bool where
  B i y s := plan.B i y s + row (1/120) (-2/120) (1/120) s
  g s _ := task.c s / 2

theorem normalized (i : Bool) : ∑ y, task.q i y = 1 := by
  cases i <;> norm_num [task, Fintype.sum_bool]

theorem admissible :
    (∀ s, (∀ z, 0 < monitor s z) ∧ ∑ z, monitor s z = 1) ∧
    (∀ i, (∀ y, 0 < task.q i y) ∧ ∑ y, task.q i y = 1) ∧
    (∀ i, (∑ s, task.m i s) = 1 ∧ ∀ s, 0 < task.c s ∧ task.c s < task.m i s) := by
  refine ⟨fun s => ?_, fun i => ⟨fun y => ?_, normalized i⟩, fun i => ⟨?_, fun s => ?_⟩⟩
  · rcases s with _ | (_ | _) <;>
      norm_num [monitor, row, Fintype.sum_bool, Bool.forall_bool]
  · cases i <;> cases y <;> norm_num [task]
  · norm_num [task, row, Fintype.sum_option, Fintype.sum_bool]
  · rcases s with _ | (_ | _) <;> norm_num [task, row]

theorem feasible : Primal task monitor plan := by
  refine ⟨fun s y => ?_, fun i y s => ?_, fun s => ?_, fun i s => ?_, ?_⟩
  · rcases s with _ | (_ | _) <;> norm_num [plan, row]
  · cases i <;> cases y <;> rcases s with _ | (_ | _) <;> norm_num [plan, row]
  · rcases s with _ | (_ | _) <;> norm_num [task, plan, row, Fintype.sum_bool]
  · cases i <;> rcases s with _ | (_ | _) <;> norm_num [task, plan, row, Fintype.sum_bool]
  · rw [reports_iff]
    intro i y z
    cases i <;> cases y <;> cases z <;>
      norm_num [task, plan, monitor, row, Fintype.sum_option, Fintype.sum_bool]

theorem certificate : Dual monitor false cert := by
  refine ⟨fun i y s => ?_, fun s => ?_, fun s y => ?_, ?_⟩
  · cases i <;> cases y <;> rcases s with _ | (_ | _) <;> norm_num [cert, row]
  · rcases s with _ | (_ | _) <;> norm_num [cert, row]
  · cases y <;> rcases s with _ | (_ | _) <;> norm_num [cert, row, Fintype.sum_bool]
  · intro i y hy
    cases y
    · exact (hy rfl).elim
    refine ⟨fun z => if i = z then -2 else 2, ?_⟩
    funext s
    cases i <;> rcases s with _ | (_ | _) <;>
      norm_num [monitor, cert, row, mulVec, dotProduct, Fintype.sum_bool]

theorem actual_price : IsPrice task monitor (1/30) := by
  have he : saving plan = bound task cert := by
    norm_num [task, plan, cert, row, saving, bound, Fintype.sum_option, Fintype.sum_bool]
  refine price_iff.mpr ⟨plan, (optimal_of_tight normalized feasible certificate he).1, ?_⟩
  norm_num [task, plan, row, cost, saving, Fintype.sum_option, Fintype.sum_bool]

theorem wrong_rows : ¬ Rows task relaxed := by
  intro h
  have he := h false none
  norm_num [relaxed, task, plan, row, Fintype.sum_bool] at he

/-- The strengthened column requirement can certify at most zero new reads. -/
theorem full_columns_fail {d : Cert Bool State Bool} (hd : Dual monitor false d)
    (hf : ∀ i y, InCol monitor (d.H i y)) : lowerCost task d ≤ 0 := by
  have he : Reports task monitor relaxed := by
    rw [reports_iff]
    intro i y z
    cases i <;> cases y <;> cases z <;>
      norm_num [relaxed, task, plan, monitor, row, Fintype.sum_option, Fintype.sum_bool]
  have hn (s y) : 0 ≤ relaxed.g s y := by
    rcases s with _ | (_ | _) <;> norm_num [relaxed, task, row]
  have hu (i y s) : relaxed.g s y ≤ relaxed.B i y s := by
    cases i <;> cases y <;> rcases s with _ | (_ | _) <;>
      norm_num [relaxed, task, plan, row]
  have hl (s) : ∑ y, relaxed.g s y = task.c s := by
    simp only [Fintype.sum_bool, relaxed]
    ring1
  rw [lowerCost, sub_nonpos]
  have h := full_column_bound hd hf he hn hu (fun s => (hl s).le)
  simpa only [saving, hl] using h

/-- Even the best lower bound under the whole-column restriction is exactly zero. -/
theorem strict_separation :
    IsPrice task monitor (1/30) ∧ (0 : ℝ) < 1/30 ∧
    (∃ d : Cert Bool State Bool, Dual monitor false d ∧
      (∀ i y, InCol monitor (d.H i y)) ∧ lowerCost task d = 0) ∧
    ∀ d : Cert Bool State Bool, Dual monitor false d →
      (∀ i y, InCol monitor (d.H i y)) → lowerCost task d ≤ 0 := by
  refine ⟨actual_price, by norm_num, ⟨_, trivial_dual monitor false, ?_, ?_⟩,
    fun _ hd hf => full_columns_fail hd hf⟩
  · exact fun _ _ => ⟨0, mulVec_zero _⟩
  · simp [lowerCost, bound]

end ThreeStates

#print axioms reports_iff
#print axioms contrasts_iff_multipliers
#print axioms cancellation
#print axioms replace_independent
#print axioms gap
#print axioms cost_gap
#print axioms losses_nonneg
#print axioms weak_duality
#print axioms tight_iff
#print axioms cost_tight_iff
#print axioms FiniteLP.finite_tests
#print axioms FiniteLP.match_bound
#print axioms Encoding.unpack_primal
#print axioms independent_feasible
#print axioms strong_duality
#print axioms optimal_eq
#print axioms optimal_complementary
#print axioms optimal_iff_complementary
#print axioms Primal.post
#print axioms Dual.pull
#print axioms retain_optima
#print axioms price_exists
#print axioms price_mono
#print axioms price_preserved_iff
#print axioms price_iff_envelope
#print axioms full_column_bound
#print axioms ThreeStates.admissible
#print axioms ThreeStates.wrong_rows
#print axioms ThreeStates.strict_separation

end ContrastLP
