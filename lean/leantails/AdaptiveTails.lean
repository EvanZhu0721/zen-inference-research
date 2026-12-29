import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The slope implication and upper tails

This file checks statements (2) and (3) of Theorem A, for one available
prefix at a time. The full quantified statement is `RecordLaw.every_prefix_iff`.
All sums are finite. The ordered indices name distinct likelihood levels.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace AdaptiveTails

variable {ι : Type*} [LinearOrder ι]

/-- A pair of arrays in the cone of (2). Only the ceiling is monotone. -/
structure Slopes (ι : Type*) [LinearOrder ι] where
  c : ι → ℝ
  a : ι → ℝ
  lo : ∀ i, 0 ≤ a i
  hi : ∀ i, a i ≤ c i
  mono : Monotone c

namespace Slopes

theorem nonneg (x : Slopes ι) (i : ι) : 0 ≤ x.c i := (x.lo i).trans (x.hi i)

def mix (x y : Slopes ι) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) : Slopes ι where
  c i := b * x.c i + d * y.c i
  a i := b * x.a i + d * y.a i
  lo i := add_nonneg (mul_nonneg hb (x.lo i)) (mul_nonneg hd (y.lo i))
  hi i := add_le_add (mul_le_mul_of_nonneg_left (x.hi i) hb)
    (mul_le_mul_of_nonneg_left (y.hi i) hd)
  mono := fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left (x.mono h) hb)
    (mul_le_mul_of_nonneg_left (y.mono h) hd)

def flat : Slopes ι where
  c _ := 1
  a _ := 0
  lo _ := le_rfl
  hi _ := zero_le_one
  mono := monotone_const

end Slopes

/-- Subtract the minimum height, charge it to the entire tail and recurse.
The finite set can omit indices of zero probability. -/
theorem monotone_sum_nonneg (s : Finset ι) (w c : ι → ℝ)
    (ht : ∀ j ∈ s, 0 ≤ ∑ i ∈ s.filter (j ≤ ·), w i)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hm : Monotone c) :
    0 ≤ ∑ i ∈ s, w i * c i := by
  induction s using Finset.induction_on_min generalizing c with
  | h0 => simp
  | step a s ha ih =>
    have hnot : a ∉ s := fun h => (ha a h).false
    have hall := ht a (mem_insert_self a s)
    rw [filter_true_of_mem (by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact (ha i hi).le)] at hall
    have hrest : ∀ j ∈ s, 0 ≤ ∑ i ∈ s.filter (j ≤ ·), w i := by
      intro j hj
      have h := ht j (mem_insert_of_mem hj)
      rwa [filter_insert, if_neg (not_le_of_gt (ha j hj))] at h
    have hdiff := ih (fun i => c i - c a) hrest
      (fun i hi => sub_nonneg.mpr (hm (ha i hi).le))
      (fun _ _ hij => sub_le_sub_right (hm hij) _)
    have h := add_nonneg (mul_nonneg hall (hc a (mem_insert_self a s))) hdiff
    simp only [sum_insert hnot, mul_sub, sum_sub_distrib, ← sum_mul] at h ⊢
    linarith only [h]

variable [Fintype ι]

/-- A signed expectation with weights w and likelihoods v. -/
def form (w v : ι → ℝ) (x : Slopes ι) : ℝ :=
  ∑ i, w i * (x.c i - v i * x.a i)

theorem form_mix (w v : ι → ℝ) (x y : Slopes ι)
    {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    form w v (x.mix y hb hd) = b * form w v x + d * form w v y := by
  unfold form
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Slopes.mix]
  ring

/-- The infimum of all upper bounds is feasible. A reversed pair of bounds
would give a feasible mixture with D = 0 and H < 0. -/
theorem multiplier_iff (μ t w v : ι → ℝ) (hμ : 0 < ∑ i, μ i) :
    (∀ x, 0 ≤ form μ t x → 0 ≤ form w v x) ↔
    ∃ k : ℝ, 0 ≤ k ∧ ∀ x, k * form μ t x ≤ form w v x := by
  let D := form μ t
  let H := form w v
  constructor
  · intro h
    let U := {q : ℝ | ∃ x, 0 < D x ∧ q = H x / D x}
    have hu : U.Nonempty := by
      have hd : 0 < D Slopes.flat := by simpa [D, form, Slopes.flat] using hμ
      exact ⟨_, Slopes.flat, hd, rfl⟩
    have hl : ∀ q ∈ U, 0 ≤ q := by
      rintro _ ⟨x, hx, rfl⟩
      exact div_nonneg (h x hx.le) hx.le
    refine ⟨sInf U, le_csInf hu hl, ?_⟩
    intro x
    change sInf U * D x ≤ H x
    rcases lt_trichotomy (D x) 0 with hx | hx | hx
    · apply (div_le_iff_of_neg hx).mp
      apply le_csInf hu
      rintro _ ⟨y, hy, rfl⟩
      have hz : 0 ≤ D (x.mix y hy.le (neg_nonneg.mpr hx.le)) := by
        dsimp only [D]
        rw [form_mix]
        change 0 ≤ D y * D x + -D x * D y
        exact le_of_eq (by ring)
      have hp := h _ hz
      rw [form_mix] at hp
      apply (div_le_iff_of_neg hx).mpr
      rw [div_mul_eq_mul_div]
      apply (div_le_iff hy).mpr
      change H y * D x ≤ H x * D y
      change 0 ≤ D y * H x + -D x * H y at hp
      linarith only [hp]
    · rw [hx, mul_zero]
      exact h x hx.ge
    · exact (le_div_iff hx).mp (csInf_le (show BddBelow U from ⟨0, hl⟩) ⟨x, hx, rfl⟩)
  · rintro ⟨k, hk, h⟩ x hx
    exact (mul_nonneg hk hx).trans (h x)

/-- The summand in (3) before multiplication by the probability. -/
def coefficient (t m L k : ℝ) : ℝ := m - k - t * max (m / L - k) 0

def tail (μ t m : ι → ℝ) (L k : ℝ) (s : ι) : ℝ :=
  ∑ i ∈ univ.filter (s ≤ ·), μ i * coefficient (t i) (m i) L k

/-- Only actual support points index inequalities. A likelihood of zero with
positive probability still indexes an inequality. -/
def Tails (μ t m : ι → ℝ) (L k : ℝ) : Prop :=
  ∀ s, 0 < μ s → 0 ≤ tail μ t m L k s

/-- H at a positive prefix ratio, after grouping by likelihood. -/
def groupedH (μ t m : ι → ℝ) (L : ℝ) : Slopes ι → ℝ :=
  form (fun i => μ i * m i) (fun i => t i / L)

private theorem slack (μ t m : ι → ℝ) (L k : ℝ) (x : Slopes ι) :
    groupedH μ t m L x - k * form μ t x =
      ∑ i, μ i * ((m i - k) * x.c i - t i * ((m i / L - k) * x.a i)) := by
  unfold groupedH form
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [div_eq_mul_inv]
  ring

private def step (s i : ι) : ℝ := if s ≤ i then 1 else 0

/-- A tail ceiling with the minimizing choice of A in each coordinate. -/
private def probe (m : ι → ℝ) (L k : ℝ) (s : ι) : Slopes ι where
  c := step s
  a i := if 0 < m i / L - k then step s i else 0
  lo i := by simp only [step]; split_ifs <;> simp
  hi i := by simp only [step]; split_ifs <;> simp
  mono := by
    intro i j hij
    unfold step
    by_cases hi : s ≤ i
    · simp [hi, hi.trans hij]
    · simp only [if_neg hi]
      split <;> simp

private theorem probe_slack (μ t m : ι → ℝ) (L k : ℝ) (s : ι) :
    groupedH μ t m L (probe m L k s) - k * form μ t (probe m L k s) =
      tail μ t m L k s := by
  rw [slack, tail, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : s ≤ i
  · by_cases hm : 0 < m i / L - k
    · simp only [probe, step, coefficient, if_pos hi, if_pos hm, max_eq_left hm.le, mul_one]
    · simp only [probe, step, coefficient, if_pos hi, if_neg hm,
        max_eq_right (le_of_not_gt hm), mul_zero, mul_one]
  · simp [probe, step, hi]

private theorem drop_null (μ f : ι → ℝ) (s : Finset ι) (hμ : ∀ i, 0 ≤ μ i) :
    ∑ i ∈ s.filter (fun i => 0 < μ i), μ i * f i = ∑ i ∈ s, μ i * f i := by
  apply sum_filter_of_ne
  intro i _ h
  exact lt_of_le_of_ne (hμ i) (fun he => h (by rw [← he, zero_mul]))

/-- The fixed-multiplier test. No independence or strict positivity of the
record weights is used here. -/
theorem fixed_iff (μ t m : ι → ℝ) (L k : ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (ht : ∀ i, 0 ≤ t i) :
    (∀ x, k * form μ t x ≤ groupedH μ t m L x) ↔ Tails μ t m L k := by
  constructor
  · intro h s _
    rw [← probe_slack]
    exact sub_nonneg.mpr (h _)
  · intro h x
    apply sub_nonneg.mp
    rw [slack]
    let f := fun i => coefficient (t i) (m i) L k
    let S := univ.filter (fun i => 0 < μ i)
    have hs : ∀ j ∈ S, 0 ≤ ∑ i ∈ S.filter (j ≤ ·), μ i * f i := by
      intro j hj
      have hp := (mem_filter.mp hj).2
      dsimp only [S]
      rw [filter_comm, drop_null μ f _ hμ]
      exact h j hp
    have hsum := monotone_sum_nonneg S (fun i => μ i * f i) x.c hs
      (fun i _ => x.nonneg i) x.mono
    simp only [mul_assoc] at hsum
    rw [drop_null μ (fun i => f i * x.c i) _ hμ] at hsum
    refine hsum.trans (sum_le_sum ?_)
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hμ i)
    dsimp only [f, coefficient]
    rw [sub_mul, mul_assoc (t i)]
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ (ht i)
    exact mul_le_mul (le_max_left _ _) (x.hi i) (x.lo i) (le_max_right _ _)

/-- A single multiplier works simultaneously for all thresholds. -/
theorem grouped_iff (μ t m : ι → ℝ) (L : ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (ht : ∀ i, 0 ≤ t i) (hp : 0 < ∑ i, μ i) :
    (∀ x, 0 ≤ form μ t x → 0 ≤ groupedH μ t m L x) ↔
    ∃ k : ℝ, 0 ≤ k ∧ Tails μ t m L k := by
  unfold groupedH
  rw [multiplier_iff _ _ _ _ hp]
  exact exists_congr (fun k => and_congr_right (fun _ => fixed_iff μ t m L k hμ ht))

/-- In a padded table the constraints apply only at indices of positive mass. -/
def OnSupport (μ c a : ι → ℝ) : Prop :=
  (∀ i, 0 < μ i → 0 ≤ a i ∧ a i ≤ c i) ∧ MonotoneOn c {i | 0 < μ i}

/-- Fill a gap with the largest preceding support ceiling, or zero if none.
The original values of both arrays away from the support are unrestricted. -/
theorem extend_support {μ c a : ι → ℝ} (h : OnSupport μ c a) :
    ∃ x : Slopes ι, ∀ i, 0 < μ i → x.c i = c i ∧ x.a i = a i := by
  let F := fun i => insert (0 : ℝ) ((univ.filter (fun j => 0 < μ j ∧ j ≤ i)).image c)
  have hn : ∀ i, (F i).Nonempty := fun i => ⟨0, mem_insert_self _ _⟩
  let C := fun i => (F i).max' (hn i)
  have hC : ∀ i, 0 < μ i → C i = c i := by
    intro i hi
    apply le_antisymm
    · apply max'_le
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact (h.1 i hi).1.trans (h.1 i hi).2
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      obtain ⟨_, hj, hji⟩ := mem_filter.mp hj
      exact h.2 hj hi hji
    · exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem c
        (mem_filter.mpr ⟨mem_univ i, hi, le_rfl⟩)))
  have hm : Monotone C := by
    intro i j hij
    apply max'_subset
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_insert_self _ _
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
    obtain ⟨_, hl, hli⟩ := mem_filter.mp hl
    exact mem_insert_of_mem (mem_image_of_mem c (mem_filter.mpr ⟨mem_univ l, hl, hli.trans hij⟩))
  let A := fun i => if 0 < μ i then a i else 0
  have hA : ∀ i, 0 ≤ A i ∧ A i ≤ C i := by
    intro i
    dsimp only [A]
    split
    next hi => rw [hC i hi]; exact h.1 i hi
    · exact ⟨le_rfl, le_max' _ _ (mem_insert_self _ _)⟩
  exact ⟨⟨C, A, fun i => (hA i).1, fun i => (hA i).2, hm⟩,
    fun i hi => ⟨hC i hi, if_pos hi⟩⟩

/-! ## From individual records to likelihood levels -/

/-- `p` is P₀ on the complete records. `atH` marks the event that a record
extends the prefix. `t (bin z)` is T on records of positive P₀ probability.
`r` is the suffix likelihood ratio, even if the prefix ratio L vanishes. -/
structure RecordLaw (Ω ι : Type*) where
  p : Ω → ℝ
  atH : Ω → Bool
  bin : Ω → ι
  t : ι → ℝ
  L : ℝ
  r : Ω → ℝ

namespace RecordLaw
variable {Ω : Type*} [Fintype Ω] (E : RecordLaw Ω ι)

def w (z : Ω) : ℝ := if E.atH z then E.p z else 0

/-- Sufficient probabilistic input to the logical equivalence.
The last inequality allows paid suffix mass outside unread support. -/
structure Valid : Prop where
  prob : ∀ z, 0 ≤ E.p z
  total : ∑ z, E.p z = 1
  sorted : StrictMono E.t
  level : ∀ i, 0 ≤ E.t i
  ratio : 0 ≤ E.L
  factor : ∀ z, 0 < E.w z → E.t (E.bin z) = E.L * E.r z
  mean : ∑ z, E.w z * E.r z ≤ ∑ z, E.w z

def rawD (c a : ι → ℝ) : ℝ :=
  ∑ z, E.p z * (c (E.bin z) - E.t (E.bin z) * a (E.bin z))

def rawH (c a : ι → ℝ) : ℝ :=
  ∑ z, E.w z * (c (E.bin z) - E.r z * a (E.bin z))

def D (x : Slopes ι) : ℝ := E.rawD x.c x.a
def H (x : Slopes ι) : ℝ := E.rawH x.c x.a

def hist (u : Ω → ℝ) (i : ι) : ℝ := ∑ z ∈ univ.filter (fun z => E.bin z = i), u z

def μ : ι → ℝ := E.hist E.p

/-- The placeholder at a null level is immaterial. -/
def m (i : ι) : ℝ := E.hist E.w i / E.μ i

theorem w_bounds (h : E.Valid) (z : Ω) : 0 ≤ E.w z ∧ E.w z ≤ E.p z := by
  unfold w
  split <;> simp [h.prob z]

theorem mass_nonneg (h : E.Valid) (i : ι) : 0 ≤ E.μ i :=
  sum_nonneg (fun z _ => h.prob z)

theorem mass_total (h : E.Valid) : ∑ i, E.μ i = 1 := by
  unfold μ hist
  rw [sum_fiberwise, h.total]

/-- This identity also holds when the denominator vanishes. -/
theorem joint_eq (h : E.Valid) (i : ι) : E.hist E.w i = E.μ i * E.m i := by
  by_cases hi : E.μ i = 0
  · rw [hi, zero_mul]
    apply le_antisymm
    · exact (show E.hist E.w i ≤ E.μ i from
        sum_le_sum (fun z _ => (E.w_bounds h z).2)).trans hi.le
    · exact sum_nonneg (fun z _ => (E.w_bounds h z).1)
  · unfold m
    rw [mul_div_cancel₀ _ hi]

private theorem group_sum (u : Ω → ℝ) (v : ι → ℝ) (x : Slopes ι) :
    ∑ z, u z * (x.c (E.bin z) - v (E.bin z) * x.a (E.bin z)) =
      form (E.hist u) v x := by
  rw [← sum_fiberwise univ E.bin, form]
  apply sum_congr rfl
  intro i _
  rw [hist, sum_mul]
  apply sum_congr rfl
  intro z hz
  rw [(mem_filter.mp hz).2]

theorem D_eq (x : Slopes ι) : E.D x = form E.μ E.t x :=
  E.group_sum E.p E.t x

theorem H_eq (h : E.Valid) (hL : 0 < E.L) (x : Slopes ι) :
    E.H x = groupedH E.μ E.t E.m E.L x := by
  have hj : E.hist E.w = fun i => E.μ i * E.m i := funext (E.joint_eq h)
  unfold groupedH
  rw [← hj, ← group_sum]
  apply sum_congr rfl
  intro z _
  rcases (E.w_bounds h z).1.eq_or_lt with hw | hw
  · rw [← hw, zero_mul, zero_mul]
  · rw [h.factor z hw, mul_div_cancel_left₀ _ hL.ne']

/-- At L = 0, every positive-weight record in h lies in the same bin.
Use only the aggregate bound on r. Individual suffix ratios may exceed one. -/
theorem zero_prefix (h : E.Valid) (hL : E.L = 0) (x : Slopes ι) : 0 ≤ E.H x := by
  by_cases hex : ∃ z, 0 < E.w z
  · obtain ⟨z₀, hz₀⟩ := hex
    let i := E.bin z₀
    have same : ∀ z, 0 < E.w z → E.bin z = i := by
      intro z hz
      apply h.sorted.injective
      dsimp only [i]
      rw [h.factor z hz, h.factor z₀ hz₀, hL, zero_mul, zero_mul]
    have he : E.H x = (∑ z, E.w z) * x.c i - (∑ z, E.w z * E.r z) * x.a i := by
      rw [sum_mul, sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro z _
      rcases (E.w_bounds h z).1.eq_or_lt with hw | hw
      · simp [← hw]
      · rw [same z hw, mul_sub, mul_assoc]
    rw [he]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right h.mean (x.lo i)).trans
      (mul_le_mul_of_nonneg_left (x.hi i) (sum_nonneg fun z _ => (E.w_bounds h z).1)))
  · apply sum_nonneg
    intro z _
    have hw := le_antisymm (le_of_not_gt (fun hz => hex ⟨z, hz⟩)) (E.w_bounds h z).1
    rw [hw, zero_mul]

/-- Theorem A, (2) iff (3), at one prefix. The multiplier precedes the
quantifier over support thresholds in `Tails`. -/
theorem slope_iff_tails (h : E.Valid) :
    (∀ x, 0 ≤ E.D x → 0 ≤ E.H x) ↔
    (0 < E.L → ∃ k : ℝ, 0 ≤ k ∧ Tails E.μ E.t E.m E.L k) := by
  rcases h.ratio.eq_or_lt with hL | hL
  · exact ⟨fun _ hp => False.elim (hp.ne hL), fun _ x _ => E.zero_prefix h hL.symm x⟩
  · simp only [E.D_eq, E.H_eq h hL, hL, true_implies]
    exact grouped_iff E.μ E.t E.m E.L (E.mass_nonneg h) h.level
      (by rw [E.mass_total h]; exact zero_lt_one)

/-- Literal support-only version of (2) iff (3). Even with extra null bins,
the implication quantifies over arrays constrained on the support alone. -/
theorem support_iff_tails (h : E.Valid) :
    (∀ c a, OnSupport E.μ c a → 0 ≤ E.rawD c a → 0 ≤ E.rawH c a) ↔
    (0 < E.L → ∃ k : ℝ, 0 ≤ k ∧ Tails E.μ E.t E.m E.L k) := by
  rw [← E.slope_iff_tails h]
  constructor
  · intro test x
    exact test x.c x.a ⟨fun i _ => ⟨x.lo i, x.hi i⟩, x.mono.monotoneOn _⟩
  · intro test c a hc hd
    obtain ⟨x, hx⟩ := extend_support hc
    have agree : ∀ z, 0 < E.p z → x.c (E.bin z) = c (E.bin z) ∧
        x.a (E.bin z) = a (E.bin z) := by
      intro z hz
      apply hx
      exact hz.trans_le (single_le_sum (fun j _ => h.prob j)
        (mem_filter.mpr ⟨mem_univ z, rfl⟩))
    have hd' : E.D x = E.rawD c a := by
      apply sum_congr rfl
      intro z _
      rcases (h.prob z).eq_or_lt with hz | hz
      · rw [← hz, zero_mul, zero_mul]
      · rw [(agree z hz).1, (agree z hz).2]
    have hh' : E.H x = E.rawH c a := by
      apply sum_congr rfl
      intro z _
      rcases (E.w_bounds h z).1.eq_or_lt with hz | hz
      · rw [← hz, zero_mul, zero_mul]
      · obtain ⟨hc', ha'⟩ := agree z (hz.trans_le (E.w_bounds h z).2)
        rw [hc', ha']
    rw [← hh']
    exact test x (hd'.symm ▸ hd)

/-- Quantifying over prefixes allows a different multiplier for each one. -/
theorem every_prefix_iff {α : Type*} (law : α → RecordLaw Ω ι) (h : ∀ a, (law a).Valid) :
    (∀ a c A, OnSupport (law a).μ c A → 0 ≤ (law a).rawD c A → 0 ≤ (law a).rawH c A) ↔
    (∀ a, 0 < (law a).L → ∃ k : ℝ, 0 ≤ k ∧
      Tails (law a).μ (law a).t (law a).m (law a).L k) :=
  forall_congr' (fun a => (law a).support_iff_tails (h a))

end RecordLaw

/-! ## The two-report separation in §3

The first outcome is h (true) or g (false). The last column of each
conditional table has zero unread mass and positive paid mass.
-/
namespace TwoReports

abbrev Record := Bool × Fin 3

def row (a b c : ℝ) (i : Fin 3) : ℝ := if i = 0 then a else if i = 1 then b else c

def p₁ (b : Bool) : ℝ := if b then 3/5 else 2/5
def q₁ (b : Bool) : ℝ := if b then 9/10 else 1/10

def p₂ (b : Bool) : Fin 3 → ℝ :=
  if b then row (5/12) (7/12) 0 else row (5/64) (59/64) 0

def q₂ (b : Bool) : Fin 3 → ℝ :=
  if b then row (5/9) 0 (4/9) else row (5/64) 0 (59/64)

def probability {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

private theorem val_two : (2 : Fin 3).val = 2 := rfl

theorem stochastic : probability p₁ ∧ probability q₁ ∧
    ∀ b, probability (p₂ b) ∧ probability (q₂ b) := by
  norm_num [Fin.ext_iff, val_two, probability, Fintype.sum_bool, Fin.sum_univ_three, p₁, q₁, p₂, q₂,
    row, Bool.forall_bool, Fin.forall_fin_succ]

def level : Fin 3 → ℝ := row 0 (1/4) 2

def bucket (z : Record) : Fin 3 :=
  if z.2 = 0 then (if z.1 then 2 else 1) else 0

def law (b : Bool) : RecordLaw Record (Fin 3) where
  p z := p₁ z.1 * p₂ z.1 z.2
  atH z := z.1 == b
  bin := bucket
  t := level
  L := q₁ b / p₁ b
  r z := q₂ b z.2 / p₂ b z.2

theorem likelihood (b : Bool) (z : Record) (hz : 0 < (law b).p z) :
    level (bucket z) = q₁ z.1 * q₂ z.1 z.2 / (law b).p z := by
  rcases z with ⟨d, i⟩
  cases d <;> fin_cases i <;>
    norm_num [Fin.ext_iff, val_two, level, bucket, row, law, p₁, p₂, q₁, q₂] at hz ⊢

theorem valid (b : Bool) : (law b).Valid := by
  constructor
  · exact fun z => mul_nonneg (stochastic.1.1 z.1) ((stochastic.2.2 z.1).1.1 z.2)
  · norm_num [Fin.ext_iff, val_two, law, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, p₁, p₂, row]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff, val_two, law, level, row, Fin.lt_def] at hij ⊢
  · intro i
    fin_cases i <;> norm_num [Fin.ext_iff, val_two, law, level, row]
  · exact div_nonneg (stochastic.2.1.1 b) (stochastic.1.1 b)
  · rintro ⟨d, i⟩ hz
    cases b <;> cases d <;> fin_cases i <;>
      norm_num [Fin.ext_iff, val_two, law, RecordLaw.w, level, bucket, p₁, p₂, q₁, q₂, row] at hz ⊢
  · cases b <;> norm_num [Fin.ext_iff, val_two, RecordLaw.w, law, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_three, p₁, p₂, q₂, row]

theorem masses (b : Bool) : (law b).μ = row (23/32) (1/32) (1/4) := by
  funext i
  fin_cases i <;>
    norm_num [RecordLaw.μ, RecordLaw.hist, law, sum_filter, Fintype.sum_prod_type,
      Fintype.sum_bool, Fin.sum_univ_three, bucket, p₁, p₂, row, Fin.ext_iff, val_two]

theorem conditional (b : Bool) :
    (law b).m = if b then row (56/115) 0 1 else row (59/115) 1 0 := by
  funext i
  rw [RecordLaw.m, masses]
  cases b <;> fin_cases i <;>
    norm_num [RecordLaw.hist, RecordLaw.w, law, sum_filter, Fintype.sum_prod_type,
      Fintype.sum_bool, Fin.sum_univ_three, bucket, p₁, p₂, row, Fin.ext_iff, val_two]

def k (b : Bool) : ℝ := if b then 1/2 else 0

theorem tail_values (b : Bool) (s : Fin 3) :
    tail (law b).μ (law b).t (law b).m (law b).L (k b) s =
      (if b then row (1/60) (5/192) (1/24) else row (59/160) 0 0) s := by
  rw [tail, masses, conditional]
  cases b <;> fin_cases s <;>
    norm_num [sum_filter, Fin.sum_univ_three, Fin.le_def, Fin.ext_iff, val_two,
      law, level, p₁, q₁, coefficient, max_def, row, k]

theorem passes (b : Bool) :
    0 ≤ k b ∧ Tails (law b).μ (law b).t (law b).m (law b).L (k b) := by
  constructor
  · cases b <;> norm_num [k]
  · intro s _
    rw [tail_values]
    cases b <;> fin_cases s <;> norm_num [row, Fin.ext_iff, val_two]

/-- The proposed pointwise bounds of §3, restricted to positive support
levels. Even these bounds alone, without the mean test, are infeasible. -/
def Pointwise (μ t m : ι → ℝ) (L u : ℝ) : Prop :=
  ∀ i, 0 < μ i → 0 < t i →
    m i - u - t i * (m i / L - u) ∈ Set.Icc 0 (m i - u)

/-- Just the lower endpoints already conflict at levels 1/4 and 2. -/
theorem lower_fails :
    ¬ ∃ u : ℝ, ∀ i, 0 < (law true).μ i → 0 < (law true).t i →
      0 ≤ (law true).m i - u - (law true).t i * ((law true).m i / (law true).L - u) := by
  rw [masses, conditional]
  rintro ⟨u, hp⟩
  have low := hp 1 (by norm_num [row]) (by norm_num [law, level, row])
  have high := hp 2 (by norm_num [row, Fin.ext_iff, val_two])
    (by norm_num [law, level, row, Fin.ext_iff, val_two])
  norm_num [law, p₁, q₁, level, row, Fin.ext_iff, val_two] at low high
  linarith

theorem pointwise_fails :
    ¬ ∃ u : ℝ, Pointwise (law true).μ (law true).t (law true).m (law true).L u := by
  rintro ⟨u, hu⟩
  exact lower_fails ⟨u, fun i hi ht => (hu i hi ht).1⟩

/-- Checking each summand of (3) individually is too strong as well. -/
theorem clipped_fails :
    ¬ ∃ u : ℝ, ∀ i, 0 < (law true).μ i → 0 < (law true).t i →
      0 ≤ coefficient ((law true).t i) ((law true).m i) (law true).L u := by
  rintro ⟨u, hu⟩
  apply lower_fails
  refine ⟨u, fun i hi ht => (hu i hi ht).trans ?_⟩
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le) _

theorem separation :
    (∀ b c a, OnSupport (law b).μ c a → 0 ≤ (law b).rawD c a → 0 ≤ (law b).rawH c a) ∧
    ¬ ∃ u : ℝ, 0 ≤ u ∧ Pointwise (law true).μ (law true).t (law true).m (law true).L u := by
  refine ⟨(RecordLaw.every_prefix_iff law valid).mpr ?_, ?_⟩
  · exact fun b _ => ⟨k b, passes b⟩
  · rintro ⟨u, _, hu⟩
    exact pointwise_fails ⟨u, hu⟩

end TwoReports

#print axioms monotone_sum_nonneg
#print axioms multiplier_iff
#print axioms fixed_iff
#print axioms grouped_iff
#print axioms RecordLaw.zero_prefix
#print axioms RecordLaw.slope_iff_tails
#print axioms RecordLaw.every_prefix_iff
#print axioms RecordLaw.support_iff_tails
#print axioms TwoReports.stochastic
#print axioms TwoReports.likelihood
#print axioms TwoReports.tail_values
#print axioms TwoReports.pointwise_fails
#print axioms TwoReports.clipped_fails
#print axioms TwoReports.separation

end AdaptiveTails
