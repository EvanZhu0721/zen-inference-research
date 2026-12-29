import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.PiLex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Linarith

/-!
# Ordered prices

A finite list of real objectives is evaluated in priority order. The weights
may depend on a parameter approaching any filter. Only adjacent ratios and
eventual positivity will matter. All maxima below are attained.
-/

open Filter Topology Set
open scoped BigOperators

noncomputable section
namespace OrderedPrices

abbrev Profile (n : ℕ) := Fin n → ℝ

variable {n : ℕ} {T : Type*} {f : Filter T} {L : Fin n → T → ℝ}

/-- The objective with weights frozen at parameter `t`. -/
def value (L : Fin n → T → ℝ) (t : T) (c : Profile n) : ℝ :=
  ∑ i, c i * L i t

/-- Covering pairs are consecutive indices in the finite priority order. -/
structure Separated (f : Filter T) (L : Fin n → T → ℝ) : Prop where
  pos : ∀ i, ∀ᶠ t in f, 0 < L i t
  step : ∀ i j, i ⋖ j → Tendsto (fun t => L j t / L i t) f (𝓝 0)

/-- Cancellation needs a nonzero intermediate weight only eventually. -/
theorem Separated.ratio (h : Separated f L) {i j : Fin n} (hij : i < j) :
    Tendsto (fun t => L j t / L i t) f (𝓝 0) := by
  rw [lt_iff_transGen_covBy] at hij
  induction hij with
  | single hstep => exact h.step _ _ hstep
  | @tail k j _ hstep ih =>
    have hm := (h.step k j hstep).mul ih
    rw [mul_zero] at hm
    exact hm.congr' ((h.pos k).mono fun t ht => div_mul_div_cancel _ ht.ne')

/-- The normalized difference tends to the first differing coefficient.
The statement also holds if the coefficient at `i` still ties. -/
theorem Separated.gap_limit (h : Separated f L) {a b : Profile n} {i : Fin n}
    (he : ∀ j < i, a j = b j) :
    Tendsto (fun t => (value L t a - value L t b) / L i t) f (𝓝 (a i - b i)) := by
  let term (j : Fin n) (t : T) := (a j - b j) * (L j t / L i t)
  let lim (j : Fin n) := if i = j then a i - b i else 0
  have ht : ∀ j, Tendsto (term j) f (𝓝 (lim j)) := by
    intro j
    rcases lt_trichotomy j i with hji | rfl | hij
    · simp only [term, lim, if_neg hji.ne', he j hji, sub_self, zero_mul]
      exact tendsto_const_nhds
    · simp only [lim, if_true]
      apply tendsto_const_nhds.congr'
      filter_upwards [h.pos j] with t hp
      simp only [term, div_self hp.ne', mul_one]
    · have hr := (h.ratio hij).const_mul (a j - b j)
      simpa only [term, lim, if_neg hij.ne, mul_zero] using hr
  have hs := tendsto_finset_sum Finset.univ (fun j _ => ht j)
  have hsum : ∑ j, lim j = a i - b i := by simp [lim]
  rw [hsum] at hs
  apply hs.congr
  intro t
  simp only [value, ← Finset.sum_sub_distrib, Finset.sum_div, term, ← sub_mul, ← mul_div_assoc]

/-- Two-sided control, with room to subtract any fixed multiple of a later
scale as in the transfer estimate. -/
theorem Separated.gap_bounds (h : Separated f L) {a b : Profile n} {i : Fin n}
    (he : ∀ j < i, a j = b j) (hi : b i < a i) :
    ∀ᶠ t in f, (a i - b i) / 2 * L i t < value L t a - value L t b ∧
      value L t a - value L t b < (2 * (a i - b i)) * L i t := by
  have hl := h.gap_limit he
  filter_upwards [h.pos i, hl.eventually (lt_mem_nhds (show (a i - b i) / 2 < a i - b i by
    linarith)), hl.eventually (gt_mem_nhds (show a i - b i < 2 * (a i - b i) by
    linarith))] with t ht lo up
  exact ⟨(lt_div_iff ht).mp lo, (div_lt_iff ht).mp up⟩

theorem Separated.eventually_lt (h : Separated f L) {a b : Profile n}
    (hab : toLex a < toLex b) :
    ∀ᶠ t in f, value L t a < value L t b := by
  obtain ⟨i, he, hi⟩ := hab
  have he' : ∀ j < i, b j = a j := fun j hj => (he j hj).symm
  filter_upwards [h.pos i, h.gap_bounds he' hi] with t hp hg
  exact sub_pos.mp ((mul_pos (half_pos (sub_pos.mpr hi)) hp).trans hg.1)

/-- The recursive face rule in one predicate. At stage `i` every competitor
that attains all preceding maxima is still eligible. -/
structure Successive (S : Set (Profile n)) (c : Profile n) : Prop where
  mem : c ∈ S
  best : ∀ i, ∀ v ∈ S, (∀ j < i, v j = c j) → v i ≤ c i

variable {S : Set (Profile n)} {c : Profile n}

theorem successive_iff :
    Successive S c ↔ c ∈ S ∧ ∀ v ∈ S, toLex v ≤ toLex c := by
  constructor
  · rintro h
    refine ⟨h.mem, fun v hv => le_of_not_gt ?_⟩
    rintro ⟨i, he, hi⟩
    exact (h.best i v hv (fun j hj => (he j hj).symm)).not_lt hi
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun i v hv he => le_of_not_gt fun hi => (h v hv).not_lt ?_⟩
    exact ⟨i, fun j hj => (he j hj).symm, hi⟩

theorem Successive.unique {d : Profile n} (hc : Successive S c) (hd : Successive S d) :
    c = d :=
  toLex_inj.mp (le_antisymm ((successive_iff.mp hd).2 _ hc.mem)
    ((successive_iff.mp hc).2 _ hd.mem))

theorem exists_successive (hs : S.Finite) (hne : S.Nonempty) :
    ∃ c, Successive S c := by
  obtain ⟨c, hc, hmax⟩ := S.exists_max_image toLex hs hne
  exact ⟨c, successive_iff.mpr ⟨hc, hmax⟩⟩

/-- Strictness refers to distinct *profiles*. Many feasible points can
realize the same profile. -/
structure Exposes (S : Set (Profile n)) (c : Profile n) (L : Fin n → T → ℝ)
    (t : T) : Prop where
  mem : c ∈ S
  strict : ∀ v ∈ S, v ≠ c → value L t v < value L t c

variable {t : T}

theorem Exposes.greatest (h : Exposes S c L t) :
    IsGreatest (value L t '' S) (value L t c) := by
  refine ⟨mem_image_of_mem _ h.mem, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rcases eq_or_ne v c with rfl | hne
  · exact le_rfl
  · exact (h.strict _ hv hne).le

/-- Pull the maximizing set back to the original feasible points. -/
theorem Exposes.face {A : Type*} {P : Set A} {q : A → Profile n}
    (h : Exposes (q '' P) c L t) :
    {x ∈ P | ∀ y ∈ P, value L t (q y) ≤ value L t (q x)} =
      {x ∈ P | q x = c} := by
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    obtain ⟨y, hy, hq⟩ := h.mem
    have hle := hb y hy
    rw [hq] at hle
    exact ⟨hx, Classical.byContradiction fun hn => (h.strict _ (mem_image_of_mem q hx) hn).not_le hle⟩
  · rintro ⟨hx, hq⟩
    refine ⟨hx, fun y hy => ?_⟩
    rw [hq]
    exact h.greatest.2 (mem_image_of_mem _ (mem_image_of_mem _ hy))

/-- Finiteness interchanges the threshold with the universal quantifier. -/
theorem Separated.exposes_finite (h : Separated f L) (hs : S.Finite)
    (hc : Successive S c) : ∀ᶠ t in f, Exposes S c L t := by
  have hw : ∀ᶠ t in f, ∀ v ∈ S, v ≠ c → value L t v < value L t c := by
    apply hs.eventually_all.mpr
    intro v hv
    by_cases hvc : v = c
    · exact eventually_of_forall fun _ hn => (hn hvc).elim
    have hlt := lt_of_le_of_ne ((successive_iff.mp hc).2 _ hv) (mt toLex_inj.mp hvc)
    exact (h.eventually_lt hlt).mono fun _ ht _ => ht
  exact hw.mono fun _ ht => ⟨hc.mem, ht⟩

theorem Separated.finite_max (h : Separated f L) (hs : S.Finite) (hne : S.Nonempty) :
    ∃ c, Successive S c ∧ ∀ᶠ t in f, Exposes S c L t := by
  obtain ⟨c, hc⟩ := exists_successive hs hne
  exact ⟨c, hc, h.exposes_finite hs hc⟩

/-- Universal stability is already testable on two alternatives. -/
theorem separated_iff_pairs :
    Separated f L ↔ ∀ a b : Profile n, toLex a < toLex b →
      ∀ᶠ t in f, value L t a < value L t b := by
  refine ⟨fun h _ _ => h.eventually_lt, fun h => ?_⟩
  have unit (i : Fin n) (x : ℝ) (t : T) :
      value L t (Pi.single i x) = x * L i t := by
    simp [value, Pi.single_apply, ite_mul]
  have hp (i : Fin n) : ∀ᶠ t in f, 0 < L i t := by
    have hlt : toLex (0 : Profile n) < toLex (Pi.single i (1 : ℝ)) := by
      exact ⟨i, fun j hj => by simp [Pi.single_apply, hj.ne], by simp⟩
    filter_upwards [h _ _ hlt] with t ht
    rw [unit, one_mul] at ht
    simpa [value] using ht
  refine ⟨hp, fun i j hij => tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro x hx
    filter_upwards [hp i, hp j] with t hi hj
    exact hx.trans (div_pos hj hi)
  · intro x hx
    have hlt : toLex (Pi.single j (1 : ℝ) : Profile n) < toLex (Pi.single i x) := by
      refine ⟨i, fun k hk => ?_, ?_⟩
      · simp [Pi.single_apply, hk.ne, (hk.trans hij.lt).ne]
      · simpa [Pi.single_apply, hij.lt.ne] using hx
    filter_upwards [hp i, h _ _ hlt] with t hi ht
    rw [unit, unit, one_mul] at ht
    exact (div_lt_iff hi).mpr ht

/-- For a guarantee on every finite menu, the scale assumptions are sharp.
For an individual menu they may be stronger than necessary. -/
theorem separated_iff_finite :
    Separated f L ↔ ∀ S : Set (Profile n), S.Finite → S.Nonempty →
      ∃ c, Successive S c ∧ ∀ᶠ t in f, Exposes S c L t := by
  refine ⟨fun h _ => h.finite_max, fun h => separated_iff_pairs.mpr ?_⟩
  intro a b hab
  have hb : Successive {a, b} b := by
    refine successive_iff.mpr ⟨by simp, ?_⟩
    intro v hv
    rcases (show v = a ∨ v = b by simpa using hv) with rfl | rfl
    · exact hab.le
    · exact le_rfl
  obtain ⟨c, hc, hw⟩ := h {a, b} ((finite_singleton b).insert a) ⟨b, hb.mem⟩
  rw [hc.unique hb] at hw
  exact hw.mono fun _ ht => ht.strict a (by simp) (fun he => hab.ne (congrArg toLex he))

theorem value_combo (L : Fin n → T → ℝ) (t : T) (a b : ℝ) (u v : Profile n) :
    value L t (a • u + b • v) = a * value L t u + b * value L t v := by
  simp only [value, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- A convex combination either stays at the distinguished point, or
assigns positive weight to some strictly worse term. -/
theorem Exposes.hull (h : Exposes S c L t) : Exposes (convexHull ℝ S) c L t := by
  let U := {v | v = c ∨ value L t v < value L t c}
  have sub : S ⊆ U := fun v hv => or_iff_not_imp_left.mpr (h.strict v hv)
  have bound : ∀ v ∈ U, value L t v ≤ value L t c := by
    rintro v (rfl | hlt)
    · exact le_rfl
    · exact hlt.le
  have cv : Convex ℝ U := by
    intro u hu v hv a b ha hb hab
    rcases ha.eq_or_lt with hz | ha'
    · subst a
      rw [zero_add] at hab
      simpa only [hab, zero_smul, one_smul, zero_add] using hv
    rcases hb.eq_or_lt with hz | hb'
    · subst b
      rw [add_zero] at hab
      simpa only [hab, zero_smul, one_smul, add_zero] using hu
    have he : a * value L t c + b * value L t c = value L t c := by
      rw [← add_mul, hab, one_mul]
    by_cases huc : u = c
    · subst u
      rcases hv with rfl | hv'
      · left
        rw [← add_smul, hab, one_smul]
      · right
        rw [value_combo]
        exact lt_of_lt_of_eq (add_lt_add_left (mul_lt_mul_of_pos_left hv' hb') _) he
    · right
      rw [value_combo]
      exact lt_of_lt_of_eq (add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left (Or.resolve_left hu huc) ha')
        (mul_le_mul_of_nonneg_left (bound _ hv) hb)) he
  exact ⟨subset_convexHull ℝ _ h.mem, fun _ hv hn =>
    Or.resolve_left (convexHull_min sub cv hv) hn⟩

/-- Pairwise comparison rules out a lexicographically larger point even
if the feasible set is infinite. -/
theorem Separated.successive [f.NeBot] (h : Separated f L)
    (hw : ∀ᶠ t in f, Exposes S c L t) : Successive S c := by
  obtain ⟨_, ht⟩ := hw.exists
  refine successive_iff.mpr ⟨ht.mem, fun v hv => le_of_not_gt fun hlt => ?_⟩
  obtain ⟨_, hw', hlt'⟩ := (hw.and (h.eventually_lt hlt)).exists
  exact hlt'.not_le (hw'.greatest.2 (mem_image_of_mem _ hv))

/-- It suffices that feasible profiles lie between some finite feasible
set of generators and its convex hull. -/
theorem Separated.generated_max [f.NeBot] (h : Separated f L)
    {V : Set (Profile n)} (hv : V.Finite) (hne : V.Nonempty)
    (hsub : V ⊆ S) (hgen : S ⊆ convexHull ℝ V) :
    ∃ c, Successive S c ∧ ∀ᶠ t in f, Exposes S c L t := by
  obtain ⟨c, hc, hw⟩ := h.finite_max hv hne
  have hh : ∀ᶠ t in f, Exposes S c L t :=
    hw.mono fun _ ht => ⟨hsub hc.mem, fun _ hx => ht.hull.strict _ (hgen hx)⟩
  exact ⟨c, h.successive hh, hh⟩

/-- Natural logarithms, starting at log(1/ε). -/
def logScale : ℕ → ℝ → ℝ
  | 0, ε => Real.log (1 / ε)
  | j + 1, ε => Real.log (logScale j ε)

def weights (n : ℕ) (i : Fin n) := logScale i.val

theorem logScale_top (j : ℕ) : Tendsto (logScale j) (𝓝[>] 0) atTop := by
  induction j with
  | zero =>
    simpa only [logScale, one_div, Function.comp_def] using
      (Real.tendsto_log_atTop.comp (tendsto_inv_zero_atTop (𝕜 := ℝ)))
  | succ j ih => exact Real.tendsto_log_atTop.comp ih

theorem logScale_ratio (j : ℕ) :
    Tendsto (fun ε => logScale (j+1) ε / logScale j ε) (𝓝[>] 0) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (logScale_top j)

theorem weights_separated (n : ℕ) : Separated (𝓝[>] 0) (weights n) := by
  refine ⟨fun i => (logScale_top i.val).eventually (eventually_gt_atTop 0), ?_⟩
  intro i j hij
  have hval : j.val = i.val + 1 := by
    have hle : i.val + 1 ≤ j.val := hij.lt
    refine le_antisymm (le_of_not_gt fun hgt => ?_) hle
    exact hij.2 (show i < (⟨i.val + 1, hgt.trans j.isLt⟩ : Fin n) from
      Nat.lt_succ_self _) hgt
  simp only [weights, hval]
  exact logScale_ratio _

/-- A single positive radius for the entire finite menu, with the exact
value as a real sum. No asymptotic remainder appears in this optimization. -/
theorem log_finite_max (hs : S.Finite) (hne : S.Nonempty) :
    ∃ c, Successive S c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      IsGreatest (value (weights n) ε '' S) (∑ i, c i * logScale i.val ε) ∧
      Exposes S c (weights n) ε := by
  obtain ⟨c, hc, hw⟩ := (weights_separated n).finite_max hs hne
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsWithin_Ioi_iff_exists_Ioo_subset.mp hw
  refine ⟨c, hc, δ, hδ, fun ε hε hlt => ?_⟩
  have he : Exposes S c (weights n) ε := hsub ⟨hε, hlt⟩
  exact ⟨he.greatest, he⟩

/-! ## From finitely many inequalities to a finite menu

An elementary elimination argument avoids assuming a vertex theorem.
Tight inequalities are preserved along the line through two points with
the same tight constraints. Both directions hit a new inequality.
-/

namespace Rows

variable {K E : Type*} [Fintype K] [AddCommGroup E] [Module ℝ E]
variable (A : K → E →ₗ[ℝ] ℝ) (b : K → ℝ)

def feasible : Set E := {x | ∀ k, A k x ≤ b k}

def slack (x : E) : Finset K := Finset.univ.filter fun k => A k x < b k

theorem mem_slack {k : K} {x : E} : k ∈ slack A b x ↔ A k x < b k := by
  simp [slack]

/-- Each point in this set is determined by the rows tight there. -/
def corners : Set E :=
  {x ∈ feasible A b | ∀ y ∈ feasible A b, slack A b y ⊆ slack A b x → y = x}

theorem corners_finite : (corners A b).Finite := by
  classical
  have h : (slack A b '' corners A b).Finite := finite_univ.subset (subset_univ _)
  exact h.of_finite_image fun x hx _ hy he => hy.2 x hx.1 (by rw [he])

variable {A b}

/-- No nonzero direction can remain feasible forever. The first new
boundary along a direction is given by a minimum over positive slopes. -/
theorem hit (bounded : ∀ d, d ≠ 0 → ∃ k, 0 < A k d)
    {x d : E} (hx : x ∈ feasible A b) (hd : d ≠ 0)
    (ht : ∀ k, k ∉ slack A b x → A k d = 0) :
    ∃ r : ℝ, 0 < r ∧ x + r • d ∈ feasible A b ∧
      slack A b (x + r • d) ⊂ slack A b x := by
  let J := Finset.univ.filter fun k => 0 < A k d
  let time (k : K) := (b k - A k x) / A k d
  have hJ : J.Nonempty := by
    obtain ⟨k, hk⟩ := bounded d hd
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨m, hm, hmin⟩ := J.exists_min_image time hJ
  have hp := (Finset.mem_filter.mp hm).2
  have hs : m ∈ slack A b x := by
    by_contra h
    exact hp.ne' (ht m h)
  have hr : 0 < time m := div_pos (sub_pos.mpr ((mem_slack A b).mp hs)) hp
  refine ⟨time m, hr, ?_, ?_⟩
  · intro k
    rw [map_add, map_smul, smul_eq_mul]
    rcases le_or_gt (A k d) 0 with hk | hk
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr.le hk)).trans (hx k)
    · have hl := hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      exact add_le_of_le_sub_left ((le_div_iff hk).mp hl)
  · have sub : slack A b (x + time m • d) ⊆ slack A b x := by
      intro k hk
      by_contra hn
      rw [mem_slack, map_add, map_smul, ht k hn, smul_zero, add_zero] at hk
      exact hn ((mem_slack A b).mpr hk)
    refine (Finset.ssubset_iff_of_subset sub).mpr ⟨m, hs, ?_⟩
    rw [mem_slack, map_add, map_smul, smul_eq_mul]
    dsimp only [time]
    rw [div_mul_cancel₀ _ hp.ne', add_sub_cancel, lt_self_iff_false]
    exact not_false

private theorem between {U : Set E} (hu : Convex ℝ U) {x d : E} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (high : x + a • d ∈ U) (low : x + b • (-d) ∈ U) :
    x ∈ U := by
  have hab := add_pos ha hb
  have hs : b / (a+b) + a / (a+b) = 1 := by
    rw [div_add_div_same, add_comm b a, div_self hab.ne']
  have he : b / (a+b) * a = a / (a+b) * b := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm b a]
  have h := hu high low (div_pos hb hab).le (div_pos ha hab).le hs
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_neg, he,
    add_add_add_comm, ← add_smul, hs, one_smul, add_right_neg, add_zero] at h
  exact h

/-- Induct on the set of loose rows. The two children each have fewer. -/
theorem generated (bounded : ∀ d, d ≠ 0 → ∃ k, 0 < A k d) :
    feasible A b ⊆ convexHull ℝ (corners A b) := by
  classical
  have aux : ∀ s : Finset K, ∀ x ∈ feasible A b, slack A b x = s →
      x ∈ convexHull ℝ (corners A b) := by
    refine Finset.strongInduction fun s ih x hx hs => ?_
    by_cases h : ∀ y ∈ feasible A b, slack A b y ⊆ slack A b x → y = x
    · exact subset_convexHull ℝ _ (show x ∈ corners A b from ⟨hx, h⟩)
    push_neg at h
    obtain ⟨y, hy, hsub, hne⟩ := h
    have ht : ∀ k, k ∉ slack A b x → A k (y - x) = 0 := by
      intro k hk
      have hyk : k ∉ slack A b y := fun hky => hk (hsub hky)
      rw [mem_slack] at hk hyk
      rw [map_sub, le_antisymm (hy k) (not_lt.mp hyk), le_antisymm (hx k) (not_lt.mp hk),
        sub_self]
    have hd := sub_ne_zero.mpr hne
    obtain ⟨a, ha, hu, hsu⟩ := hit bounded hx hd ht
    obtain ⟨b', hb, hv, hsv⟩ := hit bounded hx (neg_ne_zero.mpr hd)
      (fun k hk => by rw [map_neg, ht k hk, neg_zero])
    subst s
    exact between (convex_convexHull ℝ _) ha hb (ih _ hsu _ hu rfl) (ih _ hsv _ hv rfl)
  exact fun x hx => aux _ x hx rfl

end Rows

/-! ## The packing program of §2

A column is a competing point. Row `i` lists the competitors differing
from the center on coordinate `i`. The objective sets are fixed for the
duration of the optimization.
-/

section Packing
variable {I Z : Type*} (rows : I → Finset Z) (w : I → ℝ) (goals : Fin n → Finset Z)

def packing : Set (Z → ℝ) :=
  {u | (∀ z, 0 ≤ u z) ∧ ∀ i, ∑ z ∈ rows i, u z ≤ w i}

def mass (s : Finset Z) : (Z → ℝ) →ₗ[ℝ] ℝ :=
  ∑ z ∈ s, LinearMap.proj z

@[simp] theorem mass_apply (s : Finset Z) (u : Z → ℝ) :
    mass s u = ∑ z ∈ s, u z := by
  simp [mass, LinearMap.sum_apply]

def totals : (Z → ℝ) →ₗ[ℝ] Profile n := LinearMap.pi (fun j => mass (goals j))

theorem totals_apply (u : Z → ℝ) (j : Fin n) :
    totals goals u j = ∑ z ∈ goals j, u z := mass_apply _ _

private def loadRow : I ⊕ Z → (Z → ℝ) →ₗ[ℝ] ℝ :=
  Sum.elim (fun i => mass (rows i)) (fun z => -LinearMap.proj z)

private theorem packing_eq [Fintype I] [Fintype Z] :
    packing rows w = Rows.feasible (loadRow rows) (Sum.elim w (fun _ => 0)) := by
  ext u
  constructor
  · rintro ⟨hpos, hcap⟩ (i | z)
    · simpa [loadRow] using hcap i
    · simpa [loadRow] using hpos z
  · intro h
    exact ⟨fun z => by simpa [loadRow] using h (.inr z),
      fun i => by simpa [loadRow] using h (.inl i)⟩

variable [Fintype I] [Fintype Z]

/-- Each column consumes some capacity. This rules out a ray with all
row slopes nonpositive, including the rows enforcing nonnegativity. -/
theorem packing_generated (cover : ∀ z, ∃ i, z ∈ rows i) :
    ∃ V : Set (Z → ℝ), V.Finite ∧ V ⊆ packing rows w ∧
      packing rows w ⊆ convexHull ℝ V := by
  have bounded : ∀ d, d ≠ 0 → ∃ k, 0 < loadRow rows k d := by
    intro d hd
    by_contra hn
    push_neg at hn
    have hpos (z : Z) : 0 ≤ d z := by simpa [loadRow] using hn (.inr z)
    apply hd
    funext z
    obtain ⟨i, hi⟩ := cover z
    have hle : ∑ y ∈ rows i, d y ≤ 0 := by simpa [loadRow] using hn (.inl i)
    exact le_antisymm ((Finset.single_le_sum (fun y _ => hpos y) hi).trans hle) (hpos z)
  rw [packing_eq]
  exact ⟨_, Rows.corners_finite _ _, fun _ hx => hx.1, Rows.generated bounded⟩

/-- Local packing, with arbitrary nonnegative capacities and arbitrary
fixed objective sets. No assumption of a finite list of vertices. -/
theorem packing_max [f.NeBot] (h : Separated f L)
    (cover : ∀ z, ∃ i, z ∈ rows i) (hw : ∀ i, 0 ≤ w i) :
    ∃ c, Successive (totals goals '' packing rows w) c ∧
      ∀ᶠ t in f, Exposes (totals goals '' packing rows w) c L t := by
  obtain ⟨V, hv, hsub, hgen⟩ := packing_generated rows w cover
  have hzero : (0 : Z → ℝ) ∈ packing rows w :=
    ⟨fun _ => le_rfl, fun i => by simpa using hw i⟩
  have hne : V.Nonempty := by
    by_contra he
    have hmem := hgen hzero
    simp [not_nonempty_iff_eq_empty.mp he] at hmem
  apply h.generated_max (hv.image (totals goals)) (hne.image _) (image_mono hsub)
  rw [← LinearMap.image_convexHull]
  exact image_mono hgen

/-- Exact maximum and the full maximizing face for every sufficiently
small positive ε, including ties in the original packing variables. -/
theorem packing_log_max (cover : ∀ z, ∃ i, z ∈ rows i) (hw : ∀ i, 0 ≤ w i) :
    ∃ c, Successive (totals goals '' packing rows w) c ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        IsGreatest ((fun u => ∑ j, (∑ z ∈ goals j, u z) * logScale j.val ε) '' packing rows w)
          (∑ j, c j * logScale j.val ε) ∧
        {u ∈ packing rows w | ∀ v ∈ packing rows w,
          value (weights n) ε (totals goals v) ≤ value (weights n) ε (totals goals u)} =
          {u ∈ packing rows w | totals goals u = c} := by
  obtain ⟨c, hc, hex⟩ := packing_max rows w goals (weights_separated n) cover hw
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsWithin_Ioi_iff_exists_Ioo_subset.mp hex
  refine ⟨c, hc, δ, hδ, fun ε hε hlt => ?_⟩
  have he : Exposes (totals goals '' packing rows w) c (weights n) ε := hsub ⟨hε, hlt⟩
  refine ⟨?_, he.face⟩
  simpa only [image_image, value, totals_apply, weights] using he.greatest

end Packing

/-! ## Endogenous objective sets

Price tables need not be supplied in advance. From any provisional table,
build all comparison sets and solve each local packing program. Agreement
on the first k columns of two inputs forces agreement on the first k+1
columns of their outputs. Thus the equations determine a unique table.
-/

theorem Successive.prefix_eq {E : Type*} {P : Set E} {q q' : E → Profile n}
    {a b : Profile n} {k : ℕ} (ha : Successive (q '' P) a) (hb : Successive (q' '' P) b)
    (he : ∀ u i, i.val < k → q u i = q' u i) :
    ∀ i : Fin n, i.val < k → a i = b i := by
  obtain ⟨u, hu, rfl⟩ := ha.mem
  obtain ⟨v, hv, rfl⟩ := hb.mem
  intro i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    intro hi
    have prev (j : Fin n) (hj : j < i) : j.val < k := lt_trans hj hi
    apply le_antisymm
    · rw [he u i hi]
      apply hb.best i _ (mem_image_of_mem _ hu)
      exact fun j hj => (he u j (prev j hj)).symm.trans (ih j hj (prev j hj))
    · rw [← he v i hi]
      apply ha.best i _ (mem_image_of_mem _ hv)
      exact fun j hj => (he v j (prev j hj)).trans (ih j hj (prev j hj)).symm

variable {G I : Type*} {Z : G → Type*}

/-- Column labels are `none` for bad points and `some y` for good points.
The column type can omit a different center for each local program. -/
structure Program (G I : Type*) (Z : G → Type*) where
  rows : ∀ x, I → Finset (Z x)
  label : ∀ x, Z x → Option G
  w : I → ℝ
  cover : ∀ x z, ∃ i, z ∈ rows x i
  nonneg : ∀ i, 0 ≤ w i

/-- Membership of y in D_j(x). -/
def Drop (C : G → Profile n) (j : Fin n) (x y : G) : Prop :=
  (∀ k < j, C y k = C x k) ∧ C y j < C x j

namespace Program

variable (p : Program G I Z)

def targets (C : G → Profile n) (x : G) [Fintype (Z x)] (i : Fin n) : Finset (Z x) := by
  classical
  exact Finset.univ.filter fun z => match p.label x z with
    | none => i.val = 0
    | some y => ∃ j, j.val + 1 = i.val ∧ Drop C j x y

variable [∀ x, Fintype (Z x)]

def profiles (C : G → Profile n) (x : G) : Set (Profile n) :=
  totals (p.targets C x) '' packing (p.rows x) p.w

def Solves (C B : G → Profile n) : Prop := ∀ x, Successive (p.profiles C x) (B x)

variable {p} {A B C D : G → Profile n}

/-- A target at index i reads only prices strictly before i. -/
theorem targets_eq {k : ℕ} (he : ∀ x (j : Fin n), j.val < k → A x j = B x j)
    (x : G) (i : Fin n) (hi : i.val < k + 1) :
    p.targets A x i = p.targets B x i := by
  classical
  ext z
  simp only [targets, Finset.mem_filter, Finset.mem_univ, true_and]
  cases p.label x z with
  | none => rfl
  | some y =>
    simp only
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    have hjk : j.val < k := by omega
    unfold Drop
    rw [he y j hjk, he x j hjk]
    apply and_congr_left
    intro _
    apply forall_congr'
    intro l
    apply forall_congr'
    intro hl
    have hlk : l.val < k := lt_trans hl hjk
    rw [he y l hlk, he x l hlk]

theorem Solves.advance {k : ℕ} (ha : p.Solves A C) (hb : p.Solves B D)
    (he : ∀ x (j : Fin n), j.val < k → A x j = B x j) :
    ∀ x (i : Fin n), i.val < k + 1 → C x i = D x i := by
  intro x
  apply (ha x).prefix_eq (hb x)
  intro u i hi
  rw [totals_apply, totals_apply, targets_eq (p := p) he x i hi]

theorem Solves.unique (ha : p.Solves A A) (hb : p.Solves B B) : A = B := by
  have eqn : ∀ k : ℕ, ∀ x (j : Fin n), j.val < k → A x j = B x j := by
    intro k
    induction k with
    | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
    | succ _ ih => exact ha.advance hb ih
  exact funext fun x => funext fun j => eqn n x j j.isLt

variable (p) [Fintype I]

theorem solve_once (C : G → Profile n) : ∃ B, p.Solves C B := by
  have result (x : G) : ∃ b, Successive (p.profiles C x) b := by
    obtain ⟨b, hb, _⟩ := packing_log_max (p.rows x) p.w (p.targets C x) (p.cover x) p.nonneg
    exact ⟨b, hb⟩
  exact ⟨fun x => (result x).choose, fun x => (result x).choose_spec⟩

theorem solve (n : ℕ) : ∃! C : G → Profile n, p.Solves C C := by
  have aux : ∀ k : ℕ, ∃ A B : G → Profile n, p.Solves A B ∧
      ∀ x (j : Fin n), j.val < k → A x j = B x j := by
    intro k
    induction k with
    | zero =>
      obtain ⟨B, hb⟩ := p.solve_once (0 : G → Profile n)
      exact ⟨_, B, hb, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨A, B, ha, he⟩ := ih
      obtain ⟨C, hb⟩ := p.solve_once B
      exact ⟨B, C, hb, ha.advance hb he⟩
  obtain ⟨A, B, hab, he⟩ := aux n
  have h : A = B := funext fun x => funext fun j => he x j j.isLt
  subst B
  exact ⟨A, hab, fun _ hc => hc.unique hab⟩

/-- One threshold works for all centers and all their feasible packings. -/
theorem uniform_log [Finite G] (n : ℕ) :
    ∃ C : G → Profile n, p.Solves C C ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        ∀ x, Exposes (p.profiles C x) (C x) (weights n) ε := by
  obtain ⟨C, hc, _⟩ := p.solve n
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, Exposes (p.profiles C x) (C x) (weights n) ε := by
    apply eventually_all.mpr
    intro x
    obtain ⟨b, hb, hw⟩ := packing_max (p.rows x) p.w (p.targets C x)
      (weights_separated n) (p.cover x) p.nonneg
    rw [← (hc x).unique hb] at hw
    exact hw
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsWithin_Ioi_iff_exists_Ioo_subset.mp hall
  exact ⟨C, hc, δ, hδ, fun _ hε hlt => hsub ⟨hε, hlt⟩⟩

end Program

/-! ## Counting actual splits

Counting prefixes uses no properties of the packing optimizer. It bounds
the first quiet index, not the number of strictly positive coefficients.
-/

private def cut (k : ℕ) (c : Profile n) : Profile n := fun i => if i.val < k then c i else 0

private theorem cut_cut (k : ℕ) (c : Profile n) : cut k (cut (k+1) c) = cut k c := by
  funext i
  by_cases h : i.val < k
  · simp [cut, h, Nat.lt_succ_of_lt h]
  · simp [cut, h]

def Quiet (C : G → Profile n) (j : Fin n) : Prop := ∀ x y, ¬ Drop C j x y

theorem split_bound [Fintype G] [Nonempty G] (C : G → Profile n) (r : ℕ) (hr : r ≤ n)
    (hs : ∀ i : Fin n, i.val < r → ∃ x y, Drop C i x y) :
    r < Fintype.card G := by
  classical
  let parts (k : ℕ) := Finset.univ.image (fun x => cut k (C x))
  have inc (k : ℕ) (hk : k < r) : (parts k).card < (parts (k+1)).card := by
    let j : Fin n := ⟨k, hk.trans_le hr⟩
    obtain ⟨x, y, hprev, hlt⟩ := hs j hk
    have he : cut k (C y) = cut k (C x) := by
      funext i
      by_cases hi : i.val < k
      · simp [cut, hi, hprev i hi]
      · simp [cut, hi]
    have project : (parts (k+1)).image (cut k) = parts k := by
      simp only [parts, Finset.image_image, Function.comp_def, cut_cut]
    rw [← project]
    apply lt_of_le_of_ne Finset.card_image_le
    intro hcard
    have inj := Finset.card_image_iff.mp hcard
    have mem (z : G) : cut (k+1) (C z) ∈ parts (k+1) :=
      Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
    have he' := inj (mem y) (mem x) (by rw [cut_cut, cut_cut, he])
    apply hlt.ne
    simpa only [cut, if_pos (show j.val < k + 1 from Nat.lt_succ_self k)] using congrFun he' j
  have lower (k : ℕ) (hk : k ≤ r) : k < (parts k).card := by
    induction k with
    | zero => exact Finset.card_pos.mpr (Finset.univ_nonempty.image _)
    | succ k ih =>
      exact lt_of_le_of_lt (ih (Nat.le_of_succ_le hk)) (inc k hk)
  exact lt_of_lt_of_le (lower r le_rfl) (Finset.card_image_le.trans_eq (Finset.card_univ))

theorem first_quiet [Fintype G] [Nonempty G] (C : G → Profile n)
    (hn : Fintype.card G ≤ n) :
    ∃ r : Fin n, r.val < Fintype.card G ∧ Quiet C r ∧ ∀ j < r, ∃ x y, Drop C j x y := by
  classical
  have split (j : Fin n) (h : ¬ Quiet C j) : ∃ x y, Drop C j x y := by
    unfold Quiet at h
    push_neg at h
    exact h
  let Q := Finset.univ.filter (Quiet C)
  have hQ : Q.Nonempty := by
    by_contra he
    have ha (i : Fin n) (_ : i.val < n) : ∃ x y, Drop C i x y :=
      split i fun h => he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    exact hn.not_lt (split_bound C n le_rfl ha)
  let r := Q.min' hQ
  have before (j : Fin n) (hj : j < r) : ∃ x y, Drop C j x y :=
    split j fun h => hj.not_le (Q.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  exact ⟨r, split_bound C r.val r.isLt.le before,
    (Finset.mem_filter.mp (Q.min'_mem hQ)).2, before⟩

theorem Program.targets_empty [∀ x, Fintype (Z x)]
    {p : Program G I Z} {C : G → Profile n} {r : Fin n} (hq : Quiet C r)
    (i : Fin n) (hi : r < i) (ih : ∀ j < i, r < j → ∀ x, C x j = 0) (x : G) :
    p.targets C x i = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro z hz
  simp only [Program.targets, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  cases he : p.label x z with
  | none =>
    rw [he] at hz
    exact (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le r.val) hi)) hz
  | some y =>
    rw [he] at hz
    obtain ⟨j, hj, hdrop⟩ := hz
    have hle : r ≤ j := by omega
    rcases hle.eq_or_lt with rfl | hlt
    · exact hq x y hdrop
    · have hz' := ih j (by omega) hlt
      exact hdrop.2.ne ((hz' y).trans (hz' x).symm)

/-- Once every comparison set is empty, all *subsequent* objectives
vanish. The coefficient at the quiet index is unconstrained by this fact. -/
theorem Program.Solves.tail_zero [∀ x, Fintype (Z x)]
    {p : Program G I Z} {C : G → Profile n} (hc : p.Solves C C)
    {r : Fin n} (hq : Quiet C r) (i : Fin n) (hi : r < i) : ∀ x, C x i = 0 := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    intro x
    have hempty := Program.targets_empty (p := p) hq i hi ih x
    obtain ⟨u, _, hu⟩ := (hc x).mem
    exact (congrFun hu i).symm.trans (by rw [totals_apply, hempty, Finset.sum_empty])

/-- The score itself truncates for every packing, including competitors
that are suboptimal at some earlier stage. -/
theorem Program.Solves.truncate [∀ x, Fintype (Z x)]
    {p : Program G I Z} {C : G → Profile n} (hc : p.Solves C C)
    {r : Fin n} (hq : Quiet C r) (x : G) (L : Fin n → T → ℝ) (t : T) (u : Z x → ℝ) :
    value L t (totals (p.targets C x) u) =
      ∑ j ∈ Finset.Iic r, totals (p.targets C x) u j * L j t := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [Finset.mem_Iic] at hi
  have hempty := Program.targets_empty (p := p) hq i (not_le.mp hi)
    (fun j _ => hc.tail_zero hq j) x
  rw [totals_apply, hempty, Finset.sum_empty, zero_mul]

/-- The stopped local program of §2. Taking exactly |G| slots always
suffices, including the coefficient at the first quiet index. -/
theorem Program.ordered_prices [Fintype I] [∀ x, Fintype (Z x)] [Fintype G] [Nonempty G]
    (p : Program G I Z) :
    ∃ (C : G → Profile (Fintype.card G)) (r : Fin (Fintype.card G)),
      p.Solves C C ∧ Quiet C r ∧ (∀ j < r, ∃ x y, Drop C j x y) ∧
      (∀ j > r, ∀ x, C x j = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ x,
        Exposes (p.profiles C x) (C x) (weights (Fintype.card G)) ε ∧
        IsGreatest (value (weights (Fintype.card G)) ε '' p.profiles C x)
          (∑ j ∈ Finset.Iic r, C x j * logScale j.val ε) := by
  obtain ⟨C, hc, δ, hd, he⟩ := p.uniform_log (Fintype.card G)
  obtain ⟨r, _, hq, hs⟩ := first_quiet C le_rfl
  refine ⟨C, r, hc, hq, hs, hc.tail_zero hq, δ, hd, fun ε hp hlt x =>
    ⟨he ε hp hlt x, ?_⟩⟩
  have eq : (∑ j ∈ Finset.Iic r, C x j * logScale j.val ε) =
      value (weights (Fintype.card G)) ε (C x) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    rw [Finset.mem_Iic] at hj
    rw [hc.tail_zero hq j (not_le.mp hj) x, zero_mul]
  rw [eq]
  exact (he ε hp hlt x).greatest

/-- The margin used at the start of the transfer argument in §3. For
each fixed charge K, a single positive constant works for all drops. -/
theorem Separated.uniform_margin [Finite G] (h : Separated f L)
    (C : G → Profile n) (K : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in f, ∀ x y i j, Drop C i x y → i < j →
      b * L i t < value L t (C x) - value L t (C y) - K * L j t := by
  have small : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ x y i, Drop C i x y → b < C x i - C y i := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_all.mpr fun i => ?_
    by_cases hd : Drop C i x y
    · have hp := sub_pos.mpr hd.2
      exact (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)).mono fun _ hb _ => hb
    · exact eventually_of_forall fun _ h' => (hd h').elim
  have positive : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b := self_mem_nhdsWithin
  obtain ⟨b, hb, hsmall⟩ := (positive.and small).exists
  refine ⟨b, hb, eventually_all.mpr fun x => eventually_all.mpr fun y =>
    eventually_all.mpr fun i => eventually_all.mpr fun j => ?_⟩
  by_cases hd : Drop C i x y
  · by_cases hij : i < j
    · have he : ∀ k < i, C x k = C y k := fun k hk => (hd.1 k hk).symm
      have hl := (h.gap_limit he).sub ((h.ratio hij).const_mul K)
      rw [mul_zero, sub_zero] at hl
      filter_upwards [h.pos i, hl.eventually (lt_mem_nhds (hsmall x y i hd))] with t ht ht'
      intro _ _
      apply (lt_div_iff ht).mp
      rw [sub_div, mul_div_assoc]
      exact ht'
    · exact eventually_of_forall fun _ _ h' => (hij h').elim
  · exact eventually_of_forall fun _ h' => (hd h').elim

/-! ## The binary cube

Use the two Boolean values for the two signs. A column is any point
other than the current center. A point gets its good label exactly when
it belongs to the chosen support.
-/

section Cube

variable [Fintype I] [DecidableEq I] (good : Set (I → Bool)) [DecidablePred (· ∈ good)]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)

abbrev Other (x : good) := {z : I → Bool // z ≠ x.val}

def cubeProgram (hw : ∀ i, 0 ≤ w i) : Program good I (Other good) where
  rows x i := Finset.univ.filter fun z => z.val i ≠ x.val i
  label _ z := if h : z.val ∈ good then some ⟨z.val, h⟩ else none
  w := w
  cover x z := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp z.property
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  nonneg := hw

/-- A fixed packing on the final face works at every sufficiently small
parameter. The equality describes *all* optimal packings at once. -/
theorem cube_prices [Nonempty good] :
    let p := cubeProgram good w hw
    let m := Fintype.card good
    ∃ (C : good → Profile m) (r : Fin m), p.Solves C C ∧ Quiet C r ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ x : good,
        let P := packing (p.rows x) w
        let q := totals (p.targets C x)
        let score := fun u => ∑ j ∈ Finset.Iic r, q u j * logScale j.val ε
        IsGreatest (score '' P) (∑ j ∈ Finset.Iic r, C x j * logScale j.val ε) ∧
        {u ∈ P | ∀ v ∈ P, score v ≤ score u} = {u ∈ P | q u = C x} := by
  obtain ⟨C, r, hc, hq, _, _, δ, hd, hall⟩ := (cubeProgram good w hw).ordered_prices
  refine ⟨C, r, hc, hq, δ, hd, fun ε hp hlt x => ?_⟩
  obtain ⟨he, hmax⟩ := hall ε hp hlt x
  unfold Program.profiles at he hmax
  have hface := he.face
  rw [image_image] at hmax
  simp only [hc.truncate hq x (weights (Fintype.card good)) ε] at hmax hface
  exact ⟨hmax, hface⟩

end Cube

/-! ## Why compactness alone does not suffice -/

namespace Counterexample

/-- A closed box cut by a parabola in the space of objective values. -/
def region : Set (Profile 2) :=
  Icc (fun _ => -1) (fun _ => 1) ∩ {v | v 0 ≤ -(v 1)^2}

theorem compact : IsCompact region :=
  isCompact_Icc.inter_right (isClosed_le (continuous_apply 0) ((continuous_apply 1).pow 2).neg)

theorem convex : Convex ℝ region := by
  apply (convex_Icc _ _).inter
  intro u hu v hv a b ha hb hab
  change u 0 ≤ -(u 1)^2 at hu
  change v 0 ≤ -(v 1)^2 at hv
  change a * u 0 + b * v 0 ≤ -(a * u 1 + b * v 1)^2
  have hsq : (a * u 1 + b * v 1)^2 ≤ a * (u 1)^2 + b * (v 1)^2 := by
    calc
      _ ≤ (a * u 1 + b * v 1)^2 + a*b*(u 1 - v 1)^2 :=
        le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
      _ = (a+b) * (a * (u 1)^2 + b * (v 1)^2) := by ring
      _ = _ := by rw [hab, one_mul]
  have h := add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
  rw [mul_neg, mul_neg, ← neg_add] at h
  exact h.trans (neg_le_neg hsq)

theorem successive_zero : Successive region 0 := by
  refine ⟨⟨⟨fun _ => neg_nonpos.mpr zero_le_one, fun _ => zero_le_one⟩, by simp⟩, ?_⟩
  intro i v hv h
  have hpar : v 0 ≤ -(v 1)^2 := hv.2
  by_cases hi : i = 0
  · subst i
    exact hpar.trans (neg_nonpos.mpr (sq_nonneg _))
  · have hi' : i = 1 := by omega
    subst i
    have hv0 : v 0 = 0 := h 0 (by decide)
    change v 1 ≤ 0
    nlinarith

/-- For *every* pair of positive weights a feasible profile beats the
unique successive optimum. The challenger moves with the weights. -/
theorem beaten (L : Fin 2 → T → ℝ) (t : T) (h₀ : 0 < L 0 t) (h₁ : 0 < L 1 t) :
    ∃ v ∈ region, value L t 0 < value L t v := by
  let x := min 1 ((L 1 t / L 0 t) / 2)
  have hr := div_pos h₁ h₀
  have hx : 0 < x := lt_min zero_lt_one (half_pos hr)
  have hx1 : x ≤ 1 := min_le_left _ _
  have hx2 : x^2 ≤ 1 := by nlinarith
  have hs : x * L 0 t < L 1 t :=
    (lt_div_iff h₀).mp (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr))
  let v : Profile 2 := fun i => if i = 0 then -x^2 else x
  refine ⟨v, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i
    change -1 ≤ if i = 0 then -x^2 else x
    split
    · exact neg_le_neg hx2
    · linarith
  · intro i
    change (if i = 0 then -x^2 else x) ≤ 1
    split
    · exact (neg_nonpos.mpr (sq_nonneg _)).trans zero_le_one
    · exact hx1
  · change v 0 ≤ -(v 1)^2
    simp [v]
  · simp only [value, Fin.sum_univ_two, Pi.zero_apply, zero_mul, zero_add]
    have hv0 : v 0 = -x^2 := if_pos rfl
    have hv1 : v 1 = x := if_neg (by decide : (1 : Fin 2) ≠ 0)
    rw [hv0, hv1]
    calc
      0 < x * (L 1 t - x * L 0 t) := mul_pos hx (sub_pos.mpr hs)
      _ = _ := by ring

/-- Even two alternatives suffice for failure if the menu can be
chosen after seeing the weights. -/
theorem moving_pair (L : Fin 2 → T → ℝ) (t : T) (h₀ : 0 < L 0 t) (h₁ : 0 < L 1 t) :
    ∃ v, Successive {0, v} (0 : Profile 2) ∧ value L t 0 < value L t v := by
  obtain ⟨v, hv, hlt⟩ := beaten L t h₀ h₁
  have hs : ({0, v} : Set (Profile 2)) ⊆ region :=
    insert_subset_iff.mpr ⟨successive_zero.mem, singleton_subset_iff.mpr hv⟩
  exact ⟨v, ⟨by simp, fun i u hu => successive_zero.best i u (hs hu)⟩, hlt⟩

end Counterexample

end OrderedPrices
end

#print axioms OrderedPrices.Separated.gap_limit
#print axioms OrderedPrices.Separated.gap_bounds
#print axioms OrderedPrices.Separated.uniform_margin
#print axioms OrderedPrices.Separated.finite_max
#print axioms OrderedPrices.Exposes.greatest
#print axioms OrderedPrices.Exposes.face
#print axioms OrderedPrices.separated_iff_finite
#print axioms OrderedPrices.Separated.generated_max
#print axioms OrderedPrices.logScale_top
#print axioms OrderedPrices.weights_separated
#print axioms OrderedPrices.log_finite_max
#print axioms OrderedPrices.Rows.generated
#print axioms OrderedPrices.packing_generated
#print axioms OrderedPrices.packing_max
#print axioms OrderedPrices.packing_log_max
#print axioms OrderedPrices.Program.solve
#print axioms OrderedPrices.first_quiet
#print axioms OrderedPrices.Program.Solves.tail_zero
#print axioms OrderedPrices.Program.Solves.truncate
#print axioms OrderedPrices.Program.ordered_prices
#print axioms OrderedPrices.cube_prices
#print axioms OrderedPrices.Counterexample.compact
#print axioms OrderedPrices.Counterexample.convex
#print axioms OrderedPrices.Counterexample.successive_zero
#print axioms OrderedPrices.Counterexample.beaten
#print axioms OrderedPrices.Counterexample.moving_pair
