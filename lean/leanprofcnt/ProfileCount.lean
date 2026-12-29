import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Instances.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting bends in a terminal survival profile

For any base input at position zero, compare each entry with the base
entry in the same column. Every positive bend uses a distinct strict
deficit of positive slope. Deficits of slope zero account for a terminal
value below one and cannot also pay for a bend.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical

namespace ProfileCount

/-- A strict midpoint gap on arbitrarily small symmetric intervals in the ray. -/
def Knot (h : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ d < ε ∧ d ≤ t ∧
    h (t - d) + h (t + d) < h t + h t

/-- The base may be any input of position zero. No uniqueness is required. -/
structure Channel (I Y : Type*) [Fintype Y] where
  q : I → Y → ℝ
  θ : I → ℝ
  nonneg : ∀ i y, 0 ≤ q i y
  normalized : ∀ i, ∑ y, q i y = 1
  position : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1
  base : I
  at_zero : θ base = 0

namespace Channel
variable {I Y : Type*} [Fintype I] [Fintype Y] (E : Channel I Y)

def slope (i : I) (y : Y) : ℝ := E.q i y * E.θ i

def line (i : I) (y : Y) (t : ℝ) : ℝ := E.q i y + E.slope i y * t

theorem line_eq (i : I) (y : Y) (t : ℝ) :
    E.line i y t = E.q i y * (1 + E.θ i * t) := by
  unfold line slope
  ring

theorem slope_nonneg (i : I) (y : Y) : 0 ≤ E.slope i y :=
  mul_nonneg (E.nonneg i y) (E.position i).1

theorem base_flat (y : Y) : E.slope E.base y = 0 := by
  simp [slope, E.at_zero]

def column (y : Y) (t : ℝ) : ℝ :=
  univ.inf' ⟨E.base, mem_univ _⟩ (fun i => E.line i y t)

def profile (t : ℝ) : ℝ := ∑ y, E.column y t

theorem column_le (i : I) (y : Y) (t : ℝ) : E.column y t ≤ E.line i y t :=
  inf'_le _ (mem_univ i)

theorem attained (y : Y) (t : ℝ) : ∃ i, E.column y t = E.line i y t := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (s := univ) ⟨E.base, mem_univ _⟩
    (fun i => E.line i y t)
  exact ⟨i, hi⟩

/-- A line attaining the minimum at a tie with a strictly flatter line. -/
def Loss (t : ℝ) (i : I) (y : Y) : Prop :=
  E.column y t = E.line i y t ∧
  ∃ j, E.column y t = E.line j y t ∧ E.slope j y < E.slope i y

/-- A strict gap to a minimizer at t persists locally. Finiteness lets us
take this neighborhood simultaneously for every cell. -/
theorem nearby_minimizers (t : ℝ) :
    ∀ᶠ s in 𝓝 t, ∀ y i, E.column y s = E.line i y s → E.column y t = E.line i y t := by
  refine eventually_all.mpr fun y => eventually_all.mpr fun i => ?_
  rcases (E.column_le i y t).eq_or_lt with h | h
  · exact eventually_of_forall fun _ _ => h
  obtain ⟨j, hj⟩ := E.attained y t
  rw [hj] at h
  have cont (k : I) : ContinuousAt (E.line k y) t :=
    continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  filter_upwards [(cont j).eventually_lt (cont i) h] with s hs heq
  exact (hs.not_le (heq ▸ E.column_le j y s)).elim

/-- Extract a loss from the aggregate gap, even if several columns bend
at once or more than two lines meet. -/
theorem loss_of_knot {t : ℝ} (ht : Knot E.profile t) : ∃ i y, E.Loss t i y := by
  obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff.mp (E.nearby_minimizers t)
  obtain ⟨d, hd, hεd, _, gap⟩ := ht.2 ε hε
  have left := near (y := t - d) (by
    rw [Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hd]
    exact hεd)
  have right := near (y := t + d) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
    exact hεd)
  unfold profile at gap
  rw [← sum_add_distrib, ← sum_add_distrib] at gap
  obtain ⟨y, _, hy⟩ := exists_lt_of_sum_lt gap
  obtain ⟨i, hi⟩ := E.attained y (t - d)
  obtain ⟨j, hj⟩ := E.attained y (t + d)
  have hit := left y i hi
  have hjt := right y j hj
  refine ⟨i, y, hit, j, hjt, ?_⟩
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) hd.le
  unfold line at hi hj hit hjt
  linarith only [hi, hj, hit, hjt, hy, hmul]

theorem midpoint_le (y : Y) (t d : ℝ) :
    E.column y (t - d) + E.column y (t + d) ≤ E.column y t + E.column y t := by
  obtain ⟨i, hi⟩ := E.attained y t
  rw [hi]
  refine (add_le_add (E.column_le i y (t - d)) (E.column_le i y (t + d))).trans ?_
  unfold line
  exact le_of_eq (by ring)

/-- A strict slope tie at the minimum forces a gap at every positive radius. -/
theorem gap_of_loss {t : ℝ} {i : I} {y : Y} (hl : E.Loss t i y) {d : ℝ} (hd : 0 < d) :
    E.profile (t - d) + E.profile (t + d) < E.profile t + E.profile t := by
  unfold profile
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_lt_sum (fun z _ => E.midpoint_le z t d) ⟨y, mem_univ _, ?_⟩
  obtain ⟨hi, j, hj, hji⟩ := hl
  refine lt_of_le_of_lt (add_le_add (E.column_le i y (t - d)) (E.column_le j y (t + d))) ?_
  unfold line at hi hj ⊢
  linarith only [hi, hj, mul_pos (sub_pos.mpr hji) hd]

theorem knot_iff_loss (t : ℝ) :
    Knot E.profile t ↔ 0 < t ∧ ∃ i y, E.Loss t i y := by
  refine ⟨fun h => ⟨h.1, E.loss_of_knot h⟩, ?_⟩
  rintro ⟨ht, i, y, hl⟩
  refine ⟨ht, fun ε hε => ?_⟩
  obtain ⟨d, hd, hsmall⟩ := exists_between (lt_min ht hε)
  exact ⟨d, hd, (lt_min_iff.mp hsmall).2, (lt_min_iff.mp hsmall).1.le, E.gap_of_loss hl hd⟩

/-- A cell witnessing one loss is strictly above its envelope forever after. -/
theorem after_loss {t s : ℝ} {i : I} {y : Y} (hl : E.Loss t i y) (hs : t < s) :
    E.column y s < E.line i y s := by
  obtain ⟨hi, j, hj, hji⟩ := hl
  refine lt_of_le_of_lt (E.column_le j y s) ?_
  unfold line at hi hj ⊢
  linarith only [hi, hj, mul_pos (sub_pos.mpr hji) (sub_pos.mpr hs)]

theorem loss_unique {t s : ℝ} {i : I} {y : Y} (ht : E.Loss t i y) (hs : E.Loss s i y) :
    t = s := by
  rcases lt_trichotomy t s with h | h | h
  · exact ((E.after_loss ht h).ne hs.1).elim
  · exact h
  · exact ((E.after_loss hs h).ne ht.1).elim

/-! ## Strict deficits relative to the chosen base -/

theorem outcomes : (univ : Finset Y).Nonempty := by
  by_contra h
  have hn := E.normalized E.base
  rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hn
  exact zero_ne_one hn

def smaller (i : I) : Finset Y := univ.filter fun y => E.q i y < E.q E.base y

/-- Normalization rules out strict deficits in every column of one row. -/
theorem smaller_card (i : I) : (E.smaller i).card ≤ Fintype.card Y - 1 := by
  obtain ⟨y, hy, hle⟩ := exists_le_of_sum_le E.outcomes
    (show ∑ y, E.q E.base y ≤ ∑ y, E.q i y by rw [E.normalized, E.normalized])
  have hss : E.smaller i ⊂ (univ : Finset Y) := by
    refine (ssubset_iff_of_subset (subset_univ _)).mpr ⟨y, hy, fun h => ?_⟩
    exact hle.not_lt (mem_filter.mp h).2
  exact Nat.le_sub_one_of_lt (card_lt_card hss)

/-- A cell is a pair of a row and a column. The dependent pair allows
summing the number of eligible columns separately for each row. -/
def deficits : Finset (Σ _ : I, Y) := (univ.erase E.base).sigma E.smaller

theorem mem_deficits {c : Σ _ : I, Y} :
    c ∈ E.deficits ↔ E.q c.1 c.2 < E.q E.base c.2 := by
  rw [deficits, mem_sigma, mem_erase, smaller, mem_filter]
  refine ⟨fun h => h.2.2, fun h => ⟨⟨?_, mem_univ _⟩, mem_univ _, h⟩⟩
  intro he
  rw [he] at h
  exact lt_irrefl _ h

theorem deficits_card :
    E.deficits.card ≤ (Fintype.card I - 1) * (Fintype.card Y - 1) := by
  rw [deficits, card_sigma]
  refine (sum_le_card_nsmul _ _ _ (fun i _ => E.smaller_card i)).trans ?_
  rw [card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]

def flatDeficits := E.deficits.filter fun c => E.slope c.1 c.2 = 0

def risingDeficits := E.deficits.filter fun c => ¬ E.slope c.1 c.2 = 0

theorem loss_deficit {t : ℝ} {i : I} {y : Y} (ht : 0 < t) (hl : E.Loss t i y) :
    0 < E.slope i y ∧ E.q i y < E.q E.base y := by
  obtain ⟨hi, j, _, hji⟩ := hl
  have hp := lt_of_le_of_lt (E.slope_nonneg j y) hji
  have hb := E.column_le E.base y t
  rw [hi, line, line, E.base_flat, zero_mul, add_zero] at hb
  exact ⟨hp, lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hp ht)) hb⟩

/-- Choose one losing cell per knot. Only the restriction of the map to
the knot set matters. A tie between several witnesses needs no tie rule. -/
theorem knot_injection :
    ∃ f : ℝ → (Σ _ : I, Y),
      Set.MapsTo f {t | Knot E.profile t} (↑E.risingDeficits) ∧
      Set.InjOn f {t | Knot E.profile t} := by
  have pick : ∀ t, ∃ c : Σ _ : I, Y, Knot E.profile t → E.Loss t c.1 c.2 := by
    intro t
    by_cases ht : Knot E.profile t
    · obtain ⟨i, y, hl⟩ := E.loss_of_knot ht
      exact ⟨⟨i, y⟩, fun _ => hl⟩
    · obtain ⟨y, _⟩ := E.outcomes
      exact ⟨⟨E.base, y⟩, fun h => (ht h).elim⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp pick
  refine ⟨f, ?_, ?_⟩
  · intro t ht
    obtain ⟨hp, hq⟩ := E.loss_deficit ht.1 (hf t ht)
    exact mem_filter.mpr ⟨E.mem_deficits.mpr hq, hp.ne'⟩
  · intro t ht s hs he
    have h := hf s hs
    rw [← he] at h
    exact E.loss_unique (hf t ht) h

theorem knots_finite : {t | Knot E.profile t}.Finite := by
  obtain ⟨f, hm, hi⟩ := E.knot_injection
  exact Set.Finite.of_finite_image (E.risingDeficits.finite_toSet.subset hm.image_subset) hi

/-- All positive knots, with no prior bound on how many there are. -/
def knots : Finset ℝ := E.knots_finite.toFinset

theorem mem_knots {t : ℝ} : t ∈ E.knots ↔ Knot E.profile t := E.knots_finite.mem_toFinset

theorem count_deficits : E.knots.card + E.flatDeficits.card ≤ E.deficits.card := by
  obtain ⟨f, hm, hi⟩ := E.knot_injection
  have hk : E.knots.card ≤ E.risingDeficits.card :=
    card_le_card_of_injOn f (fun _ h => hm (E.mem_knots.mp h))
      (fun _ h _ h' => hi (E.mem_knots.mp h) (E.mem_knots.mp h'))
  have partition : E.flatDeficits.card + E.risingDeficits.card = E.deficits.card :=
    filter_card_add_filter_neg_card_eq_card (s := E.deficits) (fun c => E.slope c.1 c.2 = 0)
  rw [← partition, add_comm]
  exact Nat.add_le_add_left hk _

/-- The upper bound in (4), strengthened by the count of all flat deficits. -/
theorem count_with_flat :
    E.knots.card + E.flatDeficits.card ≤ (Fintype.card I - 1) * (Fintype.card Y - 1) :=
  E.count_deficits.trans E.deficits_card

theorem count_upper :
    E.knots.card ≤ (Fintype.card I - 1) * (Fintype.card Y - 1) :=
  (Nat.le_add_right _ E.flatDeficits.card).trans E.count_with_flat

/-! ## Terminal value on the full ray -/

def flatRows (y : Y) : Finset I := univ.filter fun i => E.slope i y = 0

theorem flatRows_nonempty (y : Y) : (E.flatRows y).Nonempty :=
  ⟨E.base, mem_filter.mpr ⟨mem_univ _, E.base_flat y⟩⟩

/-- Minimum of the constant lines. These include all zero entries,
even those in rows at a strictly positive position. -/
def terminalColumn (y : Y) : ℝ :=
  (E.flatRows y).inf' (E.flatRows_nonempty y) (fun i => E.q i y)

def terminal : ℝ := ∑ y, E.terminalColumn y

theorem terminalColumn_le {i : I} {y : Y} (h : E.slope i y = 0) :
    E.terminalColumn y ≤ E.q i y :=
  inf'_le (s := E.flatRows y) _ (mem_filter.mpr ⟨mem_univ i, h⟩)

theorem terminalColumn_attained (y : Y) :
    ∃ i, E.slope i y = 0 ∧ E.terminalColumn y = E.q i y := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_inf' (E.flatRows_nonempty y) (fun i => E.q i y)
  exact ⟨i, (mem_filter.mp hi).2, he⟩

theorem column_le_terminal (y : Y) (t : ℝ) : E.column y t ≤ E.terminalColumn y := by
  obtain ⟨i, hi, he⟩ := E.terminalColumn_attained y
  simpa only [line, hi, zero_mul, add_zero, he] using E.column_le i y t

theorem eventually_terminalColumn (y : Y) :
    ∀ᶠ t in atTop, E.column y t = E.terminalColumn y := by
  have all_rows : ∀ᶠ t in atTop, ∀ i, E.terminalColumn y ≤ E.line i y t := by
    refine eventually_all.mpr fun i => ?_
    rcases (E.slope_nonneg i y).eq_or_lt with h | h
    · apply eventually_of_forall
      intro t
      rw [line, ← h, zero_mul, add_zero]
      exact E.terminalColumn_le h.symm
    · filter_upwards [eventually_gt_atTop (E.terminalColumn y / E.slope i y)] with t ht
      have hlt := (div_lt_iff h).mp ht
      rw [mul_comm] at hlt
      exact hlt.le.trans (le_add_of_nonneg_left (E.nonneg i y))
  filter_upwards [all_rows] with t ht
  exact le_antisymm (E.column_le_terminal y t) (le_inf' _ _ (fun i _ => ht i))

theorem eventually_terminal : E.profile =ᶠ[atTop] fun _ => E.terminal := by
  have hall := eventually_all.mpr E.eventually_terminalColumn
  filter_upwards [hall] with t ht
  exact sum_congr rfl (fun y _ => ht y)

theorem terminal_limit : Tendsto E.profile atTop (𝓝 E.terminal) :=
  E.eventually_terminal.tendsto

theorem terminal_le_one : E.terminal ≤ 1 := by
  rw [← E.normalized E.base]
  exact sum_le_sum fun y _ => E.terminalColumn_le (E.base_flat y)

/-- A strict terminal shortfall occurs exactly when a flat deficit exists. -/
theorem terminal_lt_iff : E.terminal < 1 ↔ E.flatDeficits.Nonempty := by
  rw [← E.normalized E.base, terminal]
  constructor
  · intro h
    obtain ⟨y, _, hy⟩ := exists_lt_of_sum_lt h
    obtain ⟨i, hi, he⟩ := E.terminalColumn_attained y
    rw [he] at hy
    exact ⟨⟨i, y⟩, mem_filter.mpr ⟨E.mem_deficits.mpr hy, hi⟩⟩
  · rintro ⟨c, hc⟩
    obtain ⟨hm, hz⟩ := mem_filter.mp hc
    exact sum_lt_sum (fun y _ => E.terminalColumn_le (E.base_flat y))
      ⟨c.2, mem_univ _, lt_of_le_of_lt (E.terminalColumn_le hz) (E.mem_deficits.mp hm)⟩

theorem count_of_terminal_lt (h : E.terminal < 1) :
    E.knots.card + 1 ≤ (Fintype.card I - 1) * (Fintype.card Y - 1) := by
  have hp : 1 ≤ E.flatDeficits.card := card_pos.mpr (E.terminal_lt_iff.mp h)
  exact (Nat.add_le_add_left hp _).trans E.count_with_flat

/-- In (3), B may be supplied as an externally specified limit. -/
theorem count_at_limit {B : ℝ} (hB : Tendsto E.profile atTop (𝓝 B)) :
    E.knots.card + (if B < 1 then 1 else 0) ≤
      (Fintype.card I - 1) * (Fintype.card Y - 1) := by
  rw [tendsto_nhds_unique hB E.terminal_limit]
  split
  · exact E.count_of_terminal_lt ‹_›
  · exact E.count_upper

/-- Binary outcomes, necessity in (3). -/
theorem binary_lower (binary : Fintype.card Y = 2) {B : ℝ}
    (hB : Tendsto E.profile atTop (𝓝 B)) :
    E.knots.card + 1 + (if B < 1 then 1 else 0) ≤ Fintype.card I := by
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨E.base⟩
  have hc := E.count_at_limit hB
  rw [binary, show 2 - 1 = (1 : ℕ) by rfl, mul_one] at hc
  omega

theorem binary_lower_of_lt (binary : Fintype.card Y = 2) {B : ℝ}
    (hB : Tendsto E.profile atTop (𝓝 B)) (hb : B < 1) :
    E.knots.card + 2 ≤ Fintype.card I := by
  simpa only [if_pos hb, Nat.add_assoc] using E.binary_lower binary hB

/-! ## A target specified only on the nonnegative ray -/

/-- A realization preserves all prescribed strict knots, including a
radius whose left endpoint is zero. -/
theorem knots_of_realization {h : ℝ → ℝ} (agree : ∀ t, 0 ≤ t → E.profile t = h t)
    {K : Finset ℝ} (hk : ∀ t ∈ K, Knot h t) : K ⊆ E.knots := by
  intro t hmem
  obtain ⟨ht, hs⟩ := hk t hmem
  refine E.mem_knots.mpr ⟨ht, fun ε he => ?_⟩
  obtain ⟨d, hd, hsmall, hle, hgap⟩ := hs ε he
  refine ⟨d, hd, hsmall, hle, ?_⟩
  rw [agree _ (sub_nonneg.mpr hle), agree _ (add_nonneg ht.le hd.le), agree _ ht.le]
  exact hgap

theorem binary_realization_lower {h : ℝ → ℝ} (agree : ∀ t, 0 ≤ t → E.profile t = h t)
    {K : Finset ℝ} (hk : ∀ t ∈ K, Knot h t) (binary : Fintype.card Y = 2)
    {B : ℝ} (hB : Tendsto h atTop (𝓝 B)) :
    K.card + 1 + (if B < 1 then 1 else 0) ≤ Fintype.card I := by
  have he : h =ᶠ[atTop] E.profile := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (agree t ht).symm
  exact (Nat.add_le_add_right (Nat.add_le_add_right
    (card_le_card (E.knots_of_realization agree hk)) 1) _).trans
    (E.binary_lower binary (hB.congr' he))

end Channel

/-! ## From the explicit hinge formula (1) to the binary lower bound -/

namespace Hinge

def target (a : ℝ) (K : Finset ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  a + ∑ u ∈ K, γ u * min (1 + t) (1 + u)

theorem target_limit (a : ℝ) (K : Finset ℝ) (γ : ℝ → ℝ) :
    Tendsto (target a K γ) atTop (𝓝 (a + ∑ u ∈ K, γ u * (1 + u))) := by
  have hall : ∀ᶠ t in atTop, ∀ u ∈ K, u ≤ t :=
    (eventually_all_finset K).mpr fun u _ => eventually_ge_atTop u
  apply EventuallyEq.tendsto
  filter_upwards [hall] with t ht
  exact congrArg (a + ·) (sum_congr rfl fun u hu =>
    congrArg (γ u * ·) (min_eq_right (add_le_add_left (ht u hu) 1)))

theorem target_knot (a : ℝ) {K : Finset ℝ} {γ : ℝ → ℝ}
    (hg : ∀ u ∈ K, 0 < γ u) {t : ℝ} (ht : 0 < t) (hm : t ∈ K) :
    Knot (target a K γ) t := by
  refine ⟨ht, fun ε he => ?_⟩
  obtain ⟨d, hd, hs⟩ := exists_between (lt_min ht he)
  refine ⟨d, hd, (lt_min_iff.mp hs).2, (lt_min_iff.mp hs).1.le, ?_⟩
  let g := fun u x => γ u * min (1 + x) (1 + u)
  have weak (u : ℝ) (hu : u ∈ K) : g u (t - d) + g u (t + d) ≤ g u t + g u t := by
    dsimp only [g]
    rw [← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hg u hu).le
    rcases le_total (1 + t) (1 + u) with h | h
    · rw [min_eq_left h]
      linarith only [min_le_left (1 + (t - d)) (1 + u), min_le_left (1 + (t + d)) (1 + u)]
    · rw [min_eq_right h]
      exact add_le_add (min_le_right _ _) (min_le_right _ _)
  have strict : g t (t - d) + g t (t + d) < g t t + g t t := by
    dsimp only [g]
    rw [← mul_add, ← mul_add, min_self]
    apply mul_lt_mul_of_pos_left _ (hg t hm)
    linarith only [hd, min_le_left (1 + (t - d)) (1 + t), min_le_right (1 + (t + d)) (1 + t)]
  have hsum := sum_lt_sum weak ⟨t, hm, strict⟩
  rw [sum_add_distrib, sum_add_distrib] at hsum
  dsimp only [g] at hsum
  unfold target
  linarith only [hsum]

/-- The specified positive drops alone certify the required number of
distinct knots. No input about the shape or limit of the envelope is needed. -/
theorem binary_lower {I Y : Type*} [Fintype I] [Fintype Y] (E : Channel I Y)
    (binary : Fintype.card Y = 2) (a : ℝ) (K : Finset ℝ) (γ : ℝ → ℝ)
    (hp : ∀ u ∈ K, 0 < u) (hg : ∀ u ∈ K, 0 < γ u)
    (agree : ∀ t, 0 ≤ t → E.profile t = target a K γ t) :
    K.card + 1 + (if a + ∑ u ∈ K, γ u * (1 + u) < 1 then 1 else 0) ≤ Fintype.card I :=
  E.binary_realization_lower agree (fun t ht => target_knot a hg (hp t ht) ht)
    binary (target_limit a K γ)

end Hinge

/-! ## Sharpness of (4)

Here n and m count the extra inputs and outcomes beyond the first.
Column zero takes the unused row mass. Each other column has its own
decreasing sequence of crossing times between adjacent inputs.
-/

namespace Sharpness

variable {n m : ℕ}

/-- A sequence that decreases through index k and increases afterwards
has its global minimum at k. -/
theorem valley (v : Fin (n + 1) → ℝ) (k : Fin n)
    (left : ∀ j : Fin n, j < k → v j.succ ≤ v j.castSucc)
    (right : ∀ j : Fin n, k ≤ j → v j.castSucc ≤ v j.succ)
    (i : Fin (n + 1)) : v k.castSucc ≤ v i := by
  rcases le_total i k.castSucc with hi | hi
  · induction i using Fin.reverseInduction with
    | last => exact (k.isLt.not_le hi).elim
    | cast j ih =>
      rcases hi.eq_or_lt with he | hl
      · exact le_of_eq (congrArg v he.symm)
      · exact (ih hl).trans (left j hl)
  · induction i using Fin.induction with
    | zero => exact le_of_eq (congrArg v (le_antisymm hi (Fin.zero_le _)))
    | succ j ih =>
      rcases hi.eq_or_lt with he | hl
      · exact le_of_eq (congrArg v he)
      · have hkj : k ≤ j := Nat.lt_succ_iff.mp hl
        exact (ih hkj).trans (right j hkj)

structure Schedule (n m : ℕ) where
  θ : Fin (n + 1) → ℝ
  start : θ 0 = 0
  finish : θ (Fin.last n) = 1
  increasing : StrictMono θ
  τ : Fin n → Fin m → ℝ
  positive : ∀ i y, 0 < τ i y
  decreasing : ∀ y, StrictAnti (fun i => τ i y)

namespace Schedule
variable (S : Schedule n m)

theorem position (i : Fin (n + 1)) : 0 ≤ S.θ i ∧ S.θ i ≤ 1 := by
  have l := S.increasing.monotone (Fin.zero_le i)
  have r := S.increasing.monotone (Fin.le_last i)
  rw [S.start] at l
  rw [S.finish] at r
  exact ⟨l, r⟩

/-- Reserve 1/(m+1) in each of the m columns of the first row.
Each next entry is determined by its required crossing time. -/
def entry (i : Fin (n + 1)) (y : Fin m) : ℝ :=
  Fin.induction (motive := fun _ => ℝ) (1 / ((m : ℝ) + 1))
    (fun j q => q * (1 + S.θ j.castSucc * S.τ j y) / (1 + S.θ j.succ * S.τ j y)) i

theorem step (j : Fin n) (y : Fin m) :
    S.entry j.succ y = S.entry j.castSucc y * (1 + S.θ j.castSucc * S.τ j y) /
      (1 + S.θ j.succ * S.τ j y) := by
  unfold entry
  rw [Fin.induction_succ]

theorem factor_pos (i : Fin (n + 1)) (j : Fin n) (y : Fin m) :
    0 < 1 + S.θ i * S.τ j y :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (S.position i).1 (S.positive j y).le)

theorem entry_pos (i : Fin (n + 1)) (y : Fin m) : 0 < S.entry i y := by
  induction i using Fin.induction with
  | zero =>
    simp only [entry, Fin.induction_zero]
    exact div_pos one_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
  | succ j ih =>
    rw [S.step]
    exact div_pos (mul_pos ih (S.factor_pos _ j y)) (S.factor_pos _ j y)

theorem entry_drop (j : Fin n) (y : Fin m) : S.entry j.succ y < S.entry j.castSucc y := by
  rw [S.step, div_lt_iff (S.factor_pos _ j y)]
  exact mul_lt_mul_of_pos_left (add_lt_add_left
    (mul_lt_mul_of_pos_right (S.increasing j.castSucc_lt_succ) (S.positive j y)) _)
    (S.entry_pos _ y)

theorem total_lt (i : Fin (n + 1)) : ∑ y, S.entry i y < 1 := by
  have h : ∀ y, S.entry i y ≤ 1 / ((m : ℝ) + 1) := by
    intro y
    induction i using Fin.induction with
    | zero => simp only [entry, Fin.induction_zero, le_refl]
    | succ j ih => exact (S.entry_drop j y).le.trans ih
  refine lt_of_le_of_lt (sum_le_card_nsmul _ _ _ (fun y _ => h y)) ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact (div_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)).mpr
    (lt_add_of_pos_right _ one_pos)

def row (i : Fin (n + 1)) : Fin (m + 1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) (1 - ∑ y, S.entry i y) (S.entry i)

theorem row_pos (i : Fin (n + 1)) (y : Fin (m + 1)) : 0 < S.row i y := by
  cases y using Fin.cases with
  | zero => simpa only [row, Fin.cons_zero] using sub_pos.mpr (S.total_lt i)
  | succ j => simpa only [row, Fin.cons_succ] using S.entry_pos i j

def channel : Channel (Fin (n + 1)) (Fin (m + 1)) where
  q := S.row
  θ := S.θ
  nonneg i y := (S.row_pos i y).le
  normalized i := by
    rw [Fin.sum_univ_succ]
    simp only [row, Fin.cons_zero, Fin.cons_succ, sub_add_cancel]
  position := S.position
  base := 0
  at_zero := S.start

theorem cell (i : Fin (n + 1)) (y : Fin m) : S.channel.q i y.succ = S.entry i y := by
  simp only [channel, row, Fin.cons_succ]

theorem adjacent (j : Fin n) (y : Fin m) :
    S.channel.line j.succ y.succ (S.τ j y) = S.channel.line j.castSucc y.succ (S.τ j y) ∧
    S.channel.slope j.castSucc y.succ < S.channel.slope j.succ y.succ := by
  have he : S.channel.line j.succ y.succ (S.τ j y) =
      S.channel.line j.castSucc y.succ (S.τ j y) := by
    rw [Channel.line_eq, Channel.line_eq, S.cell, S.cell, S.step]
    exact div_mul_cancel₀ _ (S.factor_pos j.succ j y).ne'
  refine ⟨he, (mul_lt_mul_right (S.positive j y)).mp ?_⟩
  rw [Channel.line, Channel.line, S.cell, S.cell] at he
  linarith only [he, S.entry_drop j y]

theorem difference (j : Fin n) (y : Fin m) (t : ℝ) :
    S.channel.line j.succ y.succ t - S.channel.line j.castSucc y.succ t =
      (S.channel.slope j.succ y.succ - S.channel.slope j.castSucc y.succ) * (t - S.τ j y) := by
  have he := (S.adjacent j y).1
  unfold Channel.line at he ⊢
  linarith only [he]

/-- At a scheduled crossing every other line lies weakly above the
two crossing lines. This is where the order of crossing times matters. -/
theorem scheduled_knot (k : Fin n) (y : Fin m) : S.τ k y ∈ S.channel.knots := by
  let v := fun i => S.channel.line i y.succ (S.τ k y)
  have left (j : Fin n) (hj : j < k) : v j.succ ≤ v j.castSucc := by
    apply sub_nonpos.mp
    dsimp only [v]
    rw [S.difference]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (S.adjacent j y).2.le)
      (sub_nonpos.mpr (S.decreasing y hj).le)
  have right (j : Fin n) (hj : k ≤ j) : v j.castSucc ≤ v j.succ := by
    apply sub_nonneg.mp
    dsimp only [v]
    rw [S.difference]
    exact mul_nonneg (sub_nonneg.mpr (S.adjacent j y).2.le)
      (sub_nonneg.mpr ((S.decreasing y).antitone hj))
  have hmin : S.channel.column y.succ (S.τ k y) = v k.castSucc :=
    le_antisymm (S.channel.column_le _ _ _) (le_inf' _ _ (fun i _ => valley v k left right i))
  obtain ⟨he, hlt⟩ := S.adjacent k y
  rw [Channel.mem_knots, Channel.knot_iff_loss]
  exact ⟨S.positive k y, k.succ, y.succ, hmin.trans he.symm, k.castSucc, hmin, hlt⟩

end Schedule

/-- Realize any strictly ordered list of n*m positive knots. Reverse the
row index when assigning consecutive blocks to ensure decreasing times. -/
theorem prescribed (hn : 0 < n) (f : Fin (n * m) → ℝ) (hf : StrictMono f)
    (hp : ∀ i, 0 < f i) :
    ∃ E : Channel (Fin (n + 1)) (Fin (m + 1)),
      (∀ i y, 0 < E.q i y) ∧ StrictMono E.θ ∧ E.θ 0 = 0 ∧ E.θ (Fin.last n) = 1 ∧
      E.knots = univ.image f := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let S : Schedule n m :=
    { θ := fun i => (i.val : ℝ) / n
      start := by simp
      finish := by simp [hn'.ne']
      increasing := fun _ _ h => (div_lt_div_right hn').mpr (Nat.cast_lt.mpr h)
      τ := fun i y => f (finProdFinEquiv (i.rev, y))
      positive := fun _ _ => hp _
      decreasing := by
        intro y i j h
        apply hf
        change (finProdFinEquiv (j.rev, y)).val < (finProdFinEquiv (i.rev, y)).val
        rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
        have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le y.val) y.isLt
        exact Nat.add_lt_add_left
          (Nat.mul_lt_mul_of_pos_left (Fin.rev_lt_rev.mpr h) hm) _ }
  refine ⟨S.channel, S.row_pos, S.increasing, S.start, S.finish, Eq.symm ?_⟩
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨a, _, rfl⟩ := mem_image.mp ht
    obtain ⟨⟨i, y⟩, rfl⟩ := finProdFinEquiv.surjective a
    have h := S.scheduled_knot i.rev y
    change f (finProdFinEquiv (i.rev.rev, y)) ∈ S.channel.knots at h
    rwa [Fin.rev_rev] at h
  · rw [card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using S.channel.count_upper

/-- The maximum in (4) is attained with strictly positive entries and
pairwise distinct positions spanning the full unit interval. -/
theorem attainable (n m : ℕ) (hn : 0 < n) :
    ∃ E : Channel (Fin (n + 1)) (Fin (m + 1)),
      (∀ i y, 0 < E.q i y) ∧ StrictMono E.θ ∧ E.θ 0 = 0 ∧ E.θ (Fin.last n) = 1 ∧
      E.knots.card = n * m := by
  let f := fun i : Fin (n * m) => (i.val : ℝ) + 1
  have hf : StrictMono f := fun _ _ h => add_lt_add_right (Nat.cast_lt.mpr h) _
  have hp : ∀ i, 0 < f i := fun _ => add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  obtain ⟨E, hq, hi, hs, he, hk⟩ := prescribed hn f hf hp
  refine ⟨E, hq, hi, hs, he, ?_⟩
  rw [hk, card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]

end Sharpness

#print axioms Channel.knot_iff_loss
#print axioms Channel.count_deficits
#print axioms Channel.count_with_flat
#print axioms Channel.count_upper
#print axioms Channel.terminal_limit
#print axioms Channel.terminal_lt_iff
#print axioms Channel.count_at_limit
#print axioms Channel.binary_lower
#print axioms Channel.binary_lower_of_lt
#print axioms Channel.binary_realization_lower
#print axioms Hinge.binary_lower
#print axioms Sharpness.prescribed
#print axioms Sharpness.attainable

end ProfileCount
