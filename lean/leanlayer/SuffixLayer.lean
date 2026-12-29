import Bridge
import Weight
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.FundThmCalculus

/-!
# One preferred suffix, Chapter 3, equations (13)–(15)

Fix an input and a prefix before integrating. Each such integral is bounded
by the same record-dependent integral. This puts the two finite maxima in
(13) on the safe side of the inequality without interchanging them with an
integral or choosing a fresh input at each report.
-/

open Finset MeasureTheory ReadCost.Chain
noncomputable section
namespace Switch.Global.SuffixLayer

local notation "μ" => volume.restrict (Set.Ioo (0 : ℝ) 1)

/-! ## The normalized layer, equation (14) -/

/-- The diagonal of the secant formula in Weight is (1 + g*c)/(1 + g*t)^2.
We verify below that this is the derivative of the response at t ≥ 0. -/
def density (g c t : ℝ) : ℝ := ReadCost.Chain.slope g c t t

def layer (g c x : ℝ) := (Set.Ioc c x).indicator (density g c)

private theorem den_pos {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) : 0 < 1 + g*t :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hg ht)

theorem response_deriv {g c t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) :
    HasDerivAt (response g c) (density g c t) t := by
  have hd := ((hasDerivAt_id' t).const_mul g).const_add (1 : ℝ)
  have hn := (hasDerivAt_id' t).sub_const c
  apply (hn.div hd (den_pos hg ht).ne').congr_deriv
  unfold density ReadCost.Chain.slope
  rw [div_div, pow_two]
  ring

/-- (14), with the original strict lower test and weak upper test.
The change from (0,1) to (0,1] is an equality of restricted measures. -/
theorem layer_integral {g c x : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hcx : c ≤ x) (hx : x ≤ 1) :
    Integrable (layer g c x) μ ∧ (∫ t, layer g c x t ∂μ) = response g c x := by
  have hd : ContinuousOn (fun t => 1 + g*t) (Set.Icc c x) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have nz : ∀ t ∈ Set.Icc c x, 1 + g*t ≠ 0 :=
    fun _ ht => (den_pos hg (hc.trans ht.1)).ne'
  have hcont : ContinuousOn (density g c) (Set.Icc c x) :=
    (continuousOn_const.div hd nz).div hd nz
  have hint : IntervalIntegrable (density g c) volume c x :=
    hcont.intervalIntegrable_of_Icc hcx
  have sub := Set.Ioc_subset_Ioc hc hx
  unfold layer
  rw [restrict_Ioo_eq_restrict_Ioc, integrable_indicator_iff measurableSet_Ioc,
    integral_indicator measurableSet_Ioc, IntegrableOn, Measure.restrict_restrict_of_subset sub]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hcx).mp hint, ?_⟩
  have hder : ∀ t ∈ Set.uIcc c x, HasDerivAt (response g c) (density g c t) t := by
    rw [Set.uIcc_of_le hcx]
    exact fun _ ht => response_deriv hg (hc.trans ht.1)
  rw [← intervalIntegral.integral_of_le hcx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  simp [response]

/-! ## Comparing signed increments, equation (15) -/

/-- Summation by parts with a delayed start. The path B need only dominate L
after a step carrying positive weight. No sign condition on the changes of L
and no monotonicity condition at the end of the prefix are required. -/
theorem weighted_comparison (L B w : ℕ → ℝ) (l k : ℕ)
    (hstart : B l = L l)
    (hnn : ∀ j, j < k → 0 ≤ w j)
    (hpay : ∀ j, j < k → 0 < w j → l ≤ j ∧ L (j+1) ≤ B (j+1))
    (hfall : ∀ j, l ≤ j → j+1 < k → w (j+1) ≤ w j) :
    ∑ j ∈ range k, w j * (L (j+1) - L j) ≤
    ∑ j ∈ range k, w j * (B (j+1) - B j) := by
  -- Subtract the signed sums. Each difference pays for the change in v * D.
  -- The terminal value vanishes because v is cut off at k.
  let D (j : ℕ) := B j - L j
  let v (j : ℕ) := if j < k then w j else 0
  have hD : D l = 0 := sub_eq_zero.mpr hstart
  have initial : v 0 * D 0 = 0 := by
    dsimp only [v]
    split
    next h =>
      rcases (hnn 0 h).eq_or_lt with hz | hp
      · rw [← hz, zero_mul]
      · have hl := Nat.eq_zero_of_le_zero (hpay 0 h hp).1
        rw [← hl, hD, mul_zero]
    next => exact zero_mul _
  have step (j : ℕ) (hj : j < k) :
      v (j+1) * D (j+1) ≤ w j * D (j+1) := by
    have safe : 0 ≤ w j * D (j+1) := by
      rcases (hnn j hj).eq_or_lt with hz | hp
      · rw [← hz, zero_mul]
      · exact mul_nonneg hp.le (sub_nonneg.mpr (hpay j hj hp).2)
    dsimp only [v]
    split
    next hj' =>
      rcases (hnn (j+1) hj').eq_or_lt with hz | hp
      · rwa [← hz, zero_mul]
      rcases (hpay (j+1) hj' hp).1.eq_or_lt with he | hl
      · rw [← he, hD, mul_zero, mul_zero]
      have h := hfall j (Nat.le_of_lt_succ hl) hj'
      exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hpay j hj (hp.trans_le h)).2)
    next => rwa [zero_mul]
  apply sub_nonneg.mp
  rw [← sum_sub_distrib]
  calc
    0 = ∑ j ∈ range k, (v (j+1) * D (j+1) - v j * D j) := by
      rw [sum_range_sub (fun j => v j * D j), initial]
      simp [v]
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      have h := mem_range.mp hj
      have hv : v j = w j := if_pos h
      rw [hv]
      apply (sub_le_sub_right (step j h) _).trans
      dsimp only [D]
      exact le_of_eq (by ring)

/-- Record envelope initialized at the first active likelihood. The update
at step j includes the right endpoint j+1 only when j is active. -/
def envelope (L : ℕ → ℝ) (A : Finset ℕ) (l : ℕ) : ℕ → ℝ
  | 0 => L l
  | j+1 => if j ∈ A then max (envelope L A l j) (L (j+1)) else envelope L A l j

/-- A single record's contribution to the Shtarkov excess. The baseline
uses the same earliest active index for every record. -/
def excessAt (L : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  if h : A.Nonempty then
    A.sup' h (fun j => max (L j) (L (j+1))) - L (A.min' h)
  else 0

private theorem envelope_start (L : ℕ → ℝ) {A : Finset ℕ} (h : A.Nonempty) :
    envelope L A (A.min' h) (A.min' h) = L (A.min' h) := by
  suffices ∀ j, j ≤ A.min' h → envelope L A (A.min' h) j = L (A.min' h) from
    this _ le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have out : j ∉ A := fun hjA => (Nat.not_lt.mpr (min'_le A j hjA)) hj
    rw [envelope, if_neg out, ih (Nat.le_of_succ_le hj)]

private theorem envelope_le (L : ℕ → ℝ) {A : Finset ℕ} (h : A.Nonempty) (n : ℕ) :
    envelope L A (A.min' h) n ≤ A.sup' h (fun j => max (L j) (L (j+1))) := by
  induction n with
  | zero =>
    rw [envelope]
    exact (le_max_left _ _).trans (le_sup' (fun j => max (L j) (L (j+1))) (min'_mem A h))
  | succ n ih =>
    rw [envelope]
    split
    next hn =>
      exact max_le ih ((le_max_right _ _).trans (le_sup' (fun j => max (L j) (L (j+1))) hn))
    next => exact ih

/-- The right side of (15). Increments vanish outside A. -/
def weightedRise (L f : ℕ → ℝ) (A : Finset ℕ) (n : ℕ) : ℝ :=
  if h : A.Nonempty then
    let B := envelope L A (A.min' h)
    ∑ j ∈ range n, f j * (B (j+1) - B j)
  else 0

/-- Both comparisons in (15). Only a positive weight must have an active
index. The comparison with f uses the increments of B, never those of L. -/
theorem prefix_le_rise (L w f : ℕ → ℝ) (A : Finset ℕ) {k n : ℕ} (hk : k ≤ n)
    (hnn : ∀ j, j < k → 0 ≤ w j)
    (hsupp : ∀ j, j < k → 0 < w j → j ∈ A)
    (hfall : ∀ l ∈ A, ∀ j, l ≤ j → j+1 < k → w (j+1) ≤ w j)
    (hle : ∀ j ∈ A, j < k → w j ≤ f j)
    (hf : ∀ j ∈ A, 0 ≤ f j) :
    ∑ j ∈ range k, w j * (L (j+1) - L j) ≤ weightedRise L f A n := by
  unfold weightedRise
  split
  next h =>
    let l := A.min' h
    let B := envelope L A l
    have rise (j : ℕ) (hj : j ∈ A) : B (j+1) = max (B j) (L (j+1)) := by
      simp only [B, envelope, if_pos hj]
    have flat (j : ℕ) (hj : j ∉ A) : B (j+1) = B j := by
      simp only [B, envelope, if_neg hj]
    have pay (j : ℕ) (hj : j < k) (hp : 0 < w j) : l ≤ j ∧ L (j+1) ≤ B (j+1) := by
      have ha := hsupp j hj hp
      exact ⟨min'_le A j ha, (le_max_right _ _).trans_eq (rise j ha).symm⟩
    apply (weighted_comparison L B w l k (envelope_start L h) hnn pay
      (hfall l (min'_mem A h))).trans
    calc
      _ ≤ ∑ j ∈ range k, f j * (B (j+1) - B j) := by
        refine sum_le_sum fun j hj => ?_
        by_cases ha : j ∈ A
        · rw [rise j ha]
          exact mul_le_mul_of_nonneg_right (hle j ha (mem_range.mp hj))
            (sub_nonneg.mpr (le_max_left _ _))
        · simp only [flat j ha, sub_self, mul_zero, le_refl]
      _ ≤ ∑ j ∈ range n, f j * (B (j+1) - B j) := by
        refine sum_le_sum_of_subset_of_nonneg (range_subset.mpr hk) fun j _ _ => ?_
        by_cases ha : j ∈ A
        · rw [rise j ha]
          exact mul_nonneg (hf j ha) (sub_nonneg.mpr (le_max_left _ _))
        · simp only [flat j ha, sub_self, mul_zero, le_refl]
  next h =>
    apply le_of_eq
    refine sum_eq_zero fun j hj => ?_
    have hp := mem_range.mp hj
    have hz := le_antisymm (le_of_not_gt fun hw => h ⟨j, hsupp j hp hw⟩) (hnn j hp)
    rw [hz, zero_mul]

theorem rise_le_excessAt (L f : ℕ → ℝ) (A : Finset ℕ) (n : ℕ)
    (hf : ∀ j ∈ A, f j ≤ 1) : weightedRise L f A n ≤ excessAt L A := by
  unfold weightedRise excessAt
  by_cases h : A.Nonempty
  · rw [dif_pos h, dif_pos h]
    let B := envelope L A (A.min' h)
    calc
      _ ≤ ∑ j ∈ range n, (B (j+1) - B j) := by
        refine sum_le_sum fun j _ => ?_
        change f j * (B (j+1) - B j) ≤ B (j+1) - B j
        by_cases hj : j ∈ A
        · have hB : B j ≤ B (j+1) := by simp only [B, envelope, if_pos hj, le_max_left]
          exact mul_le_of_le_one_left (sub_nonneg.mpr hB) (hf j hj)
        · simp only [B, envelope, if_neg hj, sub_self, mul_zero, le_refl]
      _ ≤ _ := by
        rw [sum_range_sub B]
        exact sub_le_sub_right (envelope_le L h n) (L (A.min' h))
  · rw [dif_neg h, dif_neg h]

/-- Sharpness of the monotonicity step for an arbitrary single record.
Any upward jump pays for a recovery more than it charged for the preceding
loss. This concerns the record comparison, before summing over records. -/
theorem dip_witness (w : ℕ → ℝ) {j : ℕ} (h : w j < w (j+1)) :
    ∃ L : ℕ → ℝ, (∀ s, 0 ≤ L s ∧ L s ≤ 1) ∧
      ∀ A : Finset ℕ, j ∈ A →
        excessAt L A < ∑ s ∈ range (j+2), w s * (L (s+1) - L s) := by
  let L (s : ℕ) : ℝ := if s = j+1 then 0 else 1
  have hb (s : ℕ) : 0 ≤ L s ∧ L s ≤ 1 := by
    dsimp only [L]
    split <;> simp
  refine ⟨L, hb, fun A hj => ?_⟩
  have ha : A.Nonempty := ⟨j, hj⟩
  have before (s : ℕ) (hs : s ≤ j) : L s = 1 :=
    if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le hs))
  have flat : ∑ s ∈ range j, w s * (L (s+1) - L s) = 0 := by
    refine sum_eq_zero fun s hs => ?_
    have hs' := mem_range.mp hs
    rw [before (s+1) hs', before s hs'.le, sub_self, mul_zero]
  apply lt_of_le_of_lt (b := 0)
  · rw [excessAt, dif_pos ha, before _ (min'_le A j hj), sub_nonpos]
    exact sup'_le _ _ fun s _ => max_le (hb s).2 (hb (s+1)).2
  · rw [sum_range_succ, sum_range_succ, flat, before j le_rfl]
    have last : L (j+1+1) = 1 := if_neg (Nat.succ_ne_self _)
    have low : L (j+1) = 0 := if_pos rfl
    rw [last, low]
    linarith only [h]

/-! ## Monotonicity along the actual cells of the tree -/

variable {I Y Z : Type} [Fintype I] [Nonempty I] [Fintype Y] [DecidableEq Y] [Fintype Z]
variable (r : Residual I Y) (T : Tree Y)

private theorem mass_anti (p : Y → ℝ) (hp : ∀ x, 0 ≤ p x) (y : Y) {j k : ℕ}
    (h : j ≤ k) : mass p (T.cell y (k+1)) ≤ mass p (T.cell y (j+1)) :=
  sum_le_sum_of_subset_of_nonneg (T.shrink y (Nat.succ_le_succ h)) (fun x _ _ => hp x)

theorem e_falls (y : Y) (i : I) {j k : ℕ} (h : j ≤ k) :
    e r T y k i ≤ e r T y j i :=
  mass_anti T (r.E i) (r.nn i) y h

theorem floor_falls (y : Y) {j k : ℕ} (h : j ≤ k) :
    floorMass r T y k ≤ floorMass r T y j :=
  le_inf' _ _ fun i _ => (inf'_le (e r T y k) (mem_univ i)).trans (e_falls r T y i h)

theorem floor_bounds (y : Y) (j : ℕ) :
    0 ≤ floorMass r T y j ∧ ∀ i, floorMass r T y j ≤ e r T y j i ∧ e r T y j i ≤ 1 := by
  refine ⟨le_inf' _ _ fun i _ => sum_nonneg fun x _ => r.nn i x, fun i =>
    ⟨inf'_le _ (mem_univ i), ?_⟩⟩
  rw [← r.total i]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => r.nn i x

private theorem R_pos (y : Y) (j : ℕ) : 0 < R r T y j :=
  mul_pos (sub_pos.mpr r.small) (mass_pos r.B ⟨y, T.own y (j+1)⟩)

theorem gamma_rises (y : Y) {j k : ℕ} (h : j ≤ k) :
    r.q / R r T y j ≤ r.q / R r T y k :=
  div_le_div_of_nonneg_left r.pos.le (R_pos r T y k)
    (mul_le_mul_of_nonneg_left (mass_anti T r.B.p (fun x => (r.B.pos x).le) y h)
      (sub_nonneg.mpr r.small.le))

/-- Exact conversion between the existential test in Bridge and the floor. -/
theorem active_iff (a : Y → ℕ) (y : Y) (t : ℝ) (j : ℕ) :
    j ∈ active r T a y t ↔
    j < T.n y ∧ a y ≤ j ∧ floorMass r T y j < t ∧ ∃ i, t ≤ e r T y j i := by
  classical
  simp only [active, mem_filter, mem_range]
  constructor
  · rintro ⟨hj, ha, ⟨i, hi⟩, he⟩
    exact ⟨hj, ha, ((floor_bounds r T y j).2 i).1.trans_lt hi, he⟩
  · rintro ⟨hj, ha, hc, he⟩
    obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (e r T y j)
    exact ⟨hj, ha, ⟨i, hi ▸ hc⟩, he⟩

/-- On a single suffix the active indices are consecutive, even for repeated cells. -/
theorem between_active {a : Y → ℕ} {y : Y} {t : ℝ} {l j k : ℕ}
    (hl : l ∈ active r T a y t) (hk : k ∈ active r T a y t)
    (hlj : l ≤ j) (hjk : j ≤ k) : j ∈ active r T a y t := by
  obtain ⟨_, ha, hc, _⟩ := (active_iff r T a y t l).mp hl
  obtain ⟨hn, _, _, i, hi⟩ := (active_iff r T a y t k).mp hk
  exact (active_iff r T a y t j).mpr ⟨hjk.trans_lt hn, ha.trans hlj,
    (floor_falls r T y hlj).trans_lt hc, i, hi.trans (e_falls r T y i hjk)⟩

/-! ## Fixed-input weights at one threshold -/

def profile (y : Y) (t : ℝ) (j : ℕ) : ℝ :=
  density (r.q / R r T y j) (floorMass r T y j) t

def weight (θ : Y → Z → ℕ → ℝ) (a : Y → ℕ) (y : Y) (z : Z) (i : I) (t : ℝ) (j : ℕ) : ℝ :=
  picked a y j * (θ y z j * layer (r.q / R r T y j) (floorMass r T y j) (e r T y j i) t)

variable {T} {θ : Y → Z → ℕ → ℝ} {a : Y → ℕ} {y : Y} {t : ℝ} {j : ℕ}

theorem profile_bounds (hj : j ∈ active r T a y t) :
    0 ≤ profile r T y t j ∧ profile r T y t j ≤ 1 := by
  have hg := (div_pos r.pos (R_pos r T y j)).le
  have hc := (floor_bounds r T y j).1
  have ht := ((active_iff r T a y t j).mp hj).2.2.1.le
  exact ⟨slope_nonneg hg hc (hc.trans ht) (hc.trans ht),
    slope_le_one hg hc ht (hc.trans ht)⟩

private theorem weight_on (θ : Y → Z → ℕ → ℝ) (z : Z) (i : I)
    (hj : j ∈ active r T a y t) (hi : t ≤ e r T y j i) :
    weight r T θ a y z i t j = θ y z j * profile r T y t j := by
  obtain ⟨_, ha, hc, _⟩ := (active_iff r T a y t j).mp hj
  have ht : t ∈ Set.Ioc (floorMass r T y j) (e r T y j i) := ⟨hc, hi⟩
  simp only [weight, picked, if_pos ha, one_mul, layer, Set.indicator_of_mem ht, profile]

private theorem weight_cases (θ : Y → Z → ℕ → ℝ) (a : Y → ℕ) (z : Z) (i : I) (t : ℝ)
    (hj : j < T.n y) :
    weight r T θ a y z i t j = 0 ∨ (j ∈ active r T a y t ∧ t ≤ e r T y j i) := by
  by_cases ha : a y ≤ j
  · by_cases ht : t ∈ Set.Ioc (floorMass r T y j) (e r T y j i)
    · exact Or.inr ⟨(active_iff r T a y t j).mpr ⟨hj, ha, ht.1, i, ht.2⟩, ht.2⟩
    · exact Or.inl (by simp [weight, layer, Set.indicator_of_not_mem ht])
  · exact Or.inl (by simp [weight, picked, ha])

theorem weight_bounds (hθ : Damped T θ) (a : Y → ℕ) (z : Z) (i : I) (t : ℝ)
    (hj : j < T.n y) :
    0 ≤ weight r T θ a y z i t j ∧
    (0 < weight r T θ a y z i t j → j ∈ active r T a y t) ∧
    (j ∈ active r T a y t → weight r T θ a y z i t j ≤ profile r T y t j) := by
  rcases weight_cases r θ a z i t hj with hz | ⟨ha, hi⟩
  · rw [hz]
    exact ⟨le_rfl, fun h => (lt_irrefl _ h).elim, fun h => (profile_bounds r h).1⟩
  · rw [weight_on r θ z i ha hi]
    have hb := (hθ y z j hj).1
    have hp := (profile_bounds r ha).1
    exact ⟨mul_nonneg hb.1 hp, fun _ => ha, fun _ => mul_le_of_le_one_left hp hb.2⟩

/-- If input i contributes later, the same input clears every intervening
threshold. Damping is used only between two actual reports of this record. -/
theorem weight_falls (hθ : Damped T θ) (z : Z) (i : I) {l k : ℕ}
    (hl : l ∈ active r T a y t) (hlj : l ≤ j) (hjk : j ≤ k) (hk : k < T.n y) :
    weight r T θ a y z i t k ≤ weight r T θ a y z i t j := by
  have hj := hjk.trans_lt hk
  rcases weight_cases r θ a z i t hk with hz | ⟨ha, hi⟩
  · rw [hz]
    exact (weight_bounds r hθ a z i t hj).1
  · have hjA := between_active r T hl ha hlj hjk
    have ht := ((active_iff r T a y t j).mp hjA).2.2.1.le
    rw [weight_on r θ z i ha hi, weight_on r θ z i hjA (hi.trans (e_falls r T y i hjk))]
    exact chain_weight_falls (div_pos r.pos (R_pos r T y j)).le (gamma_rises r T y hjk)
      (floor_bounds r T y k).1 (floor_falls r T y hjk) ht ((floor_bounds r T y j).1.trans ht)
      (hθ y z k hk).1.1 ((hθ y z j hj).2 k hjk hk)

variable (W : Laws T Z)

/-- Equation (15) for the actual weights, with a common upper bound across
all input and prefix choices. This holds pointwise, even at threshold ties. -/
theorem record_at_threshold (hθ : Damped T θ) (a : Y → ℕ) (y : Y) (z : Z) (i : I)
    (t : ℝ) {k : ℕ} (hk : k ≤ T.n y) :
    (∑ j ∈ range k, weight r T θ a y z i t j * (W.L y (j+1) z - W.L y j z)) ≤
    excessAt (fun j => W.L y j z) (active r T a y t) := by
  have bounds (j : ℕ) (hj : j < k) := weight_bounds r hθ a z i t (hj.trans_le hk)
  apply le_trans _ (rise_le_excessAt _ (profile r T y t) _ (T.n y)
    (fun _ h => (profile_bounds r h).2))
  exact prefix_le_rise (fun j => W.L y j z) (weight r T θ a y z i t) _ _ hk
    (fun j hj => (bounds j hj).1) (fun j hj => (bounds j hj).2.1)
    (fun _ hl j hlj hj => weight_falls r hθ z i hl hlj (Nat.le_succ j) (hj.trans_le hk))
    (fun j ha hj => (bounds j hj).2.2 ha) (fun _ h => (profile_bounds r h).1)

/-- Subtract a *common* switch time from the per-record maxima. Its mass
sums to one by normalization, regardless of zero entries in individual rows. -/
theorem sum_excessAt (y : Y) (A : Finset ℕ) (ha : A ⊆ range (T.n y)) :
    ∑ z, excessAt (fun j => W.L y j z) A = chain W y A := by
  by_cases h : A.Nonempty
  · have hl := mem_range.mp (ha (min'_mem A h))
    simp only [excessAt, chain, dif_pos h, sum_sub_distrib, W.total y _ hl.le]
  · simp [excessAt, chain, h]

/-! ## Integrability and aggregation -/

/-- A lookup on a finite set selected by measurable tests is integrable
under any finite measure. No measurable space on the lookup keys is needed. -/
theorem integrable_filter {ν : Measure ℝ} [IsFiniteMeasure ν]
    (P : ℝ → ℕ → Prop) [∀ t, DecidablePred (P t)]
    (hp : ∀ j, MeasurableSet {t | P t j}) (s : Finset ℕ) (F : Finset ℕ → ℝ) :
    Integrable (fun t => F (s.filter (P t))) ν := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
    simp only [filter_empty]
    exact integrable_const _
  | @insert j s _ ih =>
    have h := Integrable.piecewise (hp j)
      (ih (fun A => F (insert j A))).integrableOn (ih F).integrableOn
    convert h using 1
    funext t
    rw [filter_insert, Set.piecewise]
    by_cases ht : P t j <;> simp [ht]

theorem integrable_active (T : Tree Y) (a : Y → ℕ) (y : Y) (F : Finset ℕ → ℝ) :
    Integrable (fun t => F (active r T a y t)) μ := by
  classical
  let P (t : ℝ) (j : ℕ) := a y ≤ j ∧
    (∃ i, e r T y j i < t) ∧ ∃ i, t ≤ e r T y j i
  have hp (j : ℕ) : MeasurableSet {t | P t j} := by
    simp only [P, Set.setOf_and, Set.setOf_exists]
    exact (MeasurableSet.const _).inter
      ((MeasurableSet.iUnion fun _ => measurableSet_Ioi).inter
        (MeasurableSet.iUnion fun _ => measurableSet_Iic))
  have heq (t : ℝ) : active r T a y t = (range (T.n y)).filter (P t) := by
    ext j
    simp only [active, mem_filter, P]
  simp_rw [heq]
  exact integrable_filter P hp _ F

/-- Integral of a single signed report contribution. All three factors
outside the layer may depend on the record, but none depends on t. -/
theorem integrate_step (θ : Y → Z → ℕ → ℝ) (a : Y → ℕ) (y : Y) (z : Z) (i : I) (j : ℕ) :
    Integrable (fun t => weight r T θ a y z i t j * (W.L y (j+1) z - W.L y j z)) μ ∧
    (∫ t, weight r T θ a y z i t j * (W.L y (j+1) z - W.L y j z) ∂μ) =
      picked a y j * term r W θ y z i j := by
  obtain ⟨hc, hb⟩ := floor_bounds r T y j
  obtain ⟨hi, hx⟩ := hb i
  obtain ⟨hint, heq⟩ := layer_integral (div_pos r.pos (R_pos r T y j)).le hc hi hx
  unfold weight
  refine ⟨((hint.const_mul _).const_mul _).mul_const _, ?_⟩
  rw [integral_mul_right, integral_mul_left, integral_mul_left, heq, mul_assoc]
  rfl

/-- Integrate before taking the maxima. For each record the bound on the
right is independent of both the input i and the prefix length k. -/
theorem prefix_integral_bound (hθ : Damped T θ) (a : Y → ℕ) (y : Y) (z : Z) (i : I)
    {k : ℕ} (hk : k ≤ T.n y) :
    ∑ j ∈ range k, picked a y j * term r W θ y z i j ≤
    ∫ t, excessAt (fun j => W.L y j z) (active r T a y t) ∂μ := by
  let F (j : ℕ) (t : ℝ) := weight r T θ a y z i t j * (W.L y (j+1) z - W.L y j z)
  have hint (j : ℕ) (_ : j ∈ range k) : Integrable (F j) μ :=
    (integrate_step r W θ a y z i j).1
  calc
    _ = ∫ t, ∑ j ∈ range k, F j t ∂μ := by
      rw [integral_finset_sum _ hint]
      exact sum_congr rfl fun j _ => (integrate_step r W θ a y z i j).2.symm
    _ ≤ _ := integral_mono (integrable_finset_sum _ hint)
      (integrable_active r T a y (excessAt (fun j => W.L y j z)))
      (fun t => record_at_threshold r W hθ a y z i t hk)

theorem chargeAt_le_integral (hθ : Damped T θ) (a : Y → ℕ) (y : Y) (z : Z) :
    chargeAt r W θ (picked a) y z ≤
    ∫ t, excessAt (fun j => W.L y j z) (active r T a y t) ∂μ := by
  unfold chargeAt
  apply peak_le
  intro i
  refine sup'_le _ _ fun k hk => ?_
  exact prefix_integral_bound r W hθ a y z i (Nat.le_of_lt_succ (mem_range.mp hk))

/-- Average Shtarkov excess for one preferred suffix. -/
theorem leaf_bound (hθ : Damped T θ) (a : Y → ℕ) (y : Y) :
    ∑ z, chargeAt r W θ (picked a) y z ≤
    ∫ t, chain W y (active r T a y t) ∂μ := by
  let F (z : Z) (t : ℝ) := excessAt (fun j => W.L y j z) (active r T a y t)
  have hint (z : Z) (_ : z ∈ univ) : Integrable (F z) μ :=
    integrable_active r T a y (excessAt (fun j => W.L y j z))
  have heq (t : ℝ) : ∑ z, F z t = chain W y (active r T a y t) :=
    sum_excessAt W y _ fun j hj => mem_range.mpr ((active_iff r T a y t j).mp hj).1
  calc
    _ ≤ ∑ z, ∫ t, F z t ∂μ := sum_le_sum fun z _ => chargeAt_le_integral r W hθ a y z
    _ = ∫ t, ∑ z, F z t ∂μ := (integral_finset_sum _ hint).symm
    _ = _ := by simp_rw [heq]

/-- Summing the suffix averages needs no relation between different leaves. -/
theorem charged_le_averages (hθ : Damped T θ) (a : Y → ℕ) :
    charged r W θ (picked a) ≤ ∑ y, ∫ t, chain W y (active r T a y t) ∂μ :=
  sum_le_sum fun y _ => leaf_bound r W hθ a y

/-- The interface for deterministic preferred edges. Validity is only needed
when a later argument couples the thresholds on different suffixes. -/
theorem deterministic_suffix (θ : Y → Z → ℕ → ℝ) (hθ : Damped T θ)
    (a : Y → ℕ) (_ha : Valid T a) :
    charged r W θ (picked a) ≤
      ∑ y, ∫ t, chain W y (active r T a y t) ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  charged_le_averages r W hθ a

#print axioms layer_integral
#print axioms weighted_comparison
#print axioms prefix_le_rise
#print axioms rise_le_excessAt
#print axioms dip_witness
#print axioms record_at_threshold
#print axioms integrable_active
#print axioms prefix_integral_bound
#print axioms leaf_bound
#print axioms charged_le_averages
#print axioms deterministic_suffix

end Switch.Global.SuffixLayer
