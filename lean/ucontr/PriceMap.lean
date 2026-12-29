import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators NNReal Topology
open Filter
noncomputable section
namespace PriceMap

/-!
For each centre x the covering program has a row D x z for every z ≠ x.
We separate the LP from the particular logarithmic right side of (1).
The final specialization takes X to be the Boolean cube.
-/

variable {ι X : Type*} [Fintype ι]

/-- The coefficient of a uniform increase in evidence. -/
def W (w : ι → ℝ) : ℝ := ∑ i, w i

def cost (w t : ι → ℝ) : ℝ := ∑ i, w i * t i

def Separates (D : X → X → Finset ι) : Prop :=
  ∀ x z, z ≠ x → (D x z).Nonempty

def Feasible (D : X → X → Finset ι) (x : X) (b : X → ℝ) (t : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ t i) ∧ ∀ z, z ≠ x → b z ≤ ∑ i ∈ D x z, t i

def costs (D : X → X → Finset ι) (w : ι → ℝ) (x : X) (b : X → ℝ) : Set ℝ :=
  {c | ∃ t, Feasible D x b t ∧ cost w t = c}

def value (D : X → X → Finset ι) (w : ι → ℝ) (x : X) (b : X → ℝ) : ℝ :=
  sInf (costs D w x b)

variable {D : X → X → Finset ι} {w t : ι → ℝ} {x : X} {b c : X → ℝ}

theorem cost_mono (hw : ∀ i, 0 ≤ w i) {s : ι → ℝ} (ht : t ≤ s) :
    cost w t ≤ cost w s :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (hw i)

theorem costs_bddBelow (hw : ∀ i, 0 ≤ w i) (D : X → X → Finset ι) (x : X)
    (b : X → ℝ) : BddBelow (costs D w x b) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ht.1 i)

theorem value_le_cost (hw : ∀ i, 0 ≤ w i) (ht : Feasible D x b t) :
    value D w x b ≤ cost w t :=
  csInf_le (costs_bddBelow hw D x b) ⟨t, ht, rfl⟩

/-- Increasing each coordinate by δ adds at least δ to every nonempty row. -/
theorem repair (hD : Separates D) (ht : Feasible D x c t) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ z, z ≠ x → b z ≤ c z + δ) :
    Feasible D x b (fun i => t i + δ) := by
  refine ⟨fun i => add_nonneg (ht.1 i) hδ, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := hD x z hz
  rw [Finset.sum_add_distrib]
  exact (h z hz).trans (add_le_add (ht.2 z hz)
    (Finset.single_le_sum (f := fun _ => δ) (fun _ _ => hδ) hi))

theorem cost_shift (w t : ι → ℝ) (δ : ℝ) :
    cost w (fun i => t i + δ) = cost w t + W w * δ := by
  simp only [cost, W, mul_add, Finset.sum_add_distrib, Finset.sum_mul]

variable [Fintype X]

theorem row_le_norm (b : X → ℝ) (z : X) : b z ≤ ‖b‖ := by
  have h := norm_le_pi_norm b z
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem uniform_feasible (hD : Separates D) (x : X) (b : X → ℝ) :
    Feasible D x b (fun _ => ‖b‖) := by
  refine ⟨fun _ => norm_nonneg _, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := hD x z hz
  exact (row_le_norm b z).trans
    (Finset.single_le_sum (f := fun _ => ‖b‖) (fun _ _ => norm_nonneg _) hi)

theorem costs_nonempty (hD : Separates D) (w : ι → ℝ) (x : X) (b : X → ℝ) :
    (costs D w x b).Nonempty :=
  ⟨_, _, uniform_feasible hD x b, rfl⟩

/-- The objective is bounded below. An upper bound on all feasible costs
would be false whenever the uniform shift has positive cost. -/
theorem costs_unbounded_above (hD : Separates D) (hW : 0 < W w) (x : X) (b : X → ℝ) :
    ¬ BddAbove (costs D w x b) := by
  rintro ⟨m, hm⟩
  let t : ι → ℝ := fun _ => ‖b‖
  have ht : Feasible D x b t := uniform_feasible hD x b
  have hm' : cost w t ≤ m := hm ⟨t, ht, rfl⟩
  let δ := (m - cost w t + 1) / W w
  have hδ : 0 ≤ δ := div_nonneg (by linarith only [hm']) hW.le
  have hs := repair (b := b) hD ht hδ (fun _ _ => le_add_of_nonneg_right hδ)
  have h : cost w (fun i => t i + δ) ≤ m := hm ⟨_, hs, rfl⟩
  rw [cost_shift, show W w * δ = m - cost w t + 1 from mul_div_cancel₀ _ hW.ne'] at h
  linarith only [h]

theorem value_bounds (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (x : X) (b : X → ℝ) :
    0 ≤ value D w x b ∧ value D w x b ≤ W w * ‖b‖ := by
  constructor
  · apply le_csInf (costs_nonempty hD w x b)
    rintro _ ⟨t, ht, rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ht.1 i)
  · simpa only [cost, W, Finset.sum_mul] using value_le_cost hw (uniform_feasible hD x b)

/-- One-sided sensitivity at the infimum. No optimizer is used. -/
theorem value_le_add (hD : Separates D) (hw : ∀ i, 0 ≤ w i) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ z, z ≠ x → b z ≤ c z + δ) :
    value D w x b ≤ value D w x c + W w * δ := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (costs_nonempty hD w x c)
  rintro _ ⟨t, ht, rfl⟩
  apply sub_le_iff_le_add.mpr
  rw [← cost_shift]
  exact value_le_cost hw (repair hD ht hδ h)

theorem value_stability (hD : Separates D) (hw : ∀ i, 0 ≤ w i) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ z, z ≠ x → |b z - c z| ≤ δ) :
    |value D w x b - value D w x c| ≤ W w * δ := by
  have hbc : value D w x b ≤ value D w x c + W w * δ := by
    apply value_le_add hD hw hδ
    intro z hz
    linarith only [(abs_le.mp (h z hz)).2]
  have hcb : value D w x c ≤ value D w x b + W w * δ := by
    apply value_le_add hD hw hδ
    intro z hz
    linarith only [(abs_le.mp (h z hz)).1]
  exact abs_le.mpr ⟨by linarith only [hcb], by linarith only [hbc]⟩

/-- A clipped coordinate already pays for the whole row that contains it. -/
theorem clip_feasible (ht : Feasible D x b t) :
    Feasible D x b (fun i => min (t i) ‖b‖) := by
  have hn : ∀ i, 0 ≤ min (t i) ‖b‖ := fun i => le_min (ht.1 i) (norm_nonneg _)
  refine ⟨hn, ?_⟩
  intro z hz
  by_cases h : ∃ i ∈ D x z, ‖b‖ ≤ t i
  · obtain ⟨i, hi, hbig⟩ := h
    have hsum := Finset.single_le_sum (f := fun j => min (t j) ‖b‖) (fun j _ => hn j) hi
    exact (row_le_norm b z).trans ((min_eq_right hbig).symm.le.trans hsum)
  · refine (ht.2 z hz).trans (le_of_eq (Finset.sum_congr rfl ?_))
    intro i hi
    exact (min_eq_left (le_of_not_ge (fun hbig => h ⟨i, hi, hbig⟩))).symm

/-- Attainment justifies the minimum in (1) even if some weights vanish. -/
theorem value_attained (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (x : X) (b : X → ℝ) :
    ∃ t, Feasible D x b t ∧ (∀ i, t i ≤ ‖b‖) ∧ cost w t = value D w x b := by
  let box : Set (ι → ℝ) := Set.Icc 0 (fun _ => ‖b‖)
  let rows : Set (ι → ℝ) := {s | ∀ z, z ≠ x → b z ≤ ∑ i ∈ D x z, s i}
  have hclosed : IsClosed rows := by
    simp only [rows, Set.setOf_forall]
    refine isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le continuous_const ?_
    exact continuous_finset_sum _ fun i _ => continuous_apply i
  have hcpt : IsCompact (box ∩ rows) := isCompact_Icc.inter_right hclosed
  have hne : (box ∩ rows).Nonempty :=
    ⟨fun _ => ‖b‖, ⟨fun _ => norm_nonneg _, le_rfl⟩, (uniform_feasible hD x b).2⟩
  have hc : Continuous (cost w) :=
    continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)
  obtain ⟨s, hs, hmin⟩ := hcpt.exists_isMinOn hne hc.continuousOn
  have hf : Feasible D x b s := ⟨hs.1.1, hs.2⟩
  refine ⟨s, hf, hs.1.2, le_antisymm ?_ (value_le_cost hw hf)⟩
  apply le_csInf (costs_nonempty hD w x b)
  rintro _ ⟨t, ht, rfl⟩
  have hclip := clip_feasible ht
  have hmem : (fun i => min (t i) ‖b‖) ∈ box ∩ rows :=
    ⟨⟨hclip.1, fun _ => min_le_right _ _⟩, hclip.2⟩
  have hle : cost w s ≤ cost w (fun i => min (t i) ‖b‖) := hmin hmem
  exact hle.trans (cost_mono hw fun _ => min_le_left _ _)

/-! ### Logarithmic rows of the price program -/

/-- The inner maximum is at least one, including for negative price gaps. -/
def rhs (ρ : X → ℝ) (γ : ℝ) (v : X → ℝ) (x z : X) : ℝ :=
  Real.log (max (max 1 (ρ x / ρ z)) ((v x - v z) / γ))

def F (D : X → X → Finset ι) (w : ι → ℝ) (ρ v : X → ℝ) (x : X) : ℝ :=
  value D w x (rhs ρ (4 * W w) v x)

theorem rhs_nonneg (ρ : X → ℝ) (γ : ℝ) (v : X → ℝ) (x z : X) :
    0 ≤ rhs ρ γ v x z :=
  Real.log_nonneg ((le_max_left 1 _).trans (le_max_left _ _))

/-- Apply log y ≤ y - 1 to the ratio of two clipped arguments. -/
theorem log_sub_le_of_le_add {a b δ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hδ : 0 ≤ δ) (h : a ≤ b + δ) : Real.log a - Real.log b ≤ δ := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hdiv : a / b ≤ 1 + δ := by
    apply (div_le_iff hb').mpr
    rw [add_mul, one_mul]
    exact h.trans (add_le_add_left (le_mul_of_one_le_right hδ hb) _)
  rw [← Real.log_div ha'.ne' hb'.ne']
  exact (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans (by linarith only [hdiv])

theorem log_stability {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| := by
  have h := abs_le.mp (le_refl |a - b|)
  have h₁ := log_sub_le_of_le_add ha hb (abs_nonneg (a-b)) (by linarith only [h.2])
  have h₂ := log_sub_le_of_le_add hb ha (abs_nonneg (a-b)) (by linarith only [h.1])
  exact abs_le.mpr ⟨by linarith only [h₂], h₁⟩

theorem rhs_stability (ρ : X → ℝ) {γ : ℝ} (hγ : 0 < γ) (u v : X → ℝ) (x z : X) :
    |rhs ρ γ u x z - rhs ρ γ v x z| ≤ 2 * dist u v / γ := by
  have hcoord (y : X) : |u y - v y| ≤ dist u v := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist u v y
  have hgap : |(u x - u z) - (v x - v z)| ≤ 2 * dist u v := by
    obtain ⟨hx, hx'⟩ := abs_le.mp (hcoord x)
    obtain ⟨hz, hz'⟩ := abs_le.mp (hcoord z)
    exact abs_le.mpr ⟨by linarith only [hx, hz'], by linarith only [hx', hz]⟩
  let a := max 1 (ρ x / ρ z)
  have ha (r : ℝ) : 1 ≤ max a r := (le_max_left 1 _).trans (le_max_left _ _)
  apply (log_stability (ha ((u x - u z) / γ)) (ha ((v x - v z) / γ))).trans
  rw [max_comm a, max_comm a]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [← sub_div, abs_div, abs_of_pos hγ]
  exact div_le_div_of_nonneg_right hgap hγ.le

/-! ### Contraction and fixed point in the finite sup metric -/

theorem dist_F_le_half (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (ρ u v : X → ℝ) :
    dist (F D w ρ u) (F D w ρ v) ≤ 1 / 2 * dist u v := by
  have hγ : 0 < 4 * W w := mul_pos (by norm_num) hW
  have hδ : 0 ≤ 2 * dist u v / (4 * W w) :=
    div_nonneg (mul_nonneg (by norm_num) dist_nonneg) hγ.le
  apply (dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro x
  rw [Real.dist_eq]
  have hscale : W w * (2 * dist u v / (4 * W w)) = 1 / 2 * dist u v := by
    rw [← mul_div_assoc, div_eq_iff hγ.ne']
    ring
  rw [← hscale]
  exact value_stability hD hw hδ (fun z _ => rhs_stability ρ hγ u v x z)

theorem norm_F_le_half (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (ρ u v : X → ℝ) :
    ‖F D w ρ u - F D w ρ v‖ ≤ 1 / 2 * ‖u - v‖ := by
  simpa only [dist_eq_norm] using dist_F_le_half hD hw hW ρ u v

theorem contracting (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (ρ : X → ℝ) : ContractingWith (1 / 2) (F D w ρ) := by
  refine ⟨NNReal.coe_lt_coe.mp (by norm_num), lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro u v
  simpa using dist_F_le_half hD hw hW ρ u v

def fixedPrice (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (ρ : X → ℝ) : X → ℝ :=
  ContractingWith.fixedPoint _ (contracting hD hw hW ρ)

theorem fixedPrice_eq (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (ρ : X → ℝ) :
    F D w ρ (fixedPrice hD hw hW ρ) = fixedPrice hD hw hW ρ :=
  (contracting hD hw hW ρ).fixedPoint_isFixedPt

theorem existsUnique_fixedPrice (hD : Separates D) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < W w) (ρ : X → ℝ) : ∃! v, F D w ρ v = v :=
  ⟨fixedPrice hD hw hW ρ, fixedPrice_eq hD hw hW ρ,
    fun _ hv => (contracting hD hw hW ρ).fixedPoint_unique hv⟩

/-- Residual η from the text. -/
def residual (D : X → X → Finset ι) (w : ι → ℝ) (ρ v : X → ℝ) : ℝ :=
  ‖v - F D w ρ v‖

theorem residual_error (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (ρ v : X → ℝ) :
    ‖v - fixedPrice hD hw hW ρ‖ ≤ 2 * residual D w ρ v := by
  have h := (contracting hD hw hW ρ).dist_fixedPoint_le v
  rw [dist_eq_norm, dist_eq_norm] at h
  change ‖v - fixedPrice hD hw hW ρ‖ ≤ residual D w ρ v / (1 - ↑(1 / 2 : ℝ≥0)) at h
  norm_num at h
  linarith only [h]

theorem next_error (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (ρ v : X → ℝ) :
    ‖F D w ρ v - fixedPrice hD hw hW ρ‖ ≤ residual D w ρ v := by
  have h := norm_F_le_half hD hw hW ρ v (fixedPrice hD hw hW ρ)
  rw [fixedPrice_eq] at h
  linarith only [h, residual_error hD hw hW ρ v]

theorem iterate_error (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (ρ v : X → ℝ) (n : ℕ) :
    ‖(F D w ρ)^[n] v - fixedPrice hD hw hW ρ‖ ≤
      2 * residual D w ρ v * (1 / 2 : ℝ) ^ n := by
  have h := (contracting hD hw hW ρ).apriori_dist_iterate_fixedPoint_le v n
  rw [dist_eq_norm, dist_eq_norm] at h
  change ‖(F D w ρ)^[n] v - fixedPrice hD hw hW ρ‖ ≤
    residual D w ρ v * (↑(1 / 2 : ℝ≥0) : ℝ) ^ n / (1 - ↑(1 / 2 : ℝ≥0)) at h
  rw [show (↑(1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num] at h
  refine h.trans (le_of_eq ?_)
  ring

theorem iterate_tendsto (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (ρ v : X → ℝ) :
    Tendsto (fun n : ℕ => (F D w ρ)^[n] v) atTop (𝓝 (fixedPrice hD hw hW ρ)) :=
  (contracting hD hw hW ρ).tendsto_iterate_fixedPoint v

/-- Two local uses of η in the lower and upper constructions, before rounding. -/
theorem residual_certificate (hD : Separates D) (hw : ∀ i, 0 ≤ w i)
    (ρ v : X → ℝ) (x : X) :
    (∀ t, Feasible D x (rhs ρ (4 * W w) v x) t →
      v x ≤ cost w t + residual D w ρ v) ∧
    ∃ t, Feasible D x (rhs ρ (4 * W w) v x) t ∧
      cost w t = F D w ρ v x ∧ cost w t ≤ v x + residual D w ρ v := by
  have he : |v x - F D w ρ v x| ≤ residual D w ρ v := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, residual] using norm_le_pi_norm (v - F D w ρ v) x
  constructor
  · intro t ht
    have hle : F D w ρ v x ≤ cost w t := value_le_cost hw ht
    linarith only [hle, (abs_le.mp he).2]
  · obtain ⟨t, ht, _, hc⟩ := value_attained hD hw x (rhs ρ (4 * W w) v x)
    change cost w t = F D w ρ v x at hc
    exact ⟨t, ht, hc, by linarith only [hc, (abs_le.mp he).1]⟩

/-! ### The sign cube of equation (1) -/

abbrev Cube (ι : Type*) := ι → Bool

def diff (x z : Cube ι) : Finset ι :=
  Finset.univ.filter fun i => x i ≠ z i

theorem diff_separates : Separates (diff (ι := ι)) := by
  intro x z hz
  by_contra he
  apply hz
  funext i
  exact (by_contra fun h => he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h⟩⟩)

theorem W_pos [Nonempty ι] (hw : ∀ i, 0 < w i) : 0 < W w :=
  Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty

variable [DecidableEq ι]

/-- Direct specialization. The contraction is independent of the fixed ratios. -/
theorem cube_price [Nonempty ι] (hw : ∀ i, 0 < w i) (ρ : Cube ι → ℝ) :
    (∀ v x, ∃ t, Feasible diff x (rhs ρ (4 * W w) v x) t ∧
        cost w t = F diff w ρ v x) ∧
    (∀ u v, ‖F diff w ρ u - F diff w ρ v‖ ≤ 1 / 2 * ‖u - v‖) ∧
    (∃! v, F diff w ρ v = v) := by
  have h := fun i => (hw i).le
  refine ⟨?_, norm_F_le_half diff_separates h (W_pos hw) ρ,
    existsUnique_fixedPrice diff_separates h (W_pos hw) ρ⟩
  intro v x
  obtain ⟨t, ht, _, hc⟩ := value_attained diff_separates h x (rhs ρ (4 * W w) v x)
  exact ⟨t, ht, hc⟩

/-! ### Tests of the constants on a strictly positive probability law -/

def uniform (ι : Type*) [Fintype ι] [DecidableEq ι] (_ : Cube ι) : ℝ :=
  1 / (Fintype.card (Cube ι) : ℝ)

theorem uniform_pos (x : Cube ι) : 0 < uniform ι x :=
  one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem uniform_sum : ∑ x : Cube ι, uniform ι x = 1 := by
  have hn : 0 < (Fintype.card (Cube ι) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp [uniform, Finset.sum_const, nsmul_eq_mul, hn.ne']

/-- Single flips force the constant choice to be optimal on a constant row family. -/
theorem value_const_rows (hw : ∀ i, 0 ≤ w i) (x : Cube ι) {b : Cube ι → ℝ}
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ z, z ≠ x → b z = r) :
    value diff w x b = W w * r := by
  have hc : cost w (fun _ => r) = W w * r := (Finset.sum_mul _ _ _).symm
  rw [← hc]
  apply le_antisymm
  · apply value_le_cost hw
    refine ⟨fun _ => hr, ?_⟩
    intro z hz
    obtain ⟨i, hi⟩ := diff_separates x z hz
    rw [hb z hz]
    exact Finset.single_le_sum (f := fun _ => r) (fun _ _ => hr) hi
  · apply le_csInf (costs_nonempty diff_separates w x b)
    rintro _ ⟨t, ht, rfl⟩
    apply cost_mono hw
    intro i
    let z := Function.update x i (!x i)
    have hflip : x i ≠ z i := by simp [z]
    have hz : z ≠ x := fun h => hflip (congrFun h.symm i)
    have hd : diff x z = {i} := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [diff, hflip]
      · simp [diff, z, hj]
    have h := ht.2 z hz
    rw [hb z hz, hd, Finset.sum_singleton] at h
    exact h

/-- Prices a at one vertex, b elsewhere. -/
def spike (x : Cube ι) (a b : ℝ) (y : Cube ι) : ℝ := if y = x then a else b

theorem spike_distance (x : Cube ι) (a b c d : ℝ) (h : |b - d| ≤ |a - c|) :
    ‖spike x a b - spike x c d‖ = |a - c| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro y
    by_cases hy : y = x <;> simp [spike, hy, h]
  · simpa [spike] using norm_le_pi_norm (spike x a b - spike x c d) x

theorem F_spike [Nonempty ι] (hw : ∀ i, 0 < w i) (x : Cube ι) {a b : ℝ} (h : b ≤ a) :
    F diff w (uniform ι) (spike x a b) =
      spike x (W w * Real.log (max 1 ((a - b) / (4 * W w)))) 0 := by
  have hratio (y z : Cube ι) : uniform ι y / uniform ι z = 1 :=
    div_self (uniform_pos y).ne'
  funext y
  unfold F
  by_cases hy : y = x
  · subst y
    rw [spike, if_pos rfl]
    apply value_const_rows (fun i => (hw i).le) x (Real.log_nonneg (le_max_left _ _))
    intro z hz
    simp [rhs, spike, hz, hratio]
  · change _ = (if y = x then _ else _)
    rw [if_neg hy, ← mul_zero (W w)]
    apply value_const_rows (fun i => (hw i).le) y le_rfl
    intro z _
    have hle : spike x a b y ≤ spike x a b z := by
      by_cases hz : z = x <;> simp [spike, hy, hz, h]
    have hgap := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (W_pos hw).le)
    simp [rhs, hratio, max_eq_left (hgap.trans zero_le_one)]

variable [Nonempty ι]

/-- Moving the two levels in opposite directions doubles the relevant gap. -/
def levels (w : ι → ℝ) (x : Cube ι) (s : ℝ) : Cube ι → ℝ :=
  spike x (2 * W w * s) (-(2 * W w * s))

theorem F_levels (hw : ∀ i, 0 < w i) (x : Cube ι) {s : ℝ} (hs : 1 ≤ s) :
    F diff w (uniform ι) (levels w x s) = spike x (W w * Real.log s) 0 := by
  have hW := W_pos hw
  have hp : 0 < 2 * W w * s := mul_pos (mul_pos (by norm_num) hW) (zero_lt_one.trans_le hs)
  unfold levels
  rw [F_spike hw x ((neg_nonpos.mpr hp.le).trans hp.le)]
  have he : (2 * W w * s - -(2 * W w * s)) / (4 * W w) = s := by
    apply (div_eq_iff (mul_pos (by norm_num) hW).ne').mpr
    ring
  rw [he, max_eq_right hs]

/-- A finite witness for every proposed smaller Lipschitz constant. -/
theorem half_sharp (hw : ∀ i, 0 < w i) {k : ℝ} (hk : k < 1 / 2) :
    ∃ u v, k * ‖u - v‖ < ‖F diff w (uniform ι) u - F diff w (uniform ι) v‖ := by
  let s : ℝ := 1 + (1 / 2 - k)
  have hs : 1 < s := lt_add_of_pos_right _ (sub_pos.mpr hk)
  have hs0 := zero_lt_one.trans hs
  -- log s ≥ 1 - 1/s > 2k(s - 1), without differentiating the map.
  have hlog : 2 * k * (s - 1) < Real.log s := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)
    rw [Real.log_inv] at h
    have h' : s⁻¹ < 1 - 2 * k * (s - 1) := by
      rw [inv_eq_one_div, div_lt_iff hs0]
      have hid : (1 - 2 * k * (s - 1)) * s = 1 + (s - 1)^2 * (1 + 2 * (s - 1)) := by
        dsimp only [s]
        ring
      rw [hid]
      have hp := sub_pos.mpr hs
      exact lt_add_of_pos_right _ (mul_pos (pow_pos hp _)
        (add_pos zero_lt_one (mul_pos (by norm_num) hp)))
    linarith only [h, h']
  let x : Cube ι := fun _ => false
  refine ⟨levels w x s, levels w x 1, ?_⟩
  rw [F_levels hw x hs.le, F_levels hw x le_rfl, Real.log_one, mul_zero]
  unfold levels
  rw [spike_distance x _ _ _ _ (by rw [neg_sub_neg, abs_sub_comm]),
    spike_distance x _ _ _ _ (by simp), sub_zero, mul_one]
  have hW := W_pos hw
  have hdiff : 0 ≤ 2 * W w * s - 2 * W w :=
    sub_nonneg.mpr (le_mul_of_one_le_right (mul_nonneg (by norm_num) hW.le) hs.le)
  rw [abs_of_nonneg hdiff, abs_of_nonneg (mul_nonneg hW.le (Real.log_nonneg hs.le))]
  linarith only [mul_lt_mul_of_pos_left hlog hW]

/-- The residual alone need not bound the distance to the fixed point. -/
theorem residual_counterexample (hw : ∀ i, 0 < w i) :
    ∃ v, residual diff w (uniform ι) v <
      ‖v - fixedPrice diff_separates (fun i => (hw i).le) (W_pos hw) (uniform ι)‖ := by
  let x : Cube ι := fun _ => false
  have hW := W_pos hw
  have hfix : fixedPrice diff_separates (fun i => (hw i).le) hW (uniform ι) =
      spike x 0 0 := by
    symm
    apply (contracting diff_separates (fun i => (hw i).le) hW (uniform ι)).fixedPoint_unique
    change F diff w (uniform ι) (spike x 0 0) = spike x 0 0
    simpa using F_spike hw x (le_refl (0 : ℝ))
  refine ⟨spike x (8 * W w) 0, ?_⟩
  have h8 : 0 < 8 * W w := mul_pos (by norm_num) hW
  have he : (8 * W w - 0) / (4 * W w) = 2 := by
    apply (div_eq_iff (mul_pos (by norm_num) hW).ne').mpr
    ring
  unfold residual
  rw [F_spike hw x h8.le, he, max_eq_right (by norm_num : (1 : ℝ) ≤ 2), hfix,
    spike_distance x _ _ _ _ (by simp), spike_distance x _ _ _ _ (by simp), sub_zero]
  have hpos := mul_pos hW (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hle := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (by norm_num : (0 : ℝ) < 2)) hW.le
  rw [abs_of_pos h8, abs_of_pos (by linarith only [hle, hW] : 0 < 8 * W w - W w * Real.log 2)]
  exact sub_lt_self _ hpos

/-! ### Dependency checks -/

#print axioms costs_nonempty
#print axioms costs_bddBelow
#print axioms costs_unbounded_above
#print axioms value_bounds
#print axioms value_attained
#print axioms value_stability
#print axioms rhs_stability
#print axioms norm_F_le_half
#print axioms existsUnique_fixedPrice
#print axioms residual_error
#print axioms next_error
#print axioms iterate_error
#print axioms iterate_tendsto
#print axioms residual_certificate
#print axioms cube_price
#print axioms uniform_pos
#print axioms uniform_sum
#print axioms half_sharp
#print axioms residual_counterexample

end PriceMap
end
