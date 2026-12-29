import CubeChannel
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.IntermediateValue

/-! Allocation of the first query and the eight excess bounds. -/

noncomputable section
namespace CubePrice

/-- Fill all three lower bounds to a common level until the budget is spent. -/
theorem water_level {x y z R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x + y + z ≤ R) :
    ∃ t, 0 ≤ t ∧ t ≤ R / 3 ∧ max x t + max y t + max z t = R := by
  let f (t : ℝ) := max x t + max y t + max z t
  have hc : Continuous f :=
    ((continuous_const.max continuous_id).add (continuous_const.max continuous_id)).add
      (continuous_const.max continuous_id)
  have h₀ : 0 ≤ R / 3 := by linarith
  have low : f 0 ≤ R := by
    simpa only [f, max_eq_left hx, max_eq_left hy, max_eq_left hz] using hs
  have high : R ≤ f (R / 3) := by
    dsimp only [f]
    linarith only [le_max_right x (R / 3), le_max_right y (R / 3), le_max_right z (R / 3)]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc h₀ hc.continuousOn
    (show R ∈ Set.Icc (f 0) (f (R / 3)) from ⟨low, high⟩)
  exact ⟨t, ht.1, ht.2, he⟩

/-- Used for both a capped singleton and a pair. The zero case needs x ≤ R. -/
lemma quarter {x h R : ℝ} (hx : 0 ≤ x) (hu : x ≤ R) (hh : x ≤ h) :
    x * (1 - h / R) ≤ R / 4 := by
  rcases (hx.trans hu).eq_or_lt with h₀ | hr
  · have hz : x = 0 := le_antisymm (hu.trans_eq h₀.symm) hx
    simp [hz, ← h₀]
  have he : R * (x * (1 - h / R)) = x * (R - h) := by
    rw [mul_left_comm, mul_sub, mul_one, mul_div_cancel₀ _ hr.ne']
  apply le_of_mul_le_mul_left _ hr
  rw [he]
  linarith only [sq_nonneg (R - 2 * x), mul_le_mul_of_nonneg_left hh hx]

lemma singleton_bound {M t h R : ℝ} (hm : 0 ≤ M) (ht : t ≤ R / 3)
    (hl : M ≤ h) (hu : h ≤ R) :
    max M t * (1 - h / R) ≤ R / 3 := by
  have hr := (hm.trans hl).trans hu
  rcases le_total t M with h₁ | h₁
  · rw [max_eq_left h₁]
    exact (quarter hm (hl.trans hu) hl).trans (by linarith)
  · rw [max_eq_right h₁]
    have hd := div_nonneg (hm.trans hl) hr
    linarith only [ht, mul_nonneg (hm.trans h₁) hd]

/-- Unconditional mass assigned to a group by a three-way lottery. -/
def selected (x y z : ℝ) (i j l : Bool) :=
  (if i then x else 0) + (if j then y else 0) + (if l then z else 0)

lemma selected_nn {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (i j l) :
    0 ≤ selected x y z i j l := by
  unfold selected
  exact add_nonneg (add_nonneg (ite_nonneg hx le_rfl) (ite_nonneg hy le_rfl))
    (ite_nonneg hz le_rfl)

namespace Channel
variable {A B C Y : Type} [Fintype Y] [Fintype A] [Nonempty A]
  [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] (P : Channel A B C Y)

def rate (t : ℝ) := max P.M t

lemma rate_nn (t) : 0 ≤ P.rate t := P.M_nn.trans (le_max_left _ _)

structure Level (P : Channel A B C Y) (t : ℝ) : Prop where
  nn : 0 ≤ t
  cap : t ≤ P.R / 3
  total : P.rate t + P.rot.rate t + P.rot.rot.rate t = P.R

theorem level_exists : ∃ t, P.Level t := by
  obtain ⟨t, ht, hc, he⟩ := water_level P.M_nn P.rot.M_nn P.rot.rot.M_nn P.maxima_fit
  exact ⟨t, ht, hc, he⟩

lemma at_single {t} (ht : t ≤ P.R / 3) (a b c) :
    P.rate t * (1 - P.price true false false a b c / P.R) ≤ P.R / 3 :=
  singleton_bound P.M_nn ht (P.M_le_price a b c) (P.price_bounds true false false a b c).2

lemma at_pair {t} (ht : P.rate t ≤ P.R) (a b c) :
    (P.R - P.rate t) * (1 - P.price false true true a b c / P.R) ≤ P.R / 4 := by
  rw [P.price_pair]
  exact quarter (sub_nonneg.mpr ht) (sub_le_self _ (P.rate_nn t))
    (sub_le_sub_left ((P.single_le_M a).trans (le_max_left _ t)) _)

lemma rotate_level {t} (ht : P.Level t) : P.rot.Level t := by
  refine ⟨ht.nn, by rw [P.rot_R]; exact ht.cap, ?_⟩
  rw [P.rot_R]
  change P.rot.rate t + P.rot.rot.rate t + P.rate t = P.R
  linarith only [ht.total]

lemma pair_bound {t} (ht : P.Level t) (a b c) :
    (P.rot.rate t + P.rot.rot.rate t) * (1 - P.price false true true a b c / P.R) ≤
      P.R / 3 := by
  have he : P.rot.rate t + P.rot.rot.rate t = P.R - P.rate t := by linarith only [ht.total]
  have hu : P.rate t ≤ P.R := by
    linarith only [ht.total, P.rot.rate_nn t, P.rot.rot.rate_nn t]
  rw [he]
  exact (P.at_pair hu a b c).trans (by linarith only [P.R_bounds.1])

/-- The right-hand side of (21) at the same input and group as the benchmark. -/
theorem rate_bound {t} (ht : P.Level t) (i j l a b c) :
    selected (P.rate t) (P.rot.rate t) (P.rot.rot.rate t) i j l *
      (1 - P.price i j l a b c / P.R) ≤ P.R / 3 := by
  have hb := P.rotate_level ht
  have hc := P.rot.rotate_level hb
  cases i <;> cases j <;> cases l <;> simp only [selected, Bool.false_eq_true,
    if_true, if_false, add_zero, zero_add]
  · rw [zero_mul]
    linarith only [P.R_bounds.1]
  · simpa only [rot_price, rot_R] using P.rot.rot.at_single hc.cap c a b
  · simpa only [rot_price, rot_R] using P.rot.at_single hb.cap b c a
  · exact P.pair_bound ht a b c
  · exact P.at_single ht.cap a b c
  · rw [add_comm (P.rate t)]
    simpa only [rot_price, rot_R] using P.rot.pair_bound hb b c a
  · simpa only [rot_price, rot_R] using P.rot.rot.pair_bound hc c a b
  · rw [ht.total, P.price_full]
    by_cases h : P.R = 0
    · simp [h]
    · rw [div_self h, sub_self, mul_zero]
      linarith only [P.R_bounds.1]

end Channel
end CubePrice
