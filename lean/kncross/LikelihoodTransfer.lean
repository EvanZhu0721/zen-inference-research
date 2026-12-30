import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Likelihood tests and changing the charged side

A finite transcript tree carries the two reach masses at its leaves.
The bit `true` selects P and `false` selects Q. Internal nodes charge a
common nonnegative amount per visit. Zero-cost nodes model private coins.
The side-change theorem uses a single price family on the stops of ONE tree.
-/

open MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace LikelihoodTransfer

inductive Tree where
  | leaf (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
  | node (w : ℝ) (hw : 0 ≤ w) {n : ℕ} (next : Fin n → Tree)

namespace Tree

def mass (x : Bool) : Tree → ℝ
  | .leaf p q _ _ => if x then p else q
  | .node _ _ f => ∑ i, mass x (f i)

def cost (x : Bool) : Tree → ℝ
  | .leaf .. => 0
  | .node w hw f => w * mass x (.node w hw f) + ∑ i, cost x (f i)

/-- The direction x is fixed across the entire sum. -/
def excess (x : Bool) (r : ℝ) : Tree → ℝ
  | .leaf p q hp hq =>
      max (mass x (.leaf p q hp hq) - r * mass (!x) (.leaf p q hp hq)) 0
  | .node _ _ f => ∑ i, excess x r (f i)

def test (r : ℝ) (T : Tree) : ℝ := max (excess true r T) (excess false r T)

theorem mass_nonneg (x : Bool) (T : Tree) : 0 ≤ mass x T := by
  induction T with
  | leaf p q hp hq => cases x <;> simp [mass, hp, hq]
  | node _ _ _ ih => exact Finset.sum_nonneg fun i _ => ih i

theorem cost_nonneg (x : Bool) (T : Tree) : 0 ≤ cost x T := by
  induction T with
  | leaf => exact le_rfl
  | node w hw f ih =>
    exact add_nonneg (mul_nonneg hw (mass_nonneg x _)) (Finset.sum_nonneg fun i _ => ih i)

theorem excess_nonneg (x : Bool) (r : ℝ) (T : Tree) : 0 ≤ excess x r T := by
  induction T with
  | leaf => exact le_max_right _ _
  | node _ _ _ ih => exact Finset.sum_nonneg fun i _ => ih i

theorem test_nonneg (r : ℝ) (T : Tree) : 0 ≤ test r T :=
  (excess_nonneg true r T).trans (le_max_left _ _)

theorem excess_le_mass (x : Bool) {r : ℝ} (hr : 0 ≤ r) (T : Tree) :
    excess x r T ≤ mass x T := by
  induction T with
  | leaf =>
    rw [excess]
    exact max_le (sub_le_self _ (mul_nonneg hr (mass_nonneg _ _))) (mass_nonneg _ _)
  | node _ _ _ ih => exact Finset.sum_le_sum fun i _ => ih i

theorem excess_antitone (x : Bool) (T : Tree) : Antitone fun r => excess x r T := by
  intro r s hrs
  induction T with
  | leaf =>
    simp only [excess]
    exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right hrs (mass_nonneg _ _)) _) le_rfl
  | node _ _ _ ih => exact Finset.sum_le_sum fun i _ => ih i

theorem test_antitone (T : Tree) : Antitone fun r => test r T :=
  fun _ _ hrs => max_le_max (excess_antitone true T hrs) (excess_antitone false T hrs)

/-- A surviving charged query must have Q ≥ t P. Free choices always survive. -/
def live (t w : ℝ) (T : Tree) : Prop := w = 0 ∨ t * mass true T ≤ mass false T

open Classical in
def stop (t : ℝ) : Tree → Tree
  | .leaf p q hp hq => .leaf p q hp hq
  | .node w hw f =>
    if live t w (.node w hw f) then .node w hw (fun i => stop t (f i))
    else .leaf (mass true (.node w hw f)) (mass false (.node w hw f))
      (mass_nonneg _ _) (mass_nonneg _ _)

open Classical in
/-- Total P-mass at the first removed queries. -/
def removed (t : ℝ) : Tree → ℝ
  | .leaf .. => 0
  | .node w hw f =>
    if live t w (.node w hw f) then ∑ i, removed t (f i)
    else mass true (.node w hw f)

theorem mass_stop (x : Bool) (t : ℝ) (T : Tree) : mass x (stop t T) = mass x T := by
  induction T with
  | leaf => rfl
  | node w hw f ih =>
    rw [stop]
    split
    · simp only [mass, ih]
    · cases x <;> simp [mass]

theorem stop_zero (T : Tree) : stop 0 T = T := by
  induction T with
  | leaf => rfl
  | node w hw f ih =>
    have hl : live 0 w (.node w hw f) :=
      Or.inr (by rw [zero_mul]; exact mass_nonneg _ _)
    rw [stop, if_pos hl]
    simp only [ih]

theorem stopped_cost {t w : ℝ} {hw : 0 ≤ w} {n : ℕ} {f : Fin n → Tree}
    (hl : live t w (.node w hw f)) :
    cost true (stop t (.node w hw f)) =
      w * mass true (.node w hw f) + ∑ i, cost true (stop t (f i)) := by
  rw [stop, if_pos hl, cost]
  simp only [mass, mass_stop]

theorem cost_antitone (T : Tree) : Antitone fun t => cost true (stop t T) := by
  intro t u htu
  dsimp only
  induction T with
  | leaf => exact le_rfl
  | node w hw f ih =>
    by_cases hu : live u w (.node w hw f)
    · have ht : live t w (.node w hw f) :=
        hu.imp_right fun h => (mul_le_mul_of_nonneg_right htu (mass_nonneg _ _)).trans h
      rw [stopped_cost hu, stopped_cost ht]
      exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => ih i)
    · rw [stop, if_neg hu, cost]
      exact cost_nonneg _ _

/-- On a cut subtree the forward loss is at most rQ, the reverse loss at most Q. -/
theorem excess_loss (x : Bool) {r t : ℝ} (hr : 1 ≤ r) (T : Tree) :
    excess x r T ≤ excess x r (stop t T) + r * t * removed t T := by
  induction T with
  | leaf => simp [stop, removed]
  | node w hw f ih =>
    rw [stop, removed]
    by_cases hl : live t w (.node w hw f)
    · rw [if_pos hl, if_pos hl, excess, excess, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => ih i
    rw [if_neg hl, if_neg hl]
    have hq : mass false (.node w hw f) ≤ t * mass true (.node w hw f) :=
      (lt_of_not_ge (fun h => hl (Or.inr h))).le
    refine (excess_le_mass x (le_trans zero_le_one hr) _).trans ?_
    rw [mul_assoc]
    cases x
    · refine le_add_of_nonneg_of_le (excess_nonneg _ _ _) ?_
      exact (le_mul_of_one_le_left (mass_nonneg _ _) hr).trans
        (mul_le_mul_of_nonneg_left hq (le_trans zero_le_one hr))
    · rw [excess]
      refine sub_le_iff_le_add.mp ?_
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hq (le_trans zero_le_one hr)) _).trans
        (le_max_left _ _)

theorem stopped_forward {s t : ℝ} (hs : 0 ≤ s) (T : Tree) :
    (1 - s * t) * removed t T ≤ excess true s (stop t T) := by
  induction T with
  | leaf => rw [removed, mul_zero]; exact excess_nonneg _ _ _
  | node w hw f ih =>
    rw [stop, removed]
    by_cases hl : live t w (.node w hw f)
    · rw [if_pos hl, if_pos hl, excess, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => ih i
    rw [if_neg hl, if_neg hl, excess, sub_mul, one_mul, mul_assoc]
    have hq : mass false (.node w hw f) ≤ t * mass true (.node w hw f) :=
      (lt_of_not_ge (fun h => hl (Or.inr h))).le
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hq hs) _).trans (le_max_left _ _)

/-- Both bounds in (5) use the very same cut, including its tie rule. -/
theorem stopped_tests {r s t : ℝ} (hr : 1 ≤ r) (hs : 0 ≤ s) (T : Tree) :
    test r T - r * t * removed t T ≤ test r (stop t T) ∧
    (1 - s * t) * removed t T ≤ test s (stop t T) := by
  refine ⟨sub_le_iff_le_add.mpr (max_le ?_ ?_), (stopped_forward hs T).trans (le_max_left _ _)⟩
  · exact (excess_loss true hr T).trans (add_le_add (le_max_left _ _) le_rfl)
  · exact (excess_loss false hr T).trans (add_le_add (le_max_right _ _) le_rfl)

/-- A single query contributes at most its Q-cost after integration.
When P is zero the majorant vanishes, independently of the cutoff. -/
theorem query_integral {b w p q : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 b ∧
      (∀ t ∈ Icc 0 b, 0 ≤ g t ∧ (w = 0 ∨ t * p ≤ q → w * p ≤ g t)) ∧
      (∫ t in (0 : ℝ)..b, g t) ≤ w * q := by
  let z := min b (q / p)
  have hz : z ∈ Icc 0 b := ⟨le_min hb (div_nonneg hq hp), min_le_left _ _⟩
  let g : ℝ → ℝ := {t | t ≤ z}.indicator (fun _ => w * p)
  have hwp := mul_nonneg hw hp
  have hg : Antitone g := by
    intro t u htu
    simp only [g, Set.indicator, mem_setOf_eq]
    split_ifs with hu ht ht
    · exact le_rfl
    · exact (ht (htu.trans hu)).elim
    · exact hwp
    · exact le_rfl
  refine ⟨g, hg.intervalIntegrable, ?_, ?_⟩
  · intro t ht
    have h0 : 0 ≤ g t := Set.indicator_nonneg (fun _ _ => hwp) _
    refine ⟨h0, ?_⟩
    rintro (rfl | h)
    · simpa only [zero_mul] using h0
    rcases hp.eq_or_lt with hp | hp
    · simpa only [← hp, mul_zero] using h0
    have htz : t ≤ z := le_min ht.2 ((le_div_iff hp).2 h)
    simp only [g, Set.indicator, mem_setOf_eq, if_pos htz, le_refl]
  · dsimp only [g]
    rw [intervalIntegral.integral_indicator hz, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hw
    rcases hp.eq_or_lt with hp | hp
    · simpa only [← hp, mul_zero] using hq
    exact (le_div_iff hp).mp (min_le_right _ _)

/-- (4) for any nonnegative upper endpoint and nonnegative node charges. -/
theorem cost_integral {b : ℝ} (hb : 0 ≤ b) (T : Tree) :
    (∫ t in (0 : ℝ)..b, cost true (stop t T)) ≤ cost false T := by
  induction T with
  | leaf => simp [stop, cost]
  | @node w hw n f ih =>
    let T := node w hw f
    obtain ⟨g, hg, hpoint, hint⟩ :=
      query_integral hb hw (mass_nonneg true T) (mass_nonneg false T)
    let F (i : Fin n) (t : ℝ) := cost true (stop t (f i))
    have hF : ∀ i ∈ Finset.univ, IntervalIntegrable (F i) volume 0 b :=
      fun i _ => (cost_antitone (f i)).intervalIntegrable
    have hsum : IntervalIntegrable (fun t => ∑ i, F i t) volume 0 b := by
      apply Antitone.intervalIntegrable
      intro t u htu
      exact Finset.sum_le_sum fun i _ => cost_antitone (f i) htu
    calc
      _ ≤ ∫ t in (0 : ℝ)..b, g t + ∑ i, F i t := by
        apply intervalIntegral.integral_mono_on hb
          (cost_antitone T).intervalIntegrable (hg.add hsum)
        intro t ht
        by_cases hl : live t w T
        · rw [stopped_cost hl]
          exact add_le_add ((hpoint t ht).2 hl) le_rfl
        · rw [stop, if_neg hl, cost]
          exact add_nonneg (hpoint t ht).1 (Finset.sum_nonneg fun _ _ => cost_nonneg _ _)
      _ ≤ cost false T := by
        rw [intervalIntegral.integral_add hg hsum, intervalIntegral.integral_finset_sum hF]
        exact add_le_add hint (Finset.sum_le_sum fun i _ => ih i)

end Tree

def price (η r : ℝ) : ℝ := (r - 1) / (r - 1 + η)
def nextEta (η : ℝ) : ℝ := 2 * η / 3
def cutoff (η : ℝ) : ℝ := 1 + √η

theorem price_pos {η r : ℝ} (hη : 0 < η) (hr : 1 < r) : 0 < price η r :=
  div_pos (sub_pos.mpr hr) (add_pos (sub_pos.mpr hr) hη)

theorem price_le_one {η r : ℝ} (hη : 0 < η) (hr : 1 < r) : price η r ≤ 1 :=
  (div_le_one (add_pos (sub_pos.mpr hr) hη)).mpr (le_add_of_nonneg_right hη.le)

theorem nextEta_pos {η : ℝ} (hη : 0 < η) : 0 < nextEta η := by
  unfold nextEta
  positivity

theorem cutoff_gt_one {η : ℝ} (hη : 0 < η) : 1 < cutoff η :=
  lt_add_of_pos_right _ (Real.sqrt_pos.2 hη)

theorem price_cutoff {η : ℝ} (hη : 0 < η) : price η (cutoff η) = 1 / cutoff η := by
  unfold price cutoff
  rw [add_sub_cancel_left]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  nlinarith [Real.sq_sqrt hη.le]

/-- The price family closes exactly under the reciprocal-mean estimate. -/
theorem price_update {η r : ℝ} (hη : 0 < η) (hr : 1 < r) :
    3 * price η r / (2 + price η r) = price (nextEta η) r := by
  have ha := price_pos hη hr
  have hd := add_pos (sub_pos.mpr hr) hη
  have hd' := add_pos (sub_pos.mpr hr) (nextEta_pos hη)
  apply (div_eq_div_iff (by positivity) hd'.ne').2
  unfold price nextEta
  field_simp [hd.ne']
  ring

theorem price_retained {η r : ℝ} (hη : 0 < η) (hr : 1 < r) :
    2 / 3 * price (nextEta η) r ≤ price η r := by
  rw [← price_update hη hr, ← mul_div_assoc]
  have ha := price_pos hη hr
  apply (div_le_iff (by positivity)).2
  nlinarith [sq_nonneg (price η r)]

def kernel (a u : ℝ) : ℝ := (1 - u) / (1 - u + a * u)

theorem kernel_den_pos {a u : ℝ} (ha : 0 < a) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < 1 - u + a * u := by
  rcases hu.2.eq_or_lt with he | hl
  · rw [he, sub_self, zero_add, mul_one]
    exact ha
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr hl) (mul_nonneg ha.le hu.1)

/-- Positive linear combination cancelling the unknown stopped mass p. -/
theorem intersection {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < y + x)
    (z p : ℝ) : z * y / (y + x) ≤ max (z - x * p) (y * p) := by
  apply (div_le_iff hs).2
  rw [mul_add]
  calc
    z * y = (z - x * p) * y + (y * p) * x := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hy)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)

/-- The two tests imply a lower envelope in the rescaled variable u = st. -/
theorem envelope {a b d r s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1)
    (hd : 0 ≤ d) (hr : 0 < r) (hrs : r ≤ s) (ht : 0 ≤ t) (hu : s * t ≤ 1)
    (p : ℝ) :
    a * b * d * kernel a (s * t) ≤
      max (a * (d - r * t * p)) (b * (1 - s * t) * p) := by
  have hy := sub_nonneg.mpr hu
  have hx := mul_nonneg ha.le (mul_nonneg hr.le ht)
  have hsum : 0 < b * (1 - s * t) + a * (r * t) := by
    rcases ht.eq_or_lt with h | h
    · rw [← h]
      simpa using hb
    exact add_pos_of_nonneg_of_pos (mul_nonneg hb.le hy) (by positivity)
  have hden : b * (1 - s * t) + a * (r * t) ≤ 1 - s * t + a * (s * t) :=
    add_le_add (mul_le_of_le_one_left hy hb1)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrs ht) ha.le)
  unfold kernel
  rw [← mul_div_assoc, show a * b * d * (1 - s * t) = a * d * (b * (1 - s * t)) by ring,
    show a * (d - r * t * p) = a * d - a * (r * t) * p by ring]
  exact (div_le_div_of_nonneg_left (by positivity) hsum hden).trans
    (intersection hx (mul_nonneg hb.le hy) hsum _ _)

/-- The reciprocal lies above its tangent. The gap is (x-m)²/(x m²). -/
theorem reciprocal_tangent {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    2 / m - (1 / m ^ 2) * x ≤ 1 / x := by
  rw [show 2 / m - (1 / m ^ 2) * x = (2 * m - x) / m ^ 2 by field_simp; ring,
    div_le_div_iff (sq_pos_of_pos hm) hx]
  nlinarith [sq_nonneg (x - m)]

/-- Weighted Jensen for every continuous density and positive continuous
observable on the unit interval. The two integral inputs are the moments. -/
theorem reciprocal_jensen {ρ X : ℝ → ℝ} {m : ℝ}
    (hρ : ContinuousOn ρ (Icc 0 1)) (hX : ContinuousOn X (Icc 0 1))
    (hρ0 : ∀ u ∈ Icc 0 1, 0 ≤ ρ u) (hX0 : ∀ u ∈ Icc 0 1, 0 < X u)
    (hm : 0 < m) (hprob : (∫ u in (0 : ℝ)..1, ρ u) = 1)
    (hmean : (∫ u in (0 : ℝ)..1, ρ u * X u) = m) :
    1 / m ≤ ∫ u in (0 : ℝ)..1, ρ u / X u := by
  have hi : IntervalIntegrable ρ volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le zero_le_one]
  have hj : IntervalIntegrable (fun u => ρ u * X u) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hρ.mul hX
  have hk : IntervalIntegrable (fun u => ρ u / X u) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hρ.div hX (fun u hu => (hX0 u hu).ne')
  have h₁ := hi.const_mul (2 / m)
  have h₂ := hj.const_mul (1 / m ^ 2)
  calc
    1 / m = ∫ u in (0 : ℝ)..1, (2 / m) * ρ u - (1 / m ^ 2) * (ρ u * X u) := by
      rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hprob, hmean]
      field_simp
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on zero_le_one (h₁.sub h₂) hk
      intro u hu
      convert mul_le_mul_of_nonneg_left (reciprocal_tangent (hX0 u hu) hm) (hρ0 u hu) using 1 <;>
        ring

def density (u : ℝ) : ℝ := 2 * (1 - u)

theorem density_mass : (∫ u in (0 : ℝ)..1, density u) = 1 := by
  have hi : IntervalIntegrable (fun u => u) volume (0 : ℝ) 1 :=
    continuous_id.intervalIntegrable _ _
  unfold density
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  norm_num

theorem density_mean : (∫ u in (0 : ℝ)..1, density u * u) = 1 / 3 := by
  have hi : IntervalIntegrable (fun u => u) volume (0 : ℝ) 1 :=
    continuous_id.intervalIntegrable _ _
  have hj : IntervalIntegrable (fun u => u ^ 2) volume (0 : ℝ) 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  simp_rw [show ∀ u : ℝ, density u * u = 2 * (u - u ^ 2) by intro u; unfold density; ring]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi hj,
    integral_id, integral_pow]
  norm_num

theorem kernel_jensen {a : ℝ} (ha : 0 < a) :
    3 / (2 + a) ≤ 2 * ∫ u in (0 : ℝ)..1, kernel a u := by
  let X (u : ℝ) := 1 - u + a * u
  have hρ : Continuous density := continuous_const.mul (continuous_const.sub continuous_id)
  have hX : Continuous X := (continuous_const.sub continuous_id).add
    (continuous_const.mul continuous_id)
  have hmean : (∫ u in (0 : ℝ)..1, density u * X u) = (2 + a) / 3 := by
    have h : ∀ u, density u * X u = density u - (1 - a) * (density u * u) := by
      intro u
      dsimp [X]
      ring
    simp_rw [h]
    have hi : IntervalIntegrable (fun u => density u * u) volume 0 1 :=
      (hρ.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hρ.intervalIntegrable _ _) (hi.const_mul (1 - a)),
      intervalIntegral.integral_const_mul, density_mass, density_mean]
    ring
  have h := reciprocal_jensen hρ.continuousOn hX.continuousOn
    (fun u hu => mul_nonneg (by norm_num) (sub_nonneg.mpr hu.2))
    (fun u hu => kernel_den_pos ha hu) (by positivity) density_mass hmean
  rw [div_div_eq_mul_div, one_mul] at h
  rw [← intervalIntegral.integral_const_mul]
  simpa only [density, kernel, X, mul_div_assoc] using h

theorem scaled_mem {s t : ℝ} (hs : 0 < s) (ht : t ∈ Icc (0 : ℝ) (1 / s)) :
    s * t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hs.le ht.1, by rw [mul_comm]; exact (le_div_iff hs).1 ht.2⟩

/-- Change of variables with the Jacobian, followed by the weighted estimate. -/
theorem integrate_envelope {a s M : ℝ} (ha : 0 < a) (hs : 0 < s) (hM : 0 ≤ M)
    {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 (1 / s))
    (hl : ∀ t ∈ Icc (0 : ℝ) (1 / s), M * kernel a (s * t) ≤ F t) :
    M * (1 / s) * (3 / (2 + a) / 2) ≤ ∫ t in (0 : ℝ)..(1 / s), F t := by
  have hb := div_nonneg zero_le_one hs.le
  have hk : IntervalIntegrable (fun t => kernel a (s * t)) volume 0 (1 / s) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    have hu : Continuous (fun t => s * t) := continuous_const.mul continuous_id
    have hv : Continuous (fun t => 1 - s * t) := continuous_const.sub hu
    exact hv.continuousOn.div (hv.add (continuous_const.mul hu)).continuousOn
      (fun t ht => (kernel_den_pos ha (scaled_mem hs ht)).ne')
  calc
    _ ≤ M * (1 / s) * (∫ u in (0 : ℝ)..1, kernel a u) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM hb)
      rw [div_le_iff (by norm_num : (0 : ℝ) < 2), mul_comm]
      exact kernel_jensen ha
    _ = ∫ t in (0 : ℝ)..(1 / s), M * kernel a (s * t) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
        (kernel a) hs.ne', mul_zero, mul_div_cancel₀ 1 hs.ne', smul_eq_mul, one_div, mul_assoc]
    _ ≤ _ := intervalIntegral.integral_mono_on hb (hk.const_mul M) hF hl

open Tree

/-- Equation (2) on a particular transcript tree, simultaneously for all tests. -/
def Priced (x : Bool) (A η : ℝ) (T : Tree) : Prop :=
  ∀ r : ℝ, 1 < r → A * price η r * test r T ≤ cost x T

def transfer (A η : ℝ) : ℝ := A / (2 * cutoff η ^ 3)

/-- Obtain the full integrand bound from two prices on the same stopped tree. -/
theorem priced_envelope {A η r s t : ℝ} (hA : 0 ≤ A) (hη : 0 < η)
    (hr : 1 < r) (hrs : r ≤ s) (ht : t ∈ Icc (0 : ℝ) (1 / s))
    (T : Tree) (h : Priced true A η (stop t T)) :
    A * (price η r * price η s * test r T) * kernel (price η r) (s * t) ≤
      cost true (stop t T) := by
  have hr0 := zero_lt_one.trans hr
  have hs0 := hr0.trans_le hrs
  have hs := hr.trans_le hrs
  have ha := price_pos hη hr
  have hb := price_pos hη hs
  obtain ⟨h₁, h₂⟩ := stopped_tests (t := t) hr.le hs0.le T
  have hen := envelope ha hb (price_le_one hη hs) (test_nonneg r T)
    hr0 hrs ht.1 (scaled_mem hs0 ht).2 (removed t T)
  rw [mul_assoc A]
  refine (mul_le_mul_of_nonneg_left hen hA).trans ?_
  rw [mul_max_of_nonneg _ _ hA]
  apply max_le
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hA ha.le)).trans (h r hr)
  · rw [mul_assoc (price η s), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hA hb.le)).trans (h s hs)

/-- For r ≤ s only two powers of s are paid. One comes from the Jacobian
and one from the price at s. The division by A in the text is unnecessary. -/
theorem small_ratio {A η r : ℝ} (hA : 0 ≤ A) (hη : 0 < η)
    (T : Tree) (h : ∀ t ∈ Icc (0 : ℝ) (1 / cutoff η), Priced true A η (stop t T))
    (hr : 1 < r) (hrs : r ≤ cutoff η) :
    A / (2 * cutoff η ^ 2) * price (nextEta η) r * test r T ≤ cost false T := by
  have hs := cutoff_gt_one hη
  have hs0 := zero_lt_one.trans hs
  have ha := price_pos hη hr
  have hb := price_pos hη hs
  have hM := mul_nonneg hA
    (mul_nonneg (mul_nonneg ha.le hb.le) (test_nonneg r T))
  have bound := integrate_envelope ha hs0 hM (cost_antitone T).intervalIntegrable
    (fun t ht => priced_envelope hA hη hr hrs ht T (h t ht))
  refine le_trans (le_of_eq ?_) (bound.trans (cost_integral (by positivity) T))
  rw [← price_update hη hr, price_cutoff hη]
  ring

theorem price_improves {η r : ℝ} (hη : 0 < η) (hr : 1 < r) :
    price η r ≤ price (nextEta η) r := by
  apply div_le_div_of_nonneg_left (sub_pos.mpr hr).le
    (add_pos (sub_pos.mpr hr) (nextEta_pos hη))
  unfold nextEta
  linarith

theorem transfer_split (A η : ℝ) :
    transfer A η = A / (2 * cutoff η ^ 2) * (1 / cutoff η) := by
  unfold transfer
  ring

theorem transfer_nonneg {A η : ℝ} (hA : 0 ≤ A) : 0 ≤ transfer A η := by
  unfold transfer cutoff
  positivity

/-- The extra factor 1/s extends the short interval estimate to every r > 1.
For r > s the test at the endpoint s dominates the test at r. -/
theorem all_ratios {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (T : Tree)
    (h : ∀ t ∈ Icc (0 : ℝ) (1 / cutoff η), Priced true A η (stop t T)) :
    Priced false (transfer A η) (nextEta η) T := by
  intro r hr
  have hs := cutoff_gt_one hη
  have hs0 := zero_lt_one.trans hs
  have hm := nextEta_pos hη
  have hB : 0 ≤ A / (2 * cutoff η ^ 2) := by positivity
  have hb : 1 / cutoff η ≤ 1 := (div_le_one hs0).mpr hs.le
  rw [transfer_split]
  rcases le_or_gt r (cutoff η) with hrs | hsr
  · refine le_trans ?_ (small_ratio hA hη T h hr hrs)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB hb) (price_pos hm hr).le)
      (test_nonneg r T)
  · refine le_trans ?_ (small_ratio hA hη T h hs le_rfl)
    have hc : 1 / cutoff η * price (nextEta η) r ≤ price (nextEta η) (cutoff η) := by
      rw [← price_cutoff hη]
      exact (mul_le_of_le_one_right (price_pos hη hs).le (price_le_one hm hr)).trans
        (price_improves hη hs)
    rw [mul_assoc (A / _) (1 / _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc hB) (test_antitone T hsr.le)
      (test_nonneg r T) (mul_nonneg hB (price_pos hm hs).le)

/-- The original side keeps at least two thirds of A. -/
theorem keep_side {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (T : Tree)
    (h : Priced true A η T) : Priced true (transfer A η) (nextEta η) T := by
  intro r hr
  have hs := cutoff_gt_one hη
  have hpow : (1 : ℝ) ≤ cutoff η ^ 3 := one_le_pow_of_one_le hs.le _
  have htr : transfer A η ≤ A * (2 / 3) := by
    calc
      transfer A η ≤ A / 2 := div_le_div_of_nonneg_left hA (by norm_num) (by linarith)
      _ ≤ A * (2 / 3) := by linarith
  refine le_trans ?_ (h r hr)
  apply mul_le_mul_of_nonneg_right _ (test_nonneg _ _)
  refine (mul_le_mul_of_nonneg_right htr (price_pos (nextEta_pos hη) hr).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (price_retained hη hr) hA

/-- Equation (3). Restricting the universal premise (2) to the stops of T
suffices. The interval contains zero, whose stopped tree is T itself. -/
theorem change_side {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (T : Tree)
    (h : ∀ t ∈ Icc (0 : ℝ) (1 / cutoff η), Priced true A η (stop t T)) :
    ∀ x : Bool, Priced x (transfer A η) (nextEta η) T := by
  have hs := zero_lt_one.trans (cutoff_gt_one hη)
  have h0 := h 0 ⟨le_rfl, by positivity⟩
  rw [stop_zero] at h0
  intro x
  cases x
  · exact all_ratios hA hη T h
  · exact keep_side hA hη T h0

/-! ## Accumulated loss at a common depth -/

def etaAt (η : ℝ) (h : ℕ) : ℝ := (2 / 3 : ℝ) ^ h * η

def depthFactor (η : ℝ) (h : ℕ) : ℝ :=
  ∏ i ∈ Finset.range h, 1 / (2 * cutoff (etaAt η i) ^ 3)

def potential (η : ℝ) : ℝ := Real.exp (-3 * √η / (1 - √(2 / 3 : ℝ)))

theorem etaAt_succ (η : ℝ) (h : ℕ) : etaAt η (h + 1) = nextEta (etaAt η h) := by
  unfold etaAt nextEta
  rw [pow_succ]
  ring

theorem etaAt_pos {η : ℝ} (hη : 0 < η) (h : ℕ) : 0 < etaAt η h := by
  unfold etaAt
  positivity

theorem depthFactor_pos (η : ℝ) (h : ℕ) : 0 < depthFactor η h := by
  apply Finset.prod_pos
  intro i _
  unfold cutoff
  positivity

theorem depthFactor_succ (η : ℝ) (h : ℕ) :
    depthFactor η (h + 1) = transfer (depthFactor η h) (etaAt η h) := by
  unfold depthFactor transfer
  rw [Finset.prod_range_succ, ← mul_div_assoc, mul_one]

theorem geometric_gap : 0 < 1 - √(2 / 3 : ℝ) :=
  sub_pos.mpr ((Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num))

theorem potential_le_one (η : ℝ) : potential η ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)) geometric_gap.le

/-- Multiplication by the next potential pays for the entire cubic correction.
This telescopes the geometric series without taking logs of finite products. -/
theorem potential_step (η : ℝ) : cutoff η ^ 3 * potential η ≤ potential (nextEta η) := by
  have hc : cutoff η ≤ Real.exp (√η) := by
    rw [cutoff, add_comm]
    exact Real.add_one_le_exp _
  have hc0 : 0 ≤ cutoff η := by unfold cutoff; positivity
  calc
    _ ≤ Real.exp (√η) ^ 3 * potential η :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left hc0 hc _) (Real.exp_pos _).le
    _ = potential (nextEta η) := by
      unfold potential
      rw [← Real.exp_nat_mul, ← Real.exp_add, show nextEta η = (2 / 3 : ℝ) * η by
        unfold nextEta; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      have step (x q : ℝ) (hq : 0 < 1 - q) :
          (↑(3 : ℕ) : ℝ) * x + -3 * x / (1 - q) = -3 * (q * x) / (1 - q) := by
        push_cast
        field_simp
        ring
      exact congrArg Real.exp (step _ _ geometric_gap)

theorem depth_potential (η : ℝ) (h : ℕ) :
    1 / (2 : ℝ) ^ h * potential η ≤ depthFactor η h * potential (etaAt η h) := by
  induction h with
  | zero => simp [etaAt, depthFactor]
  | succ h ih =>
    rw [depthFactor_succ, etaAt_succ]
    let e := etaAt η h
    have hc : 0 < cutoff e := by unfold cutoff; positivity
    have hF := depthFactor_pos η h
    calc
      _ = (1 / (2 : ℝ) ^ h * potential η) / 2 := by rw [pow_succ]; ring
      _ ≤ (depthFactor η h * potential e) / 2 :=
        div_le_div_of_nonneg_right ih (by norm_num)
      _ = transfer (depthFactor η h) e * (cutoff e ^ 3 * potential e) := by
        unfold transfer
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (potential_step e) (transfer_nonneg hF.le)

theorem geometric_factor (η : ℝ) (h : ℕ) :
    1 / (2 : ℝ) ^ h * potential η ≤ depthFactor η h :=
  (depth_potential η h).trans
    (mul_le_of_le_one_right (depthFactor_pos η h).le (potential_le_one _))

/-- A common height permits all leaf weights W to be collected before
applying the product. The leaf price itself is established elsewhere. -/
def coefficient (η : ℝ) (h : ℕ) (W : ℝ) : ℝ := W * (η / 6000) * depthFactor η h

theorem coefficient_zero (η W : ℝ) : coefficient η 0 W = W * η / 6000 := by
  simp [coefficient, depthFactor, mul_div_assoc]

theorem coefficient_nonneg {η W : ℝ} (hη : 0 ≤ η) (hW : 0 ≤ W) (h : ℕ) :
    0 ≤ coefficient η h W :=
  mul_nonneg (mul_nonneg hW (by positivity)) (depthFactor_pos η h).le

theorem coefficient_sum {ι : Type*} (S : Finset ι) (W : ι → ℝ) (η : ℝ) (h : ℕ) :
    transfer (∑ i ∈ S, coefficient η h (W i)) (etaAt η h) =
      coefficient η (h + 1) (∑ i ∈ S, W i) := by
  unfold coefficient
  rw [← Finset.sum_mul, ← Finset.sum_mul, depthFactor_succ]
  unfold transfer
  ring

theorem coefficient_lower {η W : ℝ} (hη : 0 ≤ η) (hW : 0 ≤ W) (h : ℕ) :
    η / 6000 * (1 / (2 : ℝ) ^ h) * W * potential η ≤ coefficient η h W := by
  unfold coefficient
  convert mul_le_mul_of_nonneg_left (geometric_factor η h)
    (mul_nonneg hW (div_nonneg hη (by norm_num : (0 : ℝ) ≤ 6000))) using 1
  ring

/-- One uniform-depth aggregation step. Forming the product input laws and
showing the one-sided price for the parent are separate obligations. -/
theorem aggregate_step {ι : Type*} {η : ℝ} (hη : 0 < η) (k : ℕ)
    (S : Finset ι) (W : ι → ℝ) (hW : ∀ i ∈ S, 0 ≤ W i) (T : Tree)
    (h : ∀ t ∈ Icc (0 : ℝ) (1 / cutoff (etaAt η k)),
      Priced true (∑ i ∈ S, coefficient η k (W i)) (etaAt η k) (stop t T)) :
    ∀ x, Priced x (coefficient η (k + 1) (∑ i ∈ S, W i)) (etaAt η (k + 1)) T := by
  rw [← coefficient_sum, etaAt_succ]
  exact change_side (Finset.sum_nonneg fun i hi => coefficient_nonneg hη.le (hW i hi) k)
    (etaAt_pos hη k) T h

/-! ## Why pricing the original transcript alone would be insufficient -/

namespace Counterexample

/-- n further unit queries after the outcome identifying P has been seen.
All but one answer at each of these nodes have zero probability. -/
def delay : ℕ → Tree
  | 0 => .leaf 1 0 zero_le_one le_rfl
  | n + 1 => .node 1 zero_le_one (fun _ : Fin 1 => delay n)

theorem delay_mass (n : ℕ) : mass true (delay n) = 1 ∧ mass false (delay n) = 0 := by
  induction n with
  | zero => simp [delay, mass]
  | succ n ih => simp [delay, mass, ih.1, ih.2]

theorem delay_cost (n : ℕ) : cost true (delay n) = n ∧ cost false (delay n) = 0 := by
  induction n with
  | zero => simp [delay, cost]
  | succ n ih =>
    rw [delay, cost, cost]
    simp [mass, (delay_mass n).1, (delay_mass n).2, ih.1, ih.2, add_comm]

theorem delay_excess (n : ℕ) {r : ℝ} (hr : 1 < r) :
    excess true r (delay n) = 1 ∧ excess false r (delay n) = 0 := by
  induction n with
  | zero =>
    have hn : -r ≤ 0 := by linarith
    simp [delay, excess, mass, max_eq_right hn]
  | succ n ih => simp [delay, excess, ih.1, ih.2]

/-- The first unit query separates two point masses. -/
def separate (n : ℕ) : Tree :=
  .node 1 zero_le_one (fun i : Fin 2 => if i = 0 then delay n else .leaf 0 1 le_rfl zero_le_one)

theorem separate_costs (n : ℕ) :
    mass true (separate n) = 1 ∧ mass false (separate n) = 1 ∧
    cost true (separate n) = 1 + n ∧ cost false (separate n) = 1 := by
  simp [separate, cost, mass, Fin.sum_univ_two, (delay_mass n).1, (delay_mass n).2,
    (delay_cost n).1, (delay_cost n).2]

theorem separate_test (n : ℕ) {r : ℝ} (hr : 1 < r) : test r (separate n) = 1 := by
  have hn : -r ≤ 0 := by linarith
  simp [test, separate, excess, mass, Fin.sum_univ_two, (delay_excess n hr).1,
    (delay_excess n hr).2, max_eq_right hn]

/-- Even pricing every r on T fails to imply the Q guarantee without
a premise covering the cuts. Here A = 32, η = 1, and r = 2 witnesses failure. -/
theorem original_only_fails :
    ∃ T : Tree, mass true T = 1 ∧ mass false T = 1 ∧ Priced true 32 1 T ∧
      ¬ Priced false (transfer 32 1) (nextEta 1) T := by
  obtain ⟨hp, hq, hcp, hcq⟩ := separate_costs 31
  refine ⟨separate 31, hp, hq, ?_, ?_⟩
  · intro r hr
    rw [separate_test 31 hr, hcp, mul_one]
    norm_num
    linarith [price_le_one zero_lt_one hr]
  · intro h
    have hf := h 2 (by norm_num)
    rw [separate_test 31 (by norm_num : (1 : ℝ) < 2), hcq] at hf
    norm_num [transfer, cutoff, price, nextEta] at hf

end Counterexample

/-! ## Consequence for a separating output event -/

/-- Selecting a subset of leaves yields these two event masses.
A deterministic output event on a full transcript induces such a selection. -/
inductive Event : Tree → ℝ → ℝ → Prop where
  | yes {p q hp hq} : Event (.leaf p q hp hq) p q
  | no {p q hp hq} : Event (.leaf p q hp hq) 0 0
  | branch {w hw} {n : ℕ} {f : Fin n → Tree} {p q : Fin n → ℝ}
      (sub : ∀ i, Event (f i) (p i) (q i)) :
      Event (.node w hw f) (∑ i, p i) (∑ i, q i)

theorem Event.bounds {T : Tree} {p q : ℝ} (he : Event T p q) (r : ℝ) :
    q ≤ mass false T ∧ p - r * q ≤ excess true r T := by
  induction he with
  | yes =>
    refine ⟨le_rfl, ?_⟩
    rw [excess]
    exact le_max_left _ _
  | no =>
    rw [mul_zero, sub_zero]
    exact ⟨mass_nonneg _ _, excess_nonneg _ _ _⟩
  | branch _ ih =>
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact ⟨Finset.sum_le_sum fun i _ => (ih i).1, Finset.sum_le_sum fun i _ => (ih i).2⟩

theorem event_test {T : Tree} {p q v : ℝ} (he : Event T p q)
    (hQ : mass false T ≤ 1) (hv : 0 ≤ v) (hgap : v ≤ p - q) :
    v / 2 ≤ test (1 + v / 2) T := by
  obtain ⟨hq, h⟩ := he.bounds (1 + v / 2)
  refine le_trans ?_ (h.trans (le_max_left _ _))
  nlinarith [mul_le_of_le_one_right hv (hq.trans hQ)]

theorem output_price {η v : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (h : ℕ)
    (hv : 0 < v) (hv1 : v ≤ 1) :
    v / 3 ≤ price (etaAt η h) (1 + v / 2) := by
  have he : etaAt η h ≤ 1 :=
    mul_le_one (pow_le_one h (by norm_num) (by norm_num)) hη.le hη1
  have he0 := etaAt_pos hη h
  rw [price, add_sub_cancel_left, le_div_iff (by positivity)]
  nlinarith [mul_le_of_le_one_right hv.le he, mul_le_of_le_one_right hv.le hv1]

/-- Final constant, conditional on the root price and an event gap.
The same statement works for either side and includes v = 0. -/
theorem root_bound {T : Tree} {x : Bool} {η W p q v : ℝ} {h : ℕ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hW : 0 ≤ W) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hQ : mass false T ≤ 1) (he : Event T p q) (hgap : v ≤ p - q)
    (hroot : Priced x (coefficient η h W) (etaAt η h) T) :
    η * potential η / 36000 * v ^ 2 * (1 / (2 : ℝ) ^ h) * W ≤ cost x T := by
  rcases hv.eq_or_lt with rfl | hv
  · simpa using cost_nonneg x T
  have hr : 1 < 1 + v / 2 := lt_add_of_pos_right _ (by positivity)
  refine le_trans ?_ (hroot _ hr)
  calc
    _ = (η / 6000 * (1 / (2 : ℝ) ^ h) * W * potential η) * (v / 3) * (v / 2) := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul (coefficient_lower hη.le hW h) (output_price hη hη1 h hv hv1)
        (by positivity) (coefficient_nonneg hη.le hW h))
      (event_test he hQ hv.le hgap) (by positivity)
      (mul_nonneg (coefficient_nonneg hη.le hW h) (price_pos (etaAt_pos hη h) hr).le)

/-! ## Kernel dependency checks -/

#print axioms Tree.stopped_tests
#print axioms Tree.cost_integral
#print axioms price_update
#print axioms kernel_jensen
#print axioms integrate_envelope
#print axioms all_ratios
#print axioms change_side
#print axioms geometric_factor
#print axioms coefficient_lower
#print axioms aggregate_step
#print axioms Counterexample.original_only_fails
#print axioms root_bound

end LikelihoodTransfer
end
