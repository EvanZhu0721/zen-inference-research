import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed clipping of binary log odds

All prices in the column calculation are in units of W. A Bool records agreement
with the centre. The one-bit sharpness example at the end uses request units.
-/

noncomputable section
open Real Finset
open scoped BigOperators

namespace SignedClip

/-! ## One coordinate -/

def hit (t : ℝ) : ℝ := exp t / (1 + exp t)
def miss (t : ℝ) : ℝ := 1 / (1 + exp t)
def mass (t : ℝ) (a : Bool) : ℝ := if a then hit t else miss t
def signed (t : ℝ) (a : Bool) : ℝ := if a then t else -t

/-- Least nonnegative charge that pays for a flip at discount exp (-L). -/
def clip (L t : ℝ) (a : Bool) : ℝ := max (L + signed t a) 0
def excess (L t : ℝ) : ℝ := max (t - L) 0 / (1 + exp t)
def price (t : ℝ) : ℝ := t * tanh (t / 2)

theorem mass_pos (t : ℝ) (a : Bool) : 0 < mass t a := by
  cases a <;> simp only [mass, hit, miss, if_true, Bool.false_eq_true, if_false] <;> positivity

theorem hit_add_miss (t : ℝ) : hit t + miss t = 1 := by
  unfold hit miss
  rw [← add_div, add_comm (exp t), div_self (by positivity)]

theorem tanh_half (t : ℝ) : tanh (t / 2) = hit t - miss t := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq,
    div_div_div_cancel_right _ (by norm_num : (2 : ℝ) ≠ 0)]
  have h : exp (t / 2) * exp (t / 2) = exp t := by rw [← exp_add, add_halves]
  rw [exp_neg, hit, miss, ← sub_div, ← h]
  field_simp
  ring_nf
  simp

theorem odds (t : ℝ) (a : Bool) :
    mass t a = mass t (!a) * exp (signed t a) := by
  cases a <;> simp [mass, hit, miss, signed, exp_neg] <;> field_simp

theorem clip_cases {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) :
    clip L t true = L + t ∧ clip L t false = L - min t L := by
  simp only [clip, signed, if_true, Bool.false_eq_true, if_false, max_eq_left (add_nonneg hL ht)]
  constructor
  · trivial
  rcases le_total t L with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith), sub_self]

theorem clip_nonneg (L t : ℝ) (a : Bool) : 0 ≤ clip L t a := le_max_right _ _

/-- The odds requirement and nonnegativity are equivalent to the single floor. -/
theorem clip_iff (L t c : ℝ) (a : Bool) :
    clip L t a ≤ c ↔
      0 ≤ c ∧ mass t a * exp (-c) ≤ exp (-L) * mass t (!a) := by
  rw [odds t a, mul_assoc, ← exp_add, mul_comm (exp (-L)),
    mul_le_mul_left (mass_pos _ _), exp_le_exp, clip, max_le_iff, and_comm]
  exact and_congr_right fun _ => by constructor <;> intro <;> linarith

theorem odds_eq_iff (L t : ℝ) (a : Bool) :
    mass t a * exp (-clip L t a) = exp (-L) * mass t (!a) ↔
      0 ≤ L + signed t a := by
  rw [odds t a, mul_assoc, ← exp_add, mul_comm (exp (-L)),
    mul_right_inj' (mass_pos t (!a)).ne', exp_injective.eq_iff]
  constructor
  · intro h
    linarith [clip_nonneg L t a]
  · intro h
    rw [clip, max_eq_left h]
    ring

/-- A binary expectation, with the actual hyperbolic price subtracted. -/
theorem mean_clip {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) :
    (∑ a : Bool, mass t a * clip L t a) - price t = L + excess L t := by
  have hm : max (t - L) 0 = t - min t L := by
    rcases le_total t L with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_self]
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
  rw [Fintype.sum_bool, (clip_cases hL ht).1, (clip_cases hL ht).2,
    price, tanh_half, excess, hm, div_eq_mul_one_div]
  change hit t * _ + miss t * _ - _ = L + (t - min t L) * miss t
  linear_combination L * hit_add_miss t

/-! ## Optimal continuous envelope

The shifted problem has its own exact constant. The unshifted value is β.
-/

theorem root_exists (L : ℝ) : ∃ b : ℝ, b * exp (L + 1 + b) = 1 := by
  let u := exp (-(L + 1))
  have hu : 0 < u := exp_pos _
  have hc : Continuous (fun x : ℝ => x * exp (L + 1 + x)) :=
    continuous_id.mul (continuous_exp.comp (continuous_const.add continuous_id))
  have hu' : 1 ≤ u * exp (L + 1 + u) := by
    change 1 ≤ exp (-(L + 1)) * exp (L + 1 + u)
    rw [← exp_add, ← exp_zero, exp_le_exp]
    linarith
  obtain ⟨b, _, hb⟩ := intermediate_value_Icc hu.le hc.continuousOn
    (show (1 : ℝ) ∈ Set.Icc ((0 : ℝ) * exp (L + 1 + 0)) (u * exp (L + 1 + u)) from
      ⟨by simp, hu'⟩)
  exact ⟨b, hb⟩

def envelope (L : ℝ) := Classical.choose (root_exists L)
def peak (L : ℝ) := L + 1 + envelope L
def beta := envelope 0

theorem envelope_spec (L : ℝ) : envelope L * exp (peak L) = 1 :=
  Classical.choose_spec (root_exists L)

theorem envelope_pos (L : ℝ) : 0 < envelope L := by
  exact pos_of_mul_pos_left (by rw [envelope_spec]; norm_num) (exp_pos (peak L)).le

theorem beta_pos : 0 < beta := envelope_pos 0

theorem beta_spec : beta * exp beta = exp (-1) := by
  have h := envelope_spec 0
  rw [peak, zero_add, exp_add, mul_left_comm, ← mul_assoc] at h
  rw [exp_neg, ← one_div, eq_div_iff (exp_pos _).ne']
  unfold beta
  convert h using 1
  ring

/-- Uniqueness even if the proposed solution is not assumed positive. -/
theorem beta_unique {b : ℝ} (hb : b * exp b = exp (-1)) : b = beta := by
  have hb' := pos_of_mul_pos_left (hb.symm ▸ exp_pos (-1) : 0 < b * exp b) (exp_pos b).le
  rcases lt_trichotomy b beta with h | h | h
  · have h' := mul_lt_mul h (exp_le_exp.mpr h.le) (exp_pos b) beta_pos.le
    rw [hb, beta_spec] at h'
    exact (lt_irrefl _ h').elim
  · exact h
  · have h' := mul_lt_mul h (exp_le_exp.mpr h.le) (exp_pos beta) hb'.le
    rw [hb, beta_spec] at h'
    exact (lt_irrefl _ h').elim

theorem peak_value (L : ℝ) : excess L (peak L) = envelope L := by
  rw [excess, div_eq_iff (by positivity), max_eq_left (by unfold peak; linarith [envelope_pos L]),
    mul_add, envelope_spec]
  unfold peak
  ring

/-- Strictness comes directly from the strict exponential tangent at the peak. -/
theorem off_peak {L t : ℝ} (hne : t ≠ peak L) : excess L t < envelope L := by
  rw [excess, div_lt_iff (by positivity), max_lt_iff]
  refine ⟨?_, by have := envelope_pos L; positivity⟩
  have h := add_one_lt_exp (sub_ne_zero.mpr hne)
  have e : exp (t - peak L) = exp t * envelope L := by
    rw [exp_sub, div_eq_iff (exp_pos _).ne', mul_assoc, envelope_spec, mul_one]
  rw [e, peak] at h
  linarith

theorem excess_le_envelope (L t : ℝ) : excess L t ≤ envelope L := by
  by_cases h : t = peak L
  · rw [h, peak_value]
  · exact (off_peak h).le

theorem excess_eq_envelope_iff (L t : ℝ) : excess L t = envelope L ↔ t = peak L :=
  ⟨fun h => by_contra fun ne => (off_peak ne).ne h, fun h => h.symm ▸ peak_value L⟩

theorem excess_le_beta {L : ℝ} (hL : 0 ≤ L) (t : ℝ) : excess L t ≤ beta := by
  refine le_trans ?_ (excess_le_envelope 0 t)
  unfold excess
  exact div_le_div_of_nonneg_right (max_le_max (by linarith) le_rfl) (by positivity)

theorem excess_eq_beta_iff {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    excess L t = beta ↔ L = 0 ∧ t = 1 + beta := by
  constructor
  · intro h
    have hp : 0 < max (t - L) 0 :=
      by
        have he := h
        rw [excess, div_eq_iff (by positivity)] at he
        rw [he]
        exact mul_pos beta_pos (by positivity)
    have hlt : L < t := by simpa using hp
    have hzero := excess_le_envelope 0 t
    change excess 0 t ≤ beta at hzero
    rw [← h, excess, excess, sub_zero, max_eq_left (by linarith : 0 ≤ t),
      max_eq_left (sub_nonneg.mpr hlt.le), div_le_div_right (by positivity)] at hzero
    have hz : L = 0 := by linarith
    subst L
    exact ⟨rfl, by simpa [peak, beta] using (excess_eq_envelope_iff 0 t).mp h⟩
  · rintro ⟨rfl, rfl⟩
    simpa [peak, beta] using peak_value 0

/-! ## The exact lattice maximum in (B) -/

private theorem tangent {x y : ℝ} (h : x ≠ y) :
    (x - y + 1) * exp y < exp x := by
  have ht := add_one_lt_exp (sub_ne_zero.mpr h)
  rwa [exp_sub, lt_div_iff (exp_pos _)] at ht

theorem excess_rises {L x y : ℝ} (hx : L ≤ x) (h : x < y) (hy : y ≤ peak L) :
    excess L x < excess L y := by
  have h1 : (y - L) * exp y ≤ 1 + exp y := by
    calc
      _ ≤ (1 + envelope L) * exp y := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        unfold peak at hy
        linarith
      _ = envelope L * exp y + exp y := by ring
      _ ≤ _ := by
        apply add_le_add_right
        rw [← envelope_spec L]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hy) (envelope_pos _).le
  rw [excess, excess, max_eq_left (sub_nonneg.mpr hx),
    max_eq_left (sub_nonneg.mpr (hx.trans h.le)), div_lt_div_iff (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left (tangent h.ne) (sub_pos.mpr (hx.trans_lt h)),
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h.le)]

theorem excess_falls {L x y : ℝ} (hx : peak L ≤ x) (h : x < y) :
    excess L y < excess L x := by
  have hp : L < x := by unfold peak at hx; linarith [envelope_pos L]
  have h1 : 1 + exp x ≤ (x - L) * exp x := by
    calc
      _ ≤ envelope L * exp x + exp x := by
        apply add_le_add_right
        rw [← envelope_spec L]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (envelope_pos _).le
      _ = (1 + envelope L) * exp x := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        unfold peak at hx
        linarith
  rw [excess, excess, max_eq_left (sub_nonneg.mpr (hp.trans h).le),
    max_eq_left (sub_nonneg.mpr hp.le), div_lt_div_iff (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left (tangent h.ne') (sub_pos.mpr hp),
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h.le)]

def leftIndex (L step : ℝ) : ℕ := ⌊peak L / step⌋₊
def onMesh (L step : ℝ) (k : ℕ) := excess L (k * step)
def mesh (L step : ℝ) :=
  max (onMesh L step (leftIndex L step)) (onMesh L step (leftIndex L step + 1))

theorem bracket {L step : ℝ} (hL : 0 ≤ L) (hs : 0 < step) :
    leftIndex L step * step ≤ peak L ∧ peak L < ((leftIndex L step + 1 : ℕ) : ℝ) * step := by
  have hp : 0 < peak L := by unfold peak; linarith [envelope_pos L]
  rw [← le_div_iff hs, ← div_lt_iff hs, Nat.cast_add, Nat.cast_one]
  exact ⟨Nat.floor_le (div_nonneg hp.le hs.le), Nat.lt_floor_add_one _⟩

theorem outside_bracket {L step : ℝ} (hL : 0 ≤ L) (hs : 0 < step) {k : ℕ}
    (h : k ≠ leftIndex L step) (h' : k ≠ leftIndex L step + 1) :
    onMesh L step k < mesh L step := by
  obtain ⟨hl, hr⟩ := bracket hL hs
  unfold onMesh mesh
  rcases lt_or_gt_of_ne h with hk | hk
  · by_cases hp : L ≤ (k : ℝ) * step
    · exact lt_max_of_lt_left (excess_rises hp
        (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk) hs) hl)
    · apply lt_max_of_lt_right
      have hu : L < ((leftIndex L step + 1 : ℕ) : ℝ) * step := by
        unfold peak at hr
        linarith [envelope_pos L]
      rw [excess, max_eq_right (sub_nonpos.mpr (not_le.mp hp).le), zero_div, onMesh,
        excess, max_eq_left (sub_nonneg.mpr hu.le)]
      exact div_pos (sub_pos.mpr hu) (by positivity)
  · have hk' : leftIndex L step + 1 < k := lt_of_le_of_ne (Nat.succ_le_of_lt hk) h'.symm
    exact lt_max_of_lt_right (excess_falls hr.le
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk') hs))

theorem onMesh_le {L step : ℝ} (hL : 0 ≤ L) (hs : 0 < step) (k : ℕ) :
    onMesh L step k ≤ mesh L step := by
  by_cases h : k = leftIndex L step
  · rw [h]; exact le_max_left _ _
  by_cases h' : k = leftIndex L step + 1
  · rw [h']; exact le_max_right _ _
  exact (outside_bracket hL hs h h').le

/-- Both adjacent indices are allowed in case of a tie. -/
theorem onMesh_eq_iff {L step : ℝ} (hL : 0 ≤ L) (hs : 0 < step) (k : ℕ) :
    onMesh L step k = mesh L step ↔
      (k = leftIndex L step ∧ onMesh L step (leftIndex L step + 1) ≤ onMesh L step k) ∨
      (k = leftIndex L step + 1 ∧ onMesh L step (leftIndex L step) ≤ onMesh L step k) := by
  constructor
  · intro he
    by_cases h : k = leftIndex L step
    · exact Or.inl ⟨h, he.symm ▸ onMesh_le hL hs _⟩
    by_cases h' : k = leftIndex L step + 1
    · exact Or.inr ⟨h', he.symm ▸ onMesh_le hL hs _⟩
    exact ((outside_bracket hL hs h h').ne he).elim
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact (max_eq_left h).symm
    · exact (max_eq_right h).symm

theorem mesh_isGreatest {L step : ℝ} (hL : 0 ≤ L) (hs : 0 < step) :
    IsGreatest (Set.range (onMesh L step)) (mesh L step) := by
  constructor
  · unfold mesh
    rcases le_total (onMesh L step (leftIndex L step)) (onMesh L step (leftIndex L step + 1))
      with h | h
    · exact ⟨_, (max_eq_right h).symm⟩
    · exact ⟨_, (max_eq_left h).symm⟩
  · rintro _ ⟨k, rfl⟩
    exact onMesh_le hL hs k

theorem mesh_le_beta {L step : ℝ} (hL : 0 ≤ L) : mesh L step ≤ beta :=
  max_le (excess_le_beta hL _) (excess_le_beta hL _)

theorem mesh_eq_beta_iff {L step : ℝ} (hL : 0 ≤ L) (hs : 0 < step) :
    mesh L step = beta ↔ L = 0 ∧ ∃ k : ℕ, (k : ℝ) * step = 1 + beta := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (mesh_isGreatest hL hs).1
    obtain ⟨h0, ht⟩ := (excess_eq_beta_iff hL _).mp (hk.trans h)
    exact ⟨h0, k, ht⟩
  · rintro ⟨h0, k, hk⟩
    apply le_antisymm (mesh_le_beta hL)
    exact ((excess_eq_beta_iff hL _).mpr ⟨h0, hk⟩).symm.le.trans (onMesh_le hL hs k)

/-! ## Genuine product columns

The centre and the outcome are both sign vectors, encoded by Bool.
No independence or marginal identity is supplied by the caller.
-/

section Columns
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def column (s : ι → Bool) (t : ι → ℝ) (x : ι → Bool) :=
  ∏ i, mass (t i) (x i == s i)

def diff (x z : ι → Bool) := univ.filter fun i => x i ≠ z i

def charge (L t : ι → ℝ) (s x : ι → Bool) (i : ι) :=
  clip (L i) (t i) (x i == s i)

def potential (p L t : ι → ℝ) (s x : ι → Bool) :=
  ∑ i, p i * charge L t s x i

def cost (p t : ι → ℝ) := ∑ i, p i * price (t i)

def toll (L t : ι → ℝ) (s x z : ι → Bool) :=
  ∑ i ∈ diff x z, charge L t s x i

private theorem mass_form (t : ℝ) (x s : Bool) :
    mass t (x == s) = exp (-(if x ≠ s then t else 0)) / (1 + exp (-t)) := by
  by_cases h : x = s
  · simp [h, mass, hit, exp_neg]
    field_simp
    ring
  · simp [h, mass, miss, exp_neg]
    field_simp
    ring

/-- Identification with (2), including its normalizer. -/
theorem column_form (s : ι → Bool) (t : ι → ℝ) (x : ι → Bool) :
    column s t x = exp (-(∑ i ∈ diff x s, t i)) / ∏ i, (1 + exp (-t i)) := by
  simp only [column, mass_form, prod_div_distrib, diff, sum_filter, ← sum_neg_distrib, exp_sum]

theorem column_pos (s : ι → Bool) (t : ι → ℝ) (x : ι → Bool) : 0 < column s t x :=
  prod_pos fun _ _ => mass_pos _ _

private theorem binary_sum (s : Bool) (f : Bool → ℝ) :
    ∑ b : Bool, f (b == s) = ∑ a : Bool, f a := by
  cases s <;> simp [Fintype.sum_bool, add_comm]

private theorem sum_at (s : Bool) (t : ℝ) : ∑ b : Bool, mass t (b == s) = 1 := by
  rw [binary_sum, Fintype.sum_bool]
  exact hit_add_miss _

theorem column_sum (s : ι → Bool) (t : ι → ℝ) : ∑ x, column s t x = 1 := by
  unfold column
  rw [← Fintype.prod_sum (fun i (b : Bool) => mass (t i) (b == s i))]
  simp only [sum_at, prod_const_one]

/-- Integrate a function of any single agreement indicator. -/
theorem marginal (s : ι → Bool) (t : ι → ℝ) (i : ι) (f : Bool → ℝ) :
    ∑ x, column s t x * f (x i == s i) = ∑ a, mass (t i) a * f a := by
  let g := fun j (b : Bool) => mass (t j) (b == s j) * (if j = i then f (b == s j) else 1)
  calc
    _ = ∑ x : ι → Bool, ∏ j, g j (x j) := by
      apply sum_congr rfl
      intro x _
      simp only [g, prod_mul_distrib, prod_ite_eq', mem_univ, if_true, column]
    _ = ∏ j, ∑ b, g j b := (Fintype.prod_sum g).symm
    _ = ∏ j, if j = i then (∑ a, mass (t j) a * f a) else 1 := by
      apply prod_congr rfl
      intro j _
      by_cases hj : j = i
      · simp only [g, if_pos hj]
        exact binary_sum (s j) (fun a => mass (t j) a * f a)
      · simp only [g, if_neg hj, mul_one, sum_at]
    _ = _ := by simp

def gap (p L t : ι → ℝ) (s : ι → Bool) :=
  (∑ x, column s t x * potential p L t s x) - cost p t

theorem gap_eq (p : ι → ℝ) {L t : ι → ℝ} (hL : ∀ i, 0 ≤ L i) (ht : ∀ i, 0 ≤ t i)
    (s : ι → Bool) :
    gap p L t s = ∑ i, p i * (L i + excess (L i) (t i)) := by
  unfold gap potential charge cost
  simp only [mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_left_comm (column s t _) (p i), ← mul_sum]
  rw [marginal s t i (clip (L i) (t i)), ← mul_sub, mean_clip (hL i) (ht i)]

/-! ## The first comparison in (C), with the exact slack -/

def slack (L t : ℝ) (a : Bool) := clip L t a - (L + signed t a)

theorem slack_nonneg (L t : ℝ) (a : Bool) : 0 ≤ slack L t a :=
  sub_nonneg.mpr (le_max_left _ _)

theorem slack_eq_zero (L t : ℝ) (a : Bool) :
    slack L t a = 0 ↔ 0 ≤ L + signed t a := by
  rw [slack, sub_eq_zero, clip, max_eq_left_iff]

private theorem flipped {x z : Bool} (s : Bool) (hx : x ≠ z) :
    (z == s) = !(x == s) := by
  cases x <;> cases z <;> cases s <;> simp_all

private theorem flip_identity (L t : ℝ) (a : Bool) :
    mass t a * exp (-clip L t a) =
      exp (-L) * mass t (!a) * exp (-slack L t a) := by
  rw [odds t a, mul_assoc, ← exp_add, mul_comm (exp (-L)), mul_assoc, ← exp_add]
  congr 2
  unfold slack
  ring

def loss (L t : ι → ℝ) (s x z : ι → Bool) :=
  ∑ i ∈ diff x z, slack (L i) (t i) (x i == s i)

theorem transport (L t : ι → ℝ) (s x z : ι → Bool) :
    column s t x * exp (-toll L t s x z) =
      (∏ i ∈ diff x z, exp (-L i)) * column s t z * exp (-loss L t s x z) := by
  unfold column toll loss charge diff
  simp only [← sum_neg_distrib, exp_sum, prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : x i = z i
  · simp [h]
  · simp only [if_pos h, flipped (s i) h]
    exact flip_identity _ _ _

theorem transport_le (L t : ι → ℝ) (s x z : ι → Bool) :
    column s t x * exp (-toll L t s x z) ≤
      (∏ i ∈ diff x z, exp (-L i)) * column s t z := by
  rw [transport]
  apply mul_le_of_le_one_right (mul_pos (prod_pos fun _ _ => exp_pos _) (column_pos _ _ _)).le
  rw [exp_le_one_iff, neg_nonpos]
  exact sum_nonneg fun _ _ => slack_nonneg _ _ _

theorem transport_eq_iff (L t : ι → ℝ) (s x z : ι → Bool) :
    column s t x * exp (-toll L t s x z) =
      (∏ i ∈ diff x z, exp (-L i)) * column s t z ↔
      ∀ i ∈ diff x z, 0 ≤ L i + signed (t i) (x i == s i) := by
  have hp : 0 < (∏ i ∈ diff x z, exp (-L i)) * column s t z :=
    mul_pos (prod_pos fun _ _ => exp_pos _) (column_pos _ _ _)
  have cancel {a b : ℝ} (ha : 0 < a) : a * b = a ↔ b = 1 := by
    calc
      _ ↔ a * b = a * 1 := by rw [mul_one]
      _ ↔ _ := mul_right_inj' ha.ne'
  rw [transport, cancel hp, exp_eq_one_iff, neg_eq_zero, loss,
    sum_eq_zero_iff_of_nonneg (fun _ _ => slack_nonneg _ _ _)]
  simp only [slack_eq_zero]

/-! ## Averaging and the support of equality -/

def overhead (p L : ι → ℝ) := ∑ i, p i * L i

theorem centered_gap (p : ι → ℝ) {L t : ι → ℝ} (hL : ∀ i, 0 ≤ L i) (ht : ∀ i, 0 ≤ t i)
    (s : ι → Bool) :
    gap p L t s - overhead p L = ∑ i, p i * excess (L i) (t i) := by
  rw [gap_eq p hL ht, overhead]
  simp only [mul_add, sum_add_distrib, add_sub_cancel_left]

/-- Zero weights put no restrictions on equality. -/
theorem weighted_bound {α : Type*} [Fintype α] {w f g : α → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    (∑ i, w i * f i) ≤ ∑ i, w i * g i ∧
    ((∑ i, w i * f i) = ∑ i, w i * g i ↔ ∀ i, 0 < w i → f i = g i) := by
  have he : ∀ i ∈ (univ : Finset α), w i * f i ≤ w i * g i :=
    fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  refine ⟨sum_le_sum he, ?_⟩
  rw [sum_eq_sum_iff_of_le he]
  constructor
  · exact fun hh i hi => (mul_right_inj' hi.ne').mp (hh i (mem_univ _))
  · intro hh i _
    rcases (hw i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul, zero_mul]
    · rw [hh i hi]

theorem weighted_const {α : Type*} [Fintype α] {w f : α → ℝ} {c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (h : ∀ i, f i ≤ c) :
    (∑ i, w i * f i) ≤ c ∧
    ((∑ i, w i * f i) = c ↔ ∀ i, 0 < w i → f i = c) := by
  simpa only [← sum_mul, hw1, one_mul] using weighted_bound (g := fun _ => c) hw h

/-! ## The second comparison in (C)

A coordinate difference cannot cost more than the whole outgoing toll.
This also yields the stronger bound 1/e.
-/

theorem toll_nonneg (L t : ι → ℝ) (s x z : ι → Bool) : 0 ≤ toll L t s x z :=
  sum_nonneg fun _ _ => clip_nonneg _ _ _

theorem potential_sub_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hne : ∑ i, p i = 1)
    (L t : ι → ℝ) (s x z : ι → Bool) :
    let d := potential p L t s x - potential p L t s z
    d ≤ toll L t s x z ∧ (d = toll L t s x z ↔
      ∀ i, 0 < p i → charge L t s x i - charge L t s z i = toll L t s x z) := by
  have hc (i : ι) : charge L t s x i - charge L t s z i ≤ toll L t s x z := by
    by_cases h : x i = z i
    · rw [charge, charge, h, sub_self]
      exact toll_nonneg _ _ _ _ _
    · exact (sub_le_self _ (clip_nonneg _ _ _)).trans
        (single_le_sum (f := charge L t s x) (fun _ _ => clip_nonneg _ _ _)
          (show i ∈ diff x z by simp [diff, h]))
  simpa only [mul_sub, sum_sub_distrib, potential] using
    weighted_const (f := fun i => charge L t s x i - charge L t s z i) hp hne hc

theorem potential_transport {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hne : ∑ i, p i = 1)
    (L t : ι → ℝ) (s x z : ι → Bool) :
    exp (-toll L t s x z) * (potential p L t s x - potential p L t s z) ≤ 1 / exp 1 := by
  let A := toll L t s x z
  have he : A ≤ exp (A - 1) := by linarith [add_one_le_exp (A - 1)]
  have he' := mul_le_mul_of_nonneg_left he (exp_pos (-A)).le
  rw [← exp_add, show -A + (A - 1) = -1 by ring, exp_neg (1 : ℝ), ← one_div] at he'
  exact (mul_le_mul_of_nonneg_left (potential_sub_le hp hne L t s x z).1
    (exp_pos _).le).trans he'

theorem potential_transport_eq_iff {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hne : ∑ i, p i = 1)
    (L t : ι → ℝ) (s x z : ι → Bool) :
    exp (-toll L t s x z) * (potential p L t s x - potential p L t s z) = 1 / exp 1 ↔
      toll L t s x z = 1 ∧ ∀ i, 0 < p i → charge L t s x i - charge L t s z i = 1 := by
  let A := toll L t s x z
  let d := potential p L t s x - potential p L t s z
  have hd := potential_sub_le hp hne L t s x z
  have he : exp (-A) * exp (A - 1) = 1 / exp 1 := by
    rw [← exp_add, show -A + (A - 1) = -1 by ring, exp_neg, one_div]
  change exp (-A) * d = _ ↔ A = 1 ∧ _
  rw [← he, mul_right_inj' (exp_pos _).ne']
  constructor
  · intro h
    have ha : A = 1 := by
      by_contra hn
      have hlt : A < exp (A - 1) := by linarith only [add_one_lt_exp (sub_ne_zero.mpr hn)]
      exact (not_lt_of_ge hd.1) (hlt.trans_eq h.symm)
    have hda : d = A := h.trans (by rw [ha, sub_self, exp_zero])
    exact ⟨ha, fun i hi => (hd.2.mp hda i hi).trans ha⟩
  · rintro ⟨ha, h⟩
    have hda : d = A := hd.2.mpr (fun i hi => (h i hi).trans ha.symm)
    rw [hda, ha, sub_self, exp_zero]

/-- A unit log-odds flip with no discount attains the comparison constant. -/
theorem potential_transport_sharp :
    let p := fun _ : Unit => (1 : ℝ)
    let L := fun _ : Unit => (0 : ℝ)
    let s := fun _ : Unit => true
    let z := fun _ : Unit => false
    exp (-toll L p s s z) * (potential p L p s s - potential p L p s z) = 1 / exp 1 := by
  dsimp only
  apply (potential_transport_eq_iff (p := fun _ : Unit => (1 : ℝ))
    (fun _ => zero_le_one) (by simp) _ _ _ _ _).mpr
  norm_num [toll, diff, charge, clip, signed]

/-- Equality after subtracting the chosen overhead. -/
theorem column_beta {p L t : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hL : ∀ i, 0 ≤ L i) (ht : ∀ i, 0 ≤ t i) (s : ι → Bool) :
    gap p L t s - overhead p L ≤ beta ∧
    (gap p L t s - overhead p L = beta ↔
      ∀ i, 0 < p i → L i = 0 ∧ t i = 1 + beta) := by
  rw [centered_gap p hL ht]
  have h := weighted_const (f := fun i => excess (L i) (t i)) hp hp1
    (fun i => excess_le_beta (hL i) (t i))
  simp only [excess_eq_beta_iff (hL _)] at h
  exact h

variable {J : Type*} [Fintype J]

/-- No matching of target rows is needed for this part of the lower bound. -/
theorem mixture_beta {p L : ι → ℝ} {w : J → ℝ} {t : J → ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hL : ∀ i, 0 ≤ L i)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (ht : ∀ j i, 0 ≤ t j i)
    (s : J → ι → Bool) :
    let D := (∑ j, w j * gap p L (t j) (s j)) - overhead p L
    D ≤ beta ∧ (D = beta ↔ ∀ j, 0 < w j → ∀ i, 0 < p i → L i = 0 ∧ t j i = 1 + beta) := by
  have h := weighted_const (f := fun j => gap p L (t j) (s j) - overhead p L) hw hw1
    (fun j => (column_beta hp hp1 hL (ht j) (s j)).1)
  have eq := fun j => (column_beta hp hp1 hL (ht j) (s j)).2
  simp only [eq] at h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul] at h
  exact h

theorem mixture_mesh {p L step : ι → ℝ} {w : J → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hL : ∀ i, 0 ≤ L i) (hs : ∀ i, 0 < step i)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (k : J → ι → ℕ)
    (s : J → ι → Bool) :
    let D := (∑ j, w j * gap p L (fun i => (k j i : ℝ) * step i) (s j)) - overhead p L
    let B := ∑ i, p i * mesh (L i) (step i)
    D ≤ B ∧ (D = B ↔ ∀ j, 0 < w j → ∀ i, 0 < p i →
      onMesh (L i) (step i) (k j i) = mesh (L i) (step i)) := by
  let f := fun j => gap p L (fun i => (k j i : ℝ) * step i) (s j) - overhead p L
  have single (j : J) :
      f j ≤ ∑ i, p i * mesh (L i) (step i) ∧
      (f j = ∑ i, p i * mesh (L i) (step i) ↔ ∀ i, 0 < p i →
        onMesh (L i) (step i) (k j i) = mesh (L i) (step i)) := by
    dsimp only [f]
    rw [centered_gap p hL (fun i => mul_nonneg (Nat.cast_nonneg _) (hs i).le)]
    exact weighted_bound (f := fun i => onMesh (L i) (step i) (k j i))
      (g := fun i => mesh (L i) (step i)) hp (fun i => onMesh_le (hL i) (hs i) _)
  have h := weighted_const hw hw1 (fun j => (single j).1)
  have eq := fun j => (single j).2
  simp only [eq] at h
  simp only [f, mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul] at h
  exact h

end Columns

/-! ## Entropy specialization, q = p -/

private theorem active {J : Type*} [Fintype J] {w : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) : ∃ j, 0 < w j := by
  by_contra hnone
  push_neg at hnone
  have hz := sum_eq_zero (s := univ) (fun j _ => le_antisymm (hnone j) (hw j))
  linarith

section Entropy
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def levels (p : ι → ℝ) (i : ι) := log (1 / p i)

theorem levels_spec {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (i : ι) :
    0 ≤ levels p i ∧ exp (-levels p i) = p i := by
  have hi : p i ≤ 1 := by
    rw [← hp1]
    exact single_le_sum (f := p) (fun j _ => (hp j).le) (mem_univ i)
  unfold levels
  rw [one_div, log_inv, neg_neg, exp_log (hp i), neg_nonneg]
  exact ⟨log_nonpos (hp i).le hi, rfl⟩

theorem entropy_beta {J : Type*} [Fintype J] {p : ι → ℝ} {w : J → ℝ} {t : J → ι → ℝ}
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (ht : ∀ j i, 0 ≤ t j i)
    (s : J → ι → Bool) :
    let D := (∑ j, w j * gap p (levels p) (t j) (s j)) - ∑ i, p i * log (1 / p i)
    D ≤ beta ∧ (D = beta ↔ Fintype.card ι = 1 ∧
      ∀ j, 0 < w j → ∀ i, t j i = 1 + beta) := by
  have h := mixture_beta (fun i => (hp i).le) hp1
    (fun i => (levels_spec hp hp1 i).1) hw hw1 ht s
  refine ⟨h.1, h.2.trans ?_⟩
  have hzero (i : ι) : levels p i = 0 ↔ p i = 1 := by
    rw [← (levels_spec hp hp1 i).2, exp_eq_one_iff, neg_eq_zero]
  constructor
  · intro he
    obtain ⟨j, hj⟩ := active hw hw1
    have hone : ∀ i, p i = 1 := fun i => (hzero i).mp (he j hj i (hp i)).1
    have hcard : (Fintype.card ι : ℝ) = 1 := by simpa [hone] using hp1
    exact ⟨by exact_mod_cast hcard, fun a ha i => (he a ha i (hp i)).2⟩
  · rintro ⟨hc, ht'⟩ j hj i _
    have hu := Fintype.card_eq_one_iff.mp hc
    obtain ⟨a, ha⟩ := hu
    have hs : ∀ b, p b = p i := fun b => congrArg p ((ha b).trans (ha i).symm)
    have hpi : p i = 1 := by
      calc
        p i = ∑ _ : ι, p i := by simp [hc]
        _ = ∑ b, p b := sum_congr rfl fun b _ => (hs b).symm
        _ = 1 := hp1
    exact ⟨(hzero i).mpr hpi, ht' j hj i⟩

end Entropy

/-! ## Exact one-bit fixed point in request units -/

namespace OneBit

def signal (step : ℝ) := tanh (step / 2)
def weight (step : ℝ) := 1 / (signal step * step)
def trial (W u : ℝ) (x : Bool) := if x then W * u else 0

theorem signal_law (step : ℝ) :
    (1 + signal step) / 2 = hit step ∧ (1 - signal step) / 2 = miss step := by
  rw [signal, tanh_half]
  constructor <;> linarith [hit_add_miss step]

theorem channel {step : ℝ} (hs : 0 < step) :
    0 < signal step ∧ signal step < 1 ∧ log ((1 + signal step) / (1 - signal step)) = step := by
  have hm : 0 < miss step := mass_pos _ false
  have he : hit step = miss step * exp step := odds _ true
  have hlt : miss step < hit step := by
    rw [he]
    exact lt_mul_of_one_lt_right hm (by simpa using exp_lt_exp.mpr hs)
  obtain ⟨h1, h2⟩ := signal_law step
  refine ⟨by linarith, by linarith, ?_⟩
  have h : (1 + signal step) / (1 - signal step) = exp step := by
    rw [div_eq_iff (by linarith : 1 - signal step ≠ 0)]
    linarith [congrArg (fun a => a * exp step) h2]
  rw [h, log_exp]

theorem weight_pos {step : ℝ} (hs : 0 < step) : 0 < weight step :=
  one_div_pos.mpr (mul_pos (channel hs).1 hs)

theorem one_request {step : ℝ} (hs : 0 < step) : weight step * price step = 1 := by
  change (1 / (signal step * step)) * (step * signal step) = 1
  rw [mul_comm step, one_div, inv_mul_cancel (mul_pos (channel hs).1 hs).ne']

/-- The max in (6), with no restriction on the trial vector. -/
def demand (ρ v : Bool → ℝ) (W : ℝ) (x z : Bool) :=
  log (max (max 1 (ρ x / ρ z)) ((v x - v z) / (4 * W)))

/-- In one dimension every distinct pair differs on the only coordinate. -/
def rowCosts (ρ v : Bool → ℝ) (W : ℝ) (x : Bool) : Set ℝ :=
  {c | ∃ r : ℝ, 0 ≤ r ∧ (∀ z, z ≠ x → demand ρ v W x z ≤ r) ∧ c = W * r}

theorem demand_trial {W u : ℝ} (hW : 0 < W) (hu : 0 ≤ u) (x : Bool) :
    demand (mass u) (trial W u) W x (!x) = if x then u else 0 := by
  have hr : mass u x / mass u (!x) = exp (signed u x) := by
    rw [div_eq_iff (mass_pos _ _).ne', odds u x, mul_comm]
  rw [demand, hr]
  cases x
  · have h := div_nonpos_of_nonpos_of_nonneg
      (show 0 - W * u ≤ 0 by linarith [mul_nonneg hW.le hu])
      (show 0 ≤ 4 * W by linarith)
    simp only [signed, trial, Bool.not_false, Bool.false_eq_true, if_false, if_true,
      max_eq_left (exp_le_one_iff.mpr (neg_nonpos.mpr hu)), max_eq_left (h.trans zero_le_one), log_one]
  · have h : (W * u - 0) / (4 * W) ≤ exp u := by
      rw [div_le_iff (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (add_one_le_exp u) hW.le, mul_nonneg hW.le hu]
    simp only [signed, trial, Bool.not_true, Bool.false_eq_true, if_false, if_true,
      max_eq_right (one_le_exp hu), max_eq_left h, log_exp]

theorem fixed_point {W u : ℝ} (hW : 0 < W) (hu : 0 ≤ u) (x : Bool) :
    IsLeast (rowCosts (mass u) (trial W u) W x) (trial W u x) := by
  constructor
  · refine ⟨if x then u else 0, by split <;> simp [hu], ?_, by simp [trial]⟩
    intro z hz
    have he : z = !x := by cases x <;> cases z <;> simp_all
    rw [he, demand_trial hW hu]
  · rintro _ ⟨r, _, h, rfl⟩
    have hd := h (!x) (by cases x <;> decide)
    rw [demand_trial hW hu] at hd
    simpa [trial] using mul_le_mul_of_nonneg_left hd hW.le

theorem fixed_gap {W u : ℝ} (hu : 0 ≤ u) :
    (∑ x, mass u x * trial W u x) - W * price u = W * excess 0 u := by
  rw [Fintype.sum_bool, price, tanh_half, excess, sub_zero, max_eq_left hu,
    div_eq_mul_one_div]
  change hit u * (W * u) + miss u * 0 - W * (u * (hit u - miss u)) = W * (u * miss u)
  ring

/-! ## Optimality over all finite mixtures of (2) in dimension one

At the target log odds u, each output sign gives a linear lower bound
on the price. Its equality test identifies the component's signed odds.
-/

def law (a : Bool) (t : ℝ) (x : Bool) := mass t (x == a)

def support (u : ℝ) (ν : Bool → ℝ) :=
  ∑ x, (ν x * (1 + signed u x) - ν (!x) * exp (signed u x))

private theorem sign_bound {m n r v : ℝ} (hn : 0 < n) (hm : m = n * exp v) :
    m * (1 + r) - n * exp r ≤ m * v ∧
    (m * (1 + r) - n * exp r = m * v ↔ r = v) := by
  by_cases h : r = v
  · subst r
    rw [hm]
    exact ⟨by linarith, iff_of_true (by ring) rfl⟩
  · have hlt : m * (1 + r) - n * exp r < m * v := by
      rw [hm]
      linarith only [mul_lt_mul_of_pos_left (tangent h) hn]
    exact ⟨hlt.le, iff_of_false hlt.ne h⟩

theorem support_bound (u t : ℝ) (a : Bool) :
    support u (law a t) ≤ price t ∧
    (support u (law a t) = price t ↔ u = signed t a) := by
  have hcost : price t = ∑ x, law a t x * signed t (x == a) := by
    rw [price, tanh_half, Fintype.sum_bool]
    cases a <;> simp [law, mass, signed] <;> ring
  have h (x : Bool) : law a t x = law a t (!x) * exp (signed t (x == a)) := by
    have he : ((!x) == a) = !(x == a) := by cases x <;> cases a <;> rfl
    rw [law, law, he, odds t (x == a)]
  have bound := fun x => sign_bound (r := signed u x) (n := law a t (!x)) (mass_pos _ _) (h x)
  have hi := fun x (_ : x ∈ (univ : Finset Bool)) => (bound x).1
  rw [support, hcost, sum_eq_sum_iff_of_le hi]
  refine ⟨sum_le_sum hi, ?_⟩
  simp only [fun x => (bound x).2, mem_univ, forall_true_left]
  cases a <;> simp [Bool.forall_bool, signed]
  intro h'
  linarith

theorem support_target (u : ℝ) : support u (mass u) = price u := by
  have he : law true u = mass u := by funext x; cases x <;> rfl
  rw [← he]
  exact (support_bound u u true).2.mpr rfl

variable {J : Type*} [Fintype J]

theorem support_mix {u : ℝ} {a : J → Bool} {t w : J → ℝ}
    (hρ : ∀ x, ∑ j, w j * law (a j) (t j) x = mass u x) :
    ∑ j, w j * support u (law (a j) (t j)) = price u := by
  rw [← support_target u]
  simp only [support, mul_sum, mul_sub, ← mul_assoc]
  rw [sum_comm]
  simp only [sum_sub_distrib, ← sum_mul, hρ]

/-- Equality forces the correct signed log odds on every active component.
The weights already sum to one by the two matching equations. -/
theorem mixture_price {u : ℝ} {a : J → Bool} {t w : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hρ : ∀ x, ∑ j, w j * law (a j) (t j) x = mass u x) :
    price u ≤ ∑ j, w j * price (t j) ∧
    (price u = ∑ j, w j * price (t j) ↔ ∀ j, 0 < w j → u = signed (t j) (a j)) := by
  have h := weighted_bound (f := fun j => support u (law (a j) (t j)))
    (g := fun j => price (t j)) hw (fun j => (support_bound u (t j) (a j)).1)
  rw [support_mix hρ] at h
  simp only [fun j => (support_bound u (t j) (a j)).2] at h
  exact h

/-- The one-bit feasible costs from finite mixtures in Lemma 1.
A Fin n index permits arbitrary finite support. -/
def costs (step u : ℝ) : Set ℝ :=
  {c | ∃ (n : ℕ) (w : Fin n → ℝ) (a : Fin n → Bool) (k : Fin n → ℕ),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
    (∀ x, ∑ j, w j * law (a j) ((k j : ℝ) * step) x = mass u x) ∧
    c = ∑ j, w j * (weight step * price ((k j : ℝ) * step))}

theorem price_floor {step u C : ℝ} (hs : 0 < step) (hC : C ∈ costs step u) :
    weight step * price u ≤ C := by
  obtain ⟨n, w, a, m, hw, _, hρ, rfl⟩ := hC
  have h := mixture_price (a := a) (t := fun j => (m j : ℝ) * step) hw hρ
  simpa only [mul_sum, mul_left_comm (weight step) (w _)] using
    mul_le_mul_of_nonneg_left h.1 (weight_pos hs).le

theorem lattice_min {step : ℝ} (hs : 0 < step) (k : ℕ) :
    IsLeast (costs step (k * step)) (weight step * price (k * step)) := by
  constructor
  · refine ⟨1, fun _ => 1, fun _ => true, fun _ => k, fun _ => zero_le_one, by simp, ?_, ?_⟩
    · intro x
      cases x <;> simp [law]
    · simp
  · exact fun _ hC => price_floor hs hC

/-! ## Arbitrary one-bit trials and the signed residual

The more likely sign is called true. Along the constant direction, the
signed residual cancels an arbitrary shift of the trial vector.
-/

def phi (W u : ℝ) (v : Bool → ℝ) (x : Bool) :=
  W * demand (mass u) v W x (!x)

theorem phi_isLeast {W : ℝ} (hW : 0 < W) (u : ℝ) (v : Bool → ℝ) (x : Bool) :
    IsLeast (rowCosts (mass u) v W x) (phi W u v x) := by
  constructor
  · refine ⟨demand (mass u) v W x (!x), ?_, ?_, rfl⟩
    · exact log_nonneg ((le_max_left _ _).trans (le_max_left _ _))
    · intro z hz
      have he : z = !x := by cases x <;> cases z <;> simp_all
      rw [he]
  · rintro _ ⟨r, _, h, rfl⟩
    exact mul_le_mul_of_nonneg_left (h (!x) (by cases x <;> decide)) hW.le

def residual (W u : ℝ) (v : Bool → ℝ) :=
  max (v true - phi W u v true) (v false - phi W u v false)

def net (W u : ℝ) (v : Bool → ℝ) :=
  (∑ x, mass u x * v x) - residual W u v

private theorem strict_row {b W q d δ : ℝ} (hb : 0 ≤ b) (hW : 0 < W)
    (hq : 0 < q) (hq' : 1 ≤ 4 * (q * exp b)) (hδ : 0 < δ) (hd : d ≤ W * b + δ) :
    W * log (max (exp b) (d / (4 * W))) < W * b + q * δ := by
  have hb' : b < b + q * δ / W := lt_add_of_pos_right _ (by positivity)
  have hr : d / (4 * W) < exp (b + q * δ / W) := by
    rw [div_lt_iff (by positivity), exp_add]
    calc
      d < 4 * W * exp b + 4 * (q * exp b) * δ := by
        linarith only [hd, mul_le_mul_of_nonneg_left (add_one_le_exp b) hW.le,
          mul_nonneg hW.le hb, mul_le_mul_of_nonneg_right hq' hδ.le, hW]
      _ = exp b * (q * δ / W + 1) * (4 * W) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos b).le) (by positivity)
  have he := (log_lt_iff_lt_exp (lt_of_lt_of_le (exp_pos b)
    (le_max_left _ (d / (4 * W))))).mpr (max_lt (exp_lt_exp.mpr hb') hr)
  have he' := mul_lt_mul_of_pos_left he hW
  rwa [mul_add, show W * (q * δ / W) = q * δ by field_simp] at he'

private theorem rows {W u : ℝ} (hu : 0 ≤ u) (v : Bool → ℝ) :
    phi W u v true = W * log (max (exp u) ((v true - v false) / (4 * W))) ∧
    phi W u v false = W * log (max (exp 0) ((v false - v true) / (4 * W))) := by
  have hr (x : Bool) : mass u x / mass u (!x) = exp (signed u x) := by
    rw [div_eq_iff (mass_pos _ _).ne', odds u x, mul_comm]
  constructor
  · rw [phi, demand, hr, max_eq_right (one_le_exp (show 0 ≤ signed u true from hu))]
    rfl
  · rw [phi, demand, hr, max_eq_left (exp_le_one_iff.mpr
      (show signed u false ≤ 0 from neg_nonpos.mpr hu)), exp_zero]
    rfl

theorem net_bound {W u : ℝ} (hW : 0 < W) (hu : 0 ≤ u) (v : Bool → ℝ) :
    net W u v ≤ ∑ x, mass u x * trial W u x ∧
    (net W u v = ∑ x, mass u x * trial W u x ↔ v true - v false = W * u) := by
  have hv := hit_add_miss u
  have hm : 0 < miss u := mass_pos _ false
  have hh : 0 < hit u := mass_pos _ true
  have he : hit u = miss u * exp u := odds _ true
  have hlo : 1 ≤ 4 * hit u := by
    linarith [mul_le_mul_of_nonneg_left (one_le_exp hu) hm.le]
  obtain ⟨h1, h2⟩ := rows (W := W) hu v
  rw [net, Fintype.sum_bool, Fintype.sum_bool (fun x => mass u x * trial W u x)]
  change hit u * v true + miss u * v false - residual W u v ≤ hit u * (W * u) + miss u * 0 ∧
    (_ = hit u * (W * u) + miss u * 0 ↔ _)
  rcases lt_trichotomy (v true - v false) (W * u) with h | h | h
  · have hq : 1 ≤ 4 * (hit u * exp 0) := by simpa using hlo
    have hr := strict_row (d := v false - v true) le_rfl hW hh hq (sub_pos.mpr h)
      (by linarith [mul_nonneg hW.le hu])
    rw [← h2] at hr
    have hneg : v false - phi W u v false ≤ residual W u v := le_max_right _ _
    have hlt : hit u * v true + miss u * v false - residual W u v < hit u * (W * u) + miss u * 0 :=
      by linarith only [hr, hneg, congrArg (fun y => y * v false) hv]
    exact ⟨hlt.le, iff_of_false hlt.ne h.ne⟩
  · have hd (x : Bool) : v x - v (!x) = trial W u x - trial W u (!x) := by
      cases x <;> simp [trial] <;> linarith
    have hp (x : Bool) : phi W u v x = trial W u x := by
      have hrow : phi W u v x = phi W u (trial W u) x := by rw [phi, phi, demand, demand, hd]
      exact hrow.trans ((phi_isLeast hW u _ x).unique (fixed_point hW hu x))
    have hr : residual W u v = v false := by
      rw [residual, hp, hp]
      change max (v true - W * u) (v false - 0) = v false
      rw [show v true - W * u = v false by linarith, sub_zero, max_self]
    have heq : hit u * v true + miss u * v false - residual W u v = hit u * (W * u) + miss u * 0 :=
      by rw [hr]; linarith only [congrArg (fun y => y * v false) hv, congrArg (fun y => hit u * y) h]
    exact ⟨heq.le, iff_of_true heq h⟩
  · have hq : 1 ≤ 4 * (miss u * exp u) := he ▸ hlo
    have hr := strict_row (d := v true - v false) hu hW hm hq (sub_pos.mpr h) (by linarith)
    rw [← h1] at hr
    have hpos : v true - phi W u v true ≤ residual W u v := le_max_left _ _
    have hlt : hit u * v true + miss u * v false - residual W u v < hit u * (W * u) + miss u * 0 :=
      by linarith only [hr, hpos, congrArg (fun y => y * v true) hv, congrArg (fun y => y * (W * u)) hv]
    exact ⟨hlt.le, iff_of_false hlt.ne h.ne'⟩

/-- The continuous price is attainable on this channel precisely on its mesh. -/
theorem real_price {step u : ℝ} (hs : 0 < step) (hu : 0 ≤ u) :
    (∀ C ∈ costs step u, weight step * price u ≤ C) ∧
    (weight step * price u ∈ costs step u ↔ ∃ k : ℕ, u = (k : ℝ) * step) := by
  constructor
  · exact fun _ hC => price_floor hs hC
  · constructor
    · rintro ⟨n, w, a, k, hw, hw1, hρ, he⟩
      obtain ⟨j, hj⟩ := active hw hw1
      have h := mixture_price (a := a) (t := fun j => (k j : ℝ) * step) hw hρ
      have he' : price u = ∑ j, w j * price (k j * step) := by
        apply (mul_right_inj' (weight_pos hs).ne').mp
        simpa only [mul_sum, mul_left_comm (weight step) (w _)] using he
      have hj' := h.2.mp he' j hj
      unfold signed at hj'
      split at hj'
      · exact ⟨k j, hj'⟩
      · have hn : u ≤ 0 := hj'.trans_le (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hs.le))
        exact ⟨0, by rw [Nat.cast_zero, zero_mul]; exact le_antisymm hn hu⟩
    · rintro ⟨k, rfl⟩
      exact (lattice_min hs k).1

/-- (A) for one bit, with any trial and any attained optimal cost.
The three equality tests concern the target, the trial and the channel. -/
theorem optimal_gap {step u C : ℝ} (hs : 0 < step) (hu : 0 ≤ u)
    (hC : IsLeast (costs step u) C) (v : Bool → ℝ) :
    let W := weight step
    net W u v - C ≤ W * beta ∧
    (net W u v - C = W * beta ↔
      u = 1 + beta ∧ v true - v false = W * u ∧ ∃ k : ℕ, u = (k : ℝ) * step) := by
  have hW := weight_pos hs
  have hn := net_bound hW hu v
  have hr := real_price hs hu
  have hc := hr.1 C hC.1
  have he := mul_le_mul_of_nonneg_left (excess_le_beta le_rfl u) hW.le
  have hg := fixed_gap (W := weight step) hu
  dsimp only
  refine ⟨by linarith only [hn.1, hc, he, hg], ?_⟩
  constructor
  · intro h
    have heq : excess 0 u = beta := by
      apply (mul_right_inj' hW.ne').mp
      linarith only [hn.1, hc, he, hg, h]
    have hcost : C = weight step * price u := by linarith only [hn.1, hc, he, hg, h]
    exact ⟨((excess_eq_beta_iff le_rfl u).mp heq).2, hn.2.mp (by linarith only [hn.1, hc, he, hg, h]),
      hr.2.mp (hcost ▸ hC.1)⟩
  · rintro ⟨h1, h2, h3⟩
    have hcost := le_antisymm (hC.2 (hr.2.mpr h3)) hc
    rw [hn.2.mpr h2, hcost, hg, (excess_eq_beta_iff le_rfl u).mpr ⟨rfl, h1⟩]

theorem lattice_gap {step : ℝ} (hs : 0 < step) (k : ℕ) {C : ℝ}
    (hC : IsLeast (costs step (k * step)) C) :
    let u := (k : ℝ) * step
    let W := weight step
    let d := (∑ x, mass u x * trial W u x) - C
    d = W * onMesh 0 step k ∧ d ≤ W * beta ∧ (d = W * beta ↔ u = 1 + beta) := by
  dsimp only
  have hu : 0 ≤ (k : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hs.le
  rw [hC.unique (lattice_min hs k), fixed_gap hu]
  refine ⟨rfl, mul_le_mul_of_nonneg_left (excess_le_beta le_rfl _) (weight_pos hs).le, ?_⟩
  rw [mul_right_inj' (weight_pos hs).ne', excess_eq_beta_iff le_rfl, and_iff_right rfl]

/-- Simultaneous equality with the actual channel, fixed point and optimum. -/
theorem sharp :
    let step := 1 + beta
    let W := weight step
    let ρ := mass step
    let v := trial W step
    0 < signal step ∧ signal step < 1 ∧
    log ((1 + signal step) / (1 - signal step)) = step ∧
    0 < W ∧ (∀ x, IsLeast (rowCosts ρ v W x) (v x)) ∧
    W * price step = 1 ∧ IsLeast (costs step step) 1 ∧
    (∑ x, ρ x * v x) - 1 = W * beta := by
  have hs : 0 < 1 + beta := by linarith [beta_pos]
  obtain ⟨hpos, hlt, he⟩ := channel hs
  have hc := one_request hs
  refine ⟨hpos, hlt, he, weight_pos hs, fixed_point (weight_pos hs) hs.le, hc, ?_, ?_⟩
  · simpa only [Nat.cast_one, one_mul, hc] using lattice_min hs 1
  · have h := fixed_gap (W := weight (1 + beta)) hs.le
    rw [hc, (excess_eq_beta_iff le_rfl _).mpr ⟨rfl, rfl⟩] at h
    exact h


/-- No smaller coefficient works uniformly, already for one-bit laws.
Quantifying over attained minima does not make this vacuous. The proof
uses the explicit one-request minimum from sharp. -/
theorem least_uniform :
    IsLeast {c : ℝ | ∀ (step u C : ℝ), 0 < step → 0 ≤ u → IsLeast (costs step u) C →
      ∀ v, net (weight step) u v - C ≤ weight step * c} beta := by
  constructor
  · exact fun _ _ _ hs hu hC v => (optimal_gap hs hu hC v).1
  · intro c hc
    have hs : 0 < 1 + beta := by linarith [beta_pos]
    have hc1 : IsLeast (costs (1 + beta) (1 + beta)) 1 := sharp.2.2.2.2.2.2.1
    let v := trial (weight (1 + beta)) (1 + beta)
    have eq := (optimal_gap hs hs.le hc1 v).2.mpr
      ⟨rfl, by simp [v, trial], 1, by simp⟩
    exact (mul_le_mul_left (weight_pos hs)).mp (eq.symm.le.trans (hc _ _ _ hs hs.le hc1 v))

end OneBit

end SignedClip

/- Main results checked by the kernel. -/
#print axioms SignedClip.clip_iff
#print axioms SignedClip.odds_eq_iff
#print axioms SignedClip.mean_clip
#print axioms SignedClip.beta_spec
#print axioms SignedClip.beta_unique
#print axioms SignedClip.peak_value
#print axioms SignedClip.off_peak
#print axioms SignedClip.excess_eq_beta_iff
#print axioms SignedClip.mesh_isGreatest
#print axioms SignedClip.onMesh_eq_iff
#print axioms SignedClip.mesh_eq_beta_iff
#print axioms SignedClip.column_form
#print axioms SignedClip.column_sum
#print axioms SignedClip.marginal
#print axioms SignedClip.gap_eq
#print axioms SignedClip.transport
#print axioms SignedClip.transport_le
#print axioms SignedClip.transport_eq_iff
#print axioms SignedClip.potential_transport
#print axioms SignedClip.potential_transport_eq_iff
#print axioms SignedClip.potential_transport_sharp
#print axioms SignedClip.mixture_mesh
#print axioms SignedClip.mixture_beta
#print axioms SignedClip.entropy_beta
#print axioms SignedClip.OneBit.fixed_point
#print axioms SignedClip.OneBit.mixture_price
#print axioms SignedClip.OneBit.net_bound
#print axioms SignedClip.OneBit.real_price
#print axioms SignedClip.OneBit.optimal_gap
#print axioms SignedClip.OneBit.lattice_gap
#print axioms SignedClip.OneBit.sharp
#print axioms SignedClip.OneBit.least_uniform
