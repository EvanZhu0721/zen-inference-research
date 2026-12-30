import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scalar step in "When shallow formulas force addition"

The inputs are real masses. The pair and tuple estimates are hypotheses.
Neither independence nor any formula semantics are encoded here.
-/

noncomputable section

namespace ShallowStep

def c (u r τ : ℝ) : ℝ := 1 + u * τ / r

def v (u r b : ℝ) (k : ℕ) : ℝ := u * b / (k * r)

def q (u r τ z : ℝ) : ℝ := min z (c u r τ / u)

/-- The value after cancellation of the two terms in z. -/
def linearBound (u r b τ : ℝ) (k : ℕ) : ℝ :=
  u / r * (1 - ((k : ℝ) + 1) * τ - b + b / k)

section Reduction

variable {u r b τ t z H P₂ Vₖ : ℝ} {k : ℕ}

theorem v_pos (hu : 0 < u) (hr : 0 < r) (hb : 0 < b) (hk : 0 < k) :
    0 < v u r b k :=
  div_pos (mul_pos hu hb) (mul_pos (Nat.cast_pos.mpr hk) hr)

/-- Bernoulli's tangent and the affine lower bound on H have opposite
slopes to the term u * z once weighted by v. -/
theorem tangent_bound (hu : 0 < u) (hr : 0 < r) (hb : 0 < b) (hk : 0 < k)
    (hH : 0 ≤ H) (hlin : (1 - ((k : ℝ) + 1) * τ - r * z) / b ≤ H) :
    linearBound u r b τ k ≤ u * z + v u r b k * H ^ k := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow := one_add_mul_sub_le_pow (show -1 ≤ H by linarith only [hH]) k
  calc
    linearBound u r b τ k =
        u * z + v u r b k * (1 + (k : ℝ) * ((1 - ((k : ℝ) + 1) * τ - r * z) / b - 1)) := by
      unfold linearBound v
      field_simp [hr.ne', hb.ne', hk'.ne']
      ring
    _ ≤ u * z + v u r b k * H ^ k := by
      apply add_le_add_left
      exact mul_le_mul_of_nonneg_left
        (le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
          (sub_le_sub_right hlin 1) hk'.le) 1) hpow) (v_pos hu hr hb hk).le

/-- On the capped branch u * q alone covers c. The other branch uses
the tangent bound and a condition involving only the parameters. -/
theorem capped_bound (hu : 0 < u) (hr : 0 < r) (hb : 0 < b) (hk : 0 < k)
    (hbudget : c u r τ ≤ linearBound u r b τ k)
    (hH : 0 ≤ H) (hlin : (1 - ((k : ℝ) + 1) * τ - r * z) / b ≤ H) :
    c u r τ ≤ u * q u r τ z + v u r b k * H ^ k := by
  unfold q
  rcases le_total z (c u r τ / u) with hz | hz
  · rw [min_eq_left hz]
    exact hbudget.trans (tangent_bound hu hr hb hk hH hlin)
  · rw [min_eq_right hz]
    calc
      c u r τ = u * (c u r τ / u) := by field_simp [hu.ne']
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (v_pos hu hr hb hk).le (pow_nonneg hH k))

/-- No division by P. For P = 0 one needs the two bounds in this
homogeneous form, which do not follow by dividing by P. -/
theorem homogeneous_step {P U U₂ V : ℝ}
    (hu : 0 < u) (hr : 0 < r) (hb : 0 < b) (hk : 0 < k)
    (hτ : 0 ≤ τ) (hbudget : c u r τ ≤ linearBound u r b τ k)
    (hP : 0 ≤ P) (hU : 0 ≤ U) (hz : 0 ≤ z) (hH : 0 ≤ H)
    (hlin : (1 - ((k : ℝ) + 1) * τ - r * z) / b ≤ H)
    (hpair : 2 * U * (q u r τ z - τ / r) - P * q u r τ z ^ 2 ≤ U₂)
    (htuple : U * H ^ k ≤ V) :
    U ≤ c u r τ ^ 2 / (2 * u) * P + u / 2 * U₂ + v u r b k * V := by
  have hc : 0 ≤ c u r τ := add_nonneg zero_le_one (div_nonneg (mul_nonneg hu.le hτ) hr.le)
  have hq : 0 ≤ q u r τ z := le_min hz (div_nonneg hc hu.le)
  have hu2 : 0 ≤ u / 2 := (half_pos hu).le
  have hsq : u / 2 * q u r τ z ^ 2 ≤ c u r τ ^ 2 / (2 * u) := by
    calc
      _ ≤ u / 2 * (c u r τ / u) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left hq (min_le_right _ _) 2) hu2
      _ = _ := by field_simp [hu.ne']; ring
  have hcover := mul_le_mul_of_nonneg_left (capped_bound hu hr hb hk hbudget hH hlin) hU
  calc
    U = U * c u r τ - U * u * (τ / r) := by unfold c; ring
    _ ≤ U * (u * q u r τ z + v u r b k * H ^ k) - U * u * (τ / r) :=
      sub_le_sub_right hcover _
    _ = u / 2 * q u r τ z ^ 2 * P +
        u / 2 * (2 * U * (q u r τ z - τ / r) - P * q u r τ z ^ 2) +
        v u r b k * (U * H ^ k) := by ring
    _ ≤ _ := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hsq hP) (mul_le_mul_of_nonneg_left hpair hu2))
      (mul_le_mul_of_nonneg_left htuple (v_pos hu hr hb hk).le)

/-- Normalized (3). No upper bound on t or z, no relation z ≤ t, and
no sign hypothesis on either supplied mass are needed. -/
theorem normalized_step (hu : 0 < u) (hr : 0 < r) (hb : 0 < b) (hk : 0 < k)
    (hτ : 0 ≤ τ) (hbudget : c u r τ ≤ linearBound u r b τ k)
    (ht : 0 ≤ t) (hz : 0 ≤ z) (hH : 0 ≤ H)
    (hlin : (1 - ((k : ℝ) + 1) * τ - r * z) / b ≤ H)
    (hpair : 2 * t * (q u r τ z - τ / r) - q u r τ z ^ 2 ≤ P₂)
    (htuple : t * H ^ k ≤ Vₖ) :
    t ≤ c u r τ ^ 2 / (2 * u) + u / 2 * P₂ + v u r b k * Vₖ := by
  simpa only [mul_one] using
    homogeneous_step (U₂ := P₂) hu hr hb hk hτ hbudget zero_le_one ht hz hH hlin
      (by simpa only [one_mul] using hpair) htuple

/-- Equation (3) for P > 0. The two lower bounds may include
nonnegative collision mass on their right sides. -/
theorem eq_three {P U U₂ V : ℝ}
    (hu : 0 < u) (hr : 0 < r) (hb : 0 < b) (hk : 0 < k)
    (hτ : 0 ≤ τ) (hbudget : c u r τ ≤ linearBound u r b τ k)
    (hP : 0 < P) (hU : 0 ≤ U) (hz : 0 ≤ z) (hH : 0 ≤ H)
    (hlin : (1 - ((k : ℝ) + 1) * τ - r * z) / b ≤ H)
    (hpair : 2 * (U / P) * (q u r τ z - τ / r) - q u r τ z ^ 2 ≤ U₂ / P)
    (htuple : U / P * H ^ k ≤ V / P) :
    U ≤ c u r τ ^ 2 / (2 * u) * P + u / 2 * U₂ + v u r b k * V := by
  have h := normalized_step hu hr hb hk hτ hbudget (div_nonneg hU hP.le) hz hH
    hlin hpair htuple
  apply le_trans ((div_le_iff hP).mp h)
  rw [add_mul, add_mul, mul_assoc (u / 2), div_mul_cancel₀ _ hP.ne',
    mul_assoc (v u r b k), div_mul_cancel₀ _ hP.ne']

end Reduction

/-- Pointwise value of the normalized mixture with weights d and e. -/
def mix (d e X Y : ℝ) : ℝ := (d * X + e * Y) / (d + e)

theorem mix_weights {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    0 < d / (d + e) ∧ 0 < e / (d + e) ∧
    d / (d + e) + e / (d + e) = 1 ∧
    ∀ X Y : ℝ, mix d e X Y = d / (d + e) * X + e / (d + e) * Y := by
  have h := add_pos hd he
  refine ⟨div_pos hd h, div_pos he h, ?_, ?_⟩
  · rw [← add_div, div_self h.ne']
  · intro X Y
    unfold mix
    ring

/-- Absorb two positive terms into one normalized error law. -/
theorem comparison_of_three {A C X Y a d e R B : ℝ}
    (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hd : 0 < d) (he : 0 < e)
    (ha : a ≤ R) (hde : d + e ≤ B)
    (h : A ≤ a * C + d * X + e * Y) :
    A ≤ R * C + B * mix d e X Y := by
  have hsum := add_pos hd he
  have hm : 0 ≤ mix d e X Y :=
    div_nonneg (add_nonneg (mul_nonneg hd.le hX) (mul_nonneg he.le hY)) hsum.le
  calc
    A ≤ a * C + d * X + e * Y := h
    _ = a * C + (d + e) * mix d e X Y := by
      rw [add_assoc, mix, mul_comm (d + e), div_mul_cancel₀ _ hsum.ne']
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right ha hC) (mul_le_mul_of_nonneg_right hde hm)

/-- If both budgets accommodate the same scaling factor, we can scale
the entire inequality. This needs no separate signs for X and Y. -/
theorem rescale_comparison {A C X Y a d e R B : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hd : 0 < d) (he : 0 < e)
    (hde : d + e ≤ B) (hfit : B / (d + e) * a ≤ R)
    (h : A ≤ a * C + d * X + e * Y) :
    A ≤ R * C + B * mix d e X Y := by
  have hscale : 1 ≤ B / (d + e) := (le_div_iff (add_pos hd he)).mpr (by simpa using hde)
  calc
    A ≤ B / (d + e) * A := le_mul_of_one_le_left hA hscale
    _ ≤ B / (d + e) * (a * C + d * X + e * Y) :=
      mul_le_mul_of_nonneg_left h (zero_le_one.trans hscale)
    _ = B / (d + e) * a * C + B * mix d e X Y := by unfold mix; ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hfit hC) _

/-- A strong comparison can also be used where an ordinary one is required. -/
theorem ordinary_of_strong {A C E r b τ : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (h : A ≤ (1 - τ) * r * C + (1 - τ) * b * E) :
    A ≤ r * C + b * E := by
  have hle := sub_le_self (1 : ℝ) hτ
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr hle) hC)
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hb hle) hE))

/-- A comparison of expectations forces a minimum approximation error. -/
theorem error_bound {A C E r b ε : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h : A ≤ r * C + b * E) (hA : 1 - ε ≤ A) (hC : C ≤ ε) (hE : E ≤ 1 + ε) :
    (1 - b) / (1 + r + b) ≤ ε := by
  apply (div_le_iff (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one hr) hb)).mpr
  linarith only [hA, h, mul_le_mul_of_nonneg_left hC hr, mul_le_mul_of_nonneg_left hE hb]


namespace Book

def r : ℝ := 37 / 100
def b : ℝ := 74 / 100
def τ : ℝ := 1 / 2 ^ 16
def u : ℝ := 11 / 8
def k : ℕ := 64

/-- Exact arithmetic for the tangent, the P coefficient and the error budget. -/
theorem step_constants :
    τ = 1 / 65536 ∧ c u r τ = 4849939 / 4849664 ∧ v u r b k = 11 / 256 ∧
    linearBound u r b τ k - c u r τ = 13197 / 2424832 ∧
    c u r τ < linearBound u r b τ k ∧
    c u r τ ^ 2 / (2 * u) < (1 - τ) * r ∧
    u / 2 + v u r b k < (1 - τ) * b ∧
    (1 - τ) * b / (u / 2 + v u r b k) * (c u r τ ^ 2 / (2 * u)) < (1 - τ) * r := by
  norm_num [linearBound, c, v, u, k, r, b, τ]

/-- Sharpness for the scalar hypotheses alone. At t = z = 1/r and H = 0,
both lower bounds can be saturated. No realization by product laws is claimed. -/
theorem sharp_example :
    ∃ t z H P₂ Vₖ : ℝ,
      0 ≤ t ∧ 0 ≤ z ∧ z ≤ t ∧ 0 ≤ H ∧ (1 - ((k : ℝ) + 1) * τ - r * z) / b ≤ H ∧
      0 ≤ P₂ ∧ P₂ ≤ t ^ 2 ∧ 0 ≤ Vₖ ∧
      2 * t * (q u r τ z - τ / r) - q u r τ z ^ 2 = P₂ ∧ t * H ^ k = Vₖ ∧
      u * q u r τ z + v u r b k * H ^ k = c u r τ ∧
      t = c u r τ ^ 2 / (2 * u) + u / 2 * P₂ + v u r b k * Vₖ ∧
      ∀ a : ℝ, a < c u r τ ^ 2 / (2 * u) → a + u / 2 * P₂ + v u r b k * Vₖ < t := by
  have hz : c u r τ / u ≤ 1 / r := by norm_num [c, u, r, τ]
  refine ⟨1 / r, 1 / r, 0, 2 * (1 / r) * (q u r τ (1 / r) - τ / r) -
    q u r τ (1 / r) ^ 2, 0, ?_⟩
  simp only [q, min_eq_right hz]
  norm_num [c, v, u, k, r, b, τ]
  intro a ha
  linarith only [ha]

/-- The specialized (3) and the resulting strong comparison on the
nonneutral side. The two mixture weights are independent of the event. -/
theorem strong_step {P U U₂ V z H : ℝ}
    (hP : 0 ≤ P) (hU : 0 ≤ U)
    (hz : 0 ≤ z) (hH : 0 ≤ H)
    (hlin : (1 - ((k : ℝ) + 1) * τ - r * z) / b ≤ H)
    (hpair : 2 * U * (q u r τ z - τ / r) - P * q u r τ z ^ 2 ≤ U₂)
    (htuple : U * H ^ k ≤ V) :
    U ≤ c u r τ ^ 2 / (2 * u) * P + 11 / 16 * U₂ + 11 / 256 * V ∧
    U ≤ (1 - τ) * r * P + (1 - τ) * b * (16 / 17 * U₂ + 1 / 17 * V) := by
  obtain ⟨_, _, hv, _, hbudget, _, hde, hfit⟩ := step_constants
  have hu : 0 < u := by norm_num [u]
  have hr : 0 < r := by norm_num [r]
  have hb : 0 < b := by norm_num [b]
  have hk : 0 < k := by norm_num [k]
  have hτ : 0 ≤ τ := by norm_num [τ]
  have h := homogeneous_step hu hr hb hk hτ hbudget.le hP hU hz hH hlin hpair htuple
  have hm := rescale_comparison hU hP (half_pos hu) (v_pos hu hr hb hk) hde.le hfit.le h
  constructor
  · rw [hv, show u / 2 = 11 / 16 by norm_num [u]] at h
    exact h
  · have hw : mix (u / 2) (v u r b k) U₂ V = 16 / 17 * U₂ + 1 / 17 * V := by
      rw [hv, mix, u]
      ring
    rw [hw] at hm
    exact hm

/-- The two conclusions at P = 1, with precisely the normalized hypotheses. -/
theorem normalized_strong {t z H P₂ Vₖ : ℝ}
    (ht : 0 ≤ t) (hz : 0 ≤ z) (hH : 0 ≤ H)
    (hlin : (1 - ((k : ℝ) + 1) * τ - r * z) / b ≤ H)
    (hpair : 2 * t * (q u r τ z - τ / r) - q u r τ z ^ 2 ≤ P₂)
    (htuple : t * H ^ k ≤ Vₖ) :
    t ≤ c u r τ ^ 2 / (2 * u) + 11 / 16 * P₂ + 11 / 256 * Vₖ ∧
    t ≤ (1 - τ) * r + (1 - τ) * b * (16 / 17 * P₂ + 1 / 17 * Vₖ) := by
  simpa only [mul_one] using strong_step (U₂ := P₂) zero_le_one ht hz hH hlin
    (by simpa only [one_mul] using hpair) htuple

/-- Section 3 of "How block prices add" gives a comparison with coefficients
ρ and δ at α = 9/20. Only their scalar constraints enter here. -/
theorem leaf_envelope {A C E ρ δ : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hδ : 0 ≤ δ) (hR : 1 ≤ ρ + δ) (hsep : 9 / 20 * (1 + (ρ + δ)) < 1 - δ)
    (h : A ≤ ρ * C + δ * E) :
    A ≤ 11 / 9 * C + 1 / 10 * E := by
  have hρ : ρ ≤ 11 / 9 := by linarith only [hδ, hsep]
  have hδ' : δ ≤ 1 / 10 := by linarith only [hR, hsep]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hρ hC)
    (mul_le_mul_of_nonneg_right hδ' hE))

theorem leaf_constants :
    3 / 10 * (11 / 9 : ℝ) = 11 / 30 ∧
    3 / 10 * (1 / 10 : ℝ) + 7 / 10 = 73 / 100 ∧
    11 / 30 < (1 - τ) * r ∧ 73 / 100 < (1 - τ) * b := by
  norm_num [τ, r, b]

/-- Mix three tenths of the envelope with seven tenths of the identity. -/
theorem leaf {A C E : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (h : A ≤ 11 / 9 * C + 1 / 10 * E) :
    A ≤ (1 - τ) * r * C + (1 - τ) * b * (3 / 73 * E + 70 / 73 * A) := by
  obtain ⟨_, _, ha, hb⟩ := leaf_constants
  have hh : A ≤ 11 / 30 * C + 3 / 100 * E + 7 / 10 * A := by linarith only [h]
  have hde : 3 / 100 + 7 / 10 ≤ (1 - τ) * b := by linarith only [hb]
  have hm := comparison_of_three hC hE hA (by norm_num) (by norm_num) ha.le hde hh
  rw [show mix (3 / 100) (7 / 10) E A = 3 / 73 * E + 70 / 73 * A by unfold mix; ring] at hm
  exact hm

theorem terminal_gap :
    8 / 9 - (r / 9 + 10 * b / 9) = 23 / 900 ∧
    r / 9 + 10 * b / 9 < 8 / 9 ∧
    (1 - b) / (1 + r + b) = 26 / 211 ∧ 1 / 9 < (1 - b) / (1 + r + b) := by
  norm_num [r, b]

/-- Incompatibility after termwise integration at error 1/9. -/
theorem terminal {A C E : ℝ} (h : A ≤ r * C + b * E)
    (hA : 8 / 9 ≤ A) (hC : C ≤ 1 / 9) (hE : E ≤ 10 / 9) : False := by
  have hmin := error_bound (show 0 ≤ r by norm_num [r]) (show 0 ≤ b by norm_num [b])
    h (by linarith only [hA]) hC (by linarith only [hE])
  exact (not_le.mpr terminal_gap.2.2.2) hmin

end Book

end ShallowStep

end

#print axioms ShallowStep.v_pos
#print axioms ShallowStep.tangent_bound
#print axioms ShallowStep.capped_bound
#print axioms ShallowStep.homogeneous_step
#print axioms ShallowStep.normalized_step
#print axioms ShallowStep.eq_three
#print axioms ShallowStep.mix_weights
#print axioms ShallowStep.comparison_of_three
#print axioms ShallowStep.rescale_comparison
#print axioms ShallowStep.ordinary_of_strong
#print axioms ShallowStep.error_bound
#print axioms ShallowStep.Book.step_constants
#print axioms ShallowStep.Book.sharp_example
#print axioms ShallowStep.Book.strong_step
#print axioms ShallowStep.Book.normalized_strong
#print axioms ShallowStep.Book.leaf_envelope
#print axioms ShallowStep.Book.leaf_constants
#print axioms ShallowStep.Book.leaf
#print axioms ShallowStep.Book.terminal_gap
#print axioms ShallowStep.Book.terminal
