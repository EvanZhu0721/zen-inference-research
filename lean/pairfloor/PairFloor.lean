import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The proposal-law step for two tosses with a shared light.

The input from the stopping argument is `Model.C` for each prefix. The two
charges need only agree *in sum* with the two conditional expected counts.
All divisions used to obtain bounds below have positive denominators.
-/

noncomputable section
namespace PairFloor

/-- The same two-term Cauchy inequality will price both kinds of imbalance.
The exact remainder also identifies every equality case. -/
theorem square_remainder {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s u v : ℝ) :
    s * u ^ 2 / x + s * v ^ 2 / y =
      s * (u + v) ^ 2 / (x + y) + s * (u * y - v * x) ^ 2 / (x * y * (x + y)) := by
  field_simp
  ring

theorem quadratic_floor {x y s F : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s)
    (u v : ℝ) (hF : s * u ^ 2 / x + s * v ^ 2 / y ≤ F) :
    s * (u + v) ^ 2 / (x + y) ≤ F ∧
    (F = s * (u + v) ^ 2 / (x + y) → u * y = v * x) := by
  rw [square_remainder hx hy] at hF
  constructor
  · exact le_trans (le_add_of_nonneg_right (by positivity)) hF
  · intro he
    by_contra hn
    have hpos : 0 < s * (u * y - v * x) ^ 2 / (x * y * (x + y)) :=
      div_pos (mul_pos hs (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))) (by positivity)
    rw [he] at hF
    exact (not_lt_of_ge hF) (lt_add_of_pos_right _ hpos)

structure Model where
  d : ℝ
  a : ℝ
  b : ℝ

namespace Model

variable (m : Model)

structure Valid : Prop where
  bias_pos : 0 < m.d
  bias_lt : m.d < 1
  open_nonneg : 0 ≤ m.b
  informative : m.b < m.a
  bright_le : m.a ≤ 1

def h := (1 + m.d) / 2
def l := (1 - m.d) / 2
def c := m.l * m.h
def w := (m.a - m.b) * m.l * m.d
def k := m.w / (1 - m.b)
def X := (m.h ^ 2 - m.k) / (1 + m.d)
def Y := (m.c + m.k) / (1 + m.d)
def T := m.h ^ 2 / m.X
def rStar := 2 * m.Y * m.h ^ 2 / (m.h ^ 2 - m.k)

/-- Precisely (A), including feasibility of the two folded masses. -/
structure A : Prop where
  diagonal : m.l ^ 2 ≤ m.X
  mixed : m.c ≤ m.Y
  cap : m.rStar ≤ min (1 - m.b) (1 - 2 * m.a * m.Y)

/-- Fixed-prefix interface (C). The proposed masses x and y are unconditional.
F is the charge for this prefix, not the mean count on one particular card. -/
def C (x y F : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r ≤ min (1 - m.b) (1 - m.a * y / (x + y)) →
    ((1 - r) * m.h ^ 2 + r * m.k) / x + r * (m.c + m.k) / y ≤ F

variable {m}

theorem h_pos (hm : m.Valid) : 0 < m.h := by
  unfold h
  linarith [hm.bias_pos]

theorem l_pos (hm : m.Valid) : 0 < m.l := by
  unfold l
  linarith [hm.bias_lt]

theorem split (hm : m.Valid) : m.X + m.Y = 1 / 2 := by
  have hd : 0 < 1 + m.d := by linarith [hm.bias_pos]
  unfold X Y c h l
  rw [← add_div, div_eq_iff hd.ne']
  ring

theorem X_pos (hm : m.Valid) (ha : m.A) : 0 < m.X :=
  lt_of_lt_of_le (pow_pos (l_pos hm) 2) ha.diagonal

theorem Y_pos (hm : m.Valid) (ha : m.A) : 0 < m.Y :=
  lt_of_lt_of_le (mul_pos (l_pos hm) (h_pos hm)) ha.mixed

theorem T_pos (hm : m.Valid) (ha : m.A) : 0 < m.T :=
  div_pos (pow_pos (h_pos hm) 2) (X_pos hm ha)

theorem X_scale (hm : m.Valid) : m.X * (1 + m.d) = m.h ^ 2 - m.k :=
  div_mul_cancel₀ _ (by linarith [hm.bias_pos] : 1 + m.d ≠ 0)

theorem Y_scale (hm : m.Valid) : m.Y * (1 + m.d) = m.c + m.k :=
  div_mul_cancel₀ _ (by linarith [hm.bias_pos] : 1 + m.d ≠ 0)

theorem T_scale (hm : m.Valid) (ha : m.A) : m.T * m.X = m.h ^ 2 :=
  div_mul_cancel₀ _ (X_pos hm ha).ne'

theorem gap_pos (hm : m.Valid) (ha : m.A) : 0 < m.h ^ 2 - m.k := by
  rw [← X_scale hm]
  exact mul_pos (X_pos hm ha) (by linarith [hm.bias_pos])

theorem rStar_pos (hm : m.Valid) (ha : m.A) : 0 < m.rStar :=
  div_pos (mul_pos (mul_pos (by norm_num) (Y_pos hm ha)) (pow_pos (h_pos hm) 2)) (gap_pos hm ha)

/-- Both expressions for the price in (B). -/
theorem price_formula (hm : m.Valid) (ha : m.A) :
    m.T = (1 + m.d) / (1 - m.k / m.h ^ 2) := by
  have hh := (pow_pos (h_pos hm) 2).ne'
  rw [show 1 - m.k / m.h ^ 2 = (m.h ^ 2 - m.k) / m.h ^ 2 by field_simp,
      eq_div_iff (div_pos (gap_pos hm ha) (pow_pos (h_pos hm) 2)).ne',
      ← mul_div_assoc, div_eq_iff hh, ← X_scale hm, ← mul_assoc, T_scale hm ha, mul_comm]

theorem weight_scale (hm : m.Valid) (ha : m.A) :
    m.rStar * (1 + m.d) = 2 * m.T * m.Y := by
  apply mul_right_cancel₀ (X_pos hm ha).ne'
  calc
    _ = m.rStar * (m.h ^ 2 - m.k) := by rw [mul_assoc, mul_comm (1 + m.d), X_scale hm]
    _ = 2 * m.Y * m.h ^ 2 := div_mul_cancel₀ _ (gap_pos hm ha).ne'
    _ = _ := by rw [← T_scale hm ha]; ring

/-- At the balancing weight both contributions have the same scale. -/
theorem numerators (hm : m.Valid) (ha : m.A) :
    (1 - m.rStar) * m.h ^ 2 + m.rStar * m.k = 2 * m.T * m.X ^ 2 ∧
    m.rStar * (m.c + m.k) = 2 * m.T * m.Y ^ 2 := by
  constructor
  · calc
      _ = m.h ^ 2 - m.rStar * (m.h ^ 2 - m.k) := by ring
      _ = m.T * m.X - 2 * m.T * m.Y * m.X := by
        rw [← X_scale hm, mul_comm m.X (1 + m.d), ← mul_assoc, weight_scale hm ha, T_scale hm ha]
      _ = _ := by rw [show m.Y = 1 / 2 - m.X by linarith [split hm]]; ring
  · rw [← Y_scale hm, mul_comm m.Y (1 + m.d), ← mul_assoc, weight_scale hm ha]
    ring

/-- Every weight, including all admissible ones, charges exactly T at the
candidate proposal law. This verifies consistency of the interface. -/
theorem candidate_charge (hm : m.Valid) (ha : m.A) (r : ℝ) :
    ((1 - r) * m.h ^ 2 + r * m.k) / m.X + r * (m.c + m.k) / m.Y = m.T := by
  have hD : (1 - r) * m.h ^ 2 + r * m.k = (m.T - r * (1 + m.d)) * m.X := by
    rw [sub_mul m.T, T_scale hm ha, mul_assoc r, mul_comm (1 + m.d), X_scale hm]
    ring
  rw [hD, mul_div_cancel_right₀ _ (X_pos hm ha).ne', ← Y_scale hm, mul_comm m.Y (1 + m.d),
      ← mul_assoc, mul_div_cancel_right₀ _ (Y_pos hm ha).ne']
  ring

variable {x y F : ℝ}

/-- Zero is admissible even if both light and proposal law are asymmetric. -/
theorem zero_bound (hm : m.Valid) (hx : 0 < x) (hy : 0 < y) (hc : m.C x y F) :
    m.h ^ 2 / x ≤ F := by
  have h0 : (0 : ℝ) ≤ min (1 - m.b) (1 - m.a * y / (x + y)) := by
    apply le_min
    · linarith [hm.informative, hm.bright_le]
    · apply sub_nonneg.mpr
      rw [div_le_iff (add_pos hx hy)]
      linarith [mul_le_mul_of_nonneg_right hm.bright_le hy.le]
  simpa using hc 0 le_rfl h0

/-- Once the diagonal share is too high, the second cap admits rStar. -/
theorem weight_admissible (hm : m.Valid) (ha : m.A) (hx : 0 < x) (hy : 0 < y)
    (hs : 2 * m.X < x / (x + y)) :
    y / (x + y) < 2 * m.Y ∧
    m.rStar ≤ min (1 - m.b) (1 - m.a * y / (x + y)) := by
  have hp := add_pos hx hy
  have hsum : x / (x + y) + y / (x + y) = 1 := by rw [← add_div, div_self hp.ne']
  have hmix : y / (x + y) < 2 * m.Y := by linarith [split hm]
  refine ⟨hmix, le_trans ha.cap (min_le_min le_rfl ?_)⟩
  rw [mul_div_assoc]
  have ha0 := lt_of_le_of_lt hm.open_nonneg hm.informative
  linarith [mul_lt_mul_of_pos_left hmix ha0]

/-- The one-prefix bound with a necessary equality condition. -/
theorem prefix_floor (hm : m.Valid) (ha : m.A) (hx : 0 < x) (hy : 0 < y)
    (hc : m.C x y F) :
    m.T / (2 * (x + y)) ≤ F ∧
    (F = m.T / (2 * (x + y)) → x / (x + y) = 2 * m.X) := by
  have hp := add_pos hx hy
  have ht := T_pos hm ha
  rcases le_or_gt (x / (x + y)) (2 * m.X) with hs | hs
  · have h0 := zero_bound hm hx hy hc
    have hsmall := (div_le_iff hp).mp hs
    have h2p : 0 < 2 * (x + y) := by positivity
    constructor
    · apply le_trans _ h0
      rw [div_le_div_iff h2p hx, ← T_scale hm ha]
      linarith only [mul_le_mul_of_nonneg_left hsmall ht.le]
    · intro he
      rw [he, div_le_div_iff hx h2p, ← T_scale hm ha] at h0
      apply le_antisymm hs
      rw [le_div_iff hp]
      apply le_of_mul_le_mul_left _ ht
      linarith only [h0]
  · have hcharge := hc m.rStar (rStar_pos hm ha).le (weight_admissible hm ha hx hy hs).2
    rw [(numerators hm ha).1, (numerators hm ha).2] at hcharge
    have hq := quadratic_floor hx hy (by positivity) m.X m.Y hcharge
    rw [split hm, show 2 * m.T * (1 / 2 : ℝ) ^ 2 / (x + y) = m.T / (2 * (x + y)) by
      field_simp
      ring] at hq
    refine ⟨hq.1, fun he => ?_⟩
    rw [div_eq_iff hp.ne']
    linarith only [hq.2 he, congrArg (fun z => z * x) (split hm)]

theorem prefix_strict (hm : m.Valid) (ha : m.A) (hx : 0 < x) (hy : 0 < y)
    (hc : m.C x y F) (hs : x / (x + y) ≠ 2 * m.X) :
    m.T / (2 * (x + y)) < F := by
  obtain ⟨hlo, he⟩ := prefix_floor hm ha hx hy hc
  exact lt_of_le_of_ne hlo (fun h => hs (he h.symm))

end Model

/-- Combining prefix charges requires neither the same split within each prefix
nor the same total probability for both prefixes. -/
theorem sum_floor {p q T F G : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < T)
    (hn : p + q = 1) (hf : T / (2 * p) ≤ F) (hg : T / (2 * q) ≤ G) :
    2 * T ≤ F + G ∧
    (F + G = 2 * T → p = 1 / 2 ∧ q = 1 / 2 ∧ F = T / (2 * p) ∧ G = T / (2 * q)) := by
  have hsum : T / 2 * 1 ^ 2 / p + T / 2 * 1 ^ 2 / q ≤ F + G := by
    rw [one_pow, mul_one, div_div, div_div]
    exact add_le_add hf hg
  have hb := quadratic_floor hp hq (by positivity) 1 1 hsum
  have hc : T / 2 * (1 + 1) ^ 2 / (p + q) = 2 * T := by rw [hn]; ring
  rw [hc] at hb
  refine ⟨hb.1, fun he => ?_⟩
  have heq := hb.2 he
  have hhalf : p = 1 / 2 := by linarith only [heq, hn]
  have hhalf' : q = 1 / 2 := by linarith only [heq, hn]
  refine ⟨hhalf, hhalf', ?_⟩
  rw [hhalf, show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one] at hf ⊢
  rw [hhalf', show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one] at hg ⊢
  constructor <;> linarith

namespace Model

variable {m : Model} {x₀ y₀ x₁ y₁ F₀ F₁ E₀ E₁ : ℝ}

/-- Law elimination for the average charge. Equality determines both rows. -/
theorem average_floor (hm : m.Valid) (ha : m.A)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hx₁ : 0 < x₁) (hy₁ : 0 < y₁)
    (hn : (x₀ + y₀) + (x₁ + y₁) = 1) (hc₀ : m.C x₀ y₀ F₀) (hc₁ : m.C x₁ y₁ F₁) :
    m.T ≤ (F₀ + F₁) / 2 ∧
    ((F₀ + F₁) / 2 = m.T →
      x₀ + y₀ = 1 / 2 ∧ x₁ + y₁ = 1 / 2 ∧
      x₀ = m.X ∧ y₀ = m.Y ∧ x₁ = m.X ∧ y₁ = m.Y ∧ F₀ = m.T ∧ F₁ = m.T) := by
  obtain ⟨hb₀, hs₀⟩ := prefix_floor hm ha hx₀ hy₀ hc₀
  obtain ⟨hb₁, hs₁⟩ := prefix_floor hm ha hx₁ hy₁ hc₁
  obtain ⟨hb, he⟩ := sum_floor (add_pos hx₀ hy₀) (add_pos hx₁ hy₁) (T_pos hm ha) hn hb₀ hb₁
  refine ⟨by linarith only [hb], fun hav => ?_⟩
  obtain ⟨hp, hq, hf, hg⟩ := he (by linarith only [hav])
  have h₀ := (div_eq_iff (add_pos hx₀ hy₀).ne').mp (hs₀ hf)
  have h₁ := (div_eq_iff (add_pos hx₁ hy₁).ne').mp (hs₁ hg)
  rw [hp] at h₀ hf
  rw [hq] at h₁ hg
  norm_num at hf hg
  refine ⟨hp, hq, ?_, ?_, ?_, ?_, hf, hg⟩ <;> linarith only [hp, hq, h₀, h₁, split hm]

/-- All policies whose prefix accounting supplies (C). E₀ and E₁ are the two
card means. No identification of an individual F with an individual E is used. -/
theorem all_policies (hm : m.Valid) (ha : m.A)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hx₁ : 0 < x₁) (hy₁ : 0 < y₁)
    (hn : (x₀ + y₀) + (x₁ + y₁) = 1) (hc₀ : m.C x₀ y₀ F₀) (hc₁ : m.C x₁ y₁ F₁)
    (hcost : F₀ + F₁ = E₀ + E₁) :
    m.T ≤ (E₀ + E₁) / 2 ∧ m.T ≤ max E₀ E₁ ∧
    (max E₀ E₁ = m.T →
      x₀ + y₀ = 1 / 2 ∧ x₁ + y₁ = 1 / 2 ∧
      x₀ = m.X ∧ y₀ = m.Y ∧ x₁ = m.X ∧ y₁ = m.Y ∧
      F₀ = m.T ∧ F₁ = m.T ∧ E₀ = m.T ∧ E₁ = m.T) := by
  obtain ⟨havg, he⟩ := average_floor hm ha hx₀ hy₀ hx₁ hy₁ hn hc₀ hc₁
  rw [hcost] at havg he
  have h₀ := le_max_left E₀ E₁
  have h₁ := le_max_right E₀ E₁
  have hmax : (E₀ + E₁) / 2 ≤ max E₀ E₁ := by linarith only [h₀, h₁]
  refine ⟨havg, havg.trans hmax, fun heq => ?_⟩
  obtain ⟨hp, hq, hx, hy, hx', hy', hf, hg⟩ := he (le_antisymm (hmax.trans_eq heq) havg)
  exact ⟨hp, hq, hx, hy, hx', hy', hf, hg, by linarith only [havg, h₀, h₁, heq],
    by linarith only [havg, h₀, h₁, heq]⟩

/-- Compare with Chapter 2 after (10) at minimum disclosure. Both bounds
count proposals, and the difference is strictly positive throughout (A). -/
theorem price_gap (hm : m.Valid) (ha : m.A) :
    m.T - (1 + m.d + 2 * m.w) = 2 * m.k * (m.Y + m.b * m.X) / m.X ∧
    1 + m.d + 2 * m.w < m.T := by
  have hb : 0 < 1 - m.b := by linarith [hm.informative, hm.bright_le]
  have hw : m.w = m.k * (1 - m.b) := (div_mul_cancel₀ _ hb.ne').symm
  have hk : 0 < m.k :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr hm.informative) (l_pos hm)) hm.bias_pos) hb
  have hx := X_pos hm ha
  have hg : m.T - (1 + m.d + 2 * m.w) = 2 * m.k * (m.Y + m.b * m.X) / m.X := by
    rw [eq_div_iff hx.ne', sub_mul, T_scale hm ha, add_mul, mul_comm (1 + m.d),
        X_scale hm, hw, show m.Y = 1 / 2 - m.X by linarith [split hm]]
    ring
  refine ⟨hg, sub_pos.mp ?_⟩
  rw [hg]
  exact div_pos (mul_pos (by positivity) (add_pos_of_pos_of_nonneg (Y_pos hm ha)
    (mul_nonneg hm.open_nonneg hx.le))) hx

end Model

/-! ## The light with probabilities 3/4 and 1/4 -/

namespace Model

variable {m : Model} {t : ℝ}

def odds (m : Model) := m.l / m.h

theorem odds_range (hm : m.Valid) : 0 < m.odds ∧ m.odds < 1 := by
  refine ⟨div_pos (l_pos hm) (h_pos hm), (div_lt_iff (h_pos hm)).mpr ?_⟩
  unfold h l
  linarith [hm.bias_pos]

theorem odds_half (hm : m.Valid) : 1 / 2 ≤ m.odds ↔ m.d ≤ 1 / 3 := by
  unfold odds
  rw [le_div_iff (h_pos hm)]
  unfold h l
  constructor <;> intro hbound <;> linarith

theorem coordinates (hm : m.Valid) (ht : m.odds = t) :
    m.l = t * m.h ∧ m.d = (1 - t) * m.h ∧ m.h = 1 / (1 + t) := by
  have hl := (div_eq_iff (h_pos hm).ne').mp ht
  have hsum : m.l + m.h = 1 := by unfold l h; ring
  have hdiff : m.h - m.l = m.d := by unfold l h; ring
  have ht0 : 0 < t := ht ▸ (odds_range hm).1
  refine ⟨hl, by linarith only [hl, hdiff], ?_⟩
  apply (eq_div_iff (by positivity : (1 : ℝ) + t ≠ 0)).mpr
  linarith only [hl, hsum]

theorem k_ratio (hm : m.Valid) (ha : m.a = 3 / 4) (hb : m.b = 1 / 4) (ht : m.odds = t) :
    m.k / m.h ^ 2 = 2 * t * (1 - t) / 3 := by
  obtain ⟨hl, hd, _⟩ := coordinates hm ht
  rw [div_eq_iff (pow_pos (h_pos hm) 2).ne']
  unfold k w
  rw [ha, hb, hl, hd]
  ring

/-- Positive factor common to X and the denominator of rStar. -/
def D (t : ℝ) := 3 - 2 * t + 2 * t ^ 2

theorem D_pos (t : ℝ) : 0 < D t := by
  unfold D
  linarith [sq_nonneg (2 * t - 1)]

theorem law_in_odds (hm : m.Valid) (ha : m.a = 3 / 4) (hb : m.b = 1 / 4)
    (ht : m.odds = t) :
    m.X = D t / (6 * (1 + t)) ∧ m.Y = t * (5 - 2 * t) / (6 * (1 + t)) := by
  have ht0 : 0 < t := ht ▸ (odds_range hm).1
  have hk := (div_eq_iff (pow_pos (h_pos hm) 2).ne').mp (k_ratio hm ha hb ht)
  have hh := (coordinates hm ht).2.2
  have hx : m.X = D t / (6 * (1 + t)) := by
    apply mul_right_cancel₀ (by linarith [hm.bias_pos] : 1 + m.d ≠ 0)
    rw [X_scale hm, hk, show 1 + m.d = 2 * m.h by unfold h; ring, hh]
    unfold D
    field_simp
    ring
  refine ⟨hx, ?_⟩
  rw [show m.Y = 1 / 2 - m.X by linarith [split hm], hx]
  unfold D
  field_simp
  ring

/-- Exact feasibility margins, before imposing the endpoint condition. -/
theorem margins (hm : m.Valid) (ha : m.a = 3 / 4) (hb : m.b = 1 / 4) (ht : m.odds = t) :
    m.X - m.l ^ 2 = (1 - t) * (3 + 4 * t - 2 * t ^ 2) / (6 * (1 + t) ^ 2) ∧
    m.Y - m.c = t * (1 - t) * (2 * t - 1) / (6 * (1 + t) ^ 2) := by
  have ht0 : 0 < t := ht ▸ (odds_range hm).1
  obtain ⟨hx, hy⟩ := law_in_odds hm ha hb ht
  obtain ⟨hl, _, hh⟩ := coordinates hm ht
  unfold c
  rw [hx, hy, hl, hh]
  unfold D
  constructor <;> field_simp <;> ring

theorem weight_in_odds (hm : m.Valid) (ha : m.a = 3 / 4) (hb : m.b = 1 / 4)
    (ht : m.odds = t) :
    m.rStar = t * (5 - 2 * t) / ((1 + t) * D t) := by
  have ht0 : 0 < t := ht ▸ (odds_range hm).1
  have hd := D_pos t
  have hh := (pow_pos (h_pos hm) 2).ne'
  have hr : m.rStar = 2 * m.Y / (1 - m.k / m.h ^ 2) := by
    rw [show 1 - m.k / m.h ^ 2 = (m.h ^ 2 - m.k) / m.h ^ 2 by field_simp,
        div_div_eq_mul_div]
    rfl
  rw [hr, (law_in_odds hm ha hb ht).2, k_ratio hm ha hb ht,
      show 1 - 2 * t * (1 - t) / 3 = D t / 3 by unfold D; ring, div_div_eq_mul_div]
  field_simp
  ring

theorem quadratic_pos (t : ℝ) : 0 < 10 * t ^ 2 - 17 * t + 8 := by
  linarith [sq_nonneg (20 * t - 17)]

/-- Homogenize the substitution in the note. The two coordinates are
2(1-t) and 2t-1, so the identity still applies at t = 1/2. -/
theorem cubic_nonneg (hlo : 1 / 2 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 6 * t ^ 3 + 10 * t ^ 2 - 22 * t + 9 := by
  have hu : 0 ≤ 2 * (1 - t) := by linarith
  have hv : 0 ≤ 2 * t - 1 := by linarith
  calc
    0 ≤ 5 / 4 * (2 * (1 - t)) ^ 3 +
        2 * (1 - t) * (2 * t - 1) ^ 2 + 3 * (2 * t - 1) ^ 3 := by positivity
    _ = _ := by ring

theorem Y_bound (hm : m.Valid) (ha : m.a = 3 / 4) (hb : m.b = 1 / 4) :
    m.Y < 4 / 15 := by
  have ht := (odds_range hm).1
  rw [(law_in_odds hm ha hb rfl).2, div_lt_iff (by positivity : 0 < 6 * (1 + m.odds))]
  linarith only [quadratic_pos m.odds]

theorem weight_bound (hm : m.Valid) (ha : m.a = 3 / 4) (hb : m.b = 1 / 4)
    (hd : m.d ≤ 1 / 3) : m.rStar ≤ 3 / 5 := by
  obtain ⟨ht₀, ht₁⟩ := odds_range hm
  have hdpos := D_pos m.odds
  rw [weight_in_odds hm ha hb rfl,
      div_le_iff (by positivity : 0 < (1 + m.odds) * D m.odds)]
  unfold D
  linarith only [cubic_nonneg ((odds_half hm).mpr hd) ht₁.le]

/-- The mixed-mass constraint alone is sharp in d for this light. -/
theorem mixed_iff (hm : m.Valid) (ha : m.a = 3 / 4) (hb : m.b = 1 / 4) :
    m.c ≤ m.Y ↔ m.d ≤ 1 / 3 := by
  obtain ⟨ht₀, ht₁⟩ := odds_range hm
  have hnum := mul_pos ht₀ (sub_pos.mpr ht₁)
  have hden : 0 < 6 * (1 + m.odds) ^ 2 := by positivity
  rw [← sub_nonneg, (margins hm ha hb rfl).2, le_div_iff hden, zero_mul, ← odds_half hm]
  constructor
  · intro hmixed
    have h := nonneg_of_mul_nonneg_right hmixed hnum
    linarith only [h]
  · intro hhalf
    exact mul_nonneg hnum.le (by linarith only [hhalf])

theorem standard_criterion (hm : m.Valid) (ha : m.a = 3 / 4) (hb : m.b = 1 / 4) :
    m.A ↔ m.d ≤ 1 / 3 := by
  refine ⟨fun hA => (mixed_iff hm ha hb).mp hA.mixed, fun hd => ?_⟩
  refine ⟨?_, (mixed_iff hm ha hb).mpr hd, ?_⟩
  · obtain ⟨ht₀, ht₁⟩ := odds_range hm
    have hdiff := sub_pos.mpr ht₁
    have hpoly : 0 < 3 + 4 * m.odds - 2 * m.odds ^ 2 := by
      linarith only [ht₀, mul_pos ht₀ hdiff]
    rw [← sub_nonneg, (margins hm ha hb rfl).1]
    exact div_nonneg (mul_nonneg hdiff.le hpoly.le) (by positivity)
  · apply le_trans (weight_bound hm ha hb hd)
    rw [ha, hb]
    apply le_min
    · norm_num
    · linarith only [Y_bound hm ha hb]

end Model

def light (d : ℝ) : Model := ⟨d, 3 / 4, 1 / 4⟩

theorem light_valid {d : ℝ} (hd : 0 < d) (hd' : d < 1) : (light d).Valid :=
  ⟨hd, hd', by norm_num [light], by norm_num [light], by norm_num [light]⟩

theorem light_A {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 3) : (light d).A :=
  (Model.standard_criterion (light_valid hd (by linarith)) rfl rfl).mpr hd'

/-! ## The 49 and 51 cards -/

def book := light (1 / 50)

theorem book_values :
    book.d + 2 * book.w = 298 / 10000 ∧
    1 + book.d + 2 * book.w = 10298 / 10000 ∧
    book.X = 7607 / 30600 ∧ book.Y = 7693 / 30600 ∧
    book.T = 397953 / 380350 := by
  norm_num [book, light, Model.T, Model.X, Model.Y, Model.c, Model.k, Model.w, Model.h, Model.l]

theorem book_floor {x₀ y₀ x₁ y₁ F₀ F₁ E₀ E₁ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hx₁ : 0 < x₁) (hy₁ : 0 < y₁)
    (hn : (x₀ + y₀) + (x₁ + y₁) = 1) (hc₀ : book.C x₀ y₀ F₀) (hc₁ : book.C x₁ y₁ F₁)
    (hcost : F₀ + F₁ = E₀ + E₁) :
    397953 / 380350 ≤ max E₀ E₁ ∧
    (max E₀ E₁ = 397953 / 380350 →
      x₀ + y₀ = 1 / 2 ∧ x₁ + y₁ = 1 / 2 ∧
      x₀ = 7607 / 30600 ∧ y₀ = 7693 / 30600 ∧
      x₁ = 7607 / 30600 ∧ y₁ = 7693 / 30600) := by
  have hm : book.Valid := light_valid (d := 1 / 50) (by norm_num) (by norm_num)
  have ha : book.A := light_A (d := 1 / 50) (by norm_num) (by norm_num)
  obtain ⟨_, hbound, he⟩ := Model.all_policies hm ha hx₀ hy₀ hx₁ hy₁ hn hc₀ hc₁ hcost
  obtain ⟨_, _, hX, hY, hT⟩ := book_values
  rw [hT] at hbound
  rw [hT, hX, hY] at he
  refine ⟨hbound, fun heq => ?_⟩
  obtain ⟨hp, hq, hx, hy, hx', hy', _⟩ := he heq
  exact ⟨hp, hq, hx, hy, hx', hy'⟩

#print axioms square_remainder
#print axioms quadratic_floor
#print axioms Model.price_formula
#print axioms Model.candidate_charge
#print axioms Model.prefix_floor
#print axioms Model.prefix_strict
#print axioms sum_floor
#print axioms Model.average_floor
#print axioms Model.all_policies
#print axioms Model.price_gap
#print axioms Model.mixed_iff
#print axioms Model.standard_criterion
#print axioms light_A
#print axioms book_values
#print axioms book_floor

end PairFloor
end
