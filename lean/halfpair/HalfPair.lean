import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.Basic

/-!
# Revealing a singleton or a high–low pair

One step of “Four halves suffice”, §3. An index is a candidate identity.
The observation records neither the actual index nor the direction of the draw.
All weights are real masses, with no requirement that their sum be one.
-/

noncomputable section
open Finset

namespace HalfPair

variable {ι : Type*} [Fintype ι] (w f : ι → ℝ) (b : ℝ)

def excess (i : ι) : ℝ := if b < f i then f i - b else 0

def slack (i : ι) : ℝ := if f i < b then b - f i else 0

def E : ℝ := ∑ i, w i * excess f b i

def D : ℝ := ∑ i, w i * slack f b i

def Budget : Prop := (∑ i, w i * f i) ≤ (∑ i, w i) * b

theorem excess_nonneg (i : ι) : 0 ≤ excess f b i := by
  unfold excess
  split
  · exact sub_nonneg.mpr (le_of_lt ‹_›)
  · exact le_rfl

theorem slack_nonneg (i : ι) : 0 ≤ slack f b i := by
  unfold slack
  split
  · exact sub_nonneg.mpr (le_of_lt ‹_›)
  · exact le_rfl

theorem centered (i : ι) : excess f b i - slack f b i = f i - b := by
  rcases lt_trichotomy (f i) b with h | h | h
  · simp [excess, slack, h, not_lt.mpr h.le]
  · simp [excess, slack, h]
  · simp [excess, slack, h, not_lt.mpr h.le]

theorem budget_iff : Budget w f b ↔ E w f b ≤ D w f b := by
  have eq : E w f b - D w f b = (∑ i, w i * f i) - (∑ i, w i) * b := by
    unfold E D
    rw [sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_sub, centered, mul_sub]
  unfold Budget
  rw [← sub_nonpos, ← eq, sub_nonpos]

variable {w f b}

theorem E_nonneg (hw : ∀ i, 0 ≤ w i) : 0 ≤ E w f b :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (excess_nonneg f b i)

theorem D_pos (hb : Budget w f b) (he : 0 < E w f b) : 0 < D w f b :=
  he.trans_le ((budget_iff w f b).mp hb)

theorem high_excess (hw : ∀ i, 0 ≤ w i) {h : ι} (hh : b < f h) (wh : 0 < w h) :
    0 < E w f b := by
  have hp : 0 < w h * excess f b h := by
    rw [excess, if_pos hh]
    exact mul_pos wh (sub_pos.mpr hh)
  exact hp.trans_le (single_le_sum (f := fun i => w i * excess f b i)
    (fun i _ => mul_nonneg (hw i) (excess_nonneg f b i)) (mem_univ h))

theorem low_slack (hw : ∀ i, 0 ≤ w i) {l : ι} (hl : f l < b) (wl : 0 < w l) :
    0 < D w f b := by
  have hp : 0 < w l * slack f b l := by
    rw [slack, if_pos hl]
    exact mul_pos wl (sub_pos.mpr hl)
  exact hp.trans_le (single_le_sum (f := fun i => w i * slack f b i)
    (fun i _ => mul_nonneg (hw i) (slack_nonneg f b i)) (mem_univ l))

/-! ## The reverse sampler -/

abbrev Label (ι : Type*) := ι ⊕ (ι × ι)

variable (w f b)

def keep (i : ι) : ℝ :=
  if 0 < E w f b then
    if b < f i then 0 else if f i < b then 1 - E w f b / D w f b else 1
  else 1

/-- Label (h,l) from actual h. -/
def down (h l : ι) : ℝ :=
  if 0 < E w f b ∧ b < f h then w l * slack f b l / D w f b else 0

/-- Label (h,l) from actual l. First join a pair, then select its high index. -/
def up (h l : ι) : ℝ :=
  if 0 < E w f b ∧ f l < b then
    (E w f b / D w f b) * (w h * excess f b h / E w f b)
  else 0

variable [DecidableEq ι]

def point (j i : ι) : ℝ := if i = j then 1 else 0

theorem point_nonneg (j i : ι) : 0 ≤ point j i := by
  unfold point
  split <;> simp

@[simp] theorem sum_point (j : ι) : ∑ i, point j i = 1 := by simp [point]

theorem at_point (g : ι → ℝ) (j i : ι) :
    g i * point j i = point j i * g j := by
  by_cases h : i = j <;> simp [point, h]

@[simp] theorem sum_at_point (g : ι → ℝ) (j : ι) :
    ∑ i, point j i * g i = g j := by simp [point, ite_mul]

@[simp] theorem sum_at_point_rev (g : ι → ℝ) (i : ι) :
    ∑ j, point j i * g j = g i := by simp [point, ite_mul]

def kernel (i : ι) : Label ι → ℝ
  | .inl j => point j i * keep w f b j
  | .inr (h,l) => point h i * down w f b h l + point l i * up w f b h l

theorem row_split (i : ι) :
    ∑ z, kernel w f b i z =
      keep w f b i + ((∑ l, down w f b i l) + ∑ h, up w f b h i) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [kernel, sum_add_distrib, ← mul_sum, sum_at_point_rev]

variable {w f b}

theorem down_sum (hb : Budget w f b) (he : 0 < E w f b) {h : ι} (hh : b < f h) :
    ∑ l, down w f b h l = 1 := by
  simp only [down, if_pos (And.intro he hh), ← sum_div]
  exact div_self (D_pos hb he).ne'

theorem up_sum (he : 0 < E w f b) {l : ι} (hl : f l < b) :
    ∑ h, up w f b h l = E w f b / D w f b := by
  simp only [up, if_pos (And.intro he hl), ← mul_sum, ← sum_div]
  rw [← E, div_self he.ne', mul_one]

theorem row_sum (hb : Budget w f b) (i : ι) : ∑ z, kernel w f b i z = 1 := by
  rw [row_split]
  by_cases he : 0 < E w f b
  · rcases lt_trichotomy (f i) b with hl | ht | hh
    · rw [up_sum he hl]
      simp [keep, down, he, hl, not_lt.mpr hl.le]
    · simp [keep, down, up, he, ht]
    · rw [down_sum hb he hh]
      simp [keep, up, he, hh, not_lt.mpr hh.le]
  · simp [keep, down, up, he]

theorem keep_nonneg (hb : Budget w f b) (i : ι) : 0 ≤ keep w f b i := by
  unfold keep
  split
  · rename_i he
    have h : E w f b / D w f b ≤ 1 :=
      (div_le_one (D_pos hb he)).mpr ((budget_iff w f b).mp hb)
    split
    · exact le_rfl
    · split
      · exact sub_nonneg.mpr h
      · exact zero_le_one
  · exact zero_le_one

theorem kernel_nonneg (hw : ∀ i, 0 ≤ w i) (hb : Budget w f b) (i : ι) (z : Label ι) :
    0 ≤ kernel w f b i z := by
  rcases z with j | ⟨h,l⟩
  · exact mul_nonneg (point_nonneg j i) (keep_nonneg hb j)
  · have hd : 0 ≤ down w f b h l := by
      unfold down
      split
      · rename_i cond
        exact div_nonneg (mul_nonneg (hw l) (slack_nonneg f b l)) (D_pos hb cond.1).le
      · exact le_rfl
    have hu : 0 ≤ up w f b h l := by
      unfold up
      split
      · rename_i cond
        exact mul_nonneg (div_nonneg cond.1.le (D_pos hb cond.1).le)
          (div_nonneg (mul_nonneg (hw h) (excess_nonneg f b h)) cond.1.le)
      · exact le_rfl
    exact add_nonneg (mul_nonneg (point_nonneg h i) hd) (mul_nonneg (point_nonneg l i) hu)

/-- Even a prescribed index of zero reference weight receives a proper row. -/
theorem singleton_row {i : ι} (h : E w f b = 0 ∨ f i = b) :
    kernel w f b i = point (Sum.inl i) := by
  funext z
  rcases z with j | ⟨j,k⟩
  · by_cases e : i = j
    · subst j
      rcases h with h | h <;> simp [kernel, keep, point, h]
    · simp [kernel, point, e, Ne.symm e]
  · rcases h with he | ht
    · simp [kernel, point, down, up, he]
    · have hd : point j i * down w f b j k = 0 := by
        by_cases e : i = j
        · subst j
          simp [down, ht]
        · simp [point, e]
      have hu : point k i * up w f b j k = 0 := by
        by_cases e : i = k
        · subst k
          simp [up, ht]
        · simp [point, e]
      simp only [kernel, hd, hu]
      simp [point]

theorem low_remainder (he : 0 < E w f b) {l : ι} (hl : f l < b) :
    kernel w f b l (.inl l) = 1 - E w f b / D w f b := by
  simp [kernel, point, keep, he, hl, not_lt.mpr hl.le]

/-- The two direction-specific probabilities of §3 give the same public label. -/
theorem pair_rows (he : 0 < E w f b) {h l : ι} (hh : b < f h) (hl : f l < b) :
    kernel w f b h (.inr (h,l)) = w l * (b - f l) / D w f b ∧
    kernel w f b l (.inr (h,l)) =
      (E w f b / D w f b) * (w h * (f h - b) / E w f b) := by
  have ne : l ≠ h := fun eq => (hl.trans hh).ne (congrArg f eq)
  simp [kernel, point, down, up, slack, excess, ne, Ne.symm ne, he, hh, hl]

/-! ## Reference mass and the two directions of formation -/

variable (w f b)

def mass (z : Label ι) : ℝ := ∑ i, w i * kernel w f b i z

theorem mass_nonneg (hw : ∀ i, 0 ≤ w i) (hb : Budget w f b) (z : Label ι) :
    0 ≤ mass w f b z := sum_nonneg fun i _ => mul_nonneg (hw i) (kernel_nonneg hw hb i z)

theorem mass_total (hb : Budget w f b) : ∑ z, mass w f b z = ∑ i, w i := by
  unfold mass
  rw [sum_comm]
  simp only [← mul_sum, row_sum hb, mul_one]

theorem joint_single (i j : ι) :
    w i * kernel w f b i (.inl j) = point j i * (w j * keep w f b j) := by
  rw [kernel, ← mul_assoc, at_point, mul_assoc]

theorem mass_single (j : ι) : mass w f b (.inl j) = w j * keep w f b j := by
  simp only [mass, joint_single, ← sum_mul, sum_point, one_mul]

/-- The common coefficient after forgetting which endpoint was prescribed. -/
def flow (h l : ι) : ℝ :=
  if 0 < E w f b ∧ b < f h ∧ f l < b then w h * w l / D w f b else 0

def gap (h l : ι) : ℝ := (b - f l) + (f h - b)

theorem down_flow (h l : ι) :
    w h * down w f b h l = flow w f b h l * (b - f l) := by
  by_cases he : 0 < E w f b
  · by_cases hh : b < f h
    · by_cases hl : f l < b <;> simp [down, slack, flow, he, hh, hl]
      ring1
    · simp [down, flow, he, hh]
  · simp [down, flow, he]

theorem up_flow (h l : ι) :
    w l * up w f b h l = flow w f b h l * (f h - b) := by
  by_cases he : 0 < E w f b
  · by_cases hl : f l < b
    · by_cases hh : b < f h
      · simp only [up, flow, excess, he, hh, hl, and_self, if_true]
        rw [div_mul_eq_mul_div, mul_div_cancel₀ _ he.ne']
        ring1
      · simp [up, flow, excess, he, hl, hh]
    · simp [up, flow, he, hl]
  · simp [up, flow, he]

theorem joint_pair (i h l : ι) :
    w i * kernel w f b i (.inr (h,l)) =
      point h i * (flow w f b h l * (b - f l)) +
      point l i * (flow w f b h l * (f h - b)) := by
  rw [kernel, mul_add, ← mul_assoc, at_point, mul_assoc, down_flow,
    ← mul_assoc (w i), at_point, mul_assoc (point l i), up_flow]

theorem mass_pair (h l : ι) :
    mass w f b (.inr (h,l)) = flow w f b h l * gap f b h l := by
  simp only [mass, joint_pair, sum_add_distrib, ← sum_mul, sum_point, one_mul,
    gap, mul_add]

variable {w f b}

theorem gap_pos {h l : ι} (hh : b < f h) (hl : f l < b) : 0 < gap f b h l :=
  add_pos (sub_pos.mpr hl) (sub_pos.mpr hh)

/-- For a positive-weight low candidate, the singleton survives precisely
when some slack is unused. This includes the case E = 0. -/
theorem single_pos_iff (hw : ∀ i, 0 ≤ w i) (j : ι) :
    0 < mass w f b (.inl j) ↔
      0 < w j ∧ (f j = b ∨ (f j < b ∧ E w f b < D w f b)) := by
  rw [mass_single]
  by_cases hj : 0 < w j
  · rw [mul_pos_iff_of_pos_left hj, and_iff_right hj]
    rcases lt_trichotomy (f j) b with hl | ht | hh
    · have hdj := low_slack hw hl hj
      by_cases he : 0 < E w f b
      · simp [keep, he, hl, hl.ne, not_lt.mpr hl.le, sub_pos, div_lt_one hdj]
      · have hlt := lt_of_le_of_lt (le_of_not_gt he) hdj
        simp [keep, he, hl, hlt]
    · simp [keep, ht]
    · simp [keep, high_excess hw hh hj, hh, Ne.symm hh.ne, not_lt.mpr hh.le]
  · have hzero := le_antisymm (le_of_not_gt hj) (hw j)
    simp [hzero]

theorem pair_pos_iff (hw : ∀ i, 0 ≤ w i) (h l : ι) :
    0 < mass w f b (.inr (h,l)) ↔ b < f h ∧ f l < b ∧ 0 < w h ∧ 0 < w l := by
  rw [mass_pair, flow]
  constructor
  · intro hp
    split at hp
    · rename_i cond
      refine ⟨cond.2.1, cond.2.2, (hw h).lt_of_ne ?_, (hw l).lt_of_ne ?_⟩
      · intro eq
        simp [← eq] at hp
      · intro eq
        simp [← eq] at hp
    · simp at hp
  · rintro ⟨hh, hl, wh, wl⟩
    have he := high_excess hw hh wh
    rw [if_pos ⟨he, hh, hl⟩]
    exact mul_pos (div_pos (mul_pos wh wl) (low_slack hw hl wl)) (gap_pos hh hl)

/-! ## Bayes factorization, including null events -/

variable (w f b)

/-- Formula (2) on a strict high–low pair. Noncanonical pairs have zero
mass and use a zero vector as a placeholder. -/
def posterior : Label ι → ι → ℝ
  | .inl j, i => point j i
  | .inr (h,l), i =>
    if b < f h ∧ f l < b then
      point h i * ((b - f l) / gap f b h l) + point l i * ((f h - b) / gap f b h l)
    else 0

/-- Neither direction of formation is part of z. -/
theorem factor (i : ι) (z : Label ι) :
    w i * kernel w f b i z = mass w f b z * posterior f b z i := by
  rcases z with j | ⟨h,l⟩
  · rw [joint_single, mass_single, posterior, mul_comm]
  · simp only [joint_pair, mass_pair, posterior]
    by_cases ok : b < f h ∧ f l < b
    · rw [if_pos ok]
      have hg := (gap_pos ok.1 ok.2).ne'
      have cancel (a x : ℝ) :
          flow w f b h l * gap f b h l * (a * (x / gap f b h l)) =
            a * (flow w f b h l * x) := by
        rw [mul_assoc, mul_left_comm (gap f b h l), mul_div_cancel₀ _ hg, mul_left_comm]
      rw [mul_add, cancel, cancel]
    · simp [ok, flow]

theorem marginal (hb : Budget w f b) (i : ι) :
    ∑ z, mass w f b z * posterior f b z i = w i := by
  simp only [← factor, ← mul_sum, row_sum hb, mul_one]

/-- Fixed-label pushforward for any signed account on candidate identities. -/
theorem weighted_factor (z : Label ι) (g : ι → ℝ) :
    ∑ i, w i * g i * kernel w f b i z =
      mass w f b z * ∑ i, posterior f b z i * g i := by
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_right_comm, factor, mul_assoc]

theorem integrate (hb : Budget w f b) (g : ι → ℝ) :
    ∑ z, mass w f b z * (∑ i, posterior f b z i * g i) = ∑ i, w i * g i := by
  simp_rw [← weighted_factor]
  rw [sum_comm]
  simp only [← mul_sum, row_sum hb, mul_one]

/-! ## Reading a realized label -/

variable {w f b}

theorem posterior_nonneg (f : ι → ℝ) (b : ℝ) (z : Label ι) (i : ι) :
    0 ≤ posterior f b z i := by
  rcases z with j | ⟨h,l⟩
  · exact point_nonneg j i
  · simp only [posterior]
    split
    · rename_i ok
      have hg := (gap_pos ok.1 ok.2).le
      exact add_nonneg (mul_nonneg (point_nonneg h i) (div_nonneg (sub_pos.mpr ok.2).le hg))
        (mul_nonneg (point_nonneg l i) (div_nonneg (sub_pos.mpr ok.1).le hg))
    · exact le_rfl

theorem posterior_sum {z : Label ι} (hz : 0 < mass w f b z) :
    ∑ i, posterior f b z i = 1 := by
  apply mul_left_cancel₀ hz.ne'
  rw [mul_sum, mul_one]
  simp only [← factor]
  rfl

theorem bayes {z : Label ι} (hz : 0 < mass w f b z) (i : ι) :
    posterior f b z i = w i * kernel w f b i z / mass w f b z := by
  rw [factor, mul_comm, mul_div_cancel_right₀ _ hz.ne']

theorem pair_test {h l : ι} (hh : b < f h) (hl : f l < b) (g : ι → ℝ) :
    ∑ i, posterior f b (.inr (h,l)) i * g i =
      (b - f l) / gap f b h l * g h + (f h - b) / gap f b h l * g l := by
  simp only [posterior, if_pos (And.intro hh hl), add_mul, sum_add_distrib]
  congr 1 <;> simp_rw [mul_comm (point _ _) _, mul_assoc, ← mul_sum, sum_at_point]

theorem pair_mean {h l : ι} (hh : b < f h) (hl : f l < b) :
    ∑ i, posterior f b (.inr (h,l)) i * f i = b := by
  rw [pair_test hh hl, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_eq_iff (gap_pos hh hl).ne']
  unfold gap
  ring1

theorem mean_bound (hw : ∀ i, 0 ≤ w i) {z : Label ι}
    (hz : 0 < mass w f b z) : ∑ i, posterior f b z i * f i ≤ b := by
  rcases z with j | ⟨h,l⟩
  · simp only [posterior, sum_at_point]
    rcases ((single_pos_iff hw j).mp hz).2 with ht | ⟨hl,_⟩
    · exact ht.le
    · exact hl.le
  · obtain ⟨hh,hl,_⟩ := (pair_pos_iff hw h l).mp hz
    exact (pair_mean hh hl).le

/-- Equality of scores never identifies two indices. -/
def atoms (p : ι → ℝ) : Finset ι := univ.filter fun i => p i ≠ 0

theorem single_atoms (f : ι → ℝ) (b : ℝ) (j : ι) :
    atoms (posterior f b (.inl j)) = {j} := by
  ext i
  simp [atoms, posterior, point]

theorem pair_weights {h l : ι} (hh : b < f h) (hl : f l < b) :
    posterior f b (.inr (h,l)) h = (b - f l) / gap f b h l ∧
    posterior f b (.inr (h,l)) l = (f h - b) / gap f b h l := by
  have ne : l ≠ h := fun eq => (hl.trans hh).ne (congrArg f eq)
  simp [posterior, point, hh, hl, ne, Ne.symm ne]

theorem pair_atoms {h l : ι} (hh : b < f h) (hl : f l < b) :
    atoms (posterior f b (.inr (h,l))) = {h,l} := by
  ext i
  simp only [atoms, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro hi
    by_contra hn
    obtain ⟨nh,nl⟩ := not_or.mp hn
    exact hi (by simp [posterior, point, nh, nl])
  · rintro (rfl | rfl)
    · rw [(pair_weights hh hl).1]
      exact (div_pos (sub_pos.mpr hl) (gap_pos hh hl)).ne'
    · rw [(pair_weights hh hl).2]
      exact (div_pos (sub_pos.mpr hh) (gap_pos hh hl)).ne'

theorem support_size (hw : ∀ i, 0 ≤ w i) {z : Label ι}
    (hz : 0 < mass w f b z) : (atoms (posterior f b z)).card ≤ 2 := by
  rcases z with j | ⟨h,l⟩
  · rw [single_atoms, card_singleton]
    exact le_of_lt one_lt_two
  · obtain ⟨hh,hl,_⟩ := (pair_pos_iff hw h l).mp hz
    rw [pair_atoms hh hl]
    exact card_le_two

/-! ## Dropping null labels -/

/-- The alphabet used for conditioning under the reference measure. -/
abbrev Live (w f : ι → ℝ) (b : ℝ) := {z : Label ι // 0 < mass w f b z}

theorem sum_live (hw : ∀ i, 0 ≤ w i) (hb : Budget w f b) (g : Label ι → ℝ) :
    ∑ z : Live w f b, mass w f b z.val * g z.val = ∑ z, mass w f b z * g z := by
  have splitSum := Fintype.sum_subtype_add_sum_subtype (fun z => 0 < mass w f b z)
    (fun z => mass w f b z * g z)
  have null : ∑ z : {z : Label ι // ¬ 0 < mass w f b z},
      mass w f b z.val * g z.val = 0 := by
    apply sum_eq_zero
    intro z _
    rw [le_antisymm (le_of_not_gt z.property) (mass_nonneg w f b hw hb z.val), zero_mul]
  rw [null, add_zero] at splitSum
  exact splitSum

/-- All conditional laws in this decomposition are genuine probability vectors.
The input may have any total mass, including zero. -/
theorem decomposition (hw : ∀ i, 0 ≤ w i) (hb : Budget w f b) :
    (∑ z : Live w f b, mass w f b z.val) = (∑ i, w i) ∧
    (∀ i, ∑ z : Live w f b, mass w f b z.val * posterior f b z.val i = w i) ∧
    (∀ z : Live w f b,
      (∀ i, 0 ≤ posterior f b z.val i) ∧
      (∑ i, posterior f b z.val i) = 1 ∧
      (∑ i, posterior f b z.val i * f i) ≤ b ∧
      (atoms (posterior f b z.val)).card ≤ 2) := by
  refine ⟨?_, ?_, fun z => ⟨posterior_nonneg f b z.val, posterior_sum z.property,
    mean_bound hw z.property, support_size hw z.property⟩⟩
  · simpa only [mul_one] using
      (sum_live hw hb (fun _ => 1)).trans (by simpa only [mul_one] using mass_total w f b hb)
  · intro i
    exact (sum_live hw hb (fun z => posterior f b z i)).trans (marginal w f b hb i)

/-- Restriction to Live preserves every positive-weight candidate's entire row. -/
theorem live_row (hw : ∀ i, 0 ≤ w i) (hb : Budget w f b) {i : ι} (hi : 0 < w i) :
    ∑ z : Live w f b, kernel w f b i z.val = 1 := by
  have prior := (decomposition hw hb).2.1 i
  simp only [← factor, ← mul_sum] at prior
  exact mul_left_cancel₀ hi.ne' (prior.trans (mul_one _).symm)

/-- A high input when E = 0 exposes why we cannot promise the bound
on every raw label while still following the prescribed singleton rule. -/
theorem null_high (hw : ∀ i, 0 ≤ w i) (he : E w f b = 0) {h : ι} (hh : b < f h) :
    w h = 0 ∧ kernel w f b h (.inl h) = 1 ∧ mass w f b (.inl h) = 0 ∧
      b < ∑ i, posterior f b (.inl h) i * f i := by
  have wh : w h = 0 :=
    ((hw h).eq_or_lt.resolve_right (fun hp => (high_excess hw hh hp).ne' he)).symm
  simp [wh, mass_single, kernel, keep, he, posterior, point, ite_mul, hh]

/-- Converse for arbitrary finite labels, with no limit on posterior support. -/
theorem budget_necessary {α : Type*} [Fintype α] {q : α → ℝ} {p : α → ι → ℝ}
    (hq : ∀ z, 0 ≤ q z) (mix : ∀ i, ∑ z, q z * p z i = w i)
    (norm : ∀ z, ∑ i, p z i = 1) (cap : ∀ z, ∑ i, p z i * f i ≤ b) :
    Budget w f b := by
  suffices h : ∑ i, w i * (f i - b) ≤ 0 by
    simpa only [Budget, mul_sub, sum_sub_distrib, ← sum_mul, sub_nonpos] using h
  simp_rw [← mix, sum_mul]
  rw [sum_comm]
  apply sum_nonpos
  intro z _
  simp only [mul_assoc, ← mul_sum]
  apply mul_nonpos_of_nonneg_of_nonpos (hq z)
  simpa only [mul_sub, sum_sub_distrib, ← sum_mul, norm z, one_mul, sub_nonpos] using cap z

/-- The failure in §3 occurs for any strict surplus of slack with both
endpoints present. The two products are the true and fresh-label masses
on the event that h is the actual candidate and the output is singleton l. -/
theorem fresh_error (hw : ∀ i, 0 ≤ w i) (unused : E w f b < D w f b)
    {h l : ι} (hh : b < f h) (hl : f l < b) (wh : 0 < w h) (wl : 0 < w l) :
    w h * kernel w f b h (.inl l) = 0 ∧
      0 < w h * (mass w f b (.inl l) / ∑ i, w i) := by
  have ne : h ≠ l := fun eq => (hl.trans hh).ne (congrArg f eq.symm)
  have total : 0 < ∑ i, w i :=
    wh.trans_le (single_le_sum (fun i _ => hw i) (mem_univ h))
  refine ⟨by simp [kernel, point, ne], mul_pos wh (div_pos ?_ total)⟩
  exact (single_pos_iff hw l).mpr ⟨wl, Or.inr ⟨hl, unused⟩⟩

/-- The two-candidate witness at the end of §3. True is high, false is low.
The last two terms measure the event used in fresh_error. -/
theorem two_candidate_error :
    let w : Bool → ℝ := fun _ => 1 / 2
    let f : Bool → ℝ := fun i => if i then 3 / 2 else 0
    let pair : Label Bool := .inr (true, false)
    (∑ i, w i) = 1 ∧ Budget w f 1 ∧
    mass w f 1 pair = 3 / 4 ∧ posterior f 1 pair true = 2 / 3 ∧
    kernel w f 1 true pair = 1 ∧
    w true * kernel w f 1 true (.inl false) = 0 ∧
    w true * mass w f 1 (.inl false) = 1 / 8 := by
  dsimp only
  rw [mass_pair, mass_single]
  norm_num [Fintype.sum_bool, Budget, flow, gap, E, D, slack, excess,
    kernel, point, keep, down, up, posterior]

end HalfPair

#print axioms HalfPair.row_sum
#print axioms HalfPair.kernel_nonneg
#print axioms HalfPair.singleton_row
#print axioms HalfPair.low_remainder
#print axioms HalfPair.pair_rows
#print axioms HalfPair.single_pos_iff
#print axioms HalfPair.pair_pos_iff
#print axioms HalfPair.factor
#print axioms HalfPair.marginal
#print axioms HalfPair.weighted_factor
#print axioms HalfPair.integrate
#print axioms HalfPair.bayes
#print axioms HalfPair.pair_weights
#print axioms HalfPair.pair_mean
#print axioms HalfPair.mean_bound
#print axioms HalfPair.decomposition
#print axioms HalfPair.live_row
#print axioms HalfPair.null_high
#print axioms HalfPair.budget_necessary
#print axioms HalfPair.fresh_error
#print axioms HalfPair.two_candidate_error
