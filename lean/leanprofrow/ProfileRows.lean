import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite two-input experiments on the ray t ≥ 0

The rows are ordered by their initial totals. In the overlap the first row
has multiplier 1 and the second has multiplier 1 + t. All equalities of
experiments below refer only to this scalar function on this ray.
-/

noncomputable section
open Finset

namespace Zen.ProfileRows

/-- A normalized experiment with two ordered inputs and a common output type. -/
structure Rows (Y : Type*) [Fintype Y] where
  p : Y → ℝ
  q : Y → ℝ
  p_nonneg : ∀ y, 0 ≤ p y
  q_nonneg : ∀ y, 0 ≤ q y
  p_sum : ∑ y, p y = 1
  q_sum : ∑ y, q y = 1

variable {Y : Type*} [Fintype Y]

def Rows.overlap (R : Rows Y) (t : ℝ) : ℝ :=
  ∑ y, min (R.p y) (R.q y * (1 + t))

def Rows.Strict (R : Rows Y) : Prop := ∀ y, 0 < R.p y ∧ 0 < R.q y

/-- Finite normal form (1). We extend the weights by zero so that equality
of profiles includes equality of the entire weight function. -/
structure Profile where
  a : ℝ
  knots : Finset ℝ
  weight : ℝ → ℝ
  a_nonneg : 0 ≤ a
  knot_pos : ∀ x ∈ knots, 0 < x
  weight_pos : ∀ x ∈ knots, 0 < weight x
  off : ∀ x ∉ knots, weight x = 0
  budget : a + ∑ x ∈ knots, weight x * (1 + x) ≤ 1

namespace Profile

variable (P : Profile)

def eval (t : ℝ) : ℝ :=
  P.a + ∑ x ∈ P.knots, P.weight x * min (1 + t) (1 + x)

def B : ℝ := P.a + ∑ x ∈ P.knots, P.weight x * (1 + x)

def size : ℕ := P.knots.card + 1 + if P.B < 1 then 1 else 0

def RealizedBy (R : Rows Y) : Prop := ∀ t : ℝ, 0 ≤ t → R.overlap t = P.eval t

theorem B_le_one : P.B ≤ 1 := P.budget

theorem B_nonneg : 0 ≤ P.B :=
  add_nonneg P.a_nonneg (sum_nonneg fun x hx =>
    mul_nonneg (P.weight_pos x hx).le (add_nonneg zero_le_one (P.knot_pos x hx).le))

theorem mem_iff (x : ℝ) : x ∈ P.knots ↔ 0 < P.weight x := by
  refine ⟨P.weight_pos x, fun h => ?_⟩
  by_contra hx
  exact (ne_of_gt h) (P.off x hx)

theorem eval_le_B (t : ℝ) : P.eval t ≤ P.B :=
  add_le_add_left (sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (min_le_right _ _) (P.weight_pos x hx).le) _

/-- The endpoint B really is the attained plateau on the ray, even if k = 0. -/
theorem plateau : ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, P.eval t = P.B := by
  have hp : ∀ x ∈ P.knots, 0 ≤ x := fun x hx => (P.knot_pos x hx).le
  refine ⟨∑ x ∈ P.knots, x, sum_nonneg hp, fun t ht => ?_⟩
  unfold eval B
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [min_eq_right (add_le_add_left ((single_le_sum hp hx).trans ht) 1)]

section Grouping

variable {ι : Type*} (s : Finset ι) (τ w : ι → ℝ)

/-- Combine all terms at a given abscissa, without assuming injectivity. -/
def grouped (x : ℝ) : ℝ := ∑ i ∈ s.filter (fun i => τ i = x), w i

theorem sum_grouped (f : ℝ → ℝ) :
    ∑ x ∈ s.image τ, grouped s τ w x * f x = ∑ i ∈ s, w i * f (τ i) := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to
    (fun i hi => mem_image_of_mem τ hi : ∀ i ∈ s, τ i ∈ s.image τ)
    (fun i => w i * f (τ i)))
  refine sum_congr rfl fun x _ => ?_
  rw [grouped, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- A possibly repeated list of positive terms, indexed by any finite set. -/
def pack (a : ℝ) (ha : 0 ≤ a) (hτ : ∀ i ∈ s, 0 < τ i)
    (hw : ∀ i ∈ s, 0 < w i) (hb : a + ∑ i ∈ s, w i * (1 + τ i) ≤ 1) :
    Profile where
  a := a
  knots := s.image τ
  weight := grouped s τ w
  a_nonneg := ha
  knot_pos := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hτ i hi
  weight_pos := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact sum_pos (fun j hj => hw j (mem_filter.mp hj).1)
      ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
  off := by
    intro x hx
    apply sum_eq_zero
    intro i hi
    exact False.elim (hx (mem_image.mpr ⟨i, mem_filter.mp hi⟩))
  budget := by
    rw [sum_grouped s τ w (fun x => 1 + x)]
    exact hb

variable (a : ℝ) (ha : 0 ≤ a) (hτ : ∀ i ∈ s, 0 < τ i)
  (hw : ∀ i ∈ s, 0 < w i) (hb : a + ∑ i ∈ s, w i * (1 + τ i) ≤ 1)

theorem pack_eval (t : ℝ) : (pack s τ w a ha hτ hw hb).eval t =
    a + ∑ i ∈ s, w i * min (1 + t) (1 + τ i) :=
  congrArg (a + ·) (sum_grouped s τ w (fun x => min (1 + t) (1 + x)))

theorem pack_B : (pack s τ w a ha hτ hw hb).B = a + ∑ i ∈ s, w i * (1 + τ i) :=
  congrArg (a + ·) (sum_grouped s τ w (fun x => 1 + x))

end Grouping


/-! ## Realizing (1) by the two rows (2) -/

/-- The constant column, one per distinct positive knot, and a column
inhabited exactly when the plateau is deficient. -/
abbrev Column := Option (↥P.knots) ⊕ PLift (P.B < 1)

theorem column_card : Fintype.card P.Column = P.size := by
  unfold Column size
  by_cases h : P.B < 1 <;> simp [h]

def first : P.Column → ℝ
  | .inl none => P.a
  | .inl (some x) => P.weight x * (1 + x.val)
  | .inr _ => 1 - P.B

def second : P.Column → ℝ
  | .inl none => 1 - ∑ x ∈ P.knots, P.weight x
  | .inl (some x) => P.weight x
  | .inr _ => 0

theorem base_le_second : P.a ≤ 1 - ∑ x ∈ P.knots, P.weight x := by
  apply le_sub_iff_add_le.mpr
  refine le_trans (add_le_add_left (sum_le_sum ?_) _) P.budget
  intro x hx
  exact le_mul_of_one_le_right (P.weight_pos x hx).le
    (le_add_of_nonneg_right (P.knot_pos x hx).le)

theorem first_sum : ∑ y, P.first y = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  change P.a + (∑ x : ↥P.knots, P.weight x * (1 + x.val)) +
    (∑ _ : PLift (P.B < 1), (1 - P.B)) = 1
  rw [sum_coe_sort P.knots (fun x => P.weight x * (1 + x))]
  change P.B + _ = 1
  rcases P.B_le_one.eq_or_lt with h | h
  · simp [h]
  · simp [h]

theorem second_sum : ∑ y, P.second y = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  change 1 - (∑ x ∈ P.knots, P.weight x) + (∑ x : ↥P.knots, P.weight x) +
    (∑ _ : PLift (P.B < 1), (0 : ℝ)) = 1
  rw [sum_coe_sort P.knots P.weight, sub_add_cancel, sum_const_zero, add_zero]

def rows : Rows P.Column where
  p := P.first
  q := P.second
  p_nonneg := by
    rintro (y | h)
    · cases y with
      | none => exact P.a_nonneg
      | some x =>
        exact mul_nonneg (P.weight_pos _ x.property).le
          (add_nonneg zero_le_one (P.knot_pos _ x.property).le)
    · exact sub_nonneg.mpr h.down.le
  q_nonneg := by
    rintro (y | _)
    · cases y with
      | none => exact P.a_nonneg.trans P.base_le_second
      | some x => exact (P.weight_pos _ x.property).le
    · exact le_rfl
  p_sum := P.first_sum
  q_sum := P.second_sum

theorem realizes_rows : P.RealizedBy P.rows := by
  intro t ht
  unfold Rows.overlap
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  have hbase : P.a ≤ (1 - ∑ x ∈ P.knots, P.weight x) * (1 + t) :=
    P.base_le_second.trans (le_mul_of_one_le_right (P.a_nonneg.trans P.base_le_second)
      (le_add_of_nonneg_right ht))
  change min P.a ((1 - ∑ x ∈ P.knots, P.weight x) * (1 + t)) +
    (∑ x : ↥P.knots, min (P.weight x * (1 + x.val)) (P.weight x * (1 + t))) +
    (∑ _ : PLift (P.B < 1), min (1 - P.B) (0 * (1 + t))) = _
  rw [min_eq_left hbase, zero_mul, min_eq_right (sub_nonneg.mpr P.B_le_one),
    sum_const_zero, add_zero, eval,
    ← sum_coe_sort P.knots (fun x => P.weight x * min (1 + t) (1 + x))]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [mul_min_of_nonneg _ _ (P.weight_pos _ x.property).le, min_comm]

theorem strict_rows (ha : 0 < P.a) (hb : P.B = 1) : P.rows.Strict := by
  rintro (y | h)
  · cases y with
    | none => exact ⟨ha, ha.trans_le P.base_le_second⟩
    | some x =>
      have hw := P.weight_pos _ x.property
      exact ⟨mul_pos hw (add_pos zero_lt_one (P.knot_pos _ x.property)), hw⟩
  · exact False.elim (h.down.ne hb)


/-! ## Recovering the coefficients from exact local increments -/

def leftSlope (x : ℝ) : ℝ := ∑ y ∈ P.knots, if x ≤ y then P.weight y else 0

def rightSlope (x : ℝ) : ℝ := ∑ y ∈ P.knots, if x < y then P.weight y else 0

private theorem gap (s : Finset ℝ) (x : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
      ∀ y ∈ s, y ≤ x - d ∨ y = x ∨ x + d ≤ y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert y s _ ih =>
    obtain ⟨ε, hε, h⟩ := ih
    have hy : ∃ r : ℝ, 0 < r ∧ ∀ d ≤ r, y ≤ x - d ∨ y = x ∨ x + d ≤ y := by
      rcases lt_trichotomy y x with hlt | he | hgt
      · exact ⟨x - y, sub_pos.mpr hlt, fun d hd => Or.inl (by linarith)⟩
      · exact ⟨1, zero_lt_one, fun _ _ => Or.inr (Or.inl he)⟩
      · exact ⟨y - x, sub_pos.mpr hgt, fun d hd => Or.inr (Or.inr (by linarith))⟩
    obtain ⟨r, hr, hy⟩ := hy
    refine ⟨min ε r, lt_min hε hr, ?_⟩
    intro d hd hd' z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hy d (le_min_iff.mp hd').2
    · exact h d hd (le_min_iff.mp hd').1 z hz

private theorem hinge_increments (x y d : ℝ) (hd : 0 < d)
    (hy : y ≤ x - d ∨ y = x ∨ x + d ≤ y) :
    (min (1 + x) (1 + y) - min (1 + (x - d)) (1 + y) = if x ≤ y then d else 0) ∧
    (min (1 + (x + d)) (1 + y) - min (1 + x) (1 + y) = if x < y then d else 0) := by
  rcases hy with h | he | h
  · have hyx : y < x := by linarith
    rw [min_eq_right (by linarith : 1 + y ≤ 1 + x),
      min_eq_right (by linarith : 1 + y ≤ 1 + (x - d)),
      min_eq_right (by linarith : 1 + y ≤ 1 + (x + d)),
      if_neg hyx.not_le, if_neg (not_lt.mpr hyx.le), sub_self]
    exact ⟨rfl, rfl⟩
  · subst y
    rw [min_self, min_eq_left (by linarith : 1 + (x - d) ≤ 1 + x),
      min_eq_right (by linarith : 1 + x ≤ 1 + (x + d)), if_pos le_rfl,
      if_neg (lt_irrefl x)]
    constructor <;> ring
  · have hxy : x < y := by linarith
    rw [min_eq_left (by linarith : 1 + x ≤ 1 + y),
      min_eq_left (by linarith : 1 + (x - d) ≤ 1 + y),
      min_eq_left (by linarith : 1 + (x + d) ≤ 1 + y),
      if_pos hxy.le, if_pos hxy]
    constructor <;> ring

/-- Exact one-sided differences, on a whole punctured neighborhood.
At zero only the right increment is needed on the ray. -/
theorem local_increments (x : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
      P.eval x - P.eval (x - d) = P.leftSlope x * d ∧
      P.eval (x + d) - P.eval x = P.rightSlope x * d := by
  obtain ⟨ε, hε, h⟩ := gap P.knots x
  refine ⟨ε, hε, fun d hd hde => ?_⟩
  unfold eval leftSlope rightSlope
  constructor <;> rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_mul] <;>
    refine sum_congr rfl fun y hy => ?_
  · rw [← mul_sub, (hinge_increments x y d hd (h d hd hde y hy)).1]
    split <;> simp
  · rw [← mul_sub, (hinge_increments x y d hd (h d hd hde y hy)).2]
    split <;> simp

theorem base_formula : P.a = P.eval 0 - P.rightSlope 0 := by
  unfold eval rightSlope
  apply eq_sub_of_add_eq
  congr 1
  refine sum_congr rfl fun y hy => ?_
  rw [if_pos (P.knot_pos y hy), min_eq_left (add_le_add_left (P.knot_pos y hy).le 1),
    add_zero, mul_one]

theorem slope_drop (x : ℝ) : P.leftSlope x - P.rightSlope x = P.weight x := by
  unfold leftSlope rightSlope
  rw [← sum_sub_distrib]
  calc
    _ = ∑ y ∈ P.knots, if x = y then P.weight y else 0 := by
      refine sum_congr rfl fun y _ => ?_
      rcases lt_trichotomy x y with h | rfl | h
      · simp [h.le, h, h.ne]
      · simp
      · simp [h.not_le, not_lt.mpr h.le, h.ne']
    _ = _ := by
      rw [sum_ite_eq]
      split
      · rfl
      · exact (P.off x ‹_›).symm

theorem knot_iff_drop (x : ℝ) : x ∈ P.knots ↔ P.rightSlope x < P.leftSlope x := by
  rw [P.mem_iff, ← P.slope_drop, sub_pos]

/-- A profile weight is a value-only observable on the positive ray. -/
theorem recover_weight (x : ℝ) (hx : 0 < x) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ x ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
      (P.eval x - P.eval (x - d)) / d - (P.eval (x + d) - P.eval x) / d =
        P.weight x := by
  obtain ⟨ε, hε, h⟩ := P.local_increments x
  refine ⟨min ε x, lt_min hε hx, min_le_right _ _, fun d hd hd' => ?_⟩
  obtain ⟨hl, hr⟩ := h d hd (le_min_iff.mp hd').1
  rw [hl, hr, mul_div_cancel_right₀ _ hd.ne', mul_div_cancel_right₀ _ hd.ne',
    P.slope_drop]

theorem eq_of_eval_eq {P Q : Profile} (h : ∀ t : ℝ, 0 ≤ t → P.eval t = Q.eval t) :
    P = Q := by
  have hw : P.weight = Q.weight := by
    funext x
    by_cases hx : 0 < x
    · obtain ⟨r, hr, hrx, hp⟩ := P.recover_weight x hx
      obtain ⟨s, hs, _, hq⟩ := Q.recover_weight x hx
      have hd := lt_min hr hs
      have hdx := (min_le_left r s).trans hrx
      rw [← hp _ hd (min_le_left r s), ← hq _ hd (min_le_right r s),
        h x hx.le, h _ (sub_nonneg.mpr hdx), h _ (add_nonneg hx.le hd.le)]
    · rw [P.off x (fun hm => hx (P.knot_pos _ hm)),
        Q.off x (fun hm => hx (Q.knot_pos _ hm))]
  have hk : P.knots = Q.knots := by
    ext x
    rw [P.mem_iff, Q.mem_iff, hw]
  have ha : P.a = Q.a := by
    rw [P.base_formula, Q.base_formula, h 0 le_rfl, rightSlope, rightSlope, hk, hw]
  cases P
  cases Q
  congr

theorem constant_iff (c : ℝ) :
    (∀ t : ℝ, 0 ≤ t → P.eval t = c) ↔ P.knots = ∅ ∧ P.B = c := by
  constructor
  · intro h
    obtain ⟨T, hT, he⟩ := P.plateau
    have hb := (he T le_rfl).symm.trans (h T hT)
    let Q : Profile :=
      ⟨P.B, ∅, fun _ => 0, P.B_nonneg, by simp, by simp, by simp, by simpa using P.B_le_one⟩
    have heq : P = Q := eq_of_eval_eq fun t ht => by
      rw [h t ht]
      simp [eval, Q, hb]
    exact ⟨congrArg Profile.knots heq, hb⟩
  · rintro ⟨hk, rfl⟩ t _
    simp [eval, B, hk]

theorem size_one_iff :
    P.size = 1 ↔ ∀ t : ℝ, 0 ≤ t → P.eval t = 1 := by
  rw [P.constant_iff]
  rcases P.B_le_one.eq_or_lt with h | h
  · simp [size, h]
  · simp [size, h, h.ne]

end Profile


/-! ## From arbitrary probability rows back to (1) -/

namespace Rows

variable (R : Rows Y)

/-- Exactly the columns that rise before saturating at a positive time. -/
def active : Finset Y := univ.filter (fun y => 0 < R.q y ∧ R.q y < R.p y)

/-- Used only on active columns, where the denominator is positive. -/
def time (y : Y) : ℝ := R.p y / R.q y - 1

def fixedPart (y : Y) : ℝ := if R.p y ≤ R.q y then R.p y else 0

def lost (y : Y) : ℝ := if R.q y = 0 then R.p y else 0

theorem mem_active (y : Y) : y ∈ R.active ↔ 0 < R.q y ∧ R.q y < R.p y := by
  simp [active]

theorem time_pos (y : Y) (hy : y ∈ R.active) : 0 < R.time y := by
  obtain ⟨hq, hlt⟩ := (R.mem_active y).mp hy
  exact sub_pos.mpr ((lt_div_iff hq).mpr (by simpa using hlt))

theorem at_time (y : Y) (hq : 0 < R.q y) : R.q y * (1 + R.time y) = R.p y := by
  rw [time, add_sub_cancel, mul_comm, div_mul_cancel₀ _ hq.ne']

theorem fixed_nonneg (y : Y) : 0 ≤ R.fixedPart y := by
  unfold fixedPart
  split
  · exact R.p_nonneg y
  · exact le_rfl

theorem lost_nonneg (y : Y) : 0 ≤ R.lost y := by
  unfold lost
  split
  · exact R.p_nonneg y
  · exact le_rfl

/-- Pointwise decomposition. This includes 0/0 columns and ties at the origin. -/
theorem column_eval (y : Y) (t : ℝ) (ht : 0 ≤ t) :
    min (R.p y) (R.q y * (1 + t)) = R.fixedPart y +
      if 0 < R.q y ∧ R.q y < R.p y then
        R.q y * min (1 + t) (1 + R.time y) else 0 := by
  unfold fixedPart
  rcases le_or_lt (R.p y) (R.q y) with h | h
  · have hmin := h.trans (le_mul_of_one_le_right (R.q_nonneg y) (le_add_of_nonneg_right ht))
    rw [min_eq_left hmin, if_pos h, if_neg (fun ha => (not_lt.mpr h) ha.2), add_zero]
  · rw [if_neg h.not_le, zero_add]
    rcases (R.q_nonneg y).eq_or_lt with hz | hq
    · simp [← hz, min_eq_right (R.p_nonneg y)]
    · rw [if_pos ⟨hq, h⟩, mul_min_of_nonneg _ _ hq.le, R.at_time y hq, min_comm]

/-- The missing mass at the plateau is exactly p on the zero set of q. -/
theorem column_budget (y : Y) :
    R.fixedPart y +
      (if 0 < R.q y ∧ R.q y < R.p y then R.q y * (1 + R.time y) else 0) +
      R.lost y = R.p y := by
  unfold fixedPart lost
  rcases (R.q_nonneg y).eq_or_lt with hz | hq
  · rw [← hz]
    by_cases hp : R.p y ≤ 0
    · simp [le_antisymm hp (R.p_nonneg y)]
    · simp [hp]
  · rw [if_neg hq.ne', add_zero]
    rcases le_or_lt (R.p y) (R.q y) with h | h
    · rw [if_pos h, if_neg (fun ha => (not_lt.mpr h) ha.2), add_zero]
    · rw [if_neg h.not_le, if_pos ⟨hq, h⟩, zero_add, R.at_time y hq]

theorem total_budget :
    (∑ y, R.fixedPart y) + (∑ y ∈ R.active, R.q y * (1 + R.time y)) +
      (∑ y, R.lost y) = 1 := by
  rw [active, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  exact (sum_congr rfl fun y _ => R.column_budget y).trans R.p_sum

def profile : Profile :=
  Profile.pack R.active R.time R.q (∑ y, R.fixedPart y)
    (sum_nonneg fun y _ => R.fixed_nonneg y) R.time_pos
    (fun y hy => ((R.mem_active y).mp hy).1)
    ((le_add_of_nonneg_right (sum_nonneg fun y _ => R.lost_nonneg y)).trans_eq R.total_budget)

theorem realizes_profile : R.profile.RealizedBy R := by
  intro t ht
  unfold profile overlap
  rw [Profile.pack_eval, active, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => R.column_eval y t ht

theorem profile_knots : R.profile.knots = R.active.image R.time := rfl

theorem profile_weight (x : ℝ) :
    R.profile.weight x = ∑ y ∈ R.active.filter (fun y => R.time y = x), R.q y := rfl

theorem profile_base : R.profile.a = ∑ y, R.fixedPart y := rfl

theorem profile_budget : R.profile.B + (∑ y, R.lost y) = 1 := by
  unfold profile
  rw [Profile.pack_B]
  exact R.total_budget

theorem deficient_iff : R.profile.B < 1 ↔ ∃ y, 0 < R.p y ∧ R.q y = 0 := by
  have hl := R.profile_budget
  constructor
  · intro hb
    by_contra hn
    have hz : ∑ y, R.lost y = 0 := by
      refine sum_eq_zero fun y _ => ?_
      unfold lost
      split
      · rename_i hq
        exact le_antisymm (le_of_not_gt (fun hp => hn ⟨y, hp, hq⟩)) (R.p_nonneg y)
      · rfl
    rw [hz, add_zero] at hl
    exact hb.ne hl
  · rintro ⟨y, hp, hq⟩
    have hsum : 0 < ∑ z, R.lost z := by
      apply sum_pos' (fun z _ => R.lost_nonneg z)
      exact ⟨y, mem_univ _, by simpa [lost, hq] using hp⟩
    exact (lt_add_of_pos_right _ hsum).trans_eq hl

end Rows


/-! ## Identifiability and the sharp output count -/

theorem realized_iff {P : Profile} {R : Rows Y} :
    P.RealizedBy R ↔ R.profile = P := by
  constructor
  · intro h
    exact Profile.eq_of_eval_eq fun t ht =>
      (R.realizes_profile t ht).symm.trans (h t ht)
  · rintro rfl
    exact R.realizes_profile

theorem same_overlap_iff {Z : Type*} [Fintype Z] (R : Rows Y) (S : Rows Z) :
    (∀ t : ℝ, 0 ≤ t → R.overlap t = S.overlap t) ↔ R.profile = S.profile := by
  constructor
  · intro h
    exact realized_iff.mp fun t ht => (h t ht).trans (S.realizes_profile t ht)
  · intro h t ht
    rw [R.realizes_profile t ht, S.realizes_profile t ht, h]

/-- Test only values of the observed function. The left secant is strictly
steeper than the right for every sufficiently small positive step. -/
def IsKnot (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ x ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
    (f (x + d) - f x) / d < (f x - f (x - d)) / d

namespace Rows

variable (R : Rows Y)

/-- Recover exactly the mass of a ratio class directly from the two rows'
overlap values. This also tests a proposed knot without knowing the others. -/
theorem recover_weight (x : ℝ) (hx : 0 < x) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ x ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
      (R.overlap x - R.overlap (x - d)) / d -
        (R.overlap (x + d) - R.overlap x) / d = R.profile.weight x := by
  obtain ⟨ε, hε, he, h⟩ := R.profile.recover_weight x hx
  refine ⟨ε, hε, he, fun d hd hd' => ?_⟩
  rw [R.realizes_profile x hx.le, R.realizes_profile _ (sub_nonneg.mpr (hd'.trans he)),
    R.realizes_profile _ (add_nonneg hx.le hd.le)]
  exact h d hd hd'

/-- The set of observable positive knots, with coincident ratios counted once. -/
theorem knots_exact :
    {x | IsKnot R.overlap x} = ↑(R.active.image R.time) := by
  rw [← R.profile_knots]
  ext x
  change IsKnot R.overlap x ↔ x ∈ R.profile.knots
  constructor
  · rintro ⟨r, hr, hrx, h⟩
    obtain ⟨s, hs, _, hw⟩ := R.recover_weight x (hr.trans_le hrx)
    have hd := lt_min hr hs
    rw [R.profile.mem_iff, ← hw _ hd (min_le_right r s), sub_pos]
    exact h _ hd (min_le_left r s)
  · intro hx
    obtain ⟨r, hr, hrx, hw⟩ := R.recover_weight x (R.profile.knot_pos _ hx)
    refine ⟨r, hr, hrx, fun d hd hde => ?_⟩
    rw [← sub_pos, hw d hd hde]
    exact R.profile.weight_pos _ hx

/-- Normalization forces a strict excess in the other direction. -/
theorem compensate {y : Y} (h : R.q y < R.p y) : ∃ z, R.p z < R.q z := by
  by_contra hn
  have hle : ∀ z, R.q z ≤ R.p z := fun z => le_of_not_gt (fun hz => hn ⟨z, hz⟩)
  have hs : (∑ z, R.q z) < ∑ z, R.p z :=
    sum_lt_sum (fun z _ => hle z) ⟨y, mem_univ _, h⟩
  rw [R.p_sum, R.q_sum] at hs
  exact (lt_irrefl _) hs

/-- Includes identical rows. The row sum also rules out an empty alphabet. -/
theorem exists_fixed : ∃ z, R.p z ≤ R.q z := by
  by_contra hn
  have he : ∀ y, R.q y < R.p y := fun y => lt_of_not_ge (fun h => hn ⟨y, h⟩)
  have hz : ∑ y, R.p y = 0 := by
    refine sum_eq_zero fun y _ => ?_
    obtain ⟨z, hz⟩ := R.compensate (he y)
    exact False.elim (hn ⟨z, hz.le⟩)
  exact one_ne_zero (R.p_sum.symm.trans hz)

theorem strict_profile (h : R.Strict) : 0 < R.profile.a ∧ R.profile.B = 1 := by
  constructor
  · obtain ⟨z, hz⟩ := R.exists_fixed
    rw [R.profile_base]
    exact sum_pos' (fun y _ => R.fixed_nonneg y)
      ⟨z, mem_univ _, by simpa [fixedPart, hz] using (h z).1⟩
  · refine R.profile.B_le_one.eq_or_lt.resolve_right fun hb => ?_
    obtain ⟨z, _, hz⟩ := R.deficient_iff.mp hb
    exact (h z).2.ne' hz

/-- Count actual columns before the quotient by equal times. The two
witness columns cannot coincide, even when the profile is constant. -/
theorem active_bound :
    R.active.card + 1 + (if R.profile.B < 1 then 1 else 0) ≤ Fintype.card Y := by
  classical
  obtain ⟨z, hz⟩ := R.exists_fixed
  have hz' : z ∉ R.active := fun hm => (not_lt.mpr hz) ((R.mem_active z).mp hm).2
  split
  · rename_i hb
    obtain ⟨y, hp, hq⟩ := R.deficient_iff.mp hb
    have hy : y ∉ insert z R.active := by
      intro hm
      rcases mem_insert.mp hm with h | h
      · subst y
        exact hp.not_le (hz.trans_eq hq)
      · exact ((R.mem_active y).mp h).1.ne' hq
    rw [← card_insert_of_not_mem hz', ← card_insert_of_not_mem hy]
    exact card_le_univ _
  · rw [Nat.add_zero, ← card_insert_of_not_mem hz']
    exact card_le_univ _

theorem size_bound : R.profile.size ≤ Fintype.card Y := by
  refine le_trans ?_ R.active_bound
  unfold Profile.size
  rw [R.profile_knots]
  exact Nat.add_le_add_right (Nat.add_le_add_right card_image_le _) _

end Rows

namespace Profile

variable (P : Profile)

/-- For any realization, k counts distinct times, not columns or labels. -/
theorem count_knots {R : Rows Y} (h : P.RealizedBy R) :
    P.knots.card = (R.active.image R.time).card := by
  rw [← realized_iff.mp h, R.profile_knots]

theorem lower_bound {R : Rows Y} (h : P.RealizedBy R) : P.size ≤ Fintype.card Y := by
  rw [← realized_iff.mp h]
  exact R.size_bound

theorem deficient_bound {R : Rows Y} (h : P.RealizedBy R) (hb : P.B < 1) :
    P.knots.card + 2 ≤ Fintype.card Y := by
  have hle := P.lower_bound h
  rw [size, if_pos hb] at hle
  exact hle

end Profile


/-! ## Prescribed output alphabets -/

/-- Split each column equally over its nonempty fiber. The same split
applies to both rows, so it preserves the overlap and strict positivity. -/
theorem Rows.split_columns {Z : Type*} [Fintype Z] (R : Rows Y)
    (f : Z → Y) (hf : Function.Surjective f) :
    ∃ S : Rows Z, (∀ t, S.overlap t = R.overlap t) ∧ (R.Strict → S.Strict) := by
  classical
  let n : Y → ℝ := fun y => ((univ.filter fun z => f z = y).card : ℝ)
  have hn (y : Y) : 0 < n y := by
    obtain ⟨z, hz⟩ := hf y
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩)
  have hs (g : Y → ℝ) : ∑ z, g (f z) / n (f z) = ∑ y, g y := by
    rw [← sum_fiberwise univ f]
    refine sum_congr rfl fun y _ => ?_
    calc
      _ = ∑ _z ∈ univ.filter (fun z => f z = y), g y / n y :=
        sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
      _ = g y := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_div_cancel₀ _ (hn y).ne'
  let S : Rows Z :=
    { p := fun z => R.p (f z) / n (f z)
      q := fun z => R.q (f z) / n (f z)
      p_nonneg := fun z => div_nonneg (R.p_nonneg _) (hn (f z)).le
      q_nonneg := fun z => div_nonneg (R.q_nonneg _) (hn (f z)).le
      p_sum := (hs R.p).trans R.p_sum
      q_sum := (hs R.q).trans R.q_sum }
  refine ⟨S, fun t => ?_, fun h z =>
    ⟨div_pos (h (f z)).1 (hn _), div_pos (h (f z)).2 (hn _)⟩⟩
  refine Eq.trans ?_ (hs fun y => min (R.p y) (R.q y * (1 + t)))
  unfold Rows.overlap
  refine sum_congr rfl fun z _ => ?_
  dsimp only [S]
  rw [div_mul_eq_mul_div, min_div_div_right (hn (f z)).le]

namespace Profile

variable (P : Profile)

theorem realize_on (h : P.size ≤ Fintype.card Y) :
    ∃ R : Rows Y, P.RealizedBy R ∧ (0 < P.a → P.B = 1 → R.Strict) := by
  have hc := P.column_card.trans_le h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  letI : Nonempty P.Column := ⟨Sum.inl none⟩
  have hs : Function.Surjective (Function.invFun e) :=
    fun y => ⟨e y, Function.leftInverse_invFun e.injective y⟩
  obtain ⟨R, hr, hpos⟩ := P.rows.split_columns _ hs
  exact ⟨R, fun t ht => (hr t).trans (P.realizes_rows t ht),
    fun ha hb => hpos (P.strict_rows ha hb)⟩

/-- Exact feasibility on any finite output alphabet, including one outcome. -/
theorem sharp (Z : Type*) [Fintype Z] :
    (∃ R : Rows Z, P.RealizedBy R) ↔ P.size ≤ Fintype.card Z := by
  constructor
  · rintro ⟨R, h⟩
    exact P.lower_bound h
  · intro h
    obtain ⟨R, hr, _⟩ := P.realize_on h
    exact ⟨R, hr⟩

theorem strict_iff (Z : Type*) [Fintype Z] :
    (∃ R : Rows Z, P.RealizedBy R ∧ R.Strict) ↔
    P.size ≤ Fintype.card Z ∧ 0 < P.a ∧ P.B = 1 := by
  constructor
  · rintro ⟨R, h, hr⟩
    refine ⟨P.lower_bound h, ?_⟩
    rw [← realized_iff.mp h]
    exact R.strict_profile hr
  · rintro ⟨h, ha, hb⟩
    obtain ⟨R, hr, hs⟩ := P.realize_on h
    exact ⟨R, hr, hs ha hb⟩

/-- The manuscript also imposes m ≥ 2, which changes only the constant 1. -/
theorem minimum_two :
    IsLeast {m : ℕ | 2 ≤ m ∧ ∃ R : Rows (Fin m), P.RealizedBy R} (max 2 P.size) := by
  have h (m : ℕ) : (∃ R : Rows (Fin m), P.RealizedBy R) ↔ P.size ≤ m := by
    rw [P.sharp, Fintype.card_fin]
  exact ⟨⟨le_max_left _ _, (h _).mpr (le_max_right _ _)⟩,
    fun m hm => max_le hm.1 ((h m).mp hm.2)⟩

end Profile

/-! ## Kernel dependency checks -/

#print axioms Profile.pack_eval
#print axioms Profile.pack_B
#print axioms Profile.plateau
#print axioms Profile.column_card
#print axioms Profile.realizes_rows
#print axioms Profile.strict_rows
#print axioms Profile.base_formula
#print axioms Profile.recover_weight
#print axioms Profile.eq_of_eval_eq
#print axioms Profile.constant_iff
#print axioms Profile.size_one_iff
#print axioms Rows.column_eval
#print axioms Rows.realizes_profile
#print axioms Rows.profile_budget
#print axioms Rows.deficient_iff
#print axioms same_overlap_iff
#print axioms Rows.recover_weight
#print axioms Rows.knots_exact
#print axioms Rows.compensate
#print axioms Rows.active_bound
#print axioms Profile.count_knots
#print axioms Profile.lower_bound
#print axioms Profile.deficient_bound
#print axioms Rows.split_columns
#print axioms Profile.sharp
#print axioms Profile.strict_iff
#print axioms Profile.minimum_two

end Zen.ProfileRows
