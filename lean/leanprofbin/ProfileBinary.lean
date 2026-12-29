import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Lattice

/-!
# Realizing a finite hinge profile with binary output

For the construction in (3) of `monograph/derivations/profile.md`, a row index
`j : Fin (k + 1)` counts the saturated terms. A knot index `i : Fin k` is
zero-based, so the prefix of length `j` is specified by `i.val < j.val`.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace ProfileBinary

variable {k : ℕ}

/-- The scalar data of (1). The plateau is computed from these data. -/
structure Profile (k : ℕ) where
  a : ℝ
  γ : Fin k → ℝ
  τ : Fin k → ℝ

namespace Profile

variable (p : Profile k)

def plateau : ℝ := ∑ i, p.γ i * (1 + p.τ i)

def B : ℝ := p.a + p.plateau

def hinges (t : ℝ) : ℝ := ∑ i, p.γ i * min (1 + t) (1 + p.τ i)

def h (t : ℝ) : ℝ := p.a + p.hinges t

structure Valid : Prop where
  knots : 0 < k
  weight : ∀ i, 0 < p.γ i
  location : ∀ i, 0 < p.τ i
  ordered : StrictMono p.τ
  base : 0 ≤ p.a
  budget : p.B ≤ 1

/-! ## The minimum over prefix cuts -/

/-- Count ties on the saturated side. -/
def cut (t : ℝ) : Fin (k + 1) :=
  ⟨(univ.filter fun i => p.τ i ≤ t).card, Nat.lt_succ_of_le (by
    simpa only [Fintype.card_fin] using
      (card_le_univ (univ.filter fun i => p.τ i ≤ t)))⟩

/-- The count is a cut because every sublevel set is an initial segment. -/
theorem cut_spec (order : Monotone p.τ) (t : ℝ) (i : Fin k) :
    i.val < (p.cut t).val ↔ p.τ i ≤ t := by
  let s := univ.filter fun l => p.τ l ≤ t
  change i.val < s.card ↔ _
  constructor
  · intro hi
    apply le_of_not_gt
    intro ht
    have sub : s ⊆ Iio i := by
      intro l hl
      apply mem_Iio.mpr
      apply lt_of_not_ge
      intro hil
      exact (not_le_of_gt ht) ((order hil).trans (mem_filter.mp hl).2)
    exact (not_le_of_gt hi) (by simpa only [Fin.card_Iio] using card_le_card sub)
  · intro hi
    have sub : Iic i ⊆ s := by
      intro l hl
      exact mem_filter.mpr ⟨mem_univ _, (order (mem_Iic.mp hl)).trans hi⟩
    exact Nat.succ_le_iff.mp (by simpa only [Fin.card_Iic] using card_le_card sub)

def c (j : Fin (k + 1)) : ℝ :=
  ∑ i : Fin k, if i.val < j.val then p.γ i * (1 + p.τ i) else 0

def b (j : Fin (k + 1)) : ℝ :=
  ∑ i : Fin k, if i.val < j.val then 0 else p.γ i

def r (j : Fin (k + 1)) : ℝ := p.c j + p.b j

def line (j : Fin (k + 1)) (t : ℝ) : ℝ := p.c j + p.b j * (1 + t)

theorem line_sum (j : Fin (k + 1)) (t : ℝ) :
    p.line j t = ∑ i : Fin k, p.γ i * (if i.val < j.val then 1 + p.τ i else 1 + t) := by
  unfold line c b
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hij : i.val < j.val <;> simp [hij]

/-- Each row chooses a branch of every minimum, hence bounds the sum above. -/
theorem hinges_le_line (hp : p.Valid) (j : Fin (k + 1)) (t : ℝ) :
    p.hinges t ≤ p.line j t := by
  rw [line_sum]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hp.weight i).le
  by_cases hij : i.val < j.val
  · rw [if_pos hij]
    exact min_le_right _ _
  · rw [if_neg hij]
    exact min_le_left _ _

/-- A single row attains all the termwise minima, even at a knot. -/
theorem line_cut (order : Monotone p.τ) (t : ℝ) :
    p.line (p.cut t) t = p.hinges t := by
  rw [line_sum]
  apply sum_congr rfl
  intro i _
  by_cases hit : p.τ i ≤ t
  · rw [if_pos ((p.cut_spec order t i).mpr hit), min_eq_right (add_le_add_left hit 1)]
  · rw [if_neg (mt (p.cut_spec order t i).mp hit),
        min_eq_left (add_le_add_left (le_of_not_ge hit) 1)]

theorem line_zero (j : Fin (k + 1)) : p.line j 0 = p.r j := by
  simp [line, r]

theorem b_last : p.b (Fin.last k) = 0 := by
  simp [b, Fin.isLt]

theorem line_last (t : ℝ) : p.line (Fin.last k) t = p.plateau := by
  simp [line, b_last, c, plateau, Fin.isLt]

/-- This identifies the scalar B with the value on the whole final ray. -/
theorem h_eq_B (t : ℝ) (ht : ∀ i, p.τ i ≤ t) : p.h t = p.B := by
  unfold h B hinges plateau
  congr 1
  apply sum_congr rfl
  intro i _
  rw [min_eq_right (add_le_add_left (ht i) 1)]

theorem eventual_B (hp : p.Valid) : ∃ T, 0 < T ∧ ∀ t, T ≤ t → p.h t = p.B := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ p.τ ⟨⟨0, hp.knots⟩, mem_univ _⟩
  exact ⟨p.τ i, hp.location i, fun t ht =>
    p.h_eq_B t (fun j => (hi j (mem_univ _)).trans ht)⟩

/-! ## Probabilities and positions -/

theorem r_pos (hp : p.Valid) (j : Fin (k + 1)) : 0 < p.r j := by
  rw [← line_zero]
  apply lt_of_lt_of_le _ (p.hinges_le_line hp j 0)
  apply sum_pos _ ⟨⟨0, hp.knots⟩, mem_univ _⟩
  intro i _
  exact mul_pos (hp.weight i)
    (lt_min (add_pos_of_pos_of_nonneg one_pos le_rfl) (add_pos one_pos (hp.location i)))

theorem r_le_plateau (hp : p.Valid) (j : Fin (k + 1)) : p.r j ≤ p.plateau := by
  rw [← line_zero, line_sum]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hp.weight i).le
  by_cases hij : i.val < j.val
  · rw [if_pos hij]
  · rw [if_neg hij]
    exact add_le_add_left (hp.location i).le _

/-- Moving the cut strictly increases at least the first newly saturated term. -/
theorem r_strict (hp : p.Valid) : StrictMono p.r := by
  intro j l hjl
  have hlt : j.val < l.val := hjl
  rw [← p.line_zero j, ← p.line_zero l, line_sum, line_sum]
  apply sum_lt_sum
  · intro i _
    apply mul_le_mul_of_nonneg_left _ (hp.weight i).le
    by_cases hij : i.val < j.val
    · rw [if_pos hij, if_pos (hij.trans hlt)]
    · rw [if_neg hij]
      by_cases hil : i.val < l.val
      · rw [if_pos hil]
        exact add_le_add_left (hp.location i).le _
      · rw [if_neg hil]
  · let i : Fin k := ⟨j.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ l.isLt)⟩
    refine ⟨i, mem_univ _, ?_⟩
    have hn : ¬ i.val < j.val := lt_irrefl _
    have hy : i.val < l.val := hlt
    rw [if_neg hn, if_pos hy]
    exact mul_lt_mul_of_pos_left (add_lt_add_left (hp.location i) _) (hp.weight i)

theorem b_bounds (hp : p.Valid) (j : Fin (k + 1)) : 0 ≤ p.b j ∧ p.b j ≤ p.r j := by
  constructor
  · apply sum_nonneg
    intro i _
    exact ite_nonneg le_rfl (hp.weight i).le
  · apply le_add_of_nonneg_left
    apply sum_nonneg
    intro i _
    exact ite_nonneg (mul_pos (hp.weight i) (add_pos one_pos (hp.location i))).le le_rfl

/-- The second summand is empty when B = 1 and a singleton when B < 1. -/
abbrev Row := Fin (k + 1) ⊕ Fin (if p.B < 1 then 1 else 0)

theorem row_count :
    Fintype.card p.Row = k + 1 + (if p.B < 1 then 1 else 0) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

def success : p.Row → ℝ
  | .inl j => p.r j
  | .inr _ => 1 - p.a

def θ : p.Row → ℝ
  | .inl j => p.b j / p.r j
  | .inr _ => 0

/-- `true` denotes success and `false` failure. -/
def q (i : p.Row) (y : Bool) : ℝ := if y then p.success i else 1 - p.success i

theorem plateau_le (hp : p.Valid) : p.plateau ≤ 1 - p.a :=
  le_sub_iff_add_le'.mpr hp.budget

theorem success_bounds (hp : p.Valid) (i : p.Row) :
    0 < p.success i ∧ p.success i ≤ 1 - p.a := by
  have hb := p.plateau_le hp
  cases i with
  | inl j => exact ⟨p.r_pos hp j, (p.r_le_plateau hp j).trans hb⟩
  | inr _ =>
    exact ⟨(p.r_pos hp 0).trans_le ((p.r_le_plateau hp 0).trans hb), le_rfl⟩

theorem q_bounds (hp : p.Valid) (i : p.Row) (y : Bool) :
    0 ≤ p.q i y ∧ p.q i y ≤ 1 := by
  obtain ⟨hpos, hub⟩ := p.success_bounds hp i
  have h1 := hub.trans (sub_le_self _ hp.base)
  cases y
  · exact ⟨sub_nonneg.mpr h1, sub_le_self _ hpos.le⟩
  · exact ⟨hpos.le, h1⟩

theorem q_sum (i : p.Row) : ∑ y : Bool, p.q i y = 1 := by
  rw [Fintype.sum_bool]
  exact add_sub_cancel _ _

theorem q_pos (hp : p.Valid) (ha : 0 < p.a) (i : p.Row) (y : Bool) :
    0 < p.q i y := by
  obtain ⟨hpos, hub⟩ := p.success_bounds hp i
  cases y
  · exact ha.trans_le (le_sub_comm.mp hub)
  · exact hpos

/-- Even the two position-zero inputs when B < 1 have different laws. -/
theorem q_injective (hp : p.Valid) : Function.Injective p.q := by
  have sep (j : Fin (k + 1)) (u : Fin (if p.B < 1 then 1 else 0)) :
      p.success (.inl j) < p.success (.inr u) := by
    have hB : p.B < 1 := by
      by_contra hn
      have hu := u.isLt
      simp [hn] at hu
    exact (p.r_le_plateau hp j).trans_lt (lt_sub_iff_add_lt'.mpr hB)
  intro i i' h
  have e : p.success i = p.success i' := congrFun h true
  rcases i with j | u <;> rcases i' with l | v
  · exact congrArg Sum.inl ((p.r_strict hp).injective e)
  · exact ((sep j v).ne e).elim
  · exact ((sep l u).ne e.symm).elim
  · have hs : Subsingleton (Fin (if p.B < 1 then 1 else 0)) := by
      split <;> infer_instance
    exact congrArg Sum.inr (hs.elim u v)

theorem θ_bounds (hp : p.Valid) (i : p.Row) : 0 ≤ p.θ i ∧ p.θ i ≤ 1 := by
  cases i with
  | inl j =>
    obtain ⟨h0, hr⟩ := p.b_bounds hp j
    have hpos := p.r_pos hp j
    exact ⟨div_nonneg h0 hpos.le, (div_le_one hpos).mpr hr⟩
  | inr _ => exact ⟨le_rfl, zero_le_one⟩

theorem θ_first (hp : p.Valid) : p.θ (.inl 0) = 1 := by
  have hr : p.r 0 = p.b 0 := by simp [r, c]
  change p.b 0 / p.r 0 = 1
  rw [← hr, div_self (p.r_pos hp 0).ne']

theorem θ_last : p.θ (.inl (Fin.last k)) = 0 := by
  simp [θ, b_last]

/-! ## Lower envelopes of the two actual columns -/

def demand (i : p.Row) (y : Bool) (t : ℝ) : ℝ :=
  p.q i y * (1 + p.θ i * t)

def envelope (y : Bool) (t : ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i => p.demand i y t

theorem demand_success (hp : p.Valid) (j : Fin (k + 1)) (t : ℝ) :
    p.demand (.inl j) true t = p.line j t := by
  change p.r j * (1 + p.b j / p.r j * t) = _
  rw [mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ (p.r_pos hp j).ne']
  rw [line, mul_add, mul_one, ← add_assoc, r]

theorem demand_extra (u : Fin (if p.B < 1 then 1 else 0)) (t : ℝ) :
    p.demand (.inr u) true t = 1 - p.a ∧ p.demand (.inr u) false t = p.a := by
  simp [demand, q, success, θ]

theorem success_lower (hp : p.Valid) (i : p.Row) (t : ℝ) :
    p.hinges t ≤ p.demand i true t := by
  cases i with
  | inl j =>
    rw [p.demand_success hp]
    exact p.hinges_le_line hp j t
  | inr u =>
    rw [(p.demand_extra u t).1]
    have hlast := p.hinges_le_line hp (Fin.last k) t
    rw [line_last] at hlast
    exact hlast.trans (p.plateau_le hp)

theorem success_attained (hp : p.Valid) (t : ℝ) :
    p.demand (.inl (p.cut t)) true t = p.hinges t := by
  rw [p.demand_success hp, p.line_cut hp.ordered.monotone]

theorem q_le_demand (hp : p.Valid) (i : p.Row) (y : Bool) {t : ℝ} (ht : 0 ≤ t) :
    p.q i y ≤ p.demand i y t :=
  le_mul_of_one_le_right (p.q_bounds hp i y).1
    (le_add_of_nonneg_right (mul_nonneg (p.θ_bounds hp i).1 ht))

theorem failure_lower (hp : p.Valid) (i : p.Row) {t : ℝ} (ht : 0 ≤ t) :
    p.a ≤ p.demand i false t := by
  have hq : p.a ≤ p.q i false := le_sub_comm.mp (p.success_bounds hp i).2
  exact hq.trans (p.q_le_demand hp i false ht)

theorem failure_last (t : ℝ) :
    p.demand (.inl (Fin.last k)) false t = 1 - p.plateau := by
  rw [demand, θ_last, zero_mul, add_zero, mul_one]
  change 1 - p.r (Fin.last k) = _
  rw [← line_zero, line_last]

/-- The same position-zero witness works on the entire ray. -/
theorem failure_attained (hp : p.Valid) :
    ∃ i : p.Row, p.θ i = 0 ∧ ∀ t, p.demand i false t = p.a := by
  by_cases hB : p.B < 1
  · let u : Fin (if p.B < 1 then 1 else 0) := ⟨0, by simp [hB]⟩
    exact ⟨.inr u, rfl, fun t => (p.demand_extra u t).2⟩
  · have heq : p.B = 1 := le_antisymm hp.budget (le_of_not_gt hB)
    refine ⟨.inl (Fin.last k), p.θ_last, fun t => ?_⟩
    rw [failure_last]
    exact (eq_sub_iff_add_eq.mpr heq).symm

/-- Record both inequalities for an actual finite minimum. -/
private theorem minimum_eq {ι : Type} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (v : ℝ) (lower : ∀ i, v ≤ f i) (w : ι) (hit : f w = v) :
    univ.inf' univ_nonempty f = v := by
  apply le_antisymm
  · exact (inf'_le f (mem_univ w)).trans hit.le
  · exact le_inf' _ _ fun i _ => lower i

/-- Removing the optional row leaves exactly this failure floor. -/
theorem regular_failure (hp : p.Valid) {t : ℝ} (ht : 0 ≤ t) :
    univ.inf' univ_nonempty (fun j : Fin (k + 1) => p.demand (.inl j) false t) =
      1 - p.plateau := by
  refine minimum_eq _ _ ?_ (Fin.last k) (p.failure_last t)
  intro j
  have hq : 1 - p.plateau ≤ p.q (.inl j) false :=
    sub_le_sub_left (p.r_le_plateau hp j) 1
  exact hq.trans (p.q_le_demand hp _ _ ht)

/-- The omitted row would make a strict difference exactly when B < 1. -/
theorem extra_needed (hp : p.Valid) {t : ℝ} (ht : 0 ≤ t) :
    p.a < univ.inf' univ_nonempty (fun j : Fin (k + 1) => p.demand (.inl j) false t)
      ↔ p.B < 1 := by
  rw [p.regular_failure hp ht, lt_sub_iff_add_lt]
  rfl

theorem success_min (hp : p.Valid) (t : ℝ) : p.envelope true t = p.hinges t :=
  minimum_eq (fun i => p.demand i true t) _ (fun i => p.success_lower hp i t)
    (.inl (p.cut t)) (p.success_attained hp t)

theorem failure_min (hp : p.Valid) {t : ℝ} (ht : 0 ≤ t) :
    p.envelope false t = p.a := by
  obtain ⟨i, _, hit⟩ := p.failure_attained hp
  exact minimum_eq (fun j => p.demand j false t) _ (fun j => p.failure_lower hp j ht)
    i (hit t)

theorem total (hp : p.Valid) {t : ℝ} (ht : 0 ≤ t) :
    p.h t = ∑ y : Bool, p.envelope y t := by
  rw [Fintype.sum_bool, p.success_min hp, p.failure_min hp ht, add_comm]
  rfl

/-- Construction direction of (3). The same rows work for every real t ≥ 0. -/
theorem realize (hp : p.Valid) :
    Fintype.card p.Row = k + 1 + (if p.B < 1 then 1 else 0) ∧
    (∀ i, (∀ y, 0 ≤ p.q i y ∧ p.q i y ≤ 1) ∧ (∑ y : Bool, p.q i y) = 1) ∧
    (∀ i, 0 ≤ p.θ i ∧ p.θ i ≤ 1) ∧
    (∃ i, p.θ i = 0) ∧ (∃ i, p.θ i = 1) ∧
    (∀ t : ℝ, 0 ≤ t → p.h t = ∑ y : Bool,
      univ.inf' univ_nonempty (fun i : p.Row => p.q i y * (1 + p.θ i * t))) :=
  ⟨p.row_count, fun i => ⟨p.q_bounds hp i, p.q_sum i⟩, p.θ_bounds hp,
    ⟨.inl (Fin.last k), p.θ_last⟩, ⟨.inl 0, p.θ_first hp⟩,
    fun _ ht => p.total hp ht⟩

#print axioms realize
#print axioms success_min
#print axioms failure_min
#print axioms extra_needed
#print axioms q_pos
#print axioms q_injective
#print axioms eventual_B

end Profile
end ProfileBinary
