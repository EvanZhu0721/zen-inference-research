import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite alternative for real inequalities with unrestricted variables

Fourier–Motzkin elimination keeps each derived row as a vector of weights on
the original rows. The row index type therefore stays fixed throughout.
-/

open Finset

namespace Matched

/-- Recover one coordinate from all zero rows and lower/upper comparisons.
A negative coefficient yields a lower bound. A positive one yields an upper bound. -/
private theorem coneAlt_scalar {ι : Type} (T : Finset ι) (a d : ι → ℝ)
    (hz : ∀ i ∈ T, a i = 0 → 0 ≤ d i)
    (hp : ∀ i ∈ T, a i < 0 → ∀ j ∈ T, 0 < a j → a i * d j ≤ a j * d i) :
    ∃ t : ℝ, ∀ i ∈ T, a i * t ≤ d i := by
  let L := T.filter (fun i => a i < 0)
  let U := T.filter (fun i => 0 < a i)
  let q := fun i => d i / a i
  have bounds : ∃ t : ℝ, (∀ i ∈ L, q i ≤ t) ∧ ∀ j ∈ U, t ≤ q j := by
    by_cases hL : L.Nonempty
    · obtain ⟨i, hi, hmax⟩ := exists_max_image L q hL
      obtain ⟨hiT, hi'⟩ := mem_filter.mp hi
      refine ⟨q i, hmax, ?_⟩
      intro j hj
      obtain ⟨hjT, hj'⟩ := mem_filter.mp hj
      change d i / a i ≤ d j / a j
      rw [div_le_iff_of_neg' hi', ← mul_div_assoc, div_le_iff hj', mul_comm (d i)]
      exact hp i hiT hi' j hjT hj'
    · have vacuous (t : ℝ) : ∀ i ∈ L, q i ≤ t := fun i hi => (hL ⟨i, hi⟩).elim
      by_cases hU : U.Nonempty
      · obtain ⟨j, _, hmin⟩ := exists_min_image U q hU
        exact ⟨q j, vacuous _, hmin⟩
      · exact ⟨0, vacuous _, fun j hj => (hU ⟨j, hj⟩).elim⟩
  obtain ⟨t, hlo, hhi⟩ := bounds
  refine ⟨t, ?_⟩
  intro i hi
  rcases lt_trichotomy (a i) 0 with hn | he | hpos
  · exact (div_le_iff_of_neg' hn).mp (hlo i (mem_filter.mpr ⟨hi, hn⟩))
  · rw [he, zero_mul]
    exact hz i hi he
  · exact (le_div_iff' hpos).mp (hhi i (mem_filter.mpr ⟨hi, hpos⟩))

variable {V R : Type} [Fintype V] [Fintype R]

/-- Evaluate a derived row on any column, including a column of residuals. -/
private theorem coneAlt_mix (p q : ℝ) (i j f : R → ℝ) :
    (∑ r, (p * i r - q * j r) * f r) =
      p * (∑ r, i r * f r) - q * (∑ r, j r * f r) := by
  simp only [sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

/-- Adding t to one coordinate changes the weighted slack by exactly −a t. -/
private theorem coneAlt_shift [DecidableEq V] (A : R → V → ℝ) (b : R → ℝ)
    (x : V → ℝ) (v : V) (t : ℝ) (y : R → ℝ) :
    (∑ r, y r * (b r - ∑ w, A r w * (x w + if w = v then t else 0))) =
      (∑ r, y r * (b r - ∑ w, A r w * x w)) - (∑ r, y r * A r v) * t := by
  have shift (r : R) :
      (∑ w, A r w * (x w + if w = v then t else 0)) =
        (∑ w, A r w * x w) + A r v * t := by
    simp [mul_add, sum_add_distrib, mul_ite]
  simp only [shift, ← sub_sub, mul_sub, sum_sub_distrib, sum_mul, mul_assoc]

/-- S contains the remaining coordinates. T is any finite family of nonnegative
weights whose weighted rows vanish outside S. We satisfy all rows in T at once. -/
private theorem coneAlt_eliminate (A : R → V → ℝ) (b : R → ℝ)
    (hd : ∀ y : R → ℝ, (∀ r, 0 ≤ y r) →
      (∀ v, (∑ r, y r * A r v) = 0) → 0 ≤ ∑ r, y r * b r)
    (S : Finset V) (T : Finset (R → ℝ))
    (hT : ∀ y ∈ T, (∀ r, 0 ≤ y r) ∧ ∀ w ∉ S, (∑ r, y r * A r w) = 0) :
    ∃ x : V → ℝ, ∀ y ∈ T, 0 ≤ ∑ r, y r * (b r - ∑ w, A r w * x w) := by
  classical
  induction S using Finset.induction_on generalizing T with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    intro y hy
    obtain ⟨hn, hzero⟩ := hT y hy
    simpa using hd y hn (fun w => hzero w (by simp))
  | @insert v S _ ih =>
    let a := fun y : R → ℝ => ∑ r, y r * A r v
    let mix := fun ij : (R → ℝ) × (R → ℝ) =>
      fun r => a ij.2 * ij.1 r - a ij.1 * ij.2 r
    let pairs := (T.filter fun i => a i < 0) ×ˢ (T.filter fun j => 0 < a j)
    let U := (T.filter fun y => a y = 0) ∪ pairs.image mix
    -- Keep the zero rows and cross every lower bound with every upper bound.
    have hU : ∀ y ∈ U, (∀ r, 0 ≤ y r) ∧ ∀ w ∉ S, (∑ r, y r * A r w) = 0 := by
      intro y hy
      rcases mem_union.mp hy with hz | hp
      · obtain ⟨hyT, he⟩ := mem_filter.mp hz
        obtain ⟨hn, hzero⟩ := hT y hyT
        refine ⟨hn, ?_⟩
        intro w hw
        by_cases heq : w = v
        · subst w
          exact he
        exact hzero w (by simp [heq, hw])
      · obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hp
        obtain ⟨hi, hj⟩ := mem_product.mp hij
        obtain ⟨hiT, hneg⟩ := mem_filter.mp hi
        obtain ⟨hjT, hpos⟩ := mem_filter.mp hj
        obtain ⟨hin, hiz⟩ := hT i hiT
        obtain ⟨hjn, hjz⟩ := hT j hjT
        constructor
        · intro r
          exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hneg.le (hjn r)).trans
            (mul_nonneg hpos.le (hin r)))
        · intro w hw
          dsimp only [mix]
          rw [coneAlt_mix (a j) (a i) i j (fun r => A r w)]
          by_cases heq : w = v
          · subst w
            exact sub_eq_zero.mpr (mul_comm (a j) (a i))
          have hold : w ∉ insert v S := by simp [heq, hw]
          rw [hiz w hold, hjz w hold, mul_zero, mul_zero, sub_zero]
    obtain ⟨x, hx⟩ := ih U hU
    -- The projected rows give precisely the comparisons for the residual bounds.
    let f := fun r => b r - ∑ w, A r w * x w
    let d := fun y : R → ℝ => ∑ r, y r * f r
    have hz : ∀ y ∈ T, a y = 0 → 0 ≤ d y :=
      fun y hy he => hx y (mem_union_left _ (mem_filter.mpr ⟨hy, he⟩))
    have hp : ∀ i ∈ T, a i < 0 → ∀ j ∈ T, 0 < a j → a i * d j ≤ a j * d i := by
      intro i hi hneg j hj hpos
      have hij : (i, j) ∈ pairs :=
        mem_product.mpr ⟨mem_filter.mpr ⟨hi, hneg⟩, mem_filter.mpr ⟨hj, hpos⟩⟩
      have hm := hx (mix (i, j)) (mem_union_right _ (mem_image_of_mem mix hij))
      change 0 ≤ ∑ r, (a j * i r - a i * j r) * f r at hm
      rw [coneAlt_mix, sub_nonneg] at hm
      exact hm
    obtain ⟨t, ht⟩ := coneAlt_scalar T a d hz hp
    refine ⟨fun w => x w + if w = v then t else 0, ?_⟩
    intro y hy
    rw [coneAlt_shift, sub_nonneg]
    exact ht y hy

private theorem coneAlt_weighted (A : R → V → ℝ) (b : R → ℝ) (x : V → ℝ)
    (hx : ∀ r, (∑ v, A r v * x v) ≤ b r) (y : R → ℝ) (hy : ∀ r, 0 ≤ y r) :
    (∑ v, (∑ r, y r * A r v) * x v) ≤ ∑ r, y r * b r := by
  calc
    _ = ∑ r, y r * (∑ v, A r v * x v) := by
      simp only [sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    _ ≤ ∑ r, y r * b r := sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hx r) (hy r)

/-- Finite Farkas alternative. Variables are unrestricted, inequalities are
weak, and either index type may be empty. -/
theorem cone_alt (A : R → V → ℝ) (b : R → ℝ) :
    (∃ x : V → ℝ, ∀ r, (∑ v, A r v * x v) ≤ b r) ↔
    ∀ y : R → ℝ, (∀ r, 0 ≤ y r) →
      (∀ v, (∑ r, y r * A r v) = 0) → 0 ≤ ∑ r, y r * b r := by
  constructor
  · rintro ⟨x, hx⟩ y hy hA
    simpa [hA] using coneAlt_weighted A b x hx y hy
  · classical
    intro hd
    -- Unit weights recover exactly the original constraints.
    let e := fun i r : R => if r = i then (1 : ℝ) else 0
    have hT : ∀ y ∈ univ.image e, (∀ r, 0 ≤ y r) ∧
        ∀ w ∉ (univ : Finset V), (∑ r, y r * A r w) = 0 := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      constructor
      · intro r
        by_cases h : r = i <;> simp [e, h]
      · intro w hw
        exact (hw (mem_univ w)).elim
    obtain ⟨x, hx⟩ := coneAlt_eliminate A b hd univ (univ.image e) hT
    refine ⟨x, ?_⟩
    intro i
    have hi := hx (e i) (mem_image_of_mem e (mem_univ i))
    simpa [e, ite_mul, sub_nonneg] using hi

/-- On a feasible system, reaching a given objective value is equivalent to
every nonnegative representation of the objective costing at least that much.
The additional row at `none` imposes the lower bound on the objective. -/
theorem coneAlt_threshold (A : R → V → ℝ) (b : R → ℝ) (g : V → ℝ) (t : ℝ)
    (hbase : ∃ x : V → ℝ, ∀ r, (∑ v, A r v * x v) ≤ b r) :
    (∃ x : V → ℝ, (∀ r, (∑ v, A r v * x v) ≤ b r) ∧ t ≤ ∑ v, g v * x v) ↔
    ∀ y : R → ℝ, (∀ r, 0 ≤ y r) →
      (∀ v, (∑ r, y r * A r v) = g v) → t ≤ ∑ r, y r * b r := by
  constructor
  · rintro ⟨x, hx, ht⟩ y hy hA
    apply ht.trans
    simpa only [hA] using coneAlt_weighted A b x hx y hy
  · intro hd
    let B : Option R → V → ℝ := fun i => i.elim (fun v => -g v) A
    let d : Option R → ℝ := fun i => i.elim (-t) b
    suffices h : ∃ x : V → ℝ, ∀ i, (∑ v, B i v * x v) ≤ d i by
      obtain ⟨x, hx⟩ := h
      refine ⟨x, fun r => hx (some r), ?_⟩
      simpa [B, d, Option.elim, neg_mul, sum_neg_distrib] using hx none
    apply (cone_alt B d).mpr
    intro w hw hB
    let y := fun r => w (some r)
    have hy (r : R) : 0 ≤ y r := hw (some r)
    have hA (v : V) : (∑ r, y r * A r v) = w none * g v := by
      have h := hB v
      rw [Fintype.sum_option] at h
      change w none * -g v + (∑ r, y r * A r v) = 0 at h
      rw [mul_neg, add_comm, ← sub_eq_add_neg, sub_eq_zero] at h
      exact h
    rw [Fintype.sum_option]
    change 0 ≤ w none * -t + ∑ r, y r * b r
    rw [mul_neg, add_comm, ← sub_eq_add_neg, sub_nonneg]
    rcases (hw none).eq_or_lt with hz | hp
    · -- This certificate ignores the objective row.
      rw [← hz, zero_mul]
      apply (cone_alt A b).mp hbase y hy
      intro v
      rw [hA, ← hz, zero_mul]
    · -- A positive objective weight can be normalized to one.
      have hn (v : V) : (∑ r, y r / w none * A r v) = g v := by
        simp only [div_mul_eq_mul_div₀, ← sum_div, hA]
        exact mul_div_cancel_left₀ _ hp.ne'
      have h := hd (fun r => y r / w none) (fun r => div_nonneg (hy r) hp.le) hn
      simp only [div_mul_eq_mul_div₀, ← sum_div] at h
      exact (le_div_iff' hp).mp h

/-- Without base feasibility the normalized test can pass for every threshold.
The two rows force lo ≤ x true ≤ hi, while the objective uses only x false.
Adding the rows with equal weights detects the contradiction. -/
private theorem coneAlt_zeroWeight (lo hi t : ℝ) (h : hi < lo) :
    let A := fun r v : Bool => if v then (if r then (1 : ℝ) else -1) else 0
    let b := fun r : Bool => if r then hi else -lo
    let g := fun v : Bool => if v then (0 : ℝ) else 1
    (∀ y : Bool → ℝ, (∀ r, 0 ≤ y r) →
      (∀ v, (∑ r, y r * A r v) = g v) → t ≤ ∑ r, y r * b r) ∧
    ¬ (∃ x : Bool → ℝ, ∀ r, (∑ v, A r v * x v) ≤ b r) := by
  intro A b g
  constructor
  · intro y _ hA
    have hfalse := hA false
    simp [A, g] at hfalse
  · intro hx
    have hz : ∀ v, (∑ r, (1 : ℝ) * A r v) = 0 := by
      intro v
      cases v <;> simp [A, Fintype.sum_bool]
    have hb := (cone_alt A b).mp hx (fun _ => 1) (fun _ => zero_le_one) hz
    apply not_le_of_gt h
    simpa [b, Fintype.sum_bool, ← sub_eq_add_neg, sub_nonneg] using hb

#print axioms coneAlt_zeroWeight

end Matched

#print axioms Matched.cone_alt
#print axioms Matched.coneAlt_threshold
