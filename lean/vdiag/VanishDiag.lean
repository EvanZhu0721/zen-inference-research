import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-!
# Positive exact mixtures near the boundary

The matrix entry `K i j` is the mass at outcome `i` of the component centred
at `j`. The target `ρ` is strictly positive, with no uniform lower bound.
See §4 of `monograph/derivations/vanishing.md`.
-/

noncomputable section

namespace VanishDiag

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Absolute row sums of the difference from the identity. -/
def rowError (A : Matrix ι ι ℝ) (i : ι) : ℝ :=
  ∑ j, |(A - 1) i j|

/-- Bound the perturbation of a single coordinate by the whole row. -/
theorem residual_le (A : Matrix ι ι ℝ) (v : ι → ℝ) {R : ℝ}
    (hv : ∀ j, |v j| ≤ R) (i : ι) :
    |(A *ᵥ v) i - v i| ≤ rowError A i * R := by
  have he : (A - 1) *ᵥ v = A *ᵥ v - v := by rw [sub_mulVec, one_mulVec]
  change |(A *ᵥ v - v) i| ≤ _
  rw [← he]
  calc
    |∑ j, (A - 1) i j * v j| ≤ ∑ j, |(A - 1) i j * v j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(A - 1) i j| * R := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = rowError A i * R := (Finset.sum_mul _ _ _).symm

/-- An inverse estimate without assuming invertibility. At a largest
coordinate, the perturbation can cancel at most a fraction `q` of it. -/
theorem inverse_bound {A : Matrix ι ι ℝ} {q R : ℝ} (hq : q < 1)
    (hrow : ∀ i, rowError A i ≤ q) (v : ι → ℝ)
    (hb : ∀ i, |(A *ᵥ v) i| ≤ (1 - q) * R) (i : ι) : |v i| ≤ R := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|)
    ⟨i, Finset.mem_univ i⟩
  have hmax : ∀ j, |v j| ≤ |v m| := fun j => hm j (Finset.mem_univ j)
  have hdiff : |v m| - |(A *ᵥ v) m| ≤ q * |v m| := by
    apply (abs_sub_abs_le_abs_sub _ _).trans
    rw [abs_sub_comm]
    exact (residual_le A v hmax m).trans
      (mul_le_mul_of_nonneg_right (hrow m) (abs_nonneg _))
  apply (hmax i).trans
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hq)
  linarith only [hdiff, hb m]

/-- On a finite square matrix the zero right-hand side estimate gives
injectivity, hence solvability for every right-hand side. -/
theorem bijective_of_row_error {A : Matrix ι ι ℝ} {q : ℝ} (hq : q < 1)
    (hrow : ∀ i, rowError A i ≤ q) : Function.Bijective A.mulVec := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hv
    have hb : ∀ i, |(A *ᵥ v) i| ≤ (1 - q) * 0 := by simp [hv]
    funext i
    exact abs_nonpos_iff.mp (inverse_bound hq hrow v hb i)
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- Strict row bounds give a strict relative error for the constant target. -/
theorem solve_one {A : Matrix ι ι ℝ} {q : ℝ} (hq : q < 1)
    (hrow : ∀ i, rowError A i < q) :
    ∃ v : ι → ℝ, A *ᵥ v = 1 ∧ (∀ w, A *ᵥ w = 1 → w = v) ∧
      ∀ i, |v i - 1| < q / (1 - q) := by
  have hp := sub_pos.mpr hq
  have hle := fun i => (hrow i).le
  obtain ⟨hinj, hsurj⟩ := bijective_of_row_error hq hle
  obtain ⟨v, hv⟩ := hsurj 1
  refine ⟨v, hv, fun _ hw => hinj (hw.trans hv.symm), ?_⟩
  have hb : ∀ i, |(A *ᵥ v) i| ≤ (1 - q) * (1 - q)⁻¹ := by
    intro i
    rw [hv, Pi.one_apply, abs_one, mul_inv_cancel hp.ne']
  have hmax := inverse_bound hq hle v hb
  intro i
  have he := residual_le A v hmax i
  rw [hv, Pi.one_apply, abs_sub_comm] at he
  rw [div_eq_mul_inv]
  exact he.trans_lt (mul_lt_mul_of_pos_right (hrow i) (inv_pos.mpr hp))

/-- Similarity by the target diagonal, in the order D⁻¹ K D. -/
def scaled (K : Matrix ι ι ℝ) (ρ : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i => (ρ i)⁻¹) * K * diagonal ρ

/-- The reciprocal diagonal really is a two-sided inverse under full support. -/
theorem diagonal_inverse {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) :
    diagonal (fun i => (ρ i)⁻¹) * diagonal ρ = 1 ∧
    diagonal ρ * diagonal (fun i => (ρ i)⁻¹) = 1 := by
  have hl : (fun i => (ρ i)⁻¹ * ρ i) = fun _ => (1 : ℝ) :=
    funext fun i => inv_mul_cancel (hρ i).ne'
  have hr : (fun i => ρ i * (ρ i)⁻¹) = fun _ => (1 : ℝ) :=
    funext fun i => mul_inv_cancel (hρ i).ne'
  constructor
  · rw [diagonal_mul_diagonal, hl, diagonal_one]
  · rw [diagonal_mul_diagonal, hr, diagonal_one]

/-- Transform the actual equation, including its right-hand side. -/
theorem scaled_equation (K : Matrix ι ι ℝ) {ρ : ι → ℝ}
    (hρ : ∀ i, 0 < ρ i) (α : ι → ℝ) :
    scaled K ρ *ᵥ (α / ρ) = 1 ↔ K *ᵥ α = ρ := by
  have hv : diagonal ρ *ᵥ (α / ρ) = α := by
    funext i
    rw [mulVec_diagonal, Pi.div_apply, mul_div_cancel₀ _ (hρ i).ne']
  rw [scaled, ← mulVec_mulVec, hv, ← mulVec_mulVec]
  simp only [Function.funext_iff]
  apply forall_congr'
  intro i
  rw [mulVec_diagonal, Pi.one_apply, inv_mul_eq_iff_eq_mul₀ (hρ i).ne', mul_one]

/-- Column sums alone preserve mass, also for rectangular matrices
and signed inputs. -/
theorem total_mulVec {κ : Type*} [Fintype κ] {K : Matrix ι κ ℝ}
    (hcol : ∀ j, ∑ i, K i j = 1) (α : κ → ℝ) :
    ∑ i, (K *ᵥ α) i = ∑ j, α j := by
  change ∑ i, ∑ j, K i j * α j = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, hcol, one_mul]

/-- Strict relative control on each entry gives positivity and controls
the mass assigned to any set of centres, in particular the bad set. -/
theorem mass_bounds {α ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hrel : ∀ i, |α i / ρ i - 1| < 1 / 2) :
    (∀ i, 0 < α i) ∧ ∀ s : Finset ι, ∑ i ∈ s, α i ≤ (3 / 2) * ∑ i ∈ s, ρ i := by
  constructor
  · intro i
    have h : 0 < α i / ρ i := by linarith only [(abs_lt.mp (hrel i)).1]
    exact (div_pos_iff_of_pos_right (hρ i)).mp h
  · intro s
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply (div_le_iff (hρ i)).mp
    linarith only [(abs_lt.mp (hrel i)).2]

/-- The §4 inverse step. Uniqueness ranges over *all* real solutions.
No sign condition on K is needed for this implication. -/
theorem positive_mixture {K : Matrix ι ι ℝ} {ρ : ι → ℝ}
    (hρ : ∀ i, 0 < ρ i) (htotal : ∑ i, ρ i = 1)
    (hcol : ∀ j, ∑ i, K i j = 1)
    (hrow : ∀ i, rowError (scaled K ρ) i < 1 / 3) :
    ∃ α : ι → ℝ, K *ᵥ α = ρ ∧ (∀ β, K *ᵥ β = ρ → β = α) ∧
      (∀ i, 0 < α i) ∧ ∑ i, α i = 1 ∧ (∀ i, |α i / ρ i - 1| < 1 / 2) ∧
      ∀ s : Finset ι, ∑ i ∈ s, α i ≤ (3 / 2) * ∑ i ∈ s, ρ i := by
  obtain ⟨v, hv, hu, he⟩ := solve_one (by norm_num : (1 : ℝ) / 3 < 1) hrow
  rw [show (1 : ℝ) / 3 / (1 - 1 / 3) = 1 / 2 by norm_num] at he
  let α := v * ρ
  have hratio : α / ρ = v := by
    funext i
    exact mul_div_cancel_right₀ (v i) (hρ i).ne'
  have hsolve : K *ᵥ α = ρ := (scaled_equation K hρ α).mp (by rw [hratio, hv])
  have hrel : ∀ i, |α i / ρ i - 1| < 1 / 2 := by
    intro i
    change |(α / ρ) i - 1| < 1 / 2
    rw [hratio]
    exact he i
  obtain ⟨hpos, hmass⟩ := mass_bounds hρ hrel
  refine ⟨α, hsolve, ?_, hpos, ?_, hrel, hmass⟩
  · intro β hβ
    have h := hu (β / ρ) ((scaled_equation K hρ β).mpr hβ)
    funext i
    exact (div_eq_iff (hρ i).ne').mp (congrFun h i)
  · rw [← total_mulVec hcol, hsolve, htotal]

/-- The denominator belongs to the outcome, the numerator weight to the centre. -/
theorem scaled_apply (K : Matrix ι ι ℝ) (ρ : ι → ℝ) (i j : ι) :
    scaled K ρ i j = K i j / ρ i * ρ j := by
  rw [scaled, mul_diagonal, diagonal_mul, div_eq_mul_inv, mul_comm (K i j)]

/-- A column probability kernel with diagonal loss at most `d` and leakage
at most `η * s i` into outcome `i`. In §4 take `s i = ε` on B and `1`
elsewhere. The common factor `s i` cancels against the target lower bound. -/
theorem scaled_row_le {K : Matrix ι ι ℝ} {ρ s : ι → ℝ} {c η d : ℝ}
    (hρ : ∀ i, 0 < ρ i) (htotal : ∑ i, ρ i = 1)
    (hK : ∀ i j, 0 ≤ K i j) (hcol : ∀ j, ∑ i, K i j = 1)
    (hc : 0 < c) (hbase : ∀ i, c * s i ≤ ρ i) (hη : 0 ≤ η)
    (hdiag : ∀ i, 1 - d ≤ K i i)
    (hoff : ∀ i j, i ≠ j → K i j ≤ η * s i) (i : ι) :
    rowError (scaled K ρ) i ≤ d + η / c := by
  have hr : 0 ≤ η / c := div_nonneg hη hc.le
  calc
    rowError (scaled K ρ) i ≤ ∑ j, ((1 : Matrix ι ι ℝ) i j * d + η / c * ρ j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.sub_apply, scaled_apply]
      by_cases hij : i = j
      · subst j
        have hii : K i i ≤ 1 := calc
          K i i ≤ ∑ k, K k i :=
            Finset.single_le_sum (fun k _ => hK k i) (Finset.mem_univ i)
          _ = 1 := hcol i
        rw [one_apply_eq, one_mul, div_mul_cancel₀ _ (hρ i).ne',
          abs_of_nonpos (sub_nonpos.mpr hii)]
        linarith only [hdiag i, mul_nonneg hr (hρ i).le]
      · rw [one_apply_ne hij, zero_mul, zero_add, sub_zero,
          abs_of_nonneg (mul_nonneg (div_nonneg (hK i j) (hρ i).le) (hρ j).le)]
        apply mul_le_mul_of_nonneg_right _ (hρ j).le
        apply (div_le_iff (hρ i)).mpr
        calc
          K i j ≤ η * s i := hoff i j hij
          _ = η / c * (c * s i) := by rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
          _ ≤ η / c * ρ i := mul_le_mul_of_nonneg_left (hbase i) hr
    _ = d + η / c := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htotal, mul_one]
      simp [Matrix.one_apply]

/-- One sufficient margin, chosen independently of ε. Sharpness of the
margin is irrelevant to the bounded additive cost in §4. -/
theorem margin_suffices (n : ℕ) {c h : ℝ}
    (hh : 3 * ((n : ℝ) + 1 / c) ≤ h) :
    n * Real.exp (-h) + Real.exp (-h) / c < 1 / 3 := by
  have hx : 3 * ((n : ℝ) + 1 / c) < Real.exp h := by
    linarith only [hh, Real.add_one_le_exp h]
  calc
    _ = ((n : ℝ) + 1 / c) / Real.exp h := by
      rw [Real.exp_neg]
      simp only [div_eq_mul_inv]
      ring
    _ < 1 / 3 := (div_lt_iff (Real.exp_pos h)).mpr (by linarith only [hx])

/-- Apply the inverse result directly to the two scales of §4. The bound
for cheaper good outcomes is only needed in the separate cost argument. -/
theorem mixture_of_column_bounds {K : Matrix ι ι ℝ} {ρ : ι → ℝ}
    (B : Finset ι) (n : ℕ) {c ε h : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hh : 3 * ((n : ℝ) + 1 / c) ≤ h)
    (hbase : ∀ i, c * (if i ∈ B then ε else 1) ≤ ρ i)
    (htotal : ∑ i, ρ i = 1)
    (hK : ∀ i j, 0 ≤ K i j) (hcol : ∀ j, ∑ i, K i j = 1)
    (hdiag : ∀ i, 1 - n * Real.exp (-h) ≤ K i i)
    (hoff : ∀ i j, i ≠ j → K i j ≤ Real.exp (-h) * (if i ∈ B then ε else 1)) :
    ∃ α : ι → ℝ, K *ᵥ α = ρ ∧ (∀ β, K *ᵥ β = ρ → β = α) ∧
      (∀ i, 0 < α i) ∧ ∑ i, α i = 1 ∧ (∀ i, |α i / ρ i - 1| < 1 / 2) ∧
      ∑ i ∈ B, α i ≤ (3 / 2) * ∑ i ∈ B, ρ i := by
  have hρ : ∀ i, 0 < ρ i := by
    intro i
    apply lt_of_lt_of_le _ (hbase i)
    apply mul_pos hc
    split
    · exact hε
    · exact one_pos
  have hrow : ∀ i, rowError (scaled K ρ) i < 1 / 3 := by
    intro i
    apply lt_of_le_of_lt _ (margin_suffices n hh)
    exact scaled_row_le (s := fun k => if k ∈ B then ε else 1)
      hρ htotal hK hcol hc hbase (Real.exp_pos _).le hdiag hoff i
  obtain ⟨α, heq, hu, hp, hm, he, hs⟩ := positive_mixture hρ htotal hcol hrow
  exact ⟨α, heq, hu, hp, hm, he, hs B⟩

/-- Arbitrarily small *unscaled* error does not suffice. A binary symmetric
channel with crossover t puts at least t on true for every probability
mixture, whereas the target puts only t/2 there. Both have full support. -/
theorem unscaled_failure {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : Matrix Bool Bool ℝ) (ρ : Bool → ℝ),
      (∀ i j, 0 < K i j) ∧ (∀ j, ∑ i, K i j = 1) ∧ (∀ i, rowError K i < δ) ∧
      (∀ i, 0 < ρ i) ∧ ∑ i, ρ i = 1 ∧
      ¬ ∃ α : Bool → ℝ, (∀ i, 0 ≤ α i) ∧ K *ᵥ α = ρ := by
  let t := min (δ / 4) (1 / 4)
  have ht : 0 < t := lt_min (by linarith only [hδ]) (by norm_num)
  have hu : t ≤ 1 / 4 := min_le_right _ _
  have he : t + t < δ := by
    have h : t ≤ δ / 4 := min_le_left _ _
    linarith only [h, hδ]
  let K : Matrix Bool Bool ℝ := fun i j => if i = j then 1 - t else t
  let ρ : Bool → ℝ := fun i => if i then t / 2 else 1 - t / 2
  have hcol : ∀ j, ∑ i, K i j = 1 := by
    intro j
    cases j <;> simp [Fintype.sum_bool, K]
  have htotal : ∑ i, ρ i = 1 := by
    simp [Fintype.sum_bool, ρ]
  refine ⟨K, ρ, ?_, hcol, ?_, ?_, htotal, ?_⟩
  · intro i j
    dsimp [K]
    split <;> linarith only [ht, hu]
  · have hd : |1 - t - 1| = t := by
      rw [show 1 - t - 1 = -t by ring, abs_neg, abs_of_pos ht]
    intro i
    cases i <;> simp [rowError, Fintype.sum_bool, one_apply, K, hd, abs_of_pos ht, he]
  · intro i
    cases i <;> simp [ρ] <;> linarith only [ht, hu]
  · rintro ⟨α, hα, heq⟩
    have hm : ∑ j, α j = 1 := by rw [← total_mulVec hcol, heq, htotal]
    have hl : ∀ j, t ≤ K true j := by
      intro j
      dsimp [K]
      split <;> linarith only [hu]
    have hbad : t ≤ ρ true := calc
      t = t * ∑ j, α j := by rw [hm, mul_one]
      _ = ∑ j, t * α j := Finset.mul_sum _ _ _
      _ ≤ ∑ j, K true j * α j := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hl j) (hα j)
      _ = ρ true := congrFun heq true
    change t ≤ t / 2 at hbad
    linarith only [ht, hbad]

end VanishDiag

#print axioms VanishDiag.residual_le
#print axioms VanishDiag.inverse_bound
#print axioms VanishDiag.bijective_of_row_error
#print axioms VanishDiag.solve_one
#print axioms VanishDiag.diagonal_inverse
#print axioms VanishDiag.scaled_equation
#print axioms VanishDiag.total_mulVec
#print axioms VanishDiag.mass_bounds
#print axioms VanishDiag.positive_mixture
#print axioms VanishDiag.scaled_apply
#print axioms VanishDiag.scaled_row_le
#print axioms VanishDiag.margin_suffices
#print axioms VanishDiag.mixture_of_column_bounds
#print axioms VanishDiag.unscaled_failure
