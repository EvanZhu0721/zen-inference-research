import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators

/-!
# Extracting the full multilinear coefficient by a signed product

We construct a squarefree expansion on the Boolean cube. Integrating each
monomial then kills every support that omits even one zero-mass block.
The final specialization has the finite-sum interface of OuterWidth.
-/

namespace OuterCoefficient

open Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bit (b : Bool) : ℝ := if b then 1 else 0

def cornerSign (b : Bool) : ℤ := if b then 1 else -1

/-- Each false input contributes a minus sign, independently of the output. -/
def coefficient (F : (ι → Bool) → Bool) : ℤ :=
  ∑ z, (if F z then 1 else 0) * ∏ j, cornerSign (z j)

def monomial (s : Finset ι) (y : ι → Bool) : ℝ := ∏ j ∈ s, bit (y j)

/-- Coefficient on support s in the indicator of the single corner z.
At a true coordinate use t, and at a false coordinate use 1 - t. -/
def cornerWeight (z : ι → Bool) (s : Finset ι) : ℝ :=
  (∏ j ∈ s, (cornerSign (z j) : ℝ)) * ∏ j ∈ sᶜ, bit (!z j)

theorem corner_expansion (y z : ι → Bool) :
    ∑ s, cornerWeight z s * monomial s y = if y = z then 1 else 0 := by
  have affine (a b : Bool) :
      (cornerSign b : ℝ) * bit a + bit (!b) = if a = b then 1 else 0 := by
    cases a <;> cases b <;> simp [cornerSign, bit]
  calc
    _ = ∏ j, ((cornerSign (z j) : ℝ) * bit (y j) + bit (!z j)) := by
      rw [Fintype.prod_add]
      refine sum_congr rfl fun s _ => ?_
      rw [prod_mul_distrib, cornerWeight, monomial, mul_right_comm]
    _ = _ := by
      simp_rw [affine]
      rw [Fintype.prod_boole]
      exact if_congr ⟨fun h => funext h, fun h j => congrFun h j⟩ rfl rfl

/-- A real coefficient for each squarefree monomial of a real-valued table. -/
def interpolant (g : (ι → Bool) → ℝ) (s : Finset ι) : ℝ :=
  ∑ z, g z * cornerWeight z s

theorem interpolate (g : (ι → Bool) → ℝ) (y : ι → Bool) :
    ∑ s, interpolant g s * monomial s y = g y := by
  unfold interpolant
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, corner_expansion]
  simp [mul_ite]

theorem interpolant_top (F : (ι → Bool) → Bool) :
    interpolant (fun z => bit (F z)) univ = (coefficient F : ℝ) := by
  simp [interpolant, cornerWeight, coefficient, bit, Int.cast_ite, Int.cast_prod]

variable {X : Type*} [Fintype X]

def integral (μ g : X → ℝ) : ℝ := ∑ x, μ x * g x

def block (μ : X → ℝ) (f : X → Bool) : ℝ := integral μ fun x => bit (f x)

section Product

variable {A : ι → Type*} [∀ j, Fintype (A j)]
variable (η : ∀ j, A j → ℝ) (f : ∀ j, A j → Bool)

/-- Before imposing zero total mass, every unused block contributes its total. -/
theorem monomial_integral (s : Finset ι) :
    ∑ x : ∀ j, A j, (∏ j, η j (x j)) * monomial s (fun j => f j (x j)) =
      ∏ j, if j ∈ s then block (η j) (f j) else ∑ t, η j t := by
  let term (j : ι) (t : A j) := η j t * (if j ∈ s then bit (f j t) else 1)
  calc
    _ = ∏ j, ∑ t, term j t := by
      rw [Fintype.prod_sum term]
      refine sum_congr rfl fun x _ => ?_
      simp only [term, monomial, prod_mul_distrib, prod_ite_mem, univ_inter]
    _ = _ := by
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ s <;> simp [term, hj, block, integral]

/-- A zero total in each block isolates the unique full support, even when
some true-side masses vanish. -/
theorem multilinear_integral (hzero : ∀ j, ∑ t, η j t = 0) (a : Finset ι → ℝ) :
    ∑ x : ∀ j, A j, (∏ j, η j (x j)) *
        (∑ s, a s * monomial s (fun j => f j (x j))) =
      a univ * ∏ j, block (η j) (f j) := by
  calc
    _ = ∑ s, a s * ∑ x : ∀ j, A j,
        (∏ j, η j (x j)) * monomial s (fun j => f j (x j)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      simp_rw [monomial_integral]
      rw [sum_eq_single_of_mem univ (mem_univ _)]
      · simp
      · intro s _ hs
        obtain ⟨j, hj⟩ := not_forall.mp (mt eq_univ_of_forall hs)
        apply mul_eq_zero_of_right
        exact prod_eq_zero (mem_univ j) (by rw [if_neg hj, hzero j])

/-- Equation (2) for heterogeneous domains, measures and gates. -/
theorem product_identity (hzero : ∀ j, ∑ t, η j t = 0) (F : (ι → Bool) → Bool) :
    ∑ x : ∀ j, A j, (∏ j, η j (x j)) * bit (F (fun j => f j (x j))) =
      (coefficient F : ℝ) * ∏ j, block (η j) (f j) := by
  have h := multilinear_integral η f hzero (interpolant (fun z => bit (F z)))
  simp_rw [interpolate, interpolant_top] at h
  exact h

end Product

/-- The alternating functional recovers the full coefficient of *any*
squarefree expansion, by taking the two point masses -1 and +1. -/
theorem recover_top (a : Finset ι → ℝ) :
    interpolant (fun z => ∑ s, a s * monomial s z) univ = a univ := by
  let μ : Bool → ℝ := fun b => (cornerSign b : ℝ)
  have hz : ∑ b, μ b = 0 := by simp [μ, Fintype.sum_bool, cornerSign]
  have hu : block μ id = 1 := by
    simp [block, integral, Fintype.sum_bool, μ, cornerSign, bit]
  have h := multilinear_integral (A := fun _ : ι => Bool) (fun _ => μ)
    (fun _ => id) (fun _ => hz) a
  simp only [hu, prod_const_one, mul_one, id_eq] at h
  refine Eq.trans ?_ h
  simp only [interpolant, cornerWeight, compl_univ, prod_empty, mul_one]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Full coefficient in any real squarefree representation of F on the cube. -/
theorem coefficient_of_expansion (F : (ι → Bool) → Bool) (a : Finset ι → ℝ)
    (ha : ∀ z, ∑ s, a s * monomial s z = bit (F z)) :
    a univ = (coefficient F : ℝ) := by
  rw [← recover_top a, funext ha, interpolant_top]

/-- Nonvanishing is needed only for the size bound. -/
theorem one_le_abs_coefficient {F : (ι → Bool) → Bool} (hF : coefficient F ≠ 0) :
    (1 : ℤ) ≤ |coefficient F| :=
  Int.one_le_abs hF

theorem one_le_abs_cast_coefficient {F : (ι → Bool) → Bool} (hF : coefficient F ≠ 0) :
    (1 : ℝ) ≤ |(coefficient F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast one_le_abs_coefficient hF

/-! ## Identical blocks -/

variable {m : ℕ}

def tensor (m : ℕ) (μ : X → ℝ) (x : Fin m → X) : ℝ := ∏ j, μ (x j)

def composed (F : (Fin m → Bool) → Bool) (f : X → Bool) (x : Fin m → X) : ℝ :=
  bit (F (fun j => f (x j)))

/-- Same statement as OuterWidth.coefficient_identity after unfolding definitions. -/
theorem coefficient_identity {η : X → ℝ} (hzero : ∑ x, η x = 0)
    (F : (Fin m → Bool) → Bool) (f : X → Bool) :
    integral (tensor m η) (composed F f) = (coefficient F : ℝ) * block η f ^ m := by
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    product_identity (A := fun _ : Fin m => X) (fun _ => η) (fun _ => f) (fun _ => hzero) F

/-- Equation (2), with the true-side mass supplied explicitly. -/
theorem equation_two {η : X → ℝ} {u : ℝ} (F : (Fin m → Bool) → Bool) (f : X → Bool)
    (hzero : ∑ x, η x = 0) (htrue : block η f = u) :
    integral (tensor m η) (composed F f) = (coefficient F : ℝ) * u ^ m := by
  rw [coefficient_identity hzero, htrue]

theorem integral_abs_lower {η : X → ℝ} {u : ℝ} {F : (Fin m → Bool) → Bool}
    {f : X → Bool} (hzero : ∑ x, η x = 0) (htrue : block η f = u)
    (hF : coefficient F ≠ 0) :
    |u| ^ m ≤ |integral (tensor m η) (composed F f)| := by
  rw [equation_two F f hzero htrue, abs_mul, abs_pow]
  exact le_mul_of_one_le_left (pow_nonneg (abs_nonneg _) m) (one_le_abs_cast_coefficient hF)

end
end OuterCoefficient

#print axioms OuterCoefficient.corner_expansion
#print axioms OuterCoefficient.interpolate
#print axioms OuterCoefficient.interpolant_top
#print axioms OuterCoefficient.monomial_integral
#print axioms OuterCoefficient.multilinear_integral
#print axioms OuterCoefficient.product_identity
#print axioms OuterCoefficient.recover_top
#print axioms OuterCoefficient.coefficient_of_expansion
#print axioms OuterCoefficient.one_le_abs_coefficient
#print axioms OuterCoefficient.one_le_abs_cast_coefficient
#print axioms OuterCoefficient.coefficient_identity
#print axioms OuterCoefficient.equation_two
#print axioms OuterCoefficient.integral_abs_lower
