import Unread

/-!
# One step of joint pricing

For a fixed child, pairing the two coefficients with its two masses restores
the full row mass. This identity is polynomial, including at zero masses.
Only the last theorem needs a mask.
-/

namespace Unread
open Finset

variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
variable {w : Law I} {μ : Law Q} {K : Mask Q → V}
variable {D : (I → V) → V} {F G : Price} {t s : ℝ}

private theorem coef_nonneg (hw : Probability w) {m : I → V} (hm : ∀ i, NN (m i))
    (b : Bool) (i : I) : NN (coef w m b i) := by
  intro a
  unfold coef
  refine sum_nonneg fun y _ => ?_
  split
  · exact mul_nonneg (hw.nn b y) (prod_nonneg fun j _ => hm j (y j))
  · exact le_rfl

-- Each assignment contributes to exactly one of the two coefficient sums.
private theorem coef_mass (w : Law I) (m : I → V) (b : Bool) (i : I) :
    inner (coef w m b i) (m i) = rowMass w m b := by
  unfold inner coef rowMass
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← prod_erase_mul univ (fun j => m j (y j)) (mem_univ i), ← mul_assoc]
  cases ha : y i <;> simp [ha]

private theorem scaled_mass (w : Law I) (m : I → V) (b : Bool) (i : I) (r : ℝ) :
    inner (coef w m b i) (fun a => r * m i a) = r * rowMass w m b := by
  rw [← coef_mass w m b i]
  unfold inner
  ring

private theorem inner_sub (c x y : V) :
    inner c (fun a => x a - y a) = inner c x - inner c y := by
  unfold inner
  ring

private theorem inner_mono {c x y : V} (hc : NN c) (h : ∀ b, x b ≤ y b) :
    inner c x ≤ inner c y :=
  add_le_add (mul_le_mul_of_nonneg_left (h false) (hc false))
    (mul_le_mul_of_nonneg_left (h true) (hc true))

/-- The child bounds can be tested at each row's coefficients. Subtract the
local correction once, then apply the joint parent bound to both rows. -/
theorem net_bound (h : Step w D F G t s) (m k : I → V) (u : I → ℝ)
    (hm : ∀ i, NN (m i))
    (hf : ∀ i, Fits F (m i) (fun b => u i * m i b - k i b)) :
    Fits G (rowMass w m) (fun b => (∑ i, u i) * rowMass w m b -
      ((∑ i, inner (coef w m b i) (k i)) + D m b)) := by
  have bound (b : Bool) :
      (∑ i, u i) * rowMass w m b - ((∑ i, inner (coef w m b i) (k i)) + D m b)
        ≤ net w F D m b := by
    unfold net
    rw [sub_add_eq_sub_sub, sum_mul, ← sum_sub_distrib]
    apply sub_le_sub_right
    refine sum_le_sum fun i _ => ?_
    rw [← scaled_mass w m b i, ← inner_sub]
    exact hf i _ (coef_nonneg h.prob hm b i)
  intro c hc
  exact (inner_mono hc bound).trans (h.fits m hm c hc)

/-- With unit masses every child contributes its full correction, once. -/
theorem initial_net (h : Step w D F G t s) (n : ℝ) (b : Bool) :
    (∑ i, inner (coef w (fun _ _ => 1) b i) (fun _ => n-t)) + D (fun _ _ => 1) b =
      (Fintype.card I : ℝ)*n - s := by
  have one (i : I) :
      inner (coef w (fun _ _ => 1) b i) (fun _ => n-t) = n-t := by
    simpa [rowMass, h.prob.total] using scaled_mass w (fun _ _ => 1) b i (n-t)
  simp_rw [one]
  rw [sum_const, card_univ, nsmul_eq_mul, h.initial b]
  ring

private theorem mass_nonneg (hμ : Probability μ) (M : Mask Q) : NN (mass μ M) := by
  intro a
  unfold mass M3Paid.mass
  refine sum_nonneg fun x _ => ?_
  split
  · exact hμ.nn a x
  · exact le_rfl

/-- Nonnegativity of the correction requires separate sign hypotheses.
The local correction is evaluated only on nonnegative masses. -/
theorem liftK_nonneg (hw : Probability w) (hμ : Probability μ) (hK : Componentwise K)
    (hD : ∀ m, (∀ i, NN (m i)) → NN (D m)) : Componentwise (liftK w μ K D) := by
  intro M b
  have hm (i : I) : NN (parts μ M i) := mass_nonneg hμ (restrictTo M i)
  unfold liftK
  refine add_nonneg (sum_nonneg fun i _ => ?_) (hD _ hm b)
  have hc := coef_nonneg hw hm b i
  exact add_nonneg
    (mul_nonneg (hc false) (hK (restrictTo M i) false))
    (mul_nonneg (hc true) (hK (restrictTo M i) true))

-- A unary identity gate whose parent price swaps the two masses.
-- The local correction is zero on the full row and additive under splits,
-- yet the consistent mask fixing the bit to true has negative correction.
private theorem step_allows_signed_correction :
    let d : (Unit → V) → V := fun m b => m () b - m () (!b)
    let g : Price := fun c m => inner c (fun b => m (!b))
    Certificate bitLaw (zeroK Unit) inner 1 ∧ Componentwise (zeroK Unit) ∧
      Step bitLaw d inner g 1 1 ∧ LinearStep d ∧
      liftK bitLaw bitLaw (zeroK Unit) d (fun _ a => a) false = -1 := by
  intro d g
  have pick (b : Bool) (f : Bits Unit → ℝ) :
      (∑ x, bitLaw b x * f x) = f (fun _ => b) := by
    rw [sum_eq_single (fun _ => b)]
    · simp [bitLaw]
    · intro x _ h
      have hx : x () ≠ b := fun he => h (funext fun | () => he)
      simp [bitLaw, hx]
    · simp
  have hw : Probability bitLaw := by
    constructor
    · intro b x
      unfold bitLaw
      split <;> norm_num
    · intro b
      simpa using pick b (fun _ => 1)
  have row (m : Unit → V) (b : Bool) : rowMass bitLaw m b = m () b := by
    unfold rowMass
    rw [pick]
    simp
  have linear : LinearStep d := by
    intro m l r i h b
    cases i
    exact (sub_add_sub_comm _ _ _ _).trans (congrArg₂ (· - ·) (h.change b) (h.change (!b)))
  have child : Certificate bitLaw (zeroK Unit) inner 1 := by
    refine ⟨hw, by simp [zeroK], by simp [Decreases, zeroK], ?_⟩
    intro M c hc
    have hfree : free M ≤ 1 := by
      simp only [free, Fintype.sum_unique]
      split <;> norm_num
    apply inner_mono hc
    intro b
    simpa [credit, zeroK] using mul_le_mul_of_nonneg_right hfree (mass_nonneg hw M b)
  have step : Step bitLaw d inner g 1 1 := by
    refine ⟨hw, by simp [d], fun m l r i h b => (linear m l r i h b).le, ?_⟩
    intro m _ c _
    apply le_of_eq
    apply congrArg (inner c)
    funext b
    simp [net, coef_mass, row, d]
  refine ⟨child, fun _ _ => le_rfl, step, linear, ?_⟩
  have fixed (b : Bool) :
      parts bitLaw (fun _ a => a) () b = if b then 1 else 0 := by
    simpa [parts, mass, M3Paid.mass, inside, restrictTo, mul_ite] using
      pick b (fun x => if x () then 1 else 0)
  norm_num [liftK, inner, zeroK, d, fixed]

#print axioms net_bound
#print axioms initial_net
#print axioms liftK_nonneg
#print axioms step_allows_signed_correction

end Unread
