import BDRWalk

/-! Add a single conditional Bernoulli draw. This serves both the count coin
and the final sign, leaving every statistic of the original outcome unchanged. -/
noncomputable section
open FCSum Finset
namespace BDRat

variable {Ω : Type*} [Fintype Ω] {P : Law Ω} {r : Ω → ℝ}

def InUnit (r : Ω → ℝ) : Prop := ∀ w, 0 ≤ r w ∧ r w ≤ 1

def flipLaw (P : Law Ω) (r : Ω → ℝ) (hr : InUnit r) : Law (Ω × Bool) where
  mass t := P.mass t.1 * bit (r t.1) t.2
  nonneg t := mul_nonneg (P.nonneg t.1) (bit_nonneg (hr t.1) t.2)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, bit_sum, mul_one, P.total]

theorem flip_lift (P : Law Ω) (hr : InUnit r) (f : Ω → ℝ) :
    (flipLaw P r hr).E (fun t => f t.1) = P.E f := by
  simp only [Law.E, Fintype.sum_prod_type, ← sum_mul, flipLaw, ← mul_sum, bit_sum, mul_one]

theorem flip_probability (P : Law Ω) (hr : InUnit r) :
    (flipLaw P r hr).E (fun t => ind t.2) = P.E r := by
  simp [Law.E, Fintype.sum_prod_type, Fintype.sum_bool, flipLaw, bit, ind]

def positive (Z : Ω → ℝ) (w : Ω) : ℝ := (1 + Z w) / 2

theorem valid_round {Z : Ω → ℝ} (h : ∀ w, |Z w| ≤ 1) : InUnit (positive Z) := by
  intro w
  obtain ⟨hl, hu⟩ := abs_le.mp (h w)
  unfold positive
  constructor <;> linarith

def sign (t : Ω × Bool) : ℝ := if t.2 then 1 else -1

theorem sign_range (t : Ω × Bool) : |sign t| = 1 := by
  unfold sign
  split <;> norm_num

theorem round_exact (P : Law Ω) {Z : Ω → ℝ} (h : InUnit (positive Z)) :
    (flipLaw P (positive Z) h).E (fun t => ind t.2) = (1 + P.E Z) / 2 ∧
    (flipLaw P (positive Z) h).E sign = P.E Z := by
  constructor
  · rw [flip_probability]
    have e : positive Z = fun w => (1/2:ℝ) * (1 + Z w) := by
      funext w
      unfold positive
      ring
    rw [e, P.scale, P.add, P.const]
    ring
  · unfold Law.E
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro w _
    simp [Fintype.sum_bool, flipLaw, sign, positive, bit]
    ring

#print axioms flip_lift
#print axioms round_exact
end BDRat
