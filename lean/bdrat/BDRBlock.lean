import BDRCoin

/-! Stopping the score at the first absolute sum of one, or at n.
We use the conditional variance identity for the centred stopped sum.
-/
noncomputable section
open FCSum
namespace BDRat

variable {Ω : Type*} [Fintype Ω] {P : Law Ω} {X : Scores Ω}
  {n : ℕ} {m q σ : ℝ}

/-- Young's inequality with weight 1/8 exploits the different scales
of the centred fluctuation and the deterministic drift. -/
theorem block_square (h : Regular P X n m q) (hq : (n:ℝ)*q ≤ 1/16)
    (hm : |(n:ℝ)*m| ≤ 1/32) :
    P.E (fun w => A X threshold n w ^ 2) ≤ 81/1024 := by
  have hv : P.E (fun w => Z X threshold m n w ^ 2) ≤ 1/16 := by
    refine (selection_centered threshold h).2.trans ?_
    have ht := P.upper (T_le threshold X n)
    have h0 := P.lower (T_nonneg threshold X n)
    rcases le_or_gt 0 q with e | e
    · linarith only [mul_le_mul_of_nonneg_left ht e,
        mul_nonneg (sq_nonneg m) h0, hq]
    · linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (e.le.trans (sq_nonneg m))) h0]
  calc
    _ ≤ P.E (fun w => 9/8 * Z X threshold m n w ^ 2 + 9 * (1/32:ℝ)^2) := by
      apply P.mono
      intro w
      have ht : |m * T X threshold n w| ≤ 1/32 := by
        rw [abs_mul, abs_of_nonneg (T_nonneg _ _ _ _)]
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), mul_comm] at hm
        exact (mul_le_mul_of_nonneg_left (T_le _ _ _ _) (abs_nonneg _)).trans hm
      have hs := pow_le_pow_left (abs_nonneg _) ht 2
      rw [sq_abs] at hs
      unfold Z
      linarith only [hs, sq_nonneg (A X threshold n w - 9*m*T X threshold n w)]
    _ ≤ _ := by
      rw [P.add, P.scale, P.const]
      linarith only [hv]

def scoreY (X : Scores Ω) (n : ℕ) (w : Ω) : ℝ := A X threshold n w / 128

def countRate (X : Scores Ω) (n : ℕ) (w : Ω) : ℝ := T X threshold n w / n

theorem count_exact (P : Law Ω) (X : Scores Ω) (hn : 0 < n) :
    (flipLaw P (countRate X n) (count_coin P X hn).1).E (fun t => ind t.2) =
      p P X n := by
  rw [flip_probability]
  exact (count_coin P X hn).2

theorem block (h : Regular P X n (σ / (32*n)) q) (hn : 0 < n)
    (hq : q ≤ 2 / (32*n)) (hs : |σ| ≤ 1)
    (hb : ∀ i < n, ∀ w, |X i w| ≤ 1) :
    P.E (fun w => A X threshold n w ^ 2) ≤ 81/1024 ∧
    943/1024 ≤ 1 - P.E (early X n) ∧
    1 - P.E (early X n) ≤ p P X n ∧ p P X n ≤ 1 ∧
    (∀ w, |scoreY X n w| ≤ 1/64) ∧ P.E (scoreY X n) = p P X n * (σ/4096) := by
  have hq' : (n:ℝ)*q ≤ 1/16 := by
    have he := (le_div_iff (by positivity : (0:ℝ) < 32*n)).mp hq
    linarith only [he]
  have hm : |(n:ℝ)*(σ/(32*n))| ≤ 1/32 := by
    rw [show (n:ℝ)*(σ/(32*n)) = σ/32 by field_simp; ring, abs_div]
    norm_num
    linarith
  have hm2 := block_square h hq' hm
  have he := (early_probability P X n).trans hm2
  refine ⟨hm2, by linarith only [he], (p_bounds P X hn).1,
    (p_bounds P X hn).2, ?_, ?_⟩
  · intro w
    rw [scoreY, abs_div]
    norm_num
    linarith only [overshoot hb w]
  · have e : scoreY X n = fun w => (1/128:ℝ) * A X threshold n w := by
      funext w
      unfold scoreY
      ring
    rw [e, P.scale, selection_mean threshold h, p]
    ring

theorem block_fresh (hi : ∀ i < n, Fresh P (history X i) (X i))
    (hm : ∀ i < n, P.E (X i) = σ/(32*n))
    (hq : ∀ i < n, P.E (fun w => X i w ^ 2) ≤ 2/(32*n))
    (hn : 0 < n) (hs : |σ| ≤ 1) (hb : ∀ i < n, ∀ w, |X i w| ≤ 1) :
    7/8 ≤ p P X n ∧ p P X n ≤ 1 ∧ (∀ w, |scoreY X n w| ≤ 1/64) ∧
    P.E (scoreY X n) = p P X n * (σ/4096) := by
  have h : Regular P X n (σ/(32*n)) (2/(32*n)) :=
    fun i e => (hi i e).moments (hm i e) (hq i e)
  obtain ⟨_, he, hp, hr⟩ := block h hn le_rfl hs hb
  exact ⟨by linarith only [he, hp], hr⟩

#print axioms block_square
#print axioms count_exact
#print axioms block
#print axioms block_fresh
end BDRat
