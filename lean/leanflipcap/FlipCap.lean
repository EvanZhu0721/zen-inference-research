import RepeatLimit

/-!
# The finite intercept of the symmetric flip

The line through two consecutive values of J has intercept
(v_{n+2} - d) / (1+d). A bound on every future intercept passes to the
residual at n because the slope at infinity is known. This argument
needs no rate of convergence for the product tests.
-/

open Filter Topology

namespace Switch.Repeat

/-- If every secant through consecutive points from n onwards has intercept
at most b, the line of limiting slope through (0,b) dominates g at n. -/
theorem le_affine_of_intercepts_le {g : ℕ → ℝ} {a b : ℝ}
    (hs : Tendsto (fun k : ℕ => g k / (k : ℝ)) atTop (𝓝 a)) (n : ℕ)
    (hi : ∀ k : ℕ, n ≤ k → ((k : ℝ) + 1) * g k - (k : ℝ) * g (k+1) ≤ b) :
    g n ≤ (n : ℝ) * a + b := by
  by_cases hz : n = 0
  · subst n
    simpa using hi 0 le_rfl
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hb : Tendsto (fun k : ℕ => b / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun k : ℕ => (g k - b) / (k : ℝ)) atTop (𝓝 a) := by
    simpa only [sub_div, sub_zero] using hs.sub hb
  have h : (g n - b) / (n : ℝ) ≤ a := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop n] with k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hκ : 0 < (k : ℝ) := hn.trans_le (by exact_mod_cast hk)
      apply ih.trans
      rw [Nat.cast_succ, div_le_div_iff hκ (by positivity)]
      linarith only [hi k hk]
  linarith only [(div_le_iff hn).mp h]

/-- The lower version follows by reflecting the graph. -/
theorem affine_le_of_le_intercepts {g : ℕ → ℝ} {a b : ℝ}
    (hs : Tendsto (fun k : ℕ => g k / (k : ℝ)) atTop (𝓝 a)) (n : ℕ)
    (hi : ∀ k : ℕ, n ≤ k → b ≤ ((k : ℝ) + 1) * g k - (k : ℝ) * g (k+1)) :
    (n : ℝ) * a + b ≤ g n := by
  have h : -g n ≤ (n : ℝ) * -a + -b := by
    apply le_affine_of_intercepts_le (g := fun k => -g k) _ n
    · intro k hk
      linarith only [hi k hk]
    · simpa only [neg_div] using hs.neg
  linarith only [h]

variable {d : ℝ}

/-- Subtract (n+1) times the one-step identity from (10) at n+1.
All coefficients growing with n cancel. -/
theorem flip_intercept (hd : 0 ≤ d) (h1 : d ≤ 1) (n : ℕ) :
    ((n : ℝ) + 1) * (fr d n - 1) - (n : ℝ) * (fr d (n+1) - 1) =
      (fv d (n+2) - d) / (1+d) := by
  apply (eq_div_iff (by positivity : 1+d ≠ 0)).mpr
  have h := FlipClosed.closed hd h1 (n+1)
  rw [Nat.add_sub_cancel, Nat.cast_succ] at h
  linear_combination h - ((n : ℝ) + 1) * FlipClosed.slope hd h1 n

private theorem flip_rows (hd : 0 ≤ d) (h1 : d ≤ 1) :
    Prob (bern ((1+d)/2)) ∧ Prob (bern ((1-d)/2)) ∧
      tv (bern ((1+d)/2)) (bern ((1-d)/2)) = d :=
  ⟨Price.bern_prob (by linarith) (by linarith),
    Price.bern_prob (by linarith) (by linarith),
    (Equality.v_one _ _).symm.trans (Pairing.fv_one hd)⟩

/-- All finite lengths, including the empty chain and both endpoint devices. -/
theorem flip_cap (hd : 0 ≤ d) (h1 : d ≤ 1) (n : ℕ) :
    fr d n - 1 ≤ (n : ℝ) * (2*d^2/(1+d)) + (1-d)/(1+d) := by
  obtain ⟨ha, hb, _⟩ := flip_rows hd h1
  apply le_affine_of_intercepts_le (g := fun k => fr d k - 1) (Price.flip_limit hd h1) n
  intro k _
  rw [flip_intercept hd h1]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (Affinity.v_le_one ha hb _) d)
    (by positivity)

private theorem flip_tests_mono (hd : 0 ≤ d) (h1 : d ≤ 1) : Monotone (fv d) := by
  apply monotone_nat_of_le_succ
  intro n
  apply sub_nonneg.mp
  change 0 ≤ FlipClosed.inc (fv d) n
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, FlipClosed.inc_even hd h1]
    have hc : 0 ≤ 1 - d^2 := by nlinarith
    positivity
  · rw [FlipClosed.inc_odd hd h1]

/-- The current secant gives a lower bound since future tests only grow. -/
theorem flip_intercept_le_residual (hd : 0 ≤ d) (h1 : d ≤ 1) (n : ℕ) :
    (fv d (n+2) - d) / (1+d) ≤ fr d n - 1 - (n : ℝ) * (2*d^2/(1+d)) := by
  rw [le_sub_iff_add_le, add_comm]
  apply affine_le_of_le_intercepts (g := fun k => fr d k - 1) (Price.flip_limit hd h1) n
  intro k hk
  rw [flip_intercept hd h1]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (flip_tests_mono hd h1 (Nat.add_le_add_right hk 2)) d) (by positivity)

/-- After subtracting the limiting slope, J is nondecreasing. -/
theorem flip_residual_mono (hd : 0 ≤ d) (h1 : d ≤ 1) :
    Monotone (fun n : ℕ => fr d n - 1 - (n : ℝ) * (2*d^2/(1+d))) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := (div_le_div_of_nonneg_right
    (sub_le_sub_right (flip_tests_mono hd h1 (Nat.le_succ (n+2))) d)
    (show 0 ≤ 1+d by positivity)).trans (flip_intercept_le_residual hd h1 (n+1))
  rw [← flip_intercept hd h1, Nat.cast_succ] at h
  rw [Nat.cast_succ]
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) + 1 by positivity)
  linarith only [h]

/-- The interval in the symmetric case of the heterogeneous-device bound. -/
theorem flip_residual_bounds (hd : 0 ≤ d) (h1 : d ≤ 1) (n : ℕ) :
    fr d n - 1 - (n : ℝ) * (2*d^2/(1+d)) ∈ Set.Icc (0 : ℝ) ((1-d)/(1+d)) := by
  constructor
  · simpa only [(FlipClosed.flip_rec hd h1).1, sub_self, Nat.cast_zero, zero_mul, sub_zero]
      using flip_residual_mono hd h1 (Nat.zero_le n)
  · linarith only [flip_cap hd h1 n]

/-- The constant in the price J is attained in the limit for positive d. -/
theorem flip_cap_limit (hd : 0 < d) (h1 : d ≤ 1) :
    Tendsto (fun n : ℕ => fr d n - 1 - (n : ℝ) * (2*d^2/(1+d)))
      atTop (𝓝 ((1-d)/(1+d))) := by
  obtain ⟨ha, hb, he⟩ := flip_rows hd.le h1
  have hv : Tendsto (fv d) atTop (𝓝 1) := Affinity.tendsto_v ha hb (he.symm ▸ hd)
  have hl : Tendsto (fun n : ℕ => (fv d (n+2) - d) / (1+d)) atTop (𝓝 ((1-d)/(1+d))) :=
    ((hv.comp (tendsto_add_atTop_nat 2)).sub tendsto_const_nhds).div_const _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (flip_intercept_le_residual hd.le h1) (fun n => (flip_residual_bounds hd.le h1 n).2)

/-- The same limit for the envelope R in the notation following (10). -/
theorem flip_fr_constant_limit (hd : 0 < d) (h1 : d ≤ 1) :
    Tendsto (fun n : ℕ => fr d n - (n : ℝ) * (2*d^2/(1+d)))
      atTop (𝓝 (2/(1+d))) := by
  have h := (flip_cap_limit hd h1).add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [show (1-d)/(1+d) + 1 = 2/(1+d) by
    field_simp
    ring] at h
  apply h.congr'
  filter_upwards with n
  ring

/-- One product test certifies both sides of the finite error.
For the lower bound drop the nonnegative error at n+1 from the intercept identity. -/
theorem flip_cap_gap (hd : 0 ≤ d) (h1 : d ≤ 1) (n : ℕ) :
    (n : ℝ) * (2*d^2/(1+d)) + (1-d)/(1+d) - (fr d n - 1) ∈
      Set.Icc ((1 - fv d (n+2)) / (1+d) / ((n : ℝ) + 1))
        ((1 - fv d (n+2)) / (1+d)) := by
  rw [show (1 - fv d (n+2)) / (1+d) = (1-d)/(1+d) - (fv d (n+2) - d)/(1+d) by
    rw [← sub_div]
    ring]
  constructor
  · apply (div_le_iff (by positivity : 0 < (n : ℝ) + 1)).mpr
    rw [← flip_intercept hd h1]
    have h := flip_cap hd h1 (n+1)
    rw [Nat.cast_succ] at h
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]
  · linarith only [flip_intercept_le_residual hd h1 n]

/-- A bound in terms of d and n alone, also valid at both endpoints. -/
theorem flip_cap_error_le (hd : 0 ≤ d) (h1 : d ≤ 1) (n : ℕ) :
    (n : ℝ) * (2*d^2/(1+d)) + (1-d)/(1+d) - (fr d n - 1) ≤
      Real.sqrt (1 - d^2) ^ (n+2) / (1+d) := by
  obtain ⟨ha, hb, he⟩ := flip_rows hd h1
  exact (flip_cap_gap hd h1 n).2.trans
    (div_le_div_of_nonneg_right (Affinity.one_sub_v_le_sqrt_pow ha hb he _) (by positivity))

/-- Only perfect reports attain the proposed cap at a finite length. -/
theorem flip_cap_eq_iff (hd : 0 ≤ d) (h1 : d ≤ 1) (n : ℕ) :
    fr d n - 1 = (n : ℝ) * (2*d^2/(1+d)) + (1-d)/(1+d) ↔ d = 1 := by
  constructor
  · intro heq
    by_contra hne
    have hlt := lt_of_le_of_ne h1 hne
    obtain ⟨ha, hb, he⟩ := flip_rows hd h1
    have hv : fv d (n+2) ≤ 1 - (1-d)^(n+2) := Equality.v_le_erasure ha hb he _
    have hp : 0 < 1 - fv d (n+2) := by
      linarith only [hv, pow_pos (sub_pos.mpr hlt) (n+2)]
    have hgap := (flip_cap_gap hd h1 n).1
    rw [heq, sub_self] at hgap
    exact (not_lt_of_ge hgap) (by positivity)
  · rintro rfl
    apply le_antisymm (flip_cap hd h1 n)
    have h := (flip_residual_bounds hd h1 n).1
    norm_num at h ⊢
    linarith only [h]

/-- With identical rows R stays at one, even for arbitrarily long chains. -/
theorem fr_zero_variation (n : ℕ) : fr 0 n = 1 := by
  obtain ⟨ha, hb, he⟩ := flip_rows (d := 0) le_rfl zero_le_one
  exact ((Affinity.zero_tv ha hb he).2.2 n).2

/-- The least uniform additive constant jumps at zero variation. -/
theorem flip_uniform_bound_iff (hd : 0 ≤ d) (h1 : d ≤ 1) (b : ℝ) :
    (∀ n : ℕ, fr d n - 1 ≤ (n : ℝ) * (2*d^2/(1+d)) + b) ↔
      (if d = 0 then 0 else (1-d)/(1+d)) ≤ b := by
  by_cases hz : d = 0
  · subst d
    simp [fr_zero_variation]
  rw [if_neg hz]
  constructor
  · intro h
    apply le_of_tendsto (flip_cap_limit (lt_of_le_of_ne hd (Ne.symm hz)) h1)
    filter_upwards with n
    linarith only [h n]
  · intro h n
    exact (flip_cap hd h1 n).trans (add_le_add_left h _)

#print axioms le_affine_of_intercepts_le
#print axioms affine_le_of_le_intercepts
#print axioms flip_intercept
#print axioms flip_cap
#print axioms flip_intercept_le_residual
#print axioms flip_residual_mono
#print axioms flip_residual_bounds
#print axioms flip_cap_limit
#print axioms flip_fr_constant_limit
#print axioms flip_cap_gap
#print axioms flip_cap_error_le
#print axioms flip_cap_eq_iff
#print axioms fr_zero_variation
#print axioms flip_uniform_bound_iff

end Switch.Repeat
