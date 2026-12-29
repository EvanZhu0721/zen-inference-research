import Uniform

/-! The exact asymptotic criterion allows a different mean in every row.
The proof includes the deterministic endpoints. -/

noncomputable section
open Finset Filter
open scoped Topology
namespace Switch.Cut

variable {d : ℝ} {w : List Sensor}

theorem mean_deviation (hd : 0 ≤ d) (h1 : d ≤ 1) (hm : Mean w d) :
    A w d ≤ 2 * Real.sqrt (w.length * D w d) := by
  have h := deviation_mean hd hm
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) w.length) (D_nn w d)
  have hc : (1+d)^3 / 2 ≤ 4 := by
    have hh := pow_le_pow_left (show 0 ≤ 1+d by linarith)
      (show 1+d ≤ (2:ℝ) by linarith) 3
    linarith only [hh]
  apply le_trans (le_abs_self _)
  rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _),?_⟩
  rw [mul_pow, Real.sq_sqrt hn]
  exact le_trans h (mul_le_mul_of_nonneg_right (by norm_num; exact hc) hn)

theorem uniform_stability (hd : 0 ≤ d) (h1 : d ≤ 1) (hm : Mean w d) :
    D w d ≤ J w - w.length * C d ∧
    J w - w.length * C d ≤ (1-d)/(1+d) + 6 * Real.sqrt (w.length * D w d) := by
  refine ⟨by linarith only [lower hd hm], ?_⟩
  by_cases he : d = 0 ∨ d = 1
  · rw [(trivial_ends he hm).1,sub_self]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr h1) (by positivity)) (by positivity)
  have ht : Repeat.fr d w.length - 1 ≤ w.length * C d + (1-d)/(1+d) :=
    Repeat.flip_cap hd h1 w.length
  have lo := lt_of_le_of_ne hd (Ne.symm fun e => he (.inl e))
  have hi := lt_of_le_of_ne h1 (fun e => he (.inr e))
  linarith only [ht, (uniform_compare lo hi hm).2, mean_deviation hd h1 hm]

theorem uniform_normalized (hd : 0 ≤ d) (h1 : d ≤ 1) (hm : Mean w d) (hp : 0 < w.length) :
    D w d / w.length ≤ J w / w.length - C d ∧
    J w / w.length - C d ≤ 1 / (w.length:ℝ) + 6 * Real.sqrt (D w d / w.length) := by
  have hn : 0 < (w.length:ℝ) := by exact_mod_cast hp
  have hs : Real.sqrt (w.length * D w d) =
      (w.length:ℝ) * Real.sqrt (D w d / w.length) := by
    have hx : (w.length:ℝ) * D w d =
        (w.length:ℝ)^2 * (D w d / w.length) := by field_simp; ring
    rw [hx, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le]
  obtain ⟨lo,hi⟩ := uniform_stability hd h1 hm
  rw [hs] at hi
  have hc : (1-d)/(1+d) ≤ 1 := by
    rw [div_le_iff (by positivity : (0:ℝ) < 1+d)]
    linarith
  constructor
  · rw [le_sub_iff_add_le, le_div_iff hn, add_mul, div_mul_cancel₀ _ hn.ne']
    linarith only [lo]
  · rw [sub_le_iff_le_add, div_le_iff hn, add_mul, add_mul,
      div_mul_cancel₀ _ hn.ne']
    linarith only [hi,hc]

theorem array_iff (W : ℕ → List Sensor) (m : ℕ → ℝ)
    (hn : Tendsto (fun n => (W n).length) atTop atTop)
    (hm : ∀ n, Mean (W n) (m n)) (hd : ∀ n, 0 ≤ m n) (h1 : ∀ n, m n ≤ 1) :
    Tendsto (fun n => J (W n) / (W n).length - C (m n)) atTop (𝓝 0) ↔
    Tendsto (fun n => D (W n) (m n) / (W n).length) atTop (𝓝 0) := by
  have he := hn.eventually (eventually_ge_atTop 1)
  have hb := he.mono (fun n h => uniform_normalized (hd n) (h1 n) (hm n) h)
  have hz : ∀ᶠ n in atTop, 0 ≤ D (W n) (m n) / (W n).length :=
    eventually_of_forall fun _ => div_nonneg (D_nn _ _) (Nat.cast_nonneg _)
  constructor
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h hz
      (hb.mono fun _ h' => h'.1)
  · intro h
    have hp : Tendsto (fun n => (1:ℝ) / (W n).length) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
    have hi := hp.add (h.sqrt.const_mul 6)
    rw [Real.sqrt_zero, mul_zero, add_zero] at hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h hi
      (hb.mono fun _ h' => h'.1) (hb.mono fun _ h' => h'.2)

end Switch.Cut
