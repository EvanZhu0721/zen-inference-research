import Tied
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sliding minima for a binomial test and for two adjacent tests

At a fixed positive gap, every interior local minimum must tie at an active
sample size. The argument uses two mean value points and a strict product
inequality. In particular, it needs neither a logarithm nor a choice among
global minimizers.
-/

noncomputable section
open Set Filter Topology
namespace Switch.Repeat.Binomial.SlidingMinimum

variable {b d x y : ℝ} {s n j : ℕ}

/-! ## Two slopes on opposite sides of a proposed minimum -/

/-- A strictly decreasing shift ratio rules out an interior local minimum.
Cross multiplication avoids dividing by a kernel value. Differentiability
and positivity are required only on the open interval of shifts. -/
theorem not_isLocalMin_of_shift {f w : ℝ → ℝ} {l r : ℝ}
    (hb : l < b) (ha : b < r)
    (hpos : ∀ t ∈ Ioo l r, 0 < w t)
    (hcross : ∀ u v, l < u → u < v → v < r →
      w (v + d) * w u < w (u + d) * w v)
    (hder : ∀ t ∈ Ioo l r, HasDerivAt f (w (t + d) - w t) t) :
    ¬ IsLocalMin f b := by
  intro hmin
  have hnear : ∀ᶠ t in 𝓝 b, t ∈ Ioo l r ∧ f b ≤ f t :=
    (eventually_mem_set.mpr (Ioo_mem_nhds hb ha)).and hmin
  obtain ⟨lo, hi, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  obtain ⟨u, hlu, hub⟩ := exists_between hl
  obtain ⟨v, hbv, hvr⟩ := exists_between hr
  obtain ⟨hu, hfu⟩ := hsub (show u ∈ Ioo lo hi from ⟨hlu, hub.trans hr⟩)
  obtain ⟨hv, hfv⟩ := hsub (show v ∈ Ioo lo hi from ⟨hl.trans hbv, hvr⟩)
  have slope {x y : ℝ} (hx : l < x) (hxy : x < y) (hy : y < r) :
      ∃ z ∈ Ioo x y, w (z + d) - w z = (f y - f x) / (y - x) := by
    have hs := Icc_subset_Ioo hx hy
    exact exists_hasDerivAt_eq_slope f (fun t => w (t + d) - w t) hxy
      (fun t ht => (hder t (hs ht)).continuousAt.continuousWithinAt)
      (fun t ht => hder t (hs (Ioo_subset_Icc_self ht)))
  obtain ⟨p, ⟨hup, hpb⟩, hp⟩ := slope hu.1 hub ha
  obtain ⟨q, ⟨hbq, hqv⟩, hq⟩ := slope hb hbv hv.2
  have hleft : w (p + d) ≤ w p := sub_nonpos.mp (hp.trans_le
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfu) (sub_nonneg.mpr hub.le)))
  have hright : w q ≤ w (q + d) := sub_nonneg.mp (hq.ge.trans'
    (div_nonneg (sub_nonneg.mpr hfv) (sub_nonneg.mpr hbv.le)))
  have hlp := hu.1.trans hup
  have hqr := hqv.trans hv.2
  have hle := mul_le_mul hleft hright (hpos q ⟨hb.trans hbq, hqr⟩).le
    (hpos p ⟨hlp, hpb.trans ha⟩).le
  rw [mul_comm (w p)] at hle
  exact (hcross p q hlp (hpb.trans hbq) hqr).not_le hle

/-! ## Strict comparison for a binomial kernel -/

private lemma word_pos (hx : 0 < x) (hx' : x < 1) (n j : ℕ) : 0 < word x n j :=
  mul_pos (pow_pos hx _) (pow_pos (sub_pos.mpr hx') _)

/-- Strictness comes from at least one nonconstant factor, even when the
threshold selects either extreme count. -/
theorem word_cross (hn : 0 < n) (j : ℕ) (hd : 0 < d)
    (hx : 0 < x) (hxy : x < y) (hy : y + d < 1) :
    word (y + d) n j * word x n j < word (x + d) n j * word y n j := by
  have ha : 0 < (y + d) * x := mul_pos (by linarith) hx
  have hb : 0 < (1 - (y + d)) * (1 - x) := mul_pos (by linarith) (by linarith)
  have h₁ : (y + d) * x < (x + d) * y := by
    nlinarith only [mul_pos hd (sub_pos.mpr hxy)]
  have h₂ : (1 - (y + d)) * (1 - x) < (1 - (x + d)) * (1 - y) := by
    nlinarith only [mul_pos hd (sub_pos.mpr hxy)]
  unfold word
  rw [mul_mul_mul_comm, mul_mul_mul_comm ((x + d) ^ j)]
  simp only [← mul_pow]
  by_cases hz : j = 0
  · simp only [hz, pow_zero, one_mul, Nat.sub_zero]
    exact pow_lt_pow_left h₂ hb.le hn.ne'
  · exact lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (pow_lt_pow_left h₁ ha.le hz) (pow_pos hb (n - j)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left hb.le h₂.le _)
        (pow_pos (ha.trans h₁) _).le)

/-- The affine factor can slope in either direction. It contributes a
non-strict comparison, with slack exactly m² d (y - x). -/
theorem affine_cross (c m : ℝ) (hd : 0 ≤ d) (hxy : x ≤ y) :
    (c + m * (y + d)) * (c + m * x) ≤ (c + m * (x + d)) * (c + m * y) := by
  nlinarith only [mul_nonneg (sq_nonneg m) (mul_nonneg hd (sub_nonneg.mpr hxy))]

/-- A primitive whose derivative is a word likelihood times a positive
affine factor has no locally minimal interior increment of fixed length. -/
theorem not_isLocalMin_increment {g : ℝ → ℝ} {c m : ℝ}
    (hn : 0 < n) (j : ℕ) (hd : 0 < d) (hb : 0 < b) (ha : b + d < 1)
    (hpos : ∀ t, 0 < t → t < 1 → 0 < c + m * t)
    (hg : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g ((c + m * t) * word t n j) t) :
    ¬ IsLocalMin (fun t => g (t + d) - g t) b := by
  apply not_isLocalMin_of_shift (d := d) (w := fun t => (c + m * t) * word t n j)
    hb (show b < 1 - d by linarith)
  · rintro t ⟨ht, ht'⟩
    exact mul_pos (hpos t ht (by linarith)) (word_pos ht (by linarith) n j)
  · intro x y hx hxy hy'
    have hy := lt_sub_iff_add_lt.mp hy'
    rw [mul_mul_mul_comm, mul_mul_mul_comm (c + m * (x + d))]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (affine_cross c m hd.le hxy.le)
        (mul_pos (word_pos (by linarith) hy n j) (word_pos hx (by linarith) n j)).le)
      (mul_lt_mul_of_pos_left (word_cross hn j hd hx hxy hy)
        (mul_pos (hpos (x + d) (by linarith) (by linarith))
          (hpos y (hx.trans hxy) (by linarith))))
  · rintro t ⟨ht, ht'⟩
    have h := (hg (t + d) ⟨by linarith, by linarith⟩).comp t ((hasDerivAt_id' t).add_const d)
    rw [mul_one] at h
    exact h.sub (hg t ⟨ht, by linarith⟩)

/-! ## Fixed thresholds -/

/-- The constant multiplying a word in the derivative of a binomial tail. -/
private def coeff (n j : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ)

private lemma coeff_pos (hj : j ≤ n) : 0 < coeff n j :=
  mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr (Nat.choose_pos hj))

private lemma tail_deriv (hj : j ≤ n) (t : ℝ) :
    HasDerivAt (fun p => tail p (n + 1) (j + 1)) (coeff n j * word t n j) t := by
  simpa only [coeff, mass, mul_assoc] using hasDerivAt_tail hj t

theorem not_isLocalMin_single (hn : 0 < n) (hj : j ≤ n)
    (hd : 0 < d) (hb : 0 < b) (ha : b + d < 1) :
    ¬ IsLocalMin (fun t => diff (t + d) t (n + 1) (j + 1)) b := by
  apply not_isLocalMin_increment (g := fun p => tail p (n + 1) (j + 1))
    (c := coeff n j) (m := 0) hn j hd hb ha
  · intro t _ _
    simpa using coeff_pos hj
  · intro t _
    simpa using tail_deriv hj t

/-- For adjacent maximizing thresholds the second tail's derivative
adds a positive multiple of either (1 - t) or t to the first coefficient. -/
theorem not_isLocalMin_pair {k : ℕ} (hn : 0 < n) (hj : j ≤ n)
    (hk : k = j + 1 ∨ k = j + 1 + 1)
    (hd : 0 < d) (hb : 0 < b) (ha : b + d < 1) :
    ¬ IsLocalMin (fun t => diff (t + d) t (n + 1) (j + 1) +
      diff (t + d) t (n + 1 + 1) k) b := by
  let g := fun p => tail p (n + 1) (j + 1) + tail p (n + 1 + 1) k
  have eq : (fun t => diff (t + d) t (n + 1) (j + 1) +
      diff (t + d) t (n + 1 + 1) k) = fun t => g (t + d) - g t := by
    funext t
    dsimp only [diff, g]
    ring
  rw [eq]
  have hA := coeff_pos hj
  rcases hk with rfl | rfl
  · have hj' : j ≤ n + 1 := by omega
    have hB := coeff_pos hj'
    apply not_isLocalMin_increment (c := coeff n j + coeff (n + 1) j)
      (m := -coeff (n + 1) j) hn j hd hb ha
    · intro t _ ht'
      linarith [mul_pos hB (sub_pos.mpr ht')]
    · intro t _
      have h := (tail_deriv hj t).add (tail_deriv hj' t)
      rw [word_miss t hj] at h
      convert h using 1
      ring
  · have hj' := Nat.succ_le_succ hj
    have hB := coeff_pos hj'
    apply not_isLocalMin_increment (c := coeff n j)
      (m := coeff (n + 1) (j + 1)) hn j hd hb ha
    · intro t ht _
      exact add_pos hA (mul_pos hB ht)
    · intro t _
      have h := (tail_deriv hj t).add (tail_deriv hj' t)
      rw [word_hit] at h
      convert h using 1
      ring

/-! ## From the maximizing tests to fixed thresholds -/

private lemma continuous_word (s i : ℕ) : Continuous (fun p => word p s i) :=
  (continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)

private lemma word_ne_of_not_tie {a : ℝ} {i : ℕ} (hs : 0 < s) (hi : i ≤ s)
    (hb : 0 ≤ b) (hab : b < a) (ha : a ≤ 1) (ht : ¬ Tie s a b) :
    word a s i ≠ word b s i := by
  by_cases hz : i = 0
  · subst i
    have h := pow_lt_pow_left (sub_lt_sub_left hab 1) (sub_nonneg.mpr ha) hs.ne'
    simpa [word] using h.ne
  by_cases he : i = s
  · subst i
    simpa [word] using (pow_lt_pow_left hab hb hs.ne').ne'
  exact fun e => ht ⟨i, by omega, by omega, e⟩

/-- Off a tie, a single threshold attains the true test throughout a
neighborhood. Both endpoint counts are handled separately from Tie. -/
theorem fixed_threshold (hd : 0 < d) (hb : 0 < b) (ha : b + d < 1)
    (ht : ¬ Tie (n + 1) (b + d) b) :
    ∃ j ≤ n, ∀ᶠ t in 𝓝 b, diff (t + d) t (n + 1) (j + 1) = Test (n + 1) (t + d) t := by
  have hab : b < b + d := by linarith
  obtain ⟨i, hi, his, hcut⟩ := exists_cut hb.le hab.le ha.le (Nat.succ_pos n)
  obtain _ | j := i
  · omega
  have hne := fun i (h : i ≤ n + 1) =>
    word_ne_of_not_tie (Nat.succ_pos n) h hb.le hab ha.le ht
  have hlo := lt_of_le_of_ne (hcut.1 j (by omega) (by omega)) (hne j (by omega))
  have hhi := lt_of_le_of_ne (hcut.2 (j + 1) le_rfl his) (hne _ his).symm
  have hshift (i : ℕ) : ContinuousAt (fun t => word (t + d) (n + 1) i) b :=
    ((continuous_word (n + 1) i).comp (continuous_id.add continuous_const)).continuousAt
  have hl := (hshift j).eventually_lt (continuous_word (n + 1) j).continuousAt hlo
  have hh := (continuous_word (n + 1) (j + 1)).continuousAt.eventually_lt (hshift (j + 1)) hhi
  refine ⟨j, by omega, ?_⟩
  filter_upwards [Ioo_mem_nhds hb (show b < 1 - d by linarith), hl, hh] with t ht' hl' hh'
  exact (diff_eq_v_iff_local ht'.1.le (le_add_of_nonneg_right hd.le)
    (lt_sub_iff_add_lt.mp ht'.2).le hi his).mpr ⟨hl'.le, hh'.le⟩

/-- Every interior local minimum ties at one of the active sample sizes.
No parity condition on s is needed for this reduction. -/
theorem interior_min_tie (pair : Bool) (hs : 2 ≤ s)
    (hd : 0 < d) (hb : 0 < b) (ha : b + d < 1)
    (hmin : IsLocalMin (fun t => Objective s pair (t + d) t) b) :
    Tie s (b + d) b ∨ (pair = true ∧ Tie (s + 1) (b + d) b) := by
  obtain _ | n := s
  · omega
  have hn : 0 < n := by omega
  by_cases ht : Tie (n + 1) (b + d) b
  · exact Or.inl ht
  obtain ⟨j, hj, h₁⟩ := fixed_threshold hd hb ha ht
  cases pair with
  | false =>
    exfalso
    apply not_isLocalMin_single hn hj hd hb ha
    apply hmin.congr
    filter_upwards [h₁] with t he
    simpa [Objective] using he.symm
  | true =>
    refine Or.inr ⟨rfl, ?_⟩
    by_contra ht'
    obtain ⟨k, _, h₂⟩ := fixed_threshold hd hb ha ht'
    have hstep := adjacent_maximizers (s := n + 1) (j := j + 1) (k := k + 1)
      hb.le (show b < b + d by linarith) ha.le (by linarith) (by omega)
      h₁.self_of_nhds h₂.self_of_nhds
    apply not_isLocalMin_pair hn hj hstep hd hb ha
    apply hmin.congr
    filter_upwards [h₁, h₂] with t he₁ he₂
    simpa [Objective] using congrArg₂ (· + ·) he₁.symm he₂.symm

/-! ## Endpoints of a nontrivial gap

At every count, the product of the smaller one-trial probabilities gives
a lower bound for the common mass. At count one, both rows exceed it
strictly in the interior when there are at least two trials.
-/

theorem test_lt_of_interior {a : ℝ} (hs : 2 ≤ s) (hb : 0 < b)
    (hab : b < a) (ha : a < 1) :
    Test s a b < 1 - (1 - (a - b)) ^ s := by
  let common := fun i => (s.choose i : ℝ) * (b ^ i * (1 - a) ^ (s - i))
  have hsum : 1 - (1 - (a - b)) ^ s =
      ∑ i ∈ Finset.range (s + 1), (mass a s i - common i) := by
    rw [Finset.sum_sub_distrib, mass_total, show 1 - (a - b) = b + (1 - a) by ring, add_pow]
    exact congrArg (fun z : ℝ => 1 - z) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_lt_sub_left hab 1
  rw [Test, v_count, hsum]
  apply Finset.sum_lt_sum
  · intro i _
    apply max_le
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left h₁.le h₂.le _) (pow_nonneg hb.le _))
        (Nat.cast_nonneg _)) _
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left hb.le hab.le _) (pow_nonneg h₁.le _))
        (Nat.cast_nonneg _))
  · have hc : 0 < (s.choose 1 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    refine ⟨1, Finset.mem_range.mpr (by omega), max_lt_iff.mpr ⟨?_, ?_⟩⟩
    · exact sub_lt_sub_left (mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_left (pow_lt_pow_left h₂ h₁.le (show s - 1 ≠ 0 by omega))
          (pow_pos hb 1)) hc) _
    · exact sub_pos.mpr (mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right (pow_lt_pow_left hab hb.le one_ne_zero) (pow_pos h₁ _)) hc)

/-- At either boundary, a single extreme count already gives the bound.
The left endpoint uses the reversed test, so the all-failure count suffices. -/
theorem le_test_of_boundary {a : ℝ} (s : ℕ) (he : b = 0 ∨ a = 1) :
    1 - (1 - (a - b)) ^ s ≤ Test s a b := by
  have hcount (p q : ℝ) (i : ℕ) (hi : i ≤ s) :
      mass p s i - mass q s i ≤ Test s p q := by
    rw [Test, v_count]
    exact (le_max_left _ (0 : ℝ)).trans (Finset.single_le_sum
      (f := fun k => max (mass p s k - mass q s k) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_range.mpr (by omega : i < s + 1)))
  rcases he with rfl | rfl
  · rw [Test, v_swap]
    simpa [Test, mass, word] using hcount 0 a 0 (Nat.zero_le s)
  · simpa [mass, word] using hcount 1 b s le_rfl

/-- At the same nontrivial gap each boundary is strictly worse than
every interior point, for either choice of active tests. -/
theorem objective_lt_boundary {a u v : ℝ} (pair : Bool) (hs : 2 ≤ s)
    (hb : 0 < b) (hab : b < a) (ha : a < 1) (hgap : u - v = a - b)
    (he : v = 0 ∨ u = 1) :
    Objective s pair a b < Objective s pair u v := by
  have htest (k : ℕ) (hk : 2 ≤ k) : Test k a b < Test k u v := by
    apply (test_lt_of_interior hk hb hab ha).trans_le
    rw [← hgap]
    exact le_test_of_boundary k he
  cases pair with
  | false => simpa [Objective] using htest s hs
  | true => simpa [Objective] using add_lt_add (htest s hs) (htest (s + 1) (by omega))

/-! ## Compactness and the fixed-gap interface -/

private lemma continuous_test (s : ℕ) (d : ℝ) :
    Continuous (fun t => Test s (t + d) t) := by
  simp_rw [Test, v_count]
  apply continuous_finset_sum
  intro i _
  have h : Continuous (fun p => mass p s i) := continuous_const.mul (continuous_word s i)
  exact ((h.comp (continuous_id.add continuous_const)).sub h).max continuous_const

theorem continuous_objective (s : ℕ) (pair : Bool) (d : ℝ) :
    Continuous (fun t => Objective s pair (t + d) t) := by
  cases pair with
  | false => simpa [Objective] using continuous_test s d
  | true => simpa [Objective] using (continuous_test s d).add (continuous_test (s + 1) d)

/-- Every global minimizer is an interior tie at an active sample size.
The midpoint is used only to disqualify the two endpoints. -/
theorem minimizer_is_tied (pair : Bool) (hs : 2 ≤ s) (hd : 0 < d) (hd' : d < 1)
    (ht : b ∈ Icc 0 (1 - d))
    (hmin : IsMinOn (fun t => Objective s pair (t + d) t) (Icc 0 (1 - d)) b) :
    b ∈ Ioo 0 (1 - d) ∧ (Tie s (b + d) b ∨ (pair = true ∧ Tie (s + 1) (b + d) b)) := by
  have hne : ¬ (b = 0 ∨ b + d = 1) := by
    intro he
    let t := (1 - d) / 2
    have ht₀ : 0 < t := by dsimp [t]; linarith
    have ht₁ : t + d < 1 := by dsimp [t]; linarith
    have hle := isMinOn_iff.mp hmin t ⟨ht₀.le, by linarith⟩
    exact (objective_lt_boundary pair hs ht₀ (by linarith) ht₁ (by ring) he).not_le hle
  have hb : 0 < b := lt_of_le_of_ne ht.1 fun e => hne (Or.inl e.symm)
  have ha : b < 1 - d := lt_of_le_of_ne ht.2 fun e => hne (Or.inr (by linarith))
  exact ⟨⟨hb, ha⟩, interior_min_tie pair hs hd hb (lt_sub_iff_add_lt.mp ha)
    (hmin.isLocalMin (Icc_mem_nhds hb ha))⟩

/-- Minimize over the entire closed interval, including the two boundaries. -/
theorem exists_tied_minimum (pair : Bool) (hs : 2 ≤ s) (hd : 0 < d) (hd' : d < 1) :
    ∃ t ∈ Ioo 0 (1 - d), IsMinOn (fun u => Objective s pair (u + d) u) (Icc 0 (1 - d)) t ∧
      (Tie s (t + d) t ∨ (pair = true ∧ Tie (s + 1) (t + d) t)) := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (sub_nonneg.mpr hd'.le)) (continuous_objective s pair d).continuousOn
  obtain ⟨hi, hcase⟩ := minimizer_is_tied pair hs hd hd' ht hmin
  exact ⟨t, hi, hmin, hcase⟩

/-- Direct interface to the tied-count comparison in §3.2.
The input may be at a boundary. Both output probabilities are interior. -/
theorem slide_to_tie {a : ℝ} (pair : Bool) (hs : 2 ≤ s)
    (hb : 0 ≤ b) (hab : b < a) (ha : a ≤ 1) (hd : a - b < 1) :
    ∃ a' b' : ℝ, 0 < b' ∧ b' < a' ∧ a' < 1 ∧ a' - b' = a - b ∧
      Objective s pair a' b' ≤ Objective s pair a b ∧
      (Tie s a' b' ∨ (pair = true ∧ Tie (s + 1) a' b')) := by
  obtain ⟨t, ⟨ht, ht'⟩, hmin, hcase⟩ := exists_tied_minimum pair hs (sub_pos.mpr hab) hd
  refine ⟨t + (a - b), t, ht, by linarith, by linarith, by ring, ?_, hcase⟩
  have hle := isMinOn_iff.mp hmin b ⟨hb, by linarith⟩
  simpa only [add_sub_cancel] using hle

/-- Section 3.1, sliding minimum. The strict ordering supplies 0 < a - b.
The case pair = false only permits a tie at s, never one at s + 1 alone. -/
theorem sliding_minimum {a : ℝ} (pair : Bool) (hs : 2 ≤ s)
    (hb : 0 ≤ b) (hab : b < a) (ha : a ≤ 1) (hd : a - b < 1) :
    ∃ a' b' : ℝ, 0 ≤ b' ∧ b' < a' ∧ a' ≤ 1 ∧ a' - b' = a - b ∧
      Objective s pair a' b' ≤ Objective s pair a b ∧
      (b' = 0 ∨ a' = 1 ∨ Tie s a' b' ∨ (pair = true ∧ Tie (s + 1) a' b')) := by
  obtain ⟨u, v, hv, hvu, hu, hgap, hle, hcase⟩ := slide_to_tie pair hs hb hab ha hd
  exact ⟨u, v, hv.le, hvu, hu.le, hgap, hle, Or.inr (Or.inr hcase)⟩

/-- Sharpness check for the stronger conclusion. With only one trial,
every interior shift minimizes the single test and none is a tie. -/
theorem one_trial_untied_minimum (hd : 0 < d) (hb : 0 < b) (ha : b + d < 1) :
    IsMinOn (fun t => Objective 1 false (t + d) t) (Icc 0 (1 - d)) b ∧
      b ≠ 0 ∧ b + d ≠ 1 ∧ ¬ Tie 1 (b + d) b := by
  have flat (t : ℝ) : Objective 1 false (t + d) t = d := by
    simp [Objective, Test, v_count, Finset.sum_range_succ, mass, word,
      show 1 - (t + d) - (1 - t) = -d by ring, max_eq_right (neg_nonpos.mpr hd.le),
      max_eq_left hd.le]
  refine ⟨isMinOn_iff.mpr (fun t _ => (flat b).trans_le (flat t).ge), hb.ne', ha.ne, ?_⟩
  rintro ⟨j, hj, hj', _⟩
  omega

#print axioms not_isLocalMin_of_shift
#print axioms not_isLocalMin_increment
#print axioms fixed_threshold
#print axioms interior_min_tie
#print axioms objective_lt_boundary
#print axioms minimizer_is_tied
#print axioms exists_tied_minimum
#print axioms slide_to_tie
#print axioms sliding_minimum
#print axioms one_trial_untied_minimum

end Switch.Repeat.Binomial.SlidingMinimum
end
