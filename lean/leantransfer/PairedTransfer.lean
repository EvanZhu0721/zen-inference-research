import Repeated
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-!
# Transferring test comparisons through the switch recurrence

All coefficient calculations use finite sums. The real parameter in the
interpolation indexes a line of recurrences, with no convergence assumption
on the ordinary generating series.
-/

open Finset Filter Topology
noncomputable section

namespace Switch.Repeat.Transfer

variable {u w r s : ℕ → ℝ}

-- The first sequence starts at index one, the second at zero.
private def conv (p f : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ range n, p (k+1) * f (n-1-k)

private theorem rec_eq (hr : Rec u r) (n : ℕ) :
    (n : ℝ) * r n = conv (fun k => 1 + u k) r n := by
  cases n with
  | zero => simp [conv]
  | succ n => simpa [conv] using hr.2 n

private theorem conv_swap (p q f : ℕ → ℝ) (n : ℕ) :
    conv p (conv q f) n = conv q (conv p f) n := by
  cases n with
  | zero => simp [conv]
  | succ n =>
    have tri (a b : ℕ → ℝ) :
        conv a (conv b f) (n+1) =
          ∑ j ∈ range n, ∑ k ∈ range (j+1),
            a (k+1) * (b (j-k+1) * f (n-1-(k+(j-k)))) := by
      rw [sum_range_diag_flip n (fun k l => a (k+1) * (b (l+1) * f (n-1-(k+l))))]
      simp only [conv, Nat.add_sub_cancel]
      rw [sum_range_succ]
      simp only [Nat.sub_self, range_zero, sum_empty, mul_zero, add_zero]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [show n-k-1-l = n-1-(k+l) by omega]
    rw [tri, tri]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_range_reflect _ (j+1)]
    refine sum_congr rfl fun k hk => ?_
    have h := mem_range.mp hk
    rw [Nat.add_sub_cancel, show j-(j-k) = k by omega, Nat.add_comm (j-k) k, mul_left_comm]

private def coeff (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (∑ k ∈ (range (n+1)).attach,
      (1 + u (k.val+1)) * coeff u (n-k.val)) / ((n : ℝ)+1)
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.sub_le _ _)

private theorem coeff_rec (u : ℕ → ℝ) : Rec u (coeff u) := by
  refine ⟨by rw [coeff], fun n => ?_⟩
  rw [coeff, mul_div_cancel₀ _ (by positivity : (n : ℝ)+1 ≠ 0)]
  exact sum_attach _ (fun k => (1+u (k+1))*coeff u (n-k))

private theorem agree_to (hr : Rec u r) (hs : Rec w s) {n : ℕ}
    (he : ∀ k, 0 < k → k ≤ n → u k = w k) : r n = s n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [hr.1, hs.1]
    | succ n =>
      apply mul_left_cancel₀ (by positivity : (n : ℝ)+1 ≠ 0)
      rw [hr.2, hs.2]
      refine sum_congr rfl fun k hk => ?_
      have h := mem_range.mp hk
      rw [he _ k.succ_pos (by omega), ih (n-k) (by omega) (fun i hi hle => he i hi (by omega))]

private theorem unique (hr : Rec u r) (hs : Rec u s) : r = s :=
  funext fun _ => agree_to hr hs (fun _ _ _ => rfl)

private theorem conv_succ (hu : ∀ k, 0 < k → 0 ≤ u k) (hr : r 0 = 1)
    (n : ℕ) (ih : ∀ j < n, r j ≤ r (j+1)) : conv u r n ≤ conv u r (n+1) := by
  unfold conv
  rw [sum_range_succ, Nat.add_sub_cancel]
  refine le_add_of_le_of_nonneg (sum_le_sum fun k hk => ?_) ?_
  · have h := mem_range.mp hk
    apply mul_le_mul_of_nonneg_left _ (hu _ (Nat.succ_pos k))
    simpa only [show n-1-k+1 = n-k by omega] using ih (n-1-k) (by omega)
  · rw [Nat.sub_self, hr, mul_one]
    exact hu _ (Nat.succ_pos n)

private theorem rec_split (hr : Rec u r) (n : ℕ) :
    (n : ℝ) * r n = (∑ k ∈ range n, r k) + conv u r n := by
  rw [rec_eq hr]
  simp only [conv, add_mul, one_mul, sum_add_distrib, sum_range_reflect]

/-- Nonnegative inputs suffice for nondecreasing coefficients, even when
the inputs themselves oscillate. -/
theorem monotone (hu : ∀ k, 0 < k → 0 ≤ u k) (hr : Rec u r) : Monotone r := by
  apply monotone_nat_of_le_succ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hconv := conv_succ hu hr.1 n ih
    have e := rec_split hr (n+1)
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one] at e
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < n+1)
    linarith only [e, rec_split hr n, hconv]

theorem one_le (hu : ∀ k, 0 < k → 0 ≤ u k) (hr : Rec u r) (n : ℕ) : 1 ≤ r n :=
  hr.1 ▸ monotone hu hr (Nat.zero_le n)

/-- Sum of coefficients of degrees 1 through n, inclusive. -/
def partialSum (p : ℕ → ℝ) (n : ℕ) := ∑ k ∈ range n, p (k+1)

private theorem partial_succ (p : ℕ → ℝ) (n : ℕ) :
    partialSum p (n+1) = partialSum p n + p (n+1) := sum_range_succ _ _

-- Write r as its constant initial value plus the running sum of its increments.
private theorem by_increments (p : ℕ → ℝ) (hr : r 0 = 1) (n : ℕ) :
    conv p r n = partialSum p n +
      ∑ k ∈ range n, (r (k+1) - r k) * partialSum p (n-1-k) := by
  let z := fun k => r k - r (k-1)
  let one := fun _ : ℕ => (1 : ℝ)
  have inc (m : ℕ) : conv z one m = r m - 1 := by
    simpa [conv, z, one, hr] using sum_range_sub r m
  have ps (m : ℕ) : conv p one m = partialSum p m := by
    simp [conv, one, partialSum]
  have e := conv_swap p z one n
  simp only [show conv z one = fun m => r m - 1 from funext inc,
    show conv p one = partialSum p from funext ps] at e
  simp only [conv, mul_sub, mul_one, sum_sub_distrib, z, Nat.add_sub_cancel] at e
  exact (sub_eq_iff_eq_add'.mp e)

private theorem conv_lower {p : ℕ → ℝ} {d n : ℕ} {a : ℝ}
    (hr : r 0 = 1) (hm : Monotone r)
    (h0 : ∀ j, 0 ≤ partialSum p j) (ha : ∀ j, d ≤ j → a ≤ partialSum p j)
    (hn : d ≤ n) : a * r (n-d) ≤ conv p r n := by
  rw [by_increments p hr]
  calc
    _ = a + ∑ k ∈ range (n-d), (r (k+1)-r k) * a := by
      rw [← sum_mul, sum_range_sub, hr]
      ring
    _ ≤ a + ∑ k ∈ range (n-d), (r (k+1)-r k) * partialSum p (n-1-k) := by
      refine add_le_add_left (sum_le_sum fun k hk => ?_) _
      have h := mem_range.mp hk
      exact mul_le_mul_of_nonneg_left (ha _ (by omega)) (sub_nonneg.mpr (hm k.le_succ))
    _ ≤ _ := add_le_add (ha n hn) (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.sub_le n d)) fun k _ _ =>
        mul_nonneg (sub_nonneg.mpr (hm k.le_succ)) (h0 _))

/-- Coefficients of the difference of the two logarithms. The value at
zero plays no role. -/
def gap (u w : ℕ → ℝ) (k : ℕ) := (w k - u k) / (k : ℝ)

private def mix (u w : ℕ → ℝ) (t : ℝ) (k : ℕ) :=
  u k + t * (w k - u k)

private def path (u w : ℕ → ℝ) (t : ℝ) := coeff (mix u w t)

private theorem path_zero (hr : Rec u r) (w : ℕ → ℝ) : path u w 0 = r := by
  apply unique _ hr
  unfold path
  rw [show mix u w 0 = u by funext k; simp [mix]]
  exact coeff_rec u

private theorem path_one (hs : Rec w s) (u : ℕ → ℝ) : path u w 1 = s := by
  apply unique _ hs
  unfold path
  rw [show mix u w 1 = w by funext k; simp [mix]]
  exact coeff_rec w

private theorem mix_nonneg (hu : ∀ k, 0 < k → 0 ≤ u k) (hw : ∀ k, 0 < k → 0 ≤ w k)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (hk : 0 < k) : 0 ≤ mix u w t k := by
  rw [mix, show u k + t * (w k - u k) = (1-t) * u k + t * w k by ring]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hu k hk)) (mul_nonneg ht.1 (hw k hk))

-- Multiplying a convolution by its degree splits the degree across
-- the two factors. Commutation then puts the recurrence back on the outside.
private theorem linearized (hr : Rec u r) (p q : ℕ → ℝ)
    (hp : ∀ k : ℕ, 0 < k → (k : ℝ) * p k = q k) (n : ℕ) :
    (n : ℝ) * conv p r n =
      conv q r n + conv (fun k => 1 + u k) (conv p r) n := by
  rw [conv_swap (fun k => 1 + u k) p]
  unfold conv
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range.mp hk
  rw [← hp _ (Nat.succ_pos k)]
  change _ = _ + _ * conv (fun i => 1 + u i) r (n-1-k)
  rw [← rec_eq hr]
  have e : (n : ℝ) = ↑(k+1 : ℕ) + ↑(n-1-k : ℕ) := by exact_mod_cast (by omega : n = k+1+(n-1-k))
  nth_rw 1 [e]
  ring

private theorem path_rec (u w : ℕ → ℝ) (t : ℝ) : Rec (mix u w t) (path u w t) :=
  coeff_rec _

/-- Coefficientwise form of ∂ₜ Rₜ = D Rₜ, proved directly from (18). -/
private theorem path_deriv (u w : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    HasDerivAt (fun y => path u w y n) (conv (gap u w) (path u w t) n) t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp only [fun y => (path_rec u w y).1, conv, range_zero, sum_empty]
      exact hasDerivAt_const _ _
    | succ n =>
      let a := fun y k => 1 + mix u w y k
      let q := fun k => w k - u k
      have da (k : ℕ) : HasDerivAt (fun y => a y k) (q k) t := by
        simpa [a, mix, q] using (hasDerivAt_const t (1 : ℝ)).add
          ((hasDerivAt_const t (u k)).add ((hasDerivAt_id' t).mul_const (q k)))
      have dh : HasDerivAt (fun y => conv (a y) (path u w y) (n+1))
          (conv q (path u w t) (n+1) +
            conv (a t) (conv (gap u w) (path u w t)) (n+1)) t := by
        unfold conv
        rw [← sum_add_distrib]
        refine HasDerivAt.sum
          (A := fun k y => a y (k+1) * path u w y (n+1-1-k)) fun k _ => ?_
        exact (da _).mul (ih _ (by omega))
      have hq (k : ℕ) (hk : 0 < k) : (k : ℝ) * gap u w k = q k :=
        mul_div_cancel₀ _ (by positivity)
      have e := linearized (path_rec u w t) _ _ hq (n+1)
      change _ = _ + conv (a t) _ _ at e
      rw [← e] at dh
      have hn : (↑(n+1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hd := dh.div_const ↑(n+1 : ℕ)
      rw [mul_div_cancel_left₀ _ hn] at hd
      refine hd.congr_of_eventuallyEq (eventually_of_forall fun y => ?_)
      exact (eq_div_iff hn).mpr ((mul_comm _ _).trans (rec_eq (path_rec u w y) _))

private theorem rise {f g : ℝ → ℝ} {x y c : ℝ} (hxy : x ≤ y)
    (hd : ∀ z, HasDerivAt f (g z) z)
    (hb : ∀ z ∈ Set.Icc x y, c ≤ g z) :
    (y-x) * c ≤ f y - f x := by
  have h (z : ℝ) : HasDerivAt (fun t => f t - t * c) (g z - c) z := by
    simpa using (hd z).sub ((hasDerivAt_id' z).mul_const c)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
    (fun z _ => (h z).continuousAt.continuousWithinAt)
    (fun z _ => (h z).hasDerivWithinAt)
    (fun z hz => sub_nonneg.mpr (hb z (interior_subset hz)))
  have hle := hm (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
  dsimp only at hle
  linarith only [hle]

section Comparison

variable (hu : ∀ k, 0 < k → 0 ≤ u k) (hw : ∀ k, 0 < k → 0 ≤ w k)
  (h0 : ∀ j, 0 ≤ partialSum (gap u w) j)
  {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (ht : ∀ j, d ≤ j → a ≤ partialSum (gap u w) j)

private theorem path_mono (n : ℕ) :
    MonotoneOn (fun t => path u w t n) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have h := rise (c := 0) hxy (fun z => path_deriv u w z n) (by
    intro z hz
    have hz' : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    have hle := conv_lower (d := 0) (a := 0) (path_rec u w z).1
      (monotone (mix_nonneg hu hw hz') (path_rec u w z)) h0 (fun j _ => h0 j) (Nat.zero_le n)
    simpa using hle)
  simpa using h

private theorem path_step {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y)
    {n : ℕ} (hn : d ≤ n) :
    (y-x) * (a * path u w x (n-d)) ≤ path u w y n - path u w x n := by
  apply rise hxy (fun z => path_deriv u w z n)
  intro z hz
  have hz' : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.trans hz.1, hz.2.trans hy⟩
  exact (mul_le_mul_of_nonneg_left
    (path_mono hu hw h0 _ ⟨hx, hxy.trans hy⟩ hz' hz.1) ha).trans
    (conv_lower (path_rec u w z).1 (monotone (mix_nonneg hu hw hz') (path_rec u w z))
      h0 ht hn)

/-- Nonnegative logarithmic partial sums imply coefficientwise order. -/
theorem compare (hr : Rec u r) (hs : Rec w s) (n : ℕ) : r n ≤ s n := by
  have h := path_mono hu hw h0 n (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [path_zero hr, path_one hs] using h

/-- A persistent logarithmic advantage from degree d gives a shifted
lower bound on the difference of the original coefficients. -/
theorem transfer (hr : Rec u r) (hs : Rec w s) {n : ℕ} (hn : d ≤ n) :
    a * r (n-d) ≤ s n - r n := by
  simpa [path_zero hr, path_one hs] using
    path_step hu hw h0 ha ht (x := 0) (y := 1) le_rfl le_rfl zero_le_one hn

-- Split [0,1] into m equal steps. Each step can exchange d degrees
-- for a factor 1 + a/m. The loss of md indices is fixed when n tends to infinity.
private theorem path_blocks (m : ℕ) (hm : 0 < m) (n j : ℕ) (hj : j ≤ m) :
    (1 + a / (m : ℝ)) ^ j * path u w 0 n ≤
      path u w ((j : ℝ) / m) (n + j*d) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have mp : (0 : ℝ) < m := by positivity
    have y1 : (↑(j+1 : ℕ) : ℝ) / m ≤ 1 := (div_le_one mp).mpr (by exact_mod_cast hj)
    have xy : (j : ℝ) / m ≤ ↑(j+1 : ℕ) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast j.le_succ) mp.le
    have hstep := path_step hu hw h0 ha ht (by positivity) y1 xy
      (Nat.le_add_left d (n+j*d))
    rw [Nat.add_sub_cancel, show (↑(j+1 : ℕ) : ℝ) / m - j / (m : ℝ) = 1/m by
      rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]] at hstep
    have hmono := monotone (mix_nonneg hu hw ⟨by positivity, xy.trans y1⟩)
      (path_rec u w ((j : ℝ) / m)) (Nat.le_add_right (n+j*d) d)
    rw [pow_succ', mul_assoc, Nat.succ_mul, ← Nat.add_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity : 0 ≤ 1 + a/m)).trans ?_
    rw [add_mul, one_mul, show a / (m : ℝ) = (1 / (m : ℝ)) * a by ring, mul_assoc]
    exact (add_le_add hmono hstep).trans_eq (by ring)

/-- Arbitrarily many finite interpolation steps, without analytic assumptions. -/
theorem blocks (hr : Rec u r) (hs : Rec w s) (m : ℕ) (hm : 0 < m) (n : ℕ) :
    (1 + a / (m : ℝ)) ^ m * r n ≤ s (n + m*d) := by
  simpa [div_self (by positivity : (m : ℝ) ≠ 0), path_zero hr, path_one hs] using
    path_blocks hu hw h0 ha ht m hm n m le_rfl

end Comparison

/-- The normalization in (19), with R = 1 + J. -/
def Slope (r : ℕ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (r n - 1) / (n : ℝ)) atTop (𝓝 c)

variable {c b : ℝ}

private theorem shifted (hc : Slope r c) (k : ℕ) :
    Tendsto (fun n : ℕ => r (n+k) / (n : ℝ)) atTop (𝓝 c) := by
  have hdiv (x : ℝ) : Tendsto (fun n : ℕ => x / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold Slope at hc
  have h := ((hc.comp (tendsto_add_atTop_nat k)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add (hdiv k))).add (hdiv 1)
  simp only [add_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply, Nat.cast_add]
  field_simp

/-- Conditional on the two slopes existing, the comparison factor is
exponential. No generating series is evaluated at its boundary. -/
theorem slope_transfer (hu : ∀ k, 0 < k → 0 ≤ u k) (hw : ∀ k, 0 < k → 0 ≤ w k)
    (hr : Rec u r) (hs : Rec w s) (h0 : ∀ j, 0 ≤ partialSum (gap u w) j)
    {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (ht : ∀ j, d ≤ j → a ≤ partialSum (gap u w) j)
    (hc : Slope r c) (hb : Slope s b) : Real.exp a * c ≤ b := by
  apply le_of_tendsto ((tendsto_one_plus_div_pow_exp a).mul_const c)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  apply le_of_tendsto_of_tendsto' ((shifted hc 0).const_mul _) (shifted hb (m*d))
  intro n
  rw [← mul_div_assoc, Nat.add_zero]
  exact div_le_div_of_nonneg_right (blocks hu hw h0 ha ht hr hs m hm n) (by positivity)

section PairedTests

private theorem first_zero (hp : Paired u w) : partialSum (gap u w) 1 = 0 := by
  simp [partialSum, gap, hp.1]

private theorem pair_lower (hp : Paired u w) {j : ℕ} (hj : 1 ≤ j) :
    (w (2*j) - u (2*j)) / (↑(2*j : ℕ) * (↑(2*j : ℕ) + 1) : ℝ) ≤
      gap u w (2*j) + gap u w (2*j+1) := by
  let k := 2*j
  have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : 0 ≤ ((w k + w (k+1)) - (u k + u (k+1))) / ((k : ℝ)+1) :=
    div_nonneg (sub_nonneg.mpr (hp.2 j hj).2) (by positivity)
  refine le_add_of_nonneg_right ht |>.trans_eq ?_
  change (w k - u k) / ((k : ℝ) * (k+1)) + _ = gap u w k + gap u w (k+1)
  simp only [gap, Nat.cast_add, Nat.cast_one]
  field_simp [hk.ne']
  ring

-- A prefix ending at an odd index has no unfinished pair.
private theorem odd_prefix (hp : Paired u w) {m : ℕ} (hm : m % 2 = 1)
    (n : ℕ) (hn : m ≤ n) :
    partialSum (gap u w) m ≤ partialSum (gap u w) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = m
    · exact he.symm ▸ le_rfl
    let j := n/2
    have hj : 1 ≤ j := by omega
    rcases (show n = 2*j ∨ n = 2*j+1 by omega) with he | ho
    · have hprev := ih (n-1) (by omega) (by omega)
      rw [show n = n-1+1 by omega, partial_succ]
      refine hprev.trans (le_add_of_nonneg_right ?_)
      rw [show n-1+1 = 2*j by omega, gap]
      exact div_nonneg (sub_nonneg.mpr (hp.2 j hj).1) (by positivity)
    · have hprev := ih (2*j-1) (by omega) (by omega)
      have hpair : 0 ≤ gap u w (2*j) + gap u w (2*j+1) :=
        (div_nonneg (sub_nonneg.mpr (hp.2 j hj).1) (by positivity)).trans (pair_lower hp hj)
      rw [ho, partial_succ, show partialSum (gap u w) (2*j) =
          partialSum (gap u w) (2*j-1) + gap u w (2*j) by
        simpa [Nat.sub_add_cancel (show 1 ≤ 2*j by omega)] using
          partial_succ (gap u w) (2*j-1)]
      rw [add_assoc]
      exact hprev.trans (le_add_of_nonneg_right hpair)

theorem paired_nonneg (hp : Paired u w) (n : ℕ) :
    0 ≤ partialSum (gap u w) n := by
  cases n with
  | zero => simp [partialSum]
  | succ n =>
    rw [← first_zero hp]
    exact odd_prefix hp (by decide) _ n.succ_pos

/-- Any favorable coordinate protects part of its advantage against
a possible loss on the next test. At k = 2 the denominator is six. -/
theorem paired_prefix_at (hp : Paired u w) {k : ℕ} (hk : 0 < k) (hle : u k ≤ w k)
    (n : ℕ) (hn : k ≤ n) :
    (w k-u k) / ((k : ℝ)*(k+1)) ≤ partialSum (gap u w) n := by
  have now : (w k-u k) / ((k : ℝ)*(k+1)) ≤ partialSum (gap u w) k := by
    have e : partialSum (gap u w) k = partialSum (gap u w) (k-1) + gap u w k := by
      simpa [Nat.sub_add_cancel hk] using partial_succ (gap u w) (k-1)
    rw [e]
    refine le_add_of_nonneg_of_le (paired_nonneg hp _) ?_
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hle) (by positivity)
      (le_mul_of_one_le_right (by positivity) (by simp))
  by_cases he : n = k
  · exact he.symm ▸ now
  by_cases ho : k % 2 = 1
  · exact now.trans (odd_prefix hp ho n hn)
  refine le_trans ?_ (odd_prefix hp (m := k+1) (by omega) n (by omega))
  obtain ⟨j, hj, rfl⟩ : ∃ j, 1 ≤ j ∧ k = 2*j := ⟨k/2, by omega, by omega⟩
  have e : partialSum (gap u w) (2*j) =
      partialSum (gap u w) (2*j-1) + gap u w (2*j) := by
    simpa [Nat.sub_add_cancel hk] using partial_succ (gap u w) (2*j-1)
  rw [partial_succ, e, add_assoc]
  exact le_add_of_nonneg_of_le (paired_nonneg hp _) (pair_lower hp hj)

private theorem second_nonneg (hp : Paired u w) : 0 ≤ (w 2-u 2)/6 :=
  div_nonneg (sub_nonneg.mpr (hp.2 1 le_rfl).1) (by norm_num)

theorem paired_prefix (hp : Paired u w) (n : ℕ) (hn : 2 ≤ n) :
    (w 2-u 2)/6 ≤ partialSum (gap u w) n := by
  have h := paired_prefix_at hp (k := 2) (by decide) (hp.2 1 le_rfl).1 n hn
  norm_num at h
  exact h

variable (hu : ∀ k, 0 < k → 0 ≤ u k) (hw : ∀ k, 0 < k → 0 ≤ w k)
  (hr : Rec u r) (hs : Rec w s) (hp : Paired u w)

theorem paired_le (n : ℕ) : r n ≤ s n :=
  compare hu hw (paired_nonneg hp) hr hs n

theorem paired_gap {n : ℕ} (hn : 2 ≤ n) :
    (w 2-u 2)/6 * r (n-2) ≤ s n - r n :=
  transfer hu hw (paired_nonneg hp) (second_nonneg hp) (paired_prefix hp) hr hs hn

/-- Strictness does not require a positive first test. -/
theorem paired_lt (h2 : u 2 < w 2) {n : ℕ} (hn : 2 ≤ n) : r n < s n :=
  sub_pos.mp (lt_of_lt_of_le (mul_pos (div_pos (sub_pos.mpr h2) (by norm_num))
    (zero_lt_one.trans_le (one_le hu hr _))) (paired_gap hu hw hr hs hp hn))

theorem paired_slope (hc : Slope r c) (hb : Slope s b) :
    Real.exp ((w 2-u 2)/6) * c ≤ b :=
  slope_transfer hu hw hr hs (paired_nonneg hp) (second_nonneg hp) (paired_prefix hp) hc hb

theorem paired_slope_lt (h2 : u 2 < w 2) (hc : Slope r c) (hb : Slope s b)
    (hcpos : 0 < c) : c < b := by
  have he : 1 < Real.exp ((w 2-u 2)/6) :=
    Real.one_lt_exp_iff.mpr (div_pos (sub_pos.mpr h2) (by norm_num))
  exact (lt_mul_of_one_lt_left hcpos he).trans_le (paired_slope hu hw hr hs hp hc hb)

theorem paired_slope_log (hc : Slope r c) (hb : Slope s b) (hcpos : 0 < c) :
    (w 2-u 2)/6 ≤ Real.log (b/c) := by
  have h := paired_slope hu hw hr hs hp hc hb
  have hbpos := (mul_pos (Real.exp_pos _) hcpos).trans_le h
  exact (Real.le_log_iff_exp_le (div_pos hbpos hcpos)).mpr ((le_div_iff hcpos).mpr h)

theorem paired_gap_at {k n : ℕ} (hk : 0 < k) (hle : u k ≤ w k) (hn : k ≤ n) :
    (w k-u k) / ((k : ℝ)*(k+1)) * r (n-k) ≤ s n - r n :=
  transfer hu hw (paired_nonneg hp) (div_nonneg (sub_nonneg.mpr hle) (by positivity))
    (paired_prefix_at hp hk hle) hr hs hn

theorem paired_slope_at {k : ℕ} (hk : 0 < k) (hle : u k ≤ w k)
    (hc : Slope r c) (hb : Slope s b) :
    Real.exp ((w k-u k) / ((k : ℝ)*(k+1))) * c ≤ b :=
  slope_transfer hu hw hr hs (paired_nonneg hp)
    (div_nonneg (sub_nonneg.mpr hle) (by positivity)) (paired_prefix_at hp hk hle) hc hb

-- In any nonidentical prefix there must be a favorable coordinate.
private theorem no_gain {k : ℕ} (hk : 0 < k) (hrev : ∀ j, 0 < j → j ≤ k → w j ≤ u j) :
    u k = w k := by
  by_cases h1 : k = 1
  · exact h1.symm ▸ hp.1
  let j := k/2
  have hj : 1 ≤ j := by omega
  obtain ⟨h₂, hsum⟩ := hp.2 j hj
  apply le_antisymm _ (hrev k hk le_rfl)
  rcases (show k = 2*j ∨ k = 2*j+1 by omega) with e | e
  · rw [e]
    exact h₂
  · rw [e]
    linarith only [hsum, hrev (2*j) (by omega) (by omega)]

/-- Under paired order a tie at n identifies all tests through n. -/
theorem paired_eq_iff (n : ℕ) :
    r n = s n ↔ ∀ k, 0 < k → k ≤ n → u k = w k := by
  refine ⟨?_, agree_to hr hs⟩
  intro he k hk hkn
  apply no_gain hp hk
  intro j hj hjk
  by_contra! hlt
  have h := paired_gap_at hu hw hr hs hp hj hlt.le (hjk.trans hkn)
  have hpos := mul_pos (div_pos (sub_pos.mpr hlt) (by positivity :
    (0 : ℝ) < (j : ℝ)*(j+1))) (zero_lt_one.trans_le (one_le hu hr (n-j)))
  exact (sub_pos.mp (hpos.trans_le h)).ne he

/-- At positive lower slope a tie identifies the entire test sequence
on the positive integers. -/
theorem paired_slope_eq_iff (hc : Slope r c) (hb : Slope s b) (hcpos : 0 < c) :
    c = b ↔ ∀ k, 0 < k → u k = w k := by
  constructor
  · intro he k hk
    apply no_gain hp hk
    intro j hj _
    by_contra! hlt
    have h := paired_slope_at hu hw hr hs hp hj hlt.le hc hb
    have hpos : 1 < Real.exp ((w j-u j) / ((j : ℝ)*(j+1))) :=
      Real.one_lt_exp_iff.mpr (div_pos (sub_pos.mpr hlt) (by positivity))
    exact ((lt_mul_of_one_lt_left hcpos hpos).trans_le h).ne he
  · intro he
    have hrs : r = s := funext fun n => agree_to hr hs (fun k hk _ => he k hk)
    rw [hrs] at hc
    exact tendsto_nhds_unique hc hb

end PairedTests

section Pointwise

variable (h : ∀ k, 0 < k → u k ≤ w k)

private theorem gap_nonneg (k : ℕ) (hk : 0 < k) : 0 ≤ gap u w k :=
  div_nonneg (sub_nonneg.mpr (h k hk)) (by positivity)

private theorem pointwise_nonneg (n : ℕ) : 0 ≤ partialSum (gap u w) n :=
  sum_nonneg fun k _ => gap_nonneg h _ k.succ_pos

private theorem pointwise_prefix {k : ℕ} (hk : 0 < k) (n : ℕ) (hn : k ≤ n) :
    gap u w k ≤ partialSum (gap u w) n := by
  cases k with
  | zero => omega
  | succ k =>
    exact single_le_sum (f := fun j => gap u w (j+1))
      (fun j _ => gap_nonneg h _ j.succ_pos) (mem_range.mpr hn)

variable (hu : ∀ k, 0 < k → 0 ≤ u k) (hr : Rec u r) (hs : Rec w s)

private theorem bigger_nonneg (k : ℕ) (hk : 0 < k) : 0 ≤ w k :=
  (hu k hk).trans (h k hk)

theorem pointwise_le (n : ℕ) : r n ≤ s n :=
  compare hu (bigger_nonneg h hu) (pointwise_nonneg h) hr hs n

theorem pointwise_gap {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (w k-u k) / (k : ℝ) * r (n-k) ≤ s n - r n :=
  transfer hu (bigger_nonneg h hu) (pointwise_nonneg h)
    (gap_nonneg h k hk) (pointwise_prefix h hk) hr hs hn

theorem pointwise_lt {k n : ℕ} (hk : 0 < k) (hlt : u k < w k) (hn : k ≤ n) :
    r n < s n :=
  sub_pos.mp (lt_of_lt_of_le (mul_pos (div_pos (sub_pos.mpr hlt) (by positivity))
    (zero_lt_one.trans_le (one_le hu hr _))) (pointwise_gap h hu hr hs hk hn))

theorem pointwise_slope {k : ℕ} (hk : 0 < k) (hc : Slope r c) (hb : Slope s b) :
    Real.exp ((w k-u k) / (k : ℝ)) * c ≤ b :=
  slope_transfer hu (bigger_nonneg h hu) hr hs (pointwise_nonneg h)
    (gap_nonneg h k hk) (pointwise_prefix h hk) hc hb

end Pointwise

section Erasure

-- The overlap-weighted sum collapses because q + δ = 1.
private theorem geom (δ : ℝ) (n : ℕ) :
    conv (fun k => (1-δ)^k) (fun j => 1 + (j : ℝ)*δ) n = n*(1-δ) := by
  induction n with
  | zero => simp [conv]
  | succ n ih =>
    have e : conv (fun k => (1-δ)^k) (fun j => 1 + (j : ℝ)*δ) (n+1) =
        conv (fun k => (1-δ)^k) (fun j => 1 + (j : ℝ)*δ) n * (1-δ) +
          (1-δ)*(1+(n : ℝ)*δ) := by
      unfold conv
      rw [sum_range_succ', sum_mul]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.zero_add, pow_one]
      refine congrArg (· + (1-δ)*(1+(n : ℝ)*δ)) (sum_congr rfl fun k _ => ?_)
      rw [pow_succ _ (k+1), show n-(k+1) = n-1-k by omega]
      ring
    rw [e, ih, Nat.cast_succ]
    ring

/-- The erasure envelope solves the recurrence identically in δ. -/
theorem erasure_rec (δ : ℝ) :
    Rec (fun k => 1 - (1-δ)^k) (fun n => 1 + (n : ℝ)*δ) := by
  have arith (n : ℕ) : 2 * (∑ j ∈ range n, (1 + (j : ℝ)*δ)) =
      (n : ℝ) * (1 + n*δ) + n*(1-δ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add 2, ih, Nat.cast_succ]
      ring
  refine ⟨by simp, fun n => ?_⟩
  have e (k : ℕ) : 1 + (1-(1-δ)^k) = 2-(1-δ)^k := by ring
  simp_rw [e, sub_mul]
  rw [sum_sub_distrib, ← mul_sum]
  have ref := sum_range_reflect (fun j => 1+(j : ℝ)*δ) (n+1)
  rw [Nat.add_sub_cancel] at ref
  have g := geom δ (n+1)
  simp only [conv, Nat.add_sub_cancel] at g
  rw [ref, g, arith, Nat.cast_succ]
  ring

theorem erasure_slope (δ : ℝ) : Slope (fun n => 1 + (n : ℝ)*δ) δ := by
  apply (tendsto_const_nhds (x := δ)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [add_sub_cancel_left]
  exact (mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)).symm

variable {δ : ℝ} (hu : ∀ k, 0 < k → 0 ≤ u k) (hr : Rec u r)
  (he : ∀ k : ℕ, 0 < k → u k ≤ 1-(1-δ)^k)

theorem upper_le (n : ℕ) : r n ≤ 1+(n : ℝ)*δ :=
  pointwise_le he hu hr (erasure_rec δ) n

theorem upper_gap {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (1-(1-δ)^k-u k) / (k : ℝ) * r (n-k) ≤ 1+(n : ℝ)*δ - r n :=
  pointwise_gap he hu hr (erasure_rec δ) hk hn

theorem upper_lt {k n : ℕ} (hk : 0 < k) (hlt : u k < 1-(1-δ)^k) (hn : k ≤ n) :
    r n < 1+(n : ℝ)*δ :=
  pointwise_lt he hu hr (erasure_rec δ) hk hlt hn

theorem upper_slope (hc : Slope r c) : c ≤ δ := by
  unfold Slope at hc
  apply le_of_tendsto hc
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply (div_le_iff (by positivity : (0 : ℝ) < n)).mpr
  linarith only [upper_le hu hr he n]

theorem upper_slope_gap {k : ℕ} (hk : 0 < k) (hc : Slope r c) :
    Real.exp ((1-(1-δ)^k-u k) / (k : ℝ)) * c ≤ δ :=
  pointwise_slope he hu hr (erasure_rec δ) hk hc (erasure_slope δ)

theorem upper_slope_lt {k : ℕ} (hk : 0 < k) (hlt : u k < 1-(1-δ)^k)
    (hc : Slope r c) (hd : 0 < δ) : c < δ := by
  rcases lt_or_ge 0 c with hpos | hzero
  · have he' : 1 < Real.exp ((1-(1-δ)^k-u k) / (k : ℝ)) :=
      Real.one_lt_exp_iff.mpr (div_pos (sub_pos.mpr hlt) (by positivity))
    exact (lt_mul_of_one_lt_left hpos he').trans_le (upper_slope_gap hu hr he hk hc)
  · exact hzero.trans_lt hd

end Erasure

section ZeroSlope

/-- A Cauchy-Schwarz obstruction to positive slope for abstract test
sequences. The inputs need not come from independent product laws. -/
theorem sublinear_sq (hu : ∀ k, 0 < k → (1 + u k)^2 ≤ 2) (hr : Rec u r) (n : ℕ) :
    (r n)^2 ≤ (n : ℝ) + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, hr.1]
    have ha : (∑ k ∈ range n, (1 + u (k+1))^2) ≤ (n : ℝ)*2 := by
      simpa using (sum_le_sum (s := range n) (f := fun k => (1 + u (k+1))^2)
        (g := fun _ => (2 : ℝ)) fun k _ => hu _ k.succ_pos)
    have hb : (∑ k ∈ range n, (r (n-1-k))^2) ≤ ∑ k ∈ range n, ((k : ℝ)+1) := by
      rw [← sum_range_reflect (fun k => (k : ℝ)+1)]
      exact sum_le_sum fun k _ => ih _ (by omega)
    have arith (m : ℕ) :
        2 * (∑ k ∈ range m, ((k : ℝ)+1)) = (m : ℝ)*(m+1) := by
      induction m with
      | zero => simp
      | succ m hm =>
        rw [sum_range_succ, mul_add, hm, Nat.cast_succ]
        ring
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (n : ℝ)^2)
    rw [← mul_pow, rec_eq hr, conv]
    refine (sum_mul_sq_le_sq_mul_sq (range n)
      (fun k => 1 + u (k+1)) (fun k => r (n-1-k))).trans ?_
    refine (mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_assoc, arith]
    ring

theorem zero_slope (hu : ∀ k, 0 < k → 0 ≤ u k)
    (ht : ∀ k, 0 < k → (1 + u k)^2 ≤ 2) (hr : Rec u r) : Slope r 0 := by
  have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := hdiv.sqrt
  rw [Real.sqrt_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · exact fun n => div_nonneg (sub_nonneg.mpr (one_le hu hr n)) (by positivity)
  · intro n
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, sq (n : ℝ), ← div_div]
    have hsq : (r n - 1)^2 ≤ (n : ℝ) := by
      linarith only [sublinear_sq ht hr n, one_le hu hr n]
    by_cases hn : n = 0
    · simp [hn]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity : (0 : ℝ) < n)).mpr hsq)
      (by positivity)

/-- A strictly positive first test and strict comparison at degree two
need not separate the slopes, even with bounded monotone inputs. -/
theorem strict_finite_equal_slopes :
    ∃ u w r s : ℕ → ℝ, Monotone u ∧ Monotone w ∧
      (∀ k, u k ∈ Set.Icc (0 : ℝ) 1 ∧ w k ∈ Set.Icc (0 : ℝ) 1) ∧
      Rec u r ∧ Rec w s ∧ Paired u w ∧ 0 < u 1 ∧ u 2 < w 2 ∧
      (∀ n, 2 ≤ n → r n < s n) ∧ Slope r 0 ∧ Slope s 0 := by
  let u := fun _ : ℕ => (1/4 : ℝ)
  let w := fun k : ℕ => if k ≤ 1 then (1/4 : ℝ) else 1/3
  have hu (k : ℕ) (_ : 0 < k) : 0 ≤ u k := by norm_num [u]
  have hw (k : ℕ) (_ : 0 < k) : 0 ≤ w k := by dsimp [w]; split <;> norm_num
  have hp : Paired u w := by
    refine ⟨by norm_num [u, w], fun j hj => ?_⟩
    have h₁ : ¬ 2*j ≤ 1 := by omega
    have h₂ : ¬ 2*j+1 ≤ 1 := by omega
    norm_num [u, w, h₁, h₂]
  have h2 : u 2 < w 2 := by norm_num [u, w]
  refine ⟨u, w, coeff u, coeff w, monotone_const, ?_, ?_, coeff_rec u, coeff_rec w, hp,
    by norm_num [u], h2, fun _ hn => paired_lt hu hw (coeff_rec u) (coeff_rec w) hp h2 hn,
    zero_slope hu ?_ (coeff_rec u), zero_slope hw ?_ (coeff_rec w)⟩
  · intro j k hjk
    dsimp [w]
    split_ifs <;> norm_num
    omega
  · intro k
    dsimp [u, w]
    split <;> norm_num [Set.mem_Icc]
  · intro k _
    norm_num [u]
  · intro k _
    dsimp [w]
    split <;> norm_num

end ZeroSlope

section BoundedTests

variable (hu : ∀ k, 0 < k → 0 ≤ u k) (h₁ : ∀ k, 0 < k → u k ≤ 1) (hr : Rec u r)

private theorem rec_deficit (n : ℕ) :
    (n : ℝ) * r n = 2 * (∑ k ∈ range n, r k) - conv (fun k => 1-u k) r n := by
  rw [rec_split hr]
  simp only [conv, sub_mul, one_mul, sum_sub_distrib, sum_range_reflect]
  ring

/-- The probability of correctly guessing a uniform switch cannot
increase with the number of reports. Only the recurrence and [0,1]
bounds on the tests enter the proof. -/
theorem normalized_antitone : Antitone (fun n : ℕ => r n / ((n : ℝ)+1)) := by
  apply antitone_nat_of_succ_le
  intro n
  have hm := monotone hu hr
  have hd := conv_succ (u := fun k => 1-u k) (fun k hk => sub_nonneg.mpr (h₁ k hk))
    hr.1 n (fun j _ => hm j.le_succ)
  have e := rec_deficit hr (n+1)
  rw [sum_range_succ, Nat.cast_succ] at e
  simp only [Nat.cast_succ]
  apply (div_le_div_iff (by positivity) (by positivity)).mpr
  linarith only [e, rec_deficit hr n, hd]

/-- The limit in (19) exists for every recurrence with bounded test inputs. -/
theorem slope_inf : Slope r (⨅ n : ℕ, r n / ((n : ℝ)+1)) := by
  have low : BddBelow (Set.range (fun n : ℕ => r n / ((n : ℝ)+1))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (zero_le_one.trans (one_le hu hr n)) (by positivity)
  have h := tendsto_atTop_ciInf (normalized_antitone hu h₁ hr) low
  have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (h.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv)).sub hdiv
  simp only [add_zero, mul_one, sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  field_simp

theorem paired_limits (hw : ∀ k, 0 < k → 0 ≤ w k) (h₂ : ∀ k, 0 < k → w k ≤ 1)
    (hs : Rec w s) (hp : Paired u w) :
    ∃ c b, Slope r c ∧ Slope s b ∧ Real.exp ((w 2-u 2)/6) * c ≤ b := by
  have hc := slope_inf hu h₁ hr
  have hb := slope_inf hw h₂ hs
  exact ⟨_, _, hc, hb, paired_slope hu hw hr hs hp hc hb⟩

end BoundedTests

-- Audit every public theorem in this module.
#print axioms monotone
#print axioms one_le
#print axioms compare
#print axioms transfer
#print axioms blocks
#print axioms slope_transfer
#print axioms paired_nonneg
#print axioms paired_prefix_at
#print axioms paired_prefix
#print axioms paired_le
#print axioms paired_gap
#print axioms paired_lt
#print axioms paired_slope
#print axioms paired_slope_lt
#print axioms paired_slope_log
#print axioms paired_gap_at
#print axioms paired_slope_at
#print axioms paired_eq_iff
#print axioms paired_slope_eq_iff
#print axioms pointwise_le
#print axioms pointwise_gap
#print axioms pointwise_lt
#print axioms pointwise_slope
#print axioms erasure_rec
#print axioms erasure_slope
#print axioms upper_le
#print axioms upper_gap
#print axioms upper_lt
#print axioms upper_slope
#print axioms upper_slope_gap
#print axioms upper_slope_lt
#print axioms sublinear_sq
#print axioms zero_slope
#print axioms strict_finite_equal_slopes
#print axioms normalized_antitone
#print axioms slope_inf
#print axioms paired_limits

end Switch.Repeat.Transfer
end
