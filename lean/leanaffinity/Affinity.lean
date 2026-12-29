import Repeated
import RepeatEquality
import PairedTransfer
import ReflectedSwitch

/-!
# Affinity bounds for independent repetitions of a pair of finite laws

All statements use the same word experiment, total variation and switch
envelope as the recurrence. In particular, common zeros are allowed.
-/

open Finset Filter Topology

noncomputable section
namespace Switch.Repeat.Affinity

variable {Z : Type} [Fintype Z] {a b : Z → ℝ} {d : ℝ}

/-- The Bhattacharyya coefficient of two rows. -/
def rho (a b : Z → ℝ) : ℝ := ∑ z, Real.sqrt (a z * b z)

theorem rho_nonneg (a b : Z → ℝ) : 0 ≤ rho a b :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem tv_nonneg (a b : Z → ℝ) : 0 ≤ tv a b :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem tv_le_one (ha : Prob a) (hb : Prob b) : tv a b ≤ 1 := by
  rw [← sub_nonneg, ← Equality.overlap ha b]
  exact sum_nonneg fun z _ => le_min (ha.nn z) (hb.nn z)

theorem sum_abs_sub (ha : Prob a) (hb : Prob b) :
    ∑ z, |a z - b z| = 2 * tv a b := by
  have step (z : Z) : |a z - b z| = a z + b z - 2 * min (a z) (b z) := by
    rcases le_total (a z) (b z) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [step]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ha.total, hb.total, Equality.overlap ha b]
  ring

section Radial

/-- The mean of points on a circle lies in its disk. The coordinates
`x i`, `y i` already include the mass `m i`, so zero masses need no division.
Equality forces every point of positive mass to be the mean. -/
theorem circle_mean {m x y : Z → ℝ} {p q : ℝ}
    (hm : ∀ i, 0 ≤ m i) (ht : 0 < ∑ i, m i)
    (hs : ∀ i, (x i)^2 + (y i)^2 = (m i)^2)
    (hx : ∑ i, x i = p * ∑ i, m i) (hy : ∑ i, y i = q * ∑ i, m i) :
    p^2 + q^2 ≤ 1 ∧
      (p^2 + q^2 = 1 → ∀ i, x i = p * m i ∧ y i = q * m i) := by
  let D (i : Z) := (1 + p^2 + q^2) * m i - 2*p*x i - 2*q*y i
  have identity (i : Z) :
      (x i - p * m i)^2 + (y i - q * m i)^2 = m i * D i := by
    dsimp [D]
    linear_combination hs i
  have nn (i : Z) (_ : i ∈ univ) : 0 ≤ D i := by
    rcases (hm i).eq_or_lt with h | h
    · have hxi : x i = 0 := by nlinarith only [hs i, h, sq_nonneg (y i)]
      have hyi : y i = 0 := by nlinarith only [hs i, h, hxi]
      simp [D, ← h, hxi, hyi]
    · apply nonneg_of_mul_nonneg_right _ h
      rw [← identity]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have total : ∑ i, D i = (1 - (p^2 + q^2)) * ∑ i, m i := by
    dsimp [D]
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hx, hy]
    ring
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ ht
    rw [← total]
    exact sum_nonneg nn
  · intro h i
    rw [h, sub_self, zero_mul] at total
    have hi := identity i
    rw [((sum_eq_zero_iff_of_nonneg nn).mp total) i (mem_univ _), mul_zero] at hi
    constructor
    · nlinarith only [hi, sq_nonneg (y i - q * m i)]
    · nlinarith only [hi, sq_nonneg (x i - p * m i)]

private theorem radial (ha : Prob a) (hb : Prob b) :
    (tv a b)^2 + (rho a b)^2 ≤ 1 ∧
      ((tv a b)^2 + (rho a b)^2 = 1 → Refines a b (tv a b)) := by
  have total : ∑ z, (a z + b z) = 2 := by
    rw [sum_add_distrib, ha.total, hb.total]
    norm_num
  have h := circle_mean (m := fun z => a z + b z) (x := fun z => |a z - b z|)
    (y := fun z => 2 * Real.sqrt (a z * b z)) (p := tv a b) (q := rho a b)
    (fun z => add_nonneg (ha.nn z) (hb.nn z)) (by rw [total]; norm_num)
    (fun z => by
      rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg (ha.nn z) (hb.nn z))]
      ring)
    (by rw [total, sum_abs_sub ha hb, mul_comm])
    (by rw [total, ← mul_sum, mul_comm]; rfl)
  exact ⟨h.1, fun he z => (h.2 he z).1⟩

theorem tv_sq_add_rho_sq_le_one (ha : Prob a) (hb : Prob b) :
    (tv a b)^2 + (rho a b)^2 ≤ 1 :=
  (radial ha hb).1

theorem rho_le_one (ha : Prob a) (hb : Prob b) : rho a b ≤ 1 := by
  nlinarith only [tv_sq_add_rho_sq_le_one ha hb, sq_nonneg (tv a b)]

theorem rho_lt_one (ha : Prob a) (hb : Prob b) (hd : 0 < tv a b) : rho a b < 1 := by
  nlinarith only [tv_sq_add_rho_sq_le_one ha hb, sq_pos_of_pos hd]

theorem rho_le_sqrt (ha : Prob a) (hb : Prob b) (hd : tv a b = d) :
    rho a b ≤ Real.sqrt (1 - d^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [← hd]
  linarith only [tv_sq_add_rho_sq_le_one ha hb]

theorem sqrt_gap_le (ha : Prob a) (hb : Prob b) (hd : tv a b = d) :
    1 - Real.sqrt (1 - d^2) ≤ 1 - rho a b :=
  sub_le_sub_left (rho_le_sqrt ha hb hd) _

/-- At fixed variation equality is exactly the pointwise condition
`Refines`. This formulation also covers both endpoints. -/
theorem rho_eq_sqrt_iff_refines (ha : Prob a) (hb : Prob b) (hd : tv a b = d) :
    rho a b = Real.sqrt (1 - d^2) ↔ Refines a b d := by
  have hd2 : 0 ≤ 1 - d^2 := by
    rw [← hd]
    nlinarith only [tv_sq_add_rho_sq_le_one ha hb, sq_nonneg (rho a b)]
  constructor
  · intro h
    rw [← hd]
    apply (radial ha hb).2
    rw [h, Real.sq_sqrt hd2, hd]
    ring
  · intro h
    have point (z : Z) :
        2 * Real.sqrt (a z * b z) = Real.sqrt (1 - d^2) * (a z + b z) := by
      have hs := congrArg (fun t : ℝ => t^2) (h z)
      dsimp at hs
      rw [sq_abs] at hs
      have ht : (2 * Real.sqrt (a z * b z))^2 =
          (Real.sqrt (1 - d^2) * (a z + b z))^2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (ha.nn z) (hb.nn z)),
            mul_pow, Real.sq_sqrt hd2]
        linear_combination -hs
      apply_fun Real.sqrt at ht
      rwa [Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)),
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (ha.nn z) (hb.nn z)))] at ht
    have ht := sum_congr (s₁ := univ) rfl (fun z _ => point z)
    rw [← mul_sum, ← mul_sum, sum_add_distrib, ha.total, hb.total] at ht
    unfold rho
    linarith only [ht]

end Radial

section Overlap

/-- Tensorization before taking any inequalities. -/
theorem rho_iid (ha : Prob a) (hb : Prob b) (n : ℕ) :
    rho (iid a n) (iid b n) = rho a b ^ n := by
  unfold rho
  rw [← Equality.sum_iid (fun z => Real.sqrt (a z * b z))]
  refine sum_congr rfl fun z _ => ?_
  have hs : (iid (fun i => Real.sqrt (a i * b i)) n z)^2 = iid a n z * iid b n z := by
    unfold iid
    rw [← prod_pow, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => Real.sq_sqrt (mul_nonneg (ha.nn _) (hb.nn _))
  rw [← hs]
  exact Real.sqrt_sq (prod_nonneg fun _ _ => Real.sqrt_nonneg _)

private theorem min_le_sqrt_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y ≤ Real.sqrt (x * y) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hx hy) hx

theorem overlap_le_rho (ha : Prob a) (hb : Prob b) : 1 - tv a b ≤ rho a b := by
  rw [← Equality.overlap ha b]
  exact sum_le_sum fun z _ => min_le_sqrt_mul (ha.nn z) (hb.nn z)

/-- The overlap bound is exact precisely when every shared symbol
has the same probability under both rows. -/
theorem rho_eq_overlap_iff (ha : Prob a) (hb : Prob b) :
    rho a b = 1 - tv a b ↔ ∀ z, 0 < a z → 0 < b z → a z = b z := by
  rw [← Equality.overlap ha b]
  unfold rho
  constructor
  · intro h z hza hzb
    rw [← sub_eq_zero, ← sum_sub_distrib] at h
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sub_nonneg.mpr (min_le_sqrt_mul (ha.nn i) (hb.nn i)))).mp h z (mem_univ z)
    have hs := Real.sq_sqrt (mul_nonneg (ha.nn z) (hb.nn z))
    rw [sub_eq_zero.mp hz, sq] at hs
    rcases le_total (a z) (b z) with hl | hl
    · rw [min_eq_left hl] at hs
      exact mul_left_cancel₀ hza.ne' hs
    · rw [min_eq_right hl] at hs
      exact (mul_right_cancel₀ hzb.ne' hs).symm
  · intro h
    refine sum_congr rfl fun z _ => ?_
    rcases (ha.nn z).eq_or_lt with hx | hx
    · simp [← hx, min_eq_left (hb.nn z)]
    rcases (hb.nn z).eq_or_lt with hy | hy
    · simp [← hy, min_eq_right (ha.nn z)]
    rw [h z hx hy, min_self, ← sq, Real.sqrt_sq hy.le]

theorem v_nonneg (a b : Z → ℝ) (n : ℕ) : 0 ≤ v a b n :=
  tv_nonneg _ _

theorem v_le_one (ha : Prob a) (hb : Prob b) (n : ℕ) : v a b n ≤ 1 :=
  tv_le_one (Equality.prob_iid ha n) (Equality.prob_iid hb n)

/-- The empty word contributes one even for disjoint supports. -/
theorem one_sub_v_le_pow (ha : Prob a) (hb : Prob b) (n : ℕ) :
    1 - v a b n ≤ rho a b ^ n := by
  rw [← rho_iid ha hb]
  exact overlap_le_rho (Equality.prob_iid ha n) (Equality.prob_iid hb n)

/-- Common bound for all pairs of rows at the same total variation. -/
theorem one_sub_v_le_sqrt_pow (ha : Prob a) (hb : Prob b) (hd : tv a b = d) (n : ℕ) :
    1 - v a b n ≤ Real.sqrt (1 - d^2) ^ n :=
  (one_sub_v_le_pow ha hb n).trans
    (pow_le_pow_left (rho_nonneg a b) (rho_le_sqrt ha hb hd) n)

theorem tendsto_pow_mul_one_sub_v (ha : Prob a) (hb : Prob b) (hd : 0 < tv a b) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^k * (1 - v a b n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_const_mul_const_pow_of_lt_one k (rho_nonneg a b) (rho_lt_one ha hb hd))
    (fun n => mul_nonneg (by positivity) (sub_nonneg.mpr (v_le_one ha hb n)))
    (fun n => mul_le_mul_of_nonneg_left (one_sub_v_le_pow ha hb n) (by positivity))

theorem tendsto_v (ha : Prob a) (hb : Prob b) (hd : 0 < tv a b) :
    Tendsto (v a b) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pow_mul_one_sub_v ha hb hd 0)

theorem tendsto_mul_one_sub_v (ha : Prob a) (hb : Prob b) (hd : 0 < tv a b) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - v a b n)) atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_one_sub_v ha hb hd 1

end Overlap

section SwitchLimit

/-- The erasure comparison uses its own disclosure probability `1 - rho a b`.
It does not require the two tests to agree at length one. -/
private theorem erasure_lower (ha : Prob a) (hb : Prob b) (k : ℕ) (_ : 0 < k) :
    1 - (1 - (1 - rho a b))^k ≤ v a b k := by
  rw [sub_sub_cancel]
  exact sub_le_comm.mp (one_sub_v_le_pow ha hb k)

private theorem erasure_nonneg (ha : Prob a) (hb : Prob b) (k : ℕ) (_ : 0 < k) :
    0 ≤ 1 - (1 - (1 - rho a b))^k := by
  rw [sub_sub_cancel]
  exact sub_nonneg.mpr (pow_le_one k (rho_nonneg a b) (rho_le_one ha hb))

/-- Lower bound on the whole envelope, without an asymptotic error term. -/
theorem erasure_le_R (ha : Prob a) (hb : Prob b) (n : ℕ) :
    1 + (n : ℝ) * (1 - rho a b) ≤ R a b n :=
  Transfer.pointwise_le (erasure_lower ha hb) (erasure_nonneg ha hb)
    (Transfer.erasure_rec (1 - rho a b)) (Reflected.repeated_rec ha hb) n

theorem normalized_lower (ha : Prob a) (hb : Prob b) (n : ℕ) :
    1 - rho a b ≤ R a b n / ((n : ℝ) + 1) := by
  apply (le_div_iff (by positivity : 0 < (n : ℝ) + 1)).mpr
  linarith only [erasure_le_R ha hb n, rho_nonneg a b]

/-- The infimum over actual finite switch experiments. -/
def rate (a b : Z → ℝ) : ℝ := ⨅ n : ℕ, R a b n / ((n : ℝ) + 1)

theorem tendsto_normalized (ha : Prob a) (hb : Prob b) :
    Tendsto (fun n : ℕ => R a b n / ((n : ℝ) + 1)) atTop (𝓝 (rate a b)) := by
  apply tendsto_atTop_ciInf (Transfer.normalized_antitone (fun k _ => v_nonneg a b k)
    (fun k _ => v_le_one ha hb k) (Reflected.repeated_rec ha hb))
  refine ⟨1 - rho a b, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact normalized_lower ha hb n

/-- The same limit for the book's excess price `J n = R n - 1` divided by `n`. -/
theorem slope_rate (ha : Prob a) (hb : Prob b) : Transfer.Slope (R a b) (rate a b) :=
  Transfer.slope_inf (fun k _ => v_nonneg a b k) (fun k _ => v_le_one ha hb k)
    (Reflected.repeated_rec ha hb)

theorem one_sub_rho_le_rate (ha : Prob a) (hb : Prob b) : 1 - rho a b ≤ rate a b :=
  le_ciInf (normalized_lower ha hb)

theorem rate_le_tv (ha : Prob a) (hb : Prob b) : rate a b ≤ tv a b :=
  Transfer.upper_slope (fun k _ => v_nonneg a b k) (Reflected.repeated_rec ha hb)
    (fun k _ => Equality.v_le_erasure ha hb rfl k) (slope_rate ha hb)

theorem rate_pos (ha : Prob a) (hb : Prob b) (hd : 0 < tv a b) : 0 < rate a b :=
  (sub_pos.mpr (rho_lt_one ha hb hd)).trans_le (one_sub_rho_le_rate ha hb)

theorem one_sub_rho_le_liminf (ha : Prob a) (hb : Prob b) :
    1 - rho a b ≤ liminf (fun n : ℕ => R a b n / ((n : ℝ) + 1)) atTop := by
  rw [(tendsto_normalized ha hb).liminf_eq]
  exact one_sub_rho_le_rate ha hb

theorem normalized_limit (ha : Prob a) (hb : Prob b) (hd : 0 < tv a b) :
    ∃ c : ℝ, 0 < c ∧ 1 - rho a b ≤ c ∧ c ≤ tv a b ∧
      Tendsto (fun n : ℕ => R a b n / ((n : ℝ) + 1)) atTop (𝓝 c) ∧
      Transfer.Slope (R a b) c :=
  ⟨rate a b, rate_pos ha hb hd, one_sub_rho_le_rate ha hb, rate_le_tv ha hb,
    tendsto_normalized ha hb, slope_rate ha hb⟩

/-- A gap at the first report survives in the limiting slope. -/
theorem rate_lower_exp (ha : Prob a) (hb : Prob b) :
    Real.exp (tv a b - (1 - rho a b)) * (1 - rho a b) ≤ rate a b := by
  have h := Transfer.pointwise_slope (erasure_lower ha hb) (erasure_nonneg ha hb)
    (Transfer.erasure_rec (1 - rho a b)) (Reflected.repeated_rec ha hb) (k := 1)
    zero_lt_one (Transfer.erasure_slope _) (slope_rate ha hb)
  simpa only [Equality.v_one, pow_one, sub_sub_cancel, Nat.cast_one, div_one] using h

/-- Equality in the lower slope bound is the erasure case, including
identical rows and disjoint supports. -/
theorem rate_eq_lower_iff (ha : Prob a) (hb : Prob b) :
    rate a b = 1 - rho a b ↔ ∀ z, 0 < a z → 0 < b z → a z = b z := by
  rw [← rho_eq_overlap_iff ha hb]
  constructor
  · intro h
    refine le_antisymm ?_ (overlap_le_rho ha hb)
    by_contra! hlt
    have hg : 1 - rho a b < tv a b := by linarith only [hlt]
    have hd : 0 < tv a b := (sub_nonneg.mpr (rho_le_one ha hb)).trans_lt hg
    have hpos := rate_pos ha hb hd
    rw [h] at hpos
    have hstrict := lt_mul_of_one_lt_left hpos (Real.one_lt_exp_iff.mpr (sub_pos.mpr hg))
    exact (lt_irrefl _ ((hstrict.trans_le (rate_lower_exp ha hb)).trans_eq h))
  · intro h
    apply le_antisymm _ (one_sub_rho_le_rate ha hb)
    rw [h, sub_sub_cancel]
    exact rate_le_tv ha hb

/-- The positive variation hypothesis cannot be dropped. -/
theorem zero_tv (ha : Prob a) (hb : Prob b) (hd : tv a b = 0) :
    rho a b = 1 ∧ rate a b = 0 ∧ ∀ n, v a b n = 0 ∧ R a b n = 1 := by
  have hρ := overlap_le_rho ha hb
  rw [hd, sub_zero] at hρ
  have he : rho a b = 1 := le_antisymm (rho_le_one ha hb) hρ
  refine ⟨he, ?_, fun n => ⟨?_, ?_⟩⟩
  · linarith only [he, hd, rate_le_tv ha hb, one_sub_rho_le_rate ha hb]
  · exact le_antisymm (by simpa using Equality.v_le_erasure ha hb hd n) (v_nonneg a b n)
  · have hl := erasure_le_R ha hb n
    have hu := Transfer.upper_le (fun k _ => v_nonneg a b k) (Reflected.repeated_rec ha hb)
      (fun k _ => Equality.v_le_erasure ha hb hd k) n
    exact le_antisymm (by simpa using hu) (by simpa [he] using hl)

end SwitchLimit

section Remainder

variable {u r : ℕ → ℝ}

/-- The decrease of the normalized envelope over one step, after clearing
denominators, costs at most the cumulative testing deficit. -/
theorem step_deficit (hu : ∀ k, 0 < k → 0 ≤ u k) (h₁ : ∀ k, 0 < k → u k ≤ 1)
    (hr : Rec u r) (n : ℕ) :
    ((n : ℝ) + 2) * r n - ((n : ℝ) + 1) * r (n+1) ≤
      ∑ k ∈ range (n+1), (1 - u (k+1)) := by
  have hm := Transfer.normalized_antitone hu h₁ hr
  have inc (j : ℕ) : r (j+1) - r j ≤ 1 := by
    have top := hm (Nat.zero_le j)
    have step := hm (Nat.le_succ j)
    simp only [Nat.cast_zero, zero_add, hr.1, div_one] at top
    rw [div_le_iff (by positivity)] at top
    simp only [Nat.cast_succ] at step
    rw [div_le_div_iff (by positivity) (by positivity)] at step
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (j : ℝ) + 1)
    linarith only [top, step]
  have prev : (n : ℝ) * r n =
      ∑ k ∈ range n, (1 + u (k+1)) * r (n-(k+1)) := by
    cases n with
    | zero => simp
    | succ m => simpa only [Nat.cast_succ, Nat.succ_sub_succ_eq_sub] using hr.2 m
  have next := hr.2 n
  rw [sum_range_succ, Nat.sub_self, hr.1, mul_one] at next
  have telescoping := sum_range_sub' (fun k => r (n-k)) n
  simp only [Nat.sub_zero, Nat.sub_self, hr.1] at telescoping
  have diff :
      ∑ k ∈ range n, (2 * (r (n-k) - r (n-(k+1))) - (1 - u (k+1))) ≤
      ∑ k ∈ range n, ((1 + u (k+1)) * r (n-k) - (1 + u (k+1)) * r (n-(k+1))) := by
    refine sum_le_sum fun k hk => ?_
    have h := mem_range.mp hk
    have hi := inc (n-(k+1))
    rw [show n-(k+1)+1 = n-k by omega] at hi
    nlinarith only [mul_nonneg (sub_nonneg.mpr (h₁ _ k.succ_pos)) (sub_nonneg.mpr hi)]
  rw [sum_sub_distrib, ← mul_sum, telescoping] at diff
  conv_rhs at diff => rw [sum_sub_distrib, ← prev]
  rw [sum_range_succ]
  linarith only [next, diff]

/-- Subtracting a uniform bound on the sum of deficits gives a monotone
lower approximation to the same limiting slope. -/
theorem corrected_monotone (hu : ∀ k, 0 < k → 0 ≤ u k) (h₁ : ∀ k, 0 < k → u k ≤ 1)
    (hr : Rec u r) {C : ℝ} (hC : ∀ n : ℕ, ∑ k ∈ range n, (1 - u (k+1)) ≤ C) :
    Monotone (fun n : ℕ => (r n - C) / ((n : ℝ) + 1)) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [Nat.cast_succ]
  apply (div_le_div_iff (by positivity) (by positivity)).mpr
  linarith only [(step_deficit hu h₁ hr n).trans (hC (n+1))]

theorem sum_deficit_le (ha : Prob a) (hb : Prob b) (hd : 0 < tv a b) (n : ℕ) :
    ∑ k ∈ range n, (1 - v a b (k+1)) ≤ rho a b / (1 - rho a b) := by
  apply le_trans (sum_le_sum fun k _ => one_sub_v_le_pow ha hb (k+1))
  simp_rw [pow_succ]
  rw [← sum_mul, le_div_iff (sub_pos.mpr (rho_lt_one ha hb hd)),
    mul_right_comm, geom_sum_mul_neg]
  exact mul_le_of_le_one_left (rho_nonneg a b) (sub_le_self _ (pow_nonneg (rho_nonneg a b) n))

/-- A two-sided certificate for the limiting rate from any finite experiment. -/
theorem normalized_remainder (ha : Prob a) (hb : Prob b) (hd : 0 < tv a b) (n : ℕ) :
    0 ≤ R a b n / ((n : ℝ) + 1) - rate a b ∧
    R a b n / ((n : ℝ) + 1) - rate a b ≤
      (rho a b / (1 - rho a b)) / ((n : ℝ) + 1) := by
  have hr := Reflected.repeated_rec ha hb
  have hu : ∀ k, 0 < k → 0 ≤ v a b k := fun k _ => v_nonneg a b k
  have h₁ : ∀ k, 0 < k → v a b k ≤ 1 := fun k _ => v_le_one ha hb k
  constructor
  · exact sub_nonneg.mpr ((Transfer.normalized_antitone hu h₁ hr).le_of_tendsto
      (tendsto_normalized ha hb) n)
  · rw [sub_le_comm, ← sub_div]
    apply ge_of_tendsto (tendsto_normalized ha hb)
    filter_upwards [eventually_ge_atTop n] with m hnm
    apply (corrected_monotone hu h₁ hr (sum_deficit_le ha hb hd) hnm).trans
    exact div_le_div_of_nonneg_right
      (sub_le_self _ (div_nonneg (rho_nonneg a b) (sub_nonneg.mpr (rho_le_one ha hb))))
      (by positivity)

/-- For the actual three-symbol erasure experiment the normalized switch
error is exactly reciprocal in length even though overlap is geometric. -/
theorem normalized_erasure_gap (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ) :
    let a := Equality.erasure d true
    let b := Equality.erasure d false
    R a b n / ((n : ℝ) + 1) - rate a b = (1 - d) / ((n : ℝ) + 1) := by
  let a := Equality.erasure d true
  let b := Equality.erasure d false
  have ha : Prob a := Equality.prob_erasure hd0 hd1 _
  have hb : Prob b := Equality.prob_erasure hd0 hd1 _
  have hr : R a b = fun k : ℕ => 1 + (k : ℝ) * d := by
    funext k
    have he : v a b = fun j => 1 - (1-d)^j := funext (Equality.v_erasure hd0 hd1)
    have hrec := Reflected.repeated_rec ha hb
    have hn : ∀ j, 0 < j → 0 ≤ v a b j := fun j _ => v_nonneg a b j
    rw [he] at hrec hn
    exact le_antisymm
      (Transfer.pointwise_le (fun _ _ => le_rfl) hn hrec (Transfer.erasure_rec d) k)
      (Transfer.pointwise_le (fun _ _ => le_rfl) hn (Transfer.erasure_rec d) hrec k)
  have hs := slope_rate ha hb
  rw [hr] at hs
  have heq := tendsto_nhds_unique hs (Transfer.erasure_slope d)
  change R a b n / ((n : ℝ) + 1) - rate a b = _
  rw [hr, heq]
  field_simp
  ring

end Remainder

/- Reusable interfaces and kernel dependency checks. -/
#check rho_lt_one
#check rho_eq_sqrt_iff_refines
#check one_sub_v_le_pow
#check one_sub_v_le_sqrt_pow
#check tendsto_v
#check tendsto_mul_one_sub_v
#check erasure_le_R
#check one_sub_rho_le_liminf
#check normalized_limit
#check rate_eq_lower_iff
#check normalized_remainder

#print axioms rho_eq_sqrt_iff_refines
#print axioms rho_lt_one
#print axioms one_sub_v_le_pow
#print axioms one_sub_v_le_sqrt_pow
#print axioms tendsto_v
#print axioms tendsto_mul_one_sub_v
#print axioms erasure_le_R
#print axioms one_sub_rho_le_liminf
#print axioms normalized_limit
#print axioms rate_eq_lower_iff
#print axioms zero_tv
#print axioms normalized_remainder
#print axioms normalized_erasure_gap

end Switch.Repeat.Affinity

end
