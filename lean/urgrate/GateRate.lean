import GateModels
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# The two prices for recursive majority of three

We iterate the actual transfer from GateModels. The cone and rate arguments
only concern the prices. They do not establish admissibility of a discount.

The useful coordinate is A - (8 - 3r) B. At a characteristic root r this
coordinate scales by r, so the cone gives sharp bounds without a limit.
-/

noncomputable section
namespace Unread

/-- Prices at a bit and after each application of the same three-child rule. -/
def seq3 (k : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | h + 1 =>
    let p := seq3 k h
    (nextA k p.1 p.2, nextB k p.1 p.2)

@[simp] theorem seq3_zero (k : ℝ) : seq3 k 0 = (1, 0) := rfl

theorem seq3_succ (k : ℝ) (h : ℕ) :
    seq3 k (h + 1) =
      (nextA k (seq3 k h).1 (seq3 k h).2, nextB k (seq3 k h).1 (seq3 k h).2) := rfl

@[simp] theorem seq3_one (k : ℝ) : seq3 k 1 = (8/3, 1/3) := by
  rw [seq3_succ, seq3_zero]
  simp [nextA, nextB]

/-- The slack in the upper bound on the second price after one step. -/
theorem nextA_sub_eight_nextB (k A B : ℝ) :
    nextA k A B - 8 * nextB k A B = (5 - 13*k) * B := by
  unfold nextA nextB
  ring

theorem nextA_lower {k A B : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ B) (hc : 8*B ≤ A) :
    21/8 * A ≤ nextA k A B := by
  unfold nextA
  linarith only [hc, mul_nonneg hk hb]

/-- A single step can be used even when the parameter changes between levels. -/
theorem next3_invariant {k A B : ℝ} (hk : 0 ≤ k) (hu : k ≤ 5/13)
    (ha : 0 < A) (hb : 0 ≤ B) (hc : 8*B ≤ A) :
    0 < nextA k A B ∧ 0 ≤ nextB k A B ∧ 8 * nextB k A B ≤ nextA k A B := by
  refine ⟨lt_of_lt_of_le (mul_pos (by norm_num) ha) (nextA_lower hk hb hc), ?_, ?_⟩
  · unfold nextB
    linarith only [hb, hc, mul_nonneg hk hb]
  · rw [← sub_nonneg, nextA_sub_eight_nextB]
    exact mul_nonneg (by linarith only [hu]) hb

theorem seq3_invariant {k : ℝ} (hk : 0 ≤ k) (hu : k ≤ 5/13) (h : ℕ) :
    0 < (seq3 k h).1 ∧ 0 ≤ (seq3 k h).2 ∧ 8 * (seq3 k h).2 ≤ (seq3 k h).1 := by
  induction h with
  | zero => norm_num
  | succ h ih => exact next3_invariant hk hu ih.1 ih.2.1 ih.2.2

/-- The range of the two transfers used in the text. -/
theorem seq3_bounds {k : ℝ} (hk : 0 ≤ k) (hu : k ≤ 1/4) (h : ℕ) :
    0 < (seq3 k h).1 ∧ 0 ≤ (seq3 k h).2 ∧ 8 * (seq3 k h).2 ≤ (seq3 k h).1 :=
  seq3_invariant hk (by linarith only [hu]) h

/-- Sharp for nonnegative k. Height two already forces the upper endpoint. -/
theorem seq3_cone_iff {k : ℝ} (hk : 0 ≤ k) :
    (∀ h, 8 * (seq3 k h).2 ≤ (seq3 k h).1) ↔ k ≤ 5/13 := by
  refine ⟨fun hall => ?_, fun hu h => (seq3_invariant hk hu h).2.2⟩
  have h2 := hall (1 + 1)
  rw [seq3_succ, seq3_one, ← sub_nonneg, nextA_sub_eight_nextB] at h2
  change 0 ≤ (5 - 13*k) * (1/3) at h2
  linarith only [h2]

/-! ## Elimination with no division by a price or by a parameter -/

theorem seq3_recurrence (k : ℝ) (h : ℕ) :
    (seq3 k (h + 2)).1 = ((6 + 5*k)/3) * (seq3 k (h + 1)).1 +
      ((5 - 13*k)/3) * (seq3 k h).1 := by
  rw [seq3_succ, seq3_succ]
  dsimp only [nextA, nextB]
  ring

theorem seq3_recurrence_snd (k : ℝ) (h : ℕ) :
    (seq3 k (h + 2)).2 = ((6 + 5*k)/3) * (seq3 k (h + 1)).2 +
      ((5 - 13*k)/3) * (seq3 k h).2 := by
  rw [seq3_succ, seq3_succ]
  dsimp only [nextA, nextB]
  ring

theorem seq3_partition (h : ℕ) :
    (seq3 0 (h + 2)).1 = 2 * (seq3 0 (h + 1)).1 + 5/3 * (seq3 0 h).1 := by
  rw [seq3_recurrence]
  norm_num

theorem seq3_tree (h : ℕ) :
    (seq3 (1/4) (h + 2)).1 =
      29/12 * (seq3 (1/4) (h + 1)).1 + 7/12 * (seq3 (1/4) h).1 := by
  rw [seq3_recurrence]
  norm_num

/-- Compare with the numerical benchmark in §1 without assuming its optimality. -/
theorem seq3_two :
    (seq3 0 2).1 = 7 ∧ (seq3 (1/4) 2).1 = 253/36 ∧
    571/81 - (seq3 (1/4) 2).1 = 7/324 := by
  rw [seq3_partition 0, seq3_tree 0]
  norm_num

/-! ## Strict comparison of the prices -/

/-- The parameter multiplies a strictly positive quantity in the recurrence. -/
theorem seq3_forcing_pos {k : ℝ} (hk : 0 ≤ k) (hu : k ≤ 5/13) (h : ℕ) :
    0 < 5 * (seq3 k (h + 1)).1 - 13 * (seq3 k h).1 := by
  obtain ⟨ha, hb, hc⟩ := seq3_invariant hk hu h
  rw [seq3_succ]
  dsimp only
  linarith only [ha, nextA_lower hk hb hc]

/-- After the initial tie, the first-price difference grows at every step. -/
theorem seq3_gap_increases {k l : ℝ} (hk : 0 ≤ k) (hlt : k < l) (hu : l ≤ 5/13)
    (h : ℕ) :
    0 ≤ (seq3 l (h + 1)).1 - (seq3 k (h + 1)).1 ∧
    (seq3 l (h + 1)).1 - (seq3 k (h + 1)).1 <
      (seq3 l (h + 2)).1 - (seq3 k (h + 2)).1 := by
  let d (n : ℕ) := (seq3 l n).1 - (seq3 k n).1
  have step (n : ℕ) (h0 : 0 ≤ d n) (h1 : 0 ≤ d (n + 1)) : d (n + 1) < d (n + 2) := by
    have hc : 0 ≤ (6 + 5*l)/3 - 1 := by linarith only [hk, hlt]
    have hd : 0 ≤ (5 - 13*l)/3 := by linarith only [hu]
    have hf := mul_pos (sub_pos.mpr hlt) (seq3_forcing_pos hk (hlt.le.trans hu) n)
    dsimp only [d] at h0 h1 ⊢
    rw [seq3_recurrence, seq3_recurrence]
    linarith only [hf, mul_nonneg hc h1, mul_nonneg hd h0]
  induction h with
  | zero => exact ⟨by simp, step 0 (by simp [d]) (by simp [d])⟩
  | succ h ih =>
    have hn := ih.1.trans ih.2.le
    exact ⟨hn, step (h + 1) ih.1 hn⟩

theorem seq3_strict {k l : ℝ} (hk : 0 ≤ k) (hlt : k < l) (hu : l ≤ 5/13)
    {h : ℕ} (hh : 2 ≤ h) : (seq3 k h).1 < (seq3 l h).1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [Nat.add_comm]
  obtain ⟨h0, h1⟩ := seq3_gap_increases hk hlt hu n
  exact sub_pos.mp (lt_of_le_of_lt h0 h1)

theorem seq3_gap {h : ℕ} (hh : 2 ≤ h) :
    (seq3 0 h).1 < (seq3 (1/4) h).1 :=
  seq3_strict le_rfl (by norm_num) (by norm_num) hh

/-- Exactly when a common multiplier preserves strict separation. -/
theorem seq3_scaled_gap_iff (δ : ℝ) (h : ℕ) :
    δ * (seq3 0 h).1 < δ * (seq3 (1/4) h).1 ↔ 0 < δ ∧ 2 ≤ h := by
  match h with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    have hh : 2 ≤ n + 2 := Nat.le_add_left 2 n
    rw [← sub_pos, ← mul_sub, mul_pos_iff_of_pos_right (sub_pos.mpr (seq3_gap hh)),
      and_iff_left hh]

/-- The second update has a negative coefficient. Its difference u satisfies
3u(n+1) + (2-5l)u(n) = f(n) with strictly increasing f and 0 ≤ 2-5l ≤ 3. -/
theorem seq3_snd_strict {k l : ℝ} (hk : 0 ≤ k) (hlt : k < l) (hu : l ≤ 5/13)
    {h : ℕ} (hh : 2 ≤ h) : (seq3 k h).2 < (seq3 l h).2 := by
  let u (n : ℕ) := (seq3 l n).2 - (seq3 k n).2
  have eqn (n : ℕ) : 3 * u (n + 1) + (2 - 5*l) * u n =
      (seq3 l n).1 - (seq3 k n).1 + 5*(l-k) * (seq3 k n).2 := by
    dsimp only [u]
    rw [seq3_succ, seq3_succ]
    dsimp only [nextB]
    ring
  have step (n : ℕ) (h0 : 0 ≤ u n) (h1 : 0 ≤ u (n + 1)) : 0 < u (n + 2) := by
    have hd : (seq3 l n).1 - (seq3 k n).1 ≤
        (seq3 l (n + 1)).1 - (seq3 k (n + 1)).1 := by
      cases n with
      | zero => simp
      | succ m => exact (seq3_gap_increases hk hlt hu m).2.le
    have hb : (seq3 k n).2 < (seq3 k (n + 1)).2 := by
      obtain ⟨ha, hnn, hc⟩ := seq3_invariant hk (hlt.le.trans hu) n
      rw [seq3_succ]
      dsimp only [nextB]
      linarith only [ha, hc, mul_nonneg hk hnn]
    have hf := mul_lt_mul_of_pos_left hb (show 0 < 5*(l-k) by linarith only [hlt])
    have hq : 0 ≤ 2 - 5*l := by linarith only [hu]
    have hr : 0 ≤ 1 + 5*l := by linarith only [hk, hlt]
    linarith only [eqn n, eqn (n + 1), hd, hf, mul_nonneg hq h0, mul_nonneg hr h1]
  have weak (n : ℕ) : 0 ≤ u n ∧ 0 ≤ u (n + 1) := by
    induction n with
    | zero => simp [u]
    | succ n ih => exact ⟨ih.2, (step n ih.1 ih.2).le⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [Nat.add_comm]
  exact sub_pos.mp (step n (weak n).1 (weak n).2)

/-! ## The positive characteristic root -/

/-- The larger root of 3x² - (6 + 5k)x - (5 - 13k) on the cone range. -/
def rate3 (k : ℝ) : ℝ :=
  (6 + 5*k + Real.sqrt ((6 + 5*k)^2 + 12*(5 - 13*k))) / 6

theorem rate3_pos {k : ℝ} (hk : 0 ≤ k) : 0 < rate3 k := by
  unfold rate3
  linarith only [hk, Real.sqrt_nonneg ((6 + 5*k)^2 + 12*(5 - 13*k))]

theorem rate3_eq {k : ℝ} (hu : k ≤ 5/13) :
    3 * rate3 k ^ 2 = (6 + 5*k) * rate3 k + (5 - 13*k) := by
  have hd : 0 ≤ (6 + 5*k)^2 + 12*(5 - 13*k) := by
    linarith only [sq_nonneg (6 + 5*k), hu]
  unfold rate3
  linarith only [Real.sq_sqrt hd]

/-- Test the sign at any positive x without ordering the two radicals. -/
private theorem rate3_factor {k x : ℝ} (hk : 0 ≤ k) (hu : k ≤ 5/13) (hx : 0 < x) :
    0 < 3 * rate3 k * x + (5 - 13*k) ∧
    (rate3 k - x) * (3 * rate3 k * x + (5 - 13*k)) =
      rate3 k * ((6 + 5*k)*x + (5 - 13*k) - 3*x^2) := by
  constructor
  · linarith only [mul_pos (rate3_pos hk) hx, hu]
  · linarith only [congrArg (fun z : ℝ => z * x) (rate3_eq hu)]

theorem lt_rate3_iff {k x : ℝ} (hk : 0 ≤ k) (hu : k ≤ 5/13) (hx : 0 < x) :
    x < rate3 k ↔ 3*x^2 < (6 + 5*k)*x + (5 - 13*k) := by
  obtain ⟨hp, he⟩ := rate3_factor hk hu hx
  calc
    x < rate3 k ↔ 0 < (rate3 k - x) * (3 * rate3 k * x + (5 - 13*k)) := by
      rw [mul_pos_iff_of_pos_right hp, sub_pos]
    _ ↔ _ := by rw [he, mul_pos_iff_of_pos_left (rate3_pos hk), sub_pos]

theorem eq_rate3_of_pos {k x : ℝ} (hk : 0 ≤ k) (hu : k ≤ 5/13) (hx : 0 < x)
    (he : 3*x^2 = (6 + 5*k)*x + (5 - 13*k)) : x = rate3 k := by
  obtain ⟨hp, hf⟩ := rate3_factor hk hu hx
  rw [he, sub_self, mul_zero, mul_eq_zero] at hf
  exact (sub_eq_zero.mp (hf.resolve_right hp.ne')).symm

theorem rate3_bounds {k : ℝ} (hk : 0 ≤ k) (hu : k ≤ 5/13) :
    21/8 < rate3 k ∧ rate3 k ≤ 8/3 := by
  constructor
  · rw [lt_rate3_iff hk hu (by norm_num)]
    linarith only [hk]
  · rw [← not_lt, lt_rate3_iff hk hu (by norm_num)]
    linarith only [hu]

theorem rate3_strict {k l : ℝ} (hk : 0 ≤ k) (hlt : k < l) (hu : l ≤ 5/13) :
    rate3 k < rate3 l := by
  have hku := hlt.le.trans hu
  have hf : 0 < 5 * rate3 k - 13 := by linarith only [(rate3_bounds hk hku).1]
  rw [lt_rate3_iff (hk.trans hlt.le) hu (rate3_pos hk)]
  linarith only [rate3_eq hku, mul_pos (sub_pos.mpr hlt) hf]

theorem rate3_partition : rate3 0 = 1 + 2 * Real.sqrt 6 / 3 := by
  symm
  apply eq_rate3_of_pos le_rfl (by norm_num)
  · linarith only [Real.sqrt_nonneg 6]
  · linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]

theorem rate3_tree : rate3 (1/4) = (29 + Real.sqrt 1177) / 24 := by
  symm
  apply eq_rate3_of_pos (by norm_num) (by norm_num)
  · linarith only [Real.sqrt_nonneg 1177]
  · linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 1177 by norm_num)]

theorem rate3_gap : rate3 0 < rate3 (1/4) :=
  rate3_strict le_rfl (by norm_num) (by norm_num)

/-! ## Finite-height bounds and their optimal constants -/

/-- A left eigenvector identity for either characteristic root. -/
theorem next3_scale {k r : ℝ} (hr : 3*r^2 = (6 + 5*k)*r + (5 - 13*k))
    (A B : ℝ) :
    nextA k A B - (8 - 3*r) * nextB k A B = r * (A - (8 - 3*r) * B) := by
  unfold nextA nextB
  linarith only [congrArg (fun z : ℝ => z * B) hr]

theorem seq3_scale {k r : ℝ} (hr : 3*r^2 = (6 + 5*k)*r + (5 - 13*k))
    (h : ℕ) : (seq3 k h).1 - (8 - 3*r) * (seq3 k h).2 = r^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [seq3_succ]
    dsimp only
    rw [next3_scale hr, ih, pow_succ']

/-- The cone sandwiches the scaled coordinate between 3rA/8 and A. -/
theorem seq3_growth {k : ℝ} (hk : 0 ≤ k) (hu : k ≤ 5/13) (h : ℕ) :
    rate3 k ^ h ≤ (seq3 k h).1 ∧
    (seq3 k h).1 ≤ 8 / (3 * rate3 k) * rate3 k ^ h := by
  obtain ⟨_, hb, hc⟩ := seq3_invariant hk hu h
  have hd : 0 ≤ 8 - 3 * rate3 k := by linarith only [(rate3_bounds hk hu).2]
  rw [← seq3_scale (rate3_eq hu) h]
  refine ⟨sub_le_self _ (mul_nonneg hd hb), ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff (mul_pos (by norm_num) (rate3_pos hk))]
  linarith only [mul_le_mul_of_nonneg_left hc hd]

/-- Heights zero and one force the two uniform constants, respectively. -/
theorem seq3_growth_iff {k a b : ℝ} (hk : 0 ≤ k) (hu : k ≤ 5/13) :
    (∀ h : ℕ, a * rate3 k ^ h ≤ (seq3 k h).1 ∧ (seq3 k h).1 ≤ b * rate3 k ^ h) ↔
    a ≤ 1 ∧ 8 / (3 * rate3 k) ≤ b := by
  constructor
  · intro hall
    have h1 := (hall 1).2
    simp only [seq3_one, pow_one] at h1
    refine ⟨by simpa using (hall 0).1, ?_⟩
    rw [div_le_iff (mul_pos (by norm_num) (rate3_pos hk))]
    linarith only [h1]
  · rintro ⟨ha, hb⟩ h
    have hp := (pow_pos (rate3_pos hk) h).le
    obtain ⟨hl, hu'⟩ := seq3_growth hk hu h
    exact ⟨(mul_le_of_le_one_left hp ha).trans hl,
      hu'.trans (mul_le_mul_of_nonneg_right hb hp)⟩

/-- Two-sided exponential comparison, including the two heights before separation. -/
theorem seq3_ratio {k l : ℝ} (hk : 0 ≤ k) (hku : k ≤ 5/13)
    (hl : 0 ≤ l) (hlu : l ≤ 5/13) (h : ℕ) :
    (3 * rate3 k / 8) * (rate3 l / rate3 k)^h ≤ (seq3 l h).1 / (seq3 k h).1 ∧
    (seq3 l h).1 / (seq3 k h).1 ≤ 8 / (3 * rate3 l) * (rate3 l / rate3 k)^h := by
  obtain ⟨hklo, hkhi⟩ := seq3_growth hk hku h
  obtain ⟨hllo, hlhi⟩ := seq3_growth hl hlu h
  have hpos := (seq3_invariant hl hlu h).1.le
  rw [div_pow]
  constructor
  · calc
      _ = rate3 l ^ h / (8 / (3 * rate3 k) * rate3 k ^ h) := by
        rw [div_mul_eq_mul_div (8 : ℝ), div_div_eq_mul_div, div_mul_div_comm]
        ring
      _ ≤ _ := div_le_div hpos hllo (seq3_invariant hk hku h).1 hkhi
  · rw [← mul_div_assoc]
    exact div_le_div (hpos.trans hlhi) hlhi (pow_pos (rate3_pos hk) h) hklo

theorem rate3_ratio_gt_one : 1 < rate3 (1/4) / rate3 0 :=
  (one_lt_div (rate3_pos le_rfl)).mpr rate3_gap

end Unread
end

#print axioms Unread.seq3_bounds
#print axioms Unread.seq3_cone_iff
#print axioms Unread.seq3_recurrence
#print axioms Unread.seq3_recurrence_snd
#print axioms Unread.seq3_partition
#print axioms Unread.seq3_tree
#print axioms Unread.seq3_two
#print axioms Unread.seq3_gap_increases
#print axioms Unread.seq3_strict
#print axioms Unread.seq3_gap
#print axioms Unread.seq3_scaled_gap_iff
#print axioms Unread.seq3_snd_strict
#print axioms Unread.rate3_partition
#print axioms Unread.rate3_tree
#print axioms Unread.rate3_gap
#print axioms Unread.seq3_scale
#print axioms Unread.seq3_growth
#print axioms Unread.seq3_growth_iff
#print axioms Unread.seq3_ratio
#print axioms Unread.rate3_ratio_gt_one
