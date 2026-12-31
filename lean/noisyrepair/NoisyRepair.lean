import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite repair and fresh retries in weak disclosure, Section 5

The inputs are stochastic tables and per-wrong-label error budgets. A row
indexes a law, never a branch available to the decoder. Only the proposed
group and letter index the binary experiment. All costs are expectations.
-/

noncomputable section
open Finset
open scoped Classical

namespace NoisyRepair

/-- A finite law may have zero masses, for instance on empty groups. -/
structure Law (A : Type*) [Fintype A] where
  p : A → ℝ
  nn : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

namespace Law
variable {A B : Type*} [Fintype A] [Fintype B]

def mix (μ : Law A) (p : A → Law B) : Law B where
  p b := ∑ a, μ.p a * (p a).p b
  nn b := sum_nonneg fun a _ => mul_nonneg (μ.nn a) ((p a).nn b)
  total := by
    rw [sum_comm]
    simp only [← mul_sum, Law.total, mul_one]

theorem le_one (μ : Law A) (a : A) : μ.p a ≤ 1 := by
  rw [← μ.total]
  exact single_le_sum (fun b _ => μ.nn b) (mem_univ a)

theorem le_mix (μ : Law A) (p : A → Law B) (b : B) {t : ℝ}
    (h : ∀ a, t ≤ (p a).p b) : t ≤ (μ.mix p).p b := by
  calc
    t = ∑ a, μ.p a * t := by rw [← sum_mul, μ.total, one_mul]
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (μ.nn a)

/-- Sum the false alarm budget over exactly the wrong labels. -/
theorem correct (r α : Law A) (u : A) {ε : ℝ} (he : 0 ≤ ε)
    (wrong : ∀ y, y ≠ u → r.p y ≤ ε * α.p y) : 1 - ε ≤ r.p u := by
  have h : ∑ y ∈ univ.erase u, r.p y ≤ ε := calc
    _ ≤ ∑ y ∈ univ.erase u, ε * α.p y :=
      sum_le_sum fun y hy => wrong y (mem_erase.mp hy).1
    _ ≤ ∑ y, ε * α.p y := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun y _ _ => mul_nonneg he (α.nn y))
    _ = ε := by rw [← mul_sum, α.total, mul_one]
  have heq := sum_erase_add univ r.p (mem_univ u)
  rw [r.total] at heq
  linarith

/-- Equation (16) after averaging the seed and the conditional search.
The seed laws need only the two linear moments from (15). -/
theorem averaged_bounds (μ : Law A) (f : A → B) (α r : A → Law B)
    (R M : Law B) {ε : ℝ} (he : 0 ≤ ε)
    (target : ∀ y, (∑ a, μ.p a * (if y = f a then 1 else 0)) = R.p y)
    (reference : ∀ y, (μ.mix α).p y = M.p y)
    (wrong : ∀ a y, y ≠ f a → (r a).p y ≤ ε * (α a).p y) (y : B) :
    (1 - ε) * R.p y ≤ (μ.mix r).p y ∧ (μ.mix r).p y ≤ R.p y + ε * M.p y := by
  rw [← target y, ← reference y]
  simp only [mix, mul_sum, ← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro a _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (μ.nn a)
    by_cases hy : y = f a
    · rw [if_pos hy, mul_one, hy]
      exact correct (r a) (α a) (f a) he (wrong a)
    · rw [if_neg hy, mul_zero]
      exact (r a).nn y
  · apply sum_le_sum
    intro a _
    rw [mul_left_comm ε, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (μ.nn a)
    by_cases hy : y = f a
    · rw [if_pos hy]
      exact ((r a).le_one y).trans (le_add_of_nonneg_right (mul_nonneg he ((α a).nn y)))
    · rw [if_neg hy, zero_add]
      exact wrong a y hy

end Law

/-- Fixed public data. A wrong group uses the mixture, even when that
group contains no records. No relation between the tag and KL is needed. -/
structure Table (I K Y : Type*) [Fintype I] [Fintype K] [Fintype Y] where
  P : I → Law Y
  pos : ∀ i y, 0 < (P i).p y
  prior : Law I
  tag : I → K
  guess : I → Law K
  weights : Law K
  false_group : ∀ i k, k ≠ tag i → (guess i).p k ≤ 1 / 8 * weights.p k
  ξ : K → ℝ
  accuracy : ∀ k, 0 < ξ k ∧ ξ k ≤ 1 / 8

variable {I K Y Ω : Type*} [Fintype I] [Fintype K] [Fintype Y] [Fintype Ω]

namespace Table
variable (T : Table I K Y)

def M := T.prior.mix T.P

def R (i : I) (k : K) := if k = T.tag i then T.P i else T.M

def q (i : I) := (T.guess i).p (T.tag i)

def s (i : I) := T.q i * (1 - 2 * T.ξ (T.tag i))

theorem q_bounds (i : I) : 7 / 8 ≤ T.q i ∧ T.q i ≤ 1 := by
  refine ⟨?_, (T.guess i).le_one _⟩
  convert Law.correct (T.guess i) T.weights (T.tag i) (by norm_num : (0:ℝ) ≤ 1/8)
    (T.false_group i) using 1
  norm_num

theorem s_bounds (i : I) : 21 / 32 ≤ T.s i ∧ T.s i ≤ T.q i := by
  have h := T.q_bounds i
  have he := T.accuracy (T.tag i)
  unfold s
  constructor
  · calc
      (21:ℝ)/32 = 7/8 * (3/4) := by norm_num
      _ ≤ _ := mul_le_mul h.1 (by linarith) (by norm_num) (by linarith)
  · exact mul_le_of_le_one_right (by linarith) (by linarith)

theorem s_pos (i : I) : 0 < T.s i := lt_of_lt_of_le (by norm_num) (T.s_bounds i).1

variable [Nonempty I]

def d (y : Y) := univ.inf' univ_nonempty fun i => (T.P i).p y

theorem d_pos (y : Y) : 0 < T.d y := (lt_inf'_iff _).mpr fun i _ => T.pos i y

theorem d_le (i : I) (y : Y) : T.d y ≤ (T.P i).p y :=
  inf'_le (fun j => (T.P j).p y) (mem_univ i)

theorem d_le_M (y : Y) : T.d y ≤ T.M.p y := T.prior.le_mix T.P y fun i => T.d_le i y

theorem M_pos (y : Y) : 0 < T.M.p y := (T.d_pos y).trans_le (T.d_le_M y)

end Table

/-- The finite public seed and noisy second search conditional on each
group. Both linear seed moments must hold before averaging over groups. -/
structure Search (T : Table I K Y) (Ω : Type*) [Fintype Ω] where
  seed : K → Law Ω
  label : K → Ω → I → Y
  α : K → Ω → Law Y
  draw : K → Ω → I → Law Y
  target : ∀ i k y, (∑ a, (seed k).p a * (if y = label k a i then 1 else 0)) =
    (T.R i k).p y
  reference : ∀ k y, ((seed k).mix (α k)).p y = T.M.p y
  alarm : ∀ i k a y, y ≠ label k a i → (draw k a i).p y ≤ T.ξ k * (α k a).p y

namespace Search
variable {T : Table I K Y} (S : Search T Ω)

def Q (i : I) (k : K) := (S.seed k).mix fun a => S.draw k a i

theorem proposal_bounds (i : I) (k : K) (y : Y) :
    (1 - T.ξ k) * (T.R i k).p y ≤ (S.Q i k).p y ∧
    (S.Q i k).p y ≤ (T.R i k).p y + T.ξ k * T.M.p y :=
  Law.averaged_bounds (S.seed k) (fun a => S.label k a i) (S.α k) (fun a => S.draw k a i)
    (T.R i k) T.M (T.accuracy k).1.le (S.target i k) (S.reference k) (S.alarm i k) y


variable [Nonempty I]

theorem Q_pos (i : I) (k : K) (y : Y) : 0 < (S.Q i k).p y := by
  apply lt_of_lt_of_le _ (S.proposal_bounds i k y).1
  refine mul_pos (by linarith [(T.accuracy k).2]) ?_
  unfold Table.R
  split
  · exact T.pos i y
  · exact T.M_pos y

end Search

namespace Table
variable [Nonempty I] (T : Table I K Y)

/-- Successful mass at y conditional on the guessed group, before
conditioning on the proposed letter. -/
def share (i : I) (k : K) (y : Y) : ℝ :=
  if k = T.tag i then
    (T.s i * (T.P i).p y - (1 - T.q i) * T.d y / 8) / T.q i
  else T.d y / 8

theorem correct_share (i : I) (y : Y) :
    T.q i * T.share i (T.tag i) y = T.s i * (T.P i).p y - (1 - T.q i) * T.d y / 8 := by
  have hq : 0 < T.q i := by linarith [(T.q_bounds i).1]
  simp only [share, if_true, mul_div_cancel₀ _ hq.ne']

/-- The sharper lower estimate in the text, before dividing by Q. -/
theorem correct_share_bounds (i : I) (y : Y) :
    (3/4 - 1/56) * (T.P i).p y ≤ T.share i (T.tag i) y ∧
    T.share i (T.tag i) y ≤ (1 - 2 * T.ξ (T.tag i)) * (T.P i).p y := by
  have hq := T.q_bounds i
  have hp := T.pos i y
  have hq' : 0 < T.q i := by linarith
  have hs := T.correct_share i y
  unfold s at hs
  have hsub := mul_le_mul_of_nonneg_left (T.d_le i y) (sub_nonneg.mpr hq.2)
  have herr := mul_le_mul_of_nonneg_right (T.accuracy (T.tag i)).2
    (mul_pos hq' hp).le
  have hfrac := mul_le_mul_of_nonneg_right hq.1 hp.le
  constructor
  · apply le_of_mul_le_mul_left _ hq'
    linarith only [hs, hsub, herr, hfrac]
  · apply le_of_mul_le_mul_left _ hq'
    linarith only [hs, mul_nonneg (sub_nonneg.mpr hq.2) (T.d_pos y).le]

/-- A single set of inequalities suffices for both branches.
In the wrong branch both lower inequalities are equalities. -/
theorem share_bounds (i : I) (k : K) (y : Y) :
    T.d y ≤ 8 * T.share i k y ∧
    T.d y * (T.R i k).p y ≤ 8 * T.M.p y * T.share i k y ∧
    T.share i k y ≤ (1 - 2 * T.ξ k) * (T.R i k).p y := by
  by_cases hk : k = T.tag i
  · subst k
    rw [R, if_pos rfl]
    have hp := T.pos i y
    have hb := T.correct_share_bounds i y
    refine ⟨by linarith [T.d_le i y, hb.1], ?_, hb.2⟩
    calc
      _ ≤ T.M.p y * (T.P i).p y := mul_le_mul_of_nonneg_right (T.d_le_M y) hp.le
      _ ≤ T.M.p y * (8 * T.share i (T.tag i) y) :=
        mul_le_mul_of_nonneg_left (by linarith [hb.1]) (T.M_pos y).le
      _ = _ := by ring
  · rw [R, if_neg hk, share, if_neg hk]
    refine ⟨le_of_eq (by ring), le_of_eq (by ring), ?_⟩
    · linarith [(T.M_pos y), T.d_le_M y,
        mul_le_mul_of_nonneg_right (T.accuracy k).2 (T.M_pos y).le]

end Table

namespace Search
variable [Nonempty I] {T : Table I K Y} (S : Search T Ω)

/-- A column of the public binary table for the observed pair (k, y).
The denominator averages over the seed and all search randomness. -/
def v (i : I) (k : K) (y : Y) : ℝ := T.share i k y / (S.Q i k).p y

theorem formula17 (i : I) (k : K) (y : Y) :
    S.v i k y = if k = T.tag i then
      (T.s i * (T.P i).p y - (1 - T.q i) * T.d y / 8) / (T.q i * (S.Q i k).p y)
    else T.d y / (8 * (S.Q i k).p y) := by
  unfold v Table.share
  split <;> rw [div_div]

theorem feasible (i : I) (k : K) (y : Y) :
    T.d y / (9 * T.M.p y) ≤ S.v i k y ∧ S.v i k y ≤ 1 - T.ξ k := by
  have he := T.accuracy k
  have hm := T.M_pos y
  have hd := T.d_pos y
  have hr : T.d y ≤ (T.R i k).p y := by
    unfold Table.R
    split
    · exact T.d_le i y
    · exact T.d_le_M y
  have hQ := S.proposal_bounds i k y
  have hs := T.share_bounds i k y
  unfold v
  constructor
  · apply (div_le_div_iff (by linarith : 0 < 9 * T.M.p y) (S.Q_pos i k y)).mpr
    calc
      _ ≤ T.d y * ((T.R i k).p y + T.ξ k * T.M.p y) :=
        mul_le_mul_of_nonneg_left hQ.2 hd.le
      _ ≤ _ := by
        linarith only [hs.2.1, mul_le_mul_of_nonneg_right hs.1 hm.le,
          mul_le_mul_of_nonneg_right he.2 (mul_pos hd hm).le]
  · apply (div_le_iff (S.Q_pos i k y)).mpr
    apply hs.2.2.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hQ.1 (by linarith : 0 ≤ 1 - T.ξ k))
    linarith only [mul_nonneg (sq_nonneg (T.ξ k)) (hd.trans_le hr).le]


theorem interior (i : I) (k : K) (y : Y) : 0 < S.v i k y ∧ S.v i k y < 1 := by
  have hv := S.feasible i k y
  exact ⟨lt_of_lt_of_le (div_pos (T.d_pos y) (mul_pos (by norm_num) (T.M_pos y))) hv.1,
    lt_of_le_of_lt hv.2 (by linarith [(T.accuracy k).1])⟩

/-! ## One trial -/

def joint (i : I) (k : K) (y : Y) := (T.guess i).p k * (S.Q i k).p y

def win (i : I) (k : K) (y : Y) := S.joint i k y * S.v i k y

def lose (i : I) (k : K) (y : Y) := S.joint i k y * (1 - S.v i k y)

def reject (i : I) (k : K) := ∑ y, S.lose i k y

theorem joint_nn (i : I) (k : K) (y : Y) : 0 ≤ S.joint i k y :=
  mul_nonneg ((T.guess i).nn k) (S.Q_pos i k y).le

theorem win_nn (i : I) (k : K) (y : Y) : 0 ≤ S.win i k y :=
  mul_nonneg (S.joint_nn i k y) (S.interior i k y).1.le

theorem lose_nn (i : I) (k : K) (y : Y) : 0 ≤ S.lose i k y :=
  mul_nonneg (S.joint_nn i k y) (sub_nonneg.mpr (S.interior i k y).2.le)

theorem joint_group (i : I) (k : K) : ∑ y, S.joint i k y = (T.guess i).p k := by
  simp only [joint, ← mul_sum, Law.total, mul_one]

theorem joint_total (i : I) : ∑ k, ∑ y, S.joint i k y = 1 := by
  simp only [joint_group, Law.total]

theorem win_share (i : I) (k : K) (y : Y) :
    S.win i k y = (T.guess i).p k * T.share i k y := by
  rw [win, joint, v, mul_assoc, mul_div_cancel₀ _ (S.Q_pos i k y).ne']

theorem wrong_share (i : I) (k : K) (y : Y) (hk : k ≠ T.tag i) :
    (S.Q i k).p y * S.v i k y = T.d y / 8 := by
  rw [v, mul_div_cancel₀ _ (S.Q_pos i k y).ne', Table.share, if_neg hk]

/-- The wrong groups contribute exactly the amount deducted from
the correct group. The statement also covers q = 1. -/
theorem win_letter (i : I) (y : Y) :
    ∑ k, S.win i k y = T.s i * (T.P i).p y := by
  have hwrong : ∑ k ∈ univ.erase (T.tag i), S.win i k y =
      (1 - T.q i) * (T.d y / 8) := by
    have hmass := sum_erase_add univ (T.guess i).p (mem_univ (T.tag i))
    rw [Law.total] at hmass
    rw [← show ∑ k ∈ univ.erase (T.tag i), (T.guess i).p k = 1 - T.q i from
      eq_sub_of_add_eq hmass, sum_mul]
    exact sum_congr rfl fun k hk => by
      rw [win_share, Table.share, if_neg (mem_erase.mp hk).1]
  rw [← sum_erase_add univ _ (mem_univ (T.tag i)), hwrong, win_share]
  change _ + T.q i * T.share i (T.tag i) y = _
  rw [T.correct_share]
  ring

theorem win_total (i : I) : ∑ k, ∑ y, S.win i k y = T.s i := by
  rw [sum_comm]
  simp only [win_letter, ← mul_sum, Law.total, mul_one]

theorem reject_eq (i : I) (k : K) :
    S.reject i k = (T.guess i).p k - ∑ y, S.win i k y := by
  rw [← S.joint_group, ← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by unfold lose win; ring

theorem reject_le (i : I) (k : K) : S.reject i k ≤ (T.guess i).p k := by
  rw [S.reject_eq]
  exact sub_le_self _ (sum_nonneg fun y _ => S.win_nn i k y)

theorem lose_total (i : I) : ∑ k, ∑ y, S.lose i k y = 1 - T.s i := by
  change ∑ k, S.reject i k = _
  simp only [reject_eq, sum_sub_distrib, Law.total, win_total]

/-- Average a conditional mean over both proposals. -/
def mean (i : I) (c : K → Y → ℝ) := ∑ k, ∑ y, S.joint i k y * c k y

/-- Exact accounting for arbitrary real prices. A success price depends
only on the letter, a failure price only on the group. -/
theorem charge_split (i : I) (A : Y → ℝ) (B : K → ℝ) (H : ℝ) :
    S.mean i (fun k y => S.v i k y * A y + (1 - S.v i k y) * B k + H) =
    T.s i * (∑ y, (T.P i).p y * A y) + (∑ k, S.reject i k * B k) + H := by
  have hw : ∑ k, ∑ y, S.win i k y * A y = T.s i * ∑ y, (T.P i).p y * A y := by
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun y _ => by rw [← sum_mul, win_letter, mul_assoc]
  have hf : ∑ k, ∑ y, S.lose i k y * B k = ∑ k, S.reject i k * B k :=
    sum_congr rfl fun k _ => (sum_mul _ _ _).symm
  have hc : ∑ k, ∑ y, S.joint i k y * H = H := by
    simp only [← sum_mul, joint_total, one_mul]
  unfold mean
  simp only [mul_add, ← mul_assoc, sum_add_distrib]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hw hf) hc


/-! ## The two logarithms in the binary bound (13) -/

def lo (k : K) (y : Y) := univ.inf' univ_nonempty fun i => S.v i k y

def hi (k : K) (y : Y) := univ.sup' univ_nonempty fun i => S.v i k y

theorem extrema (k : K) (y : Y) :
    T.d y / (9 * T.M.p y) ≤ S.lo k y ∧ S.lo k y ≤ S.hi k y ∧
    S.hi k y ≤ 1 - T.ξ k := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨le_inf' _ _ (fun j _ => (S.feasible j k y).1), ?_,
    sup'_le _ _ (fun j _ => (S.feasible j k y).2)⟩
  exact le_trans (inf'_le (fun j => S.v j k y) (mem_univ i))
    (le_sup' (fun j => S.v j k y) (mem_univ i))

/-- Right hand side of (13), in units of J, for the actual column extrema.
When all entries agree this expression is 2ρ. -/
def binaryPrice (ρ : ℝ) (i : I) (k : K) (y : Y) :=
  S.v i k y * Real.log (S.hi k y / S.lo k y) +
  (1 - S.v i k y) * Real.log ((1 - S.lo k y) / (1 - S.hi k y)) + 2 * ρ

theorem log_bounds (k : K) (y : Y) :
    Real.log (S.hi k y / S.lo k y) ≤ Real.log (T.M.p y / T.d y) + Real.log 9 ∧
    Real.log ((1 - S.lo k y) / (1 - S.hi k y)) ≤ Real.log (1 / T.ξ k) := by
  obtain ⟨hl, hlh, hh⟩ := S.extrema k y
  have hd := T.d_pos y
  have hm := T.M_pos y
  have he := (T.accuracy k).1
  have hm9 : 0 < 9 * T.M.p y := by linarith
  have hl0 := (div_pos hd hm9).trans_le hl
  have hh0 := hl0.trans_le hlh
  have hh1 : 0 < 1 - S.hi k y := by linarith
  constructor
  · rw [← Real.log_mul (div_pos hm hd).ne' (by norm_num), div_mul_eq_mul_div]
    apply Real.log_le_log (div_pos hh0 hl0)
    apply (div_le_div_iff hl0 hd).mpr
    linarith only [(div_le_iff hm9).mp hl, mul_le_mul_of_nonneg_right
      (show S.hi k y ≤ 1 by linarith) hd.le]
  · apply Real.log_le_log (div_pos (by linarith) hh1)
    apply (div_le_div_iff hh1 he).mpr
    linarith only [hh, mul_pos hl0 he]

theorem binaryPrice_le (ρ : ℝ) (i : I) (k : K) (y : Y) :
    S.binaryPrice ρ i k y ≤
      S.v i k y * (Real.log (T.M.p y / T.d y) + Real.log 9) +
      (1 - S.v i k y) * Real.log (1 / T.ξ k) + 2 * ρ := by
  have hv := S.interior i k y
  have hb := S.log_bounds k y
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hb.1 hv.1.le)
      (mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr hv.2.le))) le_rfl

theorem correction_bound (ρ : ℝ) (i : I) :
    S.mean i (S.binaryPrice ρ i) ≤
      T.s i * (∑ y, (T.P i).p y * (Real.log (T.M.p y / T.d y) + Real.log 9)) +
      (∑ k, S.reject i k * Real.log (1 / T.ξ k)) + 2 * ρ := by
  rw [← S.charge_split i (fun y => Real.log (T.M.p y / T.d y) + Real.log 9)
    (fun k => Real.log (1 / T.ξ k)) (2 * ρ)]
  exact sum_le_sum fun k _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (S.binaryPrice_le ρ i k y) (S.joint_nn i k y)

end Search


/-! ## Cost on paths ending after exactly n failures

Here s is the one-trial success probability. The two costs u and w are
*unnormalized* first moments on success and failure respectively. A fresh
failure contributes its own cost only on continuations that actually stop
at the specified time. No division by a failure probability is needed.
-/

def stoppedCost (s u w : ℝ) : ℕ → ℝ
  | 0 => u
  | n + 1 => (1 - s) * stoppedCost s u w n + w * ((1 - s)^n * s)

theorem stoppedCost_succ (s u w : ℝ) (n : ℕ) :
    stoppedCost s u w (n + 1) =
      (1 - s)^(n + 1) * u + ((n : ℝ) + 1) * (1 - s)^n * (w * s) := by
  induction n with
  | zero => simp only [stoppedCost, pow_zero, pow_one, Nat.cast_zero]; ring
  | succ n ih =>
    rw [stoppedCost, ih, Nat.cast_succ, pow_succ, pow_succ]
    ring

theorem stoppedCost_sum {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (u w : ℝ) :
    HasSum (stoppedCost s u w) ((u + w) / s) := by
  have h0 := sub_nonneg.mpr hs'
  have h1 : 1 - s < 1 := by linarith
  have hg := hasSum_geometric_of_lt_one h0 h1
  have ht := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖1 - s‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  rw [← hasSum_nat_add_iff' 1]
  have hc := (hg.mul_right ((1 - s) * u)).add ((ht.add hg).mul_right (w * s))
  convert hc using 1
  · funext n
    rw [stoppedCost_succ, pow_succ]
    ring
  · simp only [sum_range_one, stoppedCost, sub_sub_cancel]
    field_simp [hs.ne']
    ring

namespace Search
variable [Nonempty I] {T : Table I K Y} (S : Search T Ω)

/-- A path functional for exactly n failures followed by success.
Each step sums over both proposals anew. The last trial determines
the letter. All trials contribute to the accumulated charge. -/
def paths (i : I) (u w : K → Y → ℝ) : ℕ → (Y → ℝ → ℝ) → ℝ
  | 0, f => ∑ k, ∑ y, S.win i k y * f y (u k y)
  | n + 1, f => ∑ k, ∑ y, S.lose i k y *
      paths i u w n (fun z c => f z (w k y + c))

def winCost (i : I) (u : K → Y → ℝ) := ∑ k, ∑ y, S.win i k y * u k y

def loseCost (i : I) (w : K → Y → ℝ) := ∑ k, ∑ y, S.lose i k y * w k y

def trialCost (i : I) (u w : K → Y → ℝ) := S.winCost i u + S.loseCost i w

/-- Joint identity for arbitrary answer payoffs and additive path costs.
The first term is the geometric stopping law with a marked answer. -/
theorem paths_affine (i : I) (u w : K → Y → ℝ) (n : ℕ) (a : Y → ℝ) (b : ℝ) :
    S.paths i u w n (fun y c => a y + b * c) =
      (1 - T.s i)^n * T.s i * (∑ y, (T.P i).p y * a y) +
      b * stoppedCost (T.s i) (S.winCost i u) (S.loseCost i w) n := by
  induction n generalizing a with
  | zero =>
    have ha : ∑ k, ∑ y, S.win i k y * a y = T.s i * ∑ y, (T.P i).p y * a y := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun y _ => by rw [← sum_mul, win_letter, mul_assoc]
    have hb : ∑ k, ∑ y, S.win i k y * (b * u k y) = b * S.winCost i u := by
      simp only [winCost, mul_sum]
      exact sum_congr rfl fun k _ => sum_congr rfl fun y _ => mul_left_comm _ _ _
    simp only [paths, stoppedCost, pow_zero, one_mul, mul_add, sum_add_distrib, ha, hb]
  | succ n ih =>
    let t := (1 - T.s i)^n * T.s i
    let C := stoppedCost (T.s i) (S.winCost i u) (S.loseCost i w) n
    let A := ∑ y, (T.P i).p y * a y
    have step (k : K) (y : Y) :
        S.lose i k y * S.paths i u w n (fun z c => a z + b * (w k y + c)) =
          S.lose i k y * (t * A + b * C) + S.lose i k y * w k y * (t * b) := by
      have he : (fun z c => a z + b * (w k y + c)) =
          (fun z c => a z + b * w k y + b * c) := by
        funext z c
        ring
      rw [he, ih (fun z => a z + b * w k y)]
      simp only [mul_add, sum_add_distrib, ← sum_mul, Law.total, one_mul]
      dsimp only [A, t, C]
      ring
    rw [paths]
    simp only [step, sum_add_distrib, ← sum_mul, lose_total]
    rw [stoppedCost, pow_succ]
    dsimp only [A, t, C, loseCost]
    ring


theorem paths_sum (i : I) (u w : K → Y → ℝ) (a : Y → ℝ) (b : ℝ) :
    HasSum (fun n => S.paths i u w n (fun y c => a y + b * c))
      ((∑ y, (T.P i).p y * a y) + b * (S.trialCost i u w / T.s i)) := by
  have hs := T.s_pos i
  have hs' := (T.s_bounds i).2.trans (T.q_bounds i).2
  have hg := hasSum_geometric_of_lt_one (sub_nonneg.mpr hs')
    (show 1 - T.s i < 1 by linarith)
  have he := ((hg.mul_right (T.s i)).mul_right (∑ y, (T.P i).p y * a y)).add
    ((stoppedCost_sum hs hs' (S.winCost i u) (S.loseCost i w)).mul_left b)
  rw [sub_sub_cancel, inv_mul_cancel hs.ne', one_mul] at he
  exact he.congr_fun fun n => S.paths_affine i u w n a b

/-- Exact joint law. n counts failures, so the successful trial is n + 1. -/
theorem stop_letter (i : I) (u w : K → Y → ℝ) (n : ℕ) (y : Y) :
    S.paths i u w n (fun z _ => if z = y then 1 else 0) =
    (1 - T.s i)^n * T.s i * (T.P i).p y := by
  simpa only [zero_mul, add_zero, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, if_true] using
    S.paths_affine i u w n (fun z => if z = y then 1 else 0) 0

theorem stop_time (i : I) (u w : K → Y → ℝ) (n : ℕ) :
    S.paths i u w n (fun _ _ => 1) = (1 - T.s i)^n * T.s i := by
  simpa only [zero_mul, add_zero, mul_one, Law.total] using
    S.paths_affine i u w n (fun _ => 1) 0

theorem termination (i : I) (u w : K → Y → ℝ) :
    HasSum (fun n => S.paths i u w n (fun _ _ => 1)) 1 := by
  simpa only [zero_mul, add_zero, mul_one, Law.total] using
    S.paths_sum i u w (fun _ => 1) 0

theorem answer (i : I) (u w : K → Y → ℝ) (y : Y) :
    HasSum (fun n => S.paths i u w n (fun z _ => if z = y then 1 else 0)) ((T.P i).p y) := by
  simpa only [zero_mul, add_zero, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, if_true] using
    S.paths_sum i u w (fun z => if z = y then 1 else 0) 0

/-- J is an arbitrary unit conversion. The conditional durations u and w
can differ even at the same record, group and proposed letter. -/
theorem J_ratio (i : I) (u w : K → Y → ℝ) (J : ℝ) :
    HasSum (fun n => S.paths i u w n (fun _ c => J * c)) (J * S.trialCost i u w / T.s i) := by
  simpa only [zero_add, mul_zero, sum_const_zero, mul_div_assoc] using
    S.paths_sum i u w (fun _ => 0) J

/-- The average of the conditional success and failure prices is exactly
the one-trial moment used above. -/
theorem trialCost_eq (i : I) (u w : K → Y → ℝ) :
    S.trialCost i u w =
    S.mean i (fun k y => S.v i k y * u k y + (1 - S.v i k y) * w k y) := by
  simp only [trialCost, winCost, loseCost, win, lose, mean, mul_add, ← mul_assoc,
    sum_add_distrib]

end Search


/-! ## Finite witnesses for the probabilistic inputs

These are witnesses for the algebra, with real noise on both searches.
They make no claim about public simulation cost or the log moment in (15).
-/

namespace Law

/-- With probability ε replace a label by an independent α draw. -/
def noisy (α : Law Y) (y : Y) (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1) : Law Y where
  p z := (if z = y then 1 - ε else 0) + ε * α.p z
  nn z := add_nonneg (by split <;> linarith) (mul_nonneg he (α.nn z))
  total := by
    rw [sum_add_distrib, ← mul_sum, α.total]
    simp

/-- Independently draw one label for every possible row. This law is on
public maps I → Y, sampled without knowing which row is in use. -/
def independent [DecidableEq I] (r : I → Law Y) : Law (I → Y) where
  p a := ∏ i, (r i).p (a i)
  nn a := prod_nonneg fun i _ => (r i).nn (a i)
  total := by
    rw [← Fintype.prod_sum (fun i y => (r i).p y)]
    simp only [Law.total, prod_const_one]

theorem marginal [DecidableEq I] (r : I → Law Y) (i : I) (y : Y) :
    (∑ a, (independent r).p a * (if y = a i then 1 else 0)) = (r i).p y := by
  let f (j : I) (z : Y) := (r j).p z * (if i = j then (if y = z then 1 else 0) else 1)
  calc
    _ = ∑ a : I → Y, ∏ j, f j (a j) := by
      apply sum_congr rfl
      intro a _
      dsimp only [f, independent]
      rw [prod_mul_distrib, Fintype.prod_ite_eq i (fun j => if y = a j then (1:ℝ) else 0)]
    _ = ∏ j, ∑ z, f j z := (Fintype.prod_sum f).symm
    _ = ∑ z, f i z := by
      apply Fintype.prod_eq_single i
      intro j hj
      simp only [f, if_neg (Ne.symm hj), mul_one, Law.total]
    _ = _ := by simp [f]

end Law

/-- For any positive target, prior, grouping and group weights there is
a finite noisy example with the prescribed accuracy schedule. -/
def exampleTable (P : I → Law Y) (hp : ∀ i y, 0 < (P i).p y)
    (prior : Law I) (tag : I → K) (weights : Law K) (ξ : K → ℝ)
    (he : ∀ k, 0 < ξ k ∧ ξ k ≤ 1/8) : Table I K Y where
  P := P
  pos := hp
  prior := prior
  tag := tag
  weights := weights
  guess i := weights.noisy (tag i) (1/8) (by norm_num) (by norm_num)
  false_group i k hk := by simp [Law.noisy, hk]
  ξ := ξ
  accuracy := he

def exampleSearch [DecidableEq I] (T : Table I K Y) : Search T (I → Y) where
  seed k := Law.independent (fun i => T.R i k)
  label _ a i := a i
  α _ _ := T.M
  draw k a i := T.M.noisy (a i) (T.ξ k) (T.accuracy k).1.le
    (by linarith [(T.accuracy k).2])
  target i k y := Law.marginal (fun j => T.R j k) i y
  reference k y := by
    simp only [Law.mix, ← sum_mul, Law.total, one_mul]
  alarm i k a y hy := by simp [Law.noisy, hy]


theorem example_proposal [DecidableEq I] (T : Table I K Y) (i : I) (k : K) (y : Y) :
    ((exampleSearch T).Q i k).p y =
    (T.R i k).p y * (1 - T.ξ k) + T.ξ k * T.M.p y := by
  let μ := (exampleSearch T).seed k
  have hlabel : (∑ a, μ.p a * (if y = a i then 1 else 0)) = (T.R i k).p y :=
    (exampleSearch T).target i k y
  have hdraw (a : I → Y) : ((exampleSearch T).draw k a i).p y =
      (if y = a i then 1 else 0) * (1 - T.ξ k) + T.ξ k * T.M.p y := by
    simp only [exampleSearch, Law.noisy]
    split <;> simp
  change ∑ a, μ.p a * ((exampleSearch T).draw k a i).p y = _
  simp only [hdraw, mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, hlabel, μ.total, one_mul]

/-! ## Specializing the price to the grouping in Section 5 -/

namespace Table
variable [Nonempty I] (T : Table I K Y)

/-- KL to the given mixture and the estimate from (2). -/
def D (i : I) := ∑ y, (T.P i).p y * Real.log ((T.P i).p y / T.M.p y)

def L (i : I) := ∑ y, (T.P i).p y * Real.log ((T.P i).p y / T.d y)

theorem D_nonneg (i : I) : 0 ≤ T.D i := by
  calc
    (0 : ℝ) = ∑ y, ((T.P i).p y - T.M.p y) := by rw [sum_sub_distrib, Law.total, Law.total, sub_self]
    _ ≤ _ := by
      apply sum_le_sum
      intro y _
      have hp := T.pos i y
      have hm := T.M_pos y
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hm hp)) hp.le
      rw [Real.log_div hm.ne' hp.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne'] at h
      rw [Real.log_div hp.ne' hm.ne']
      linarith only [h]

theorem success_log (i : I) :
    (∑ y, (T.P i).p y * (Real.log (T.M.p y / T.d y) + Real.log 9)) =
    T.L i - T.D i + Real.log 9 := by
  calc
    _ = ∑ y, ((T.P i).p y * Real.log ((T.P i).p y / T.d y) -
        (T.P i).p y * Real.log ((T.P i).p y / T.M.p y) + (T.P i).p y * Real.log 9) := by
      apply sum_congr rfl
      intro y _
      have hp := (T.pos i y).ne'
      have hm := (T.M_pos y).ne'
      have hd := (T.d_pos y).ne'
      rw [Real.log_div hm hd, Real.log_div hp hd, Real.log_div hp hm]
      ring
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, Law.total, one_mul]; rfl

end Table

namespace Groups
def size (n : ℕ) : ℝ := 1 + (n : ℝ)

theorem size_ge (n : ℕ) : 1 ≤ size n := le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem size_pos (n : ℕ) : 0 < size n := lt_of_lt_of_le zero_lt_one (size_ge n)

/-- A decreasing majorant gives a finite telescoping proof with no
constant depending on the largest (possibly unoccupied) group. -/
def potential (n : ℕ) := (1 + Real.log (size n)) / size n

theorem log_step (n : ℕ) :
    1 / size n ^ 2 * Real.log (size n) ≤ 2 * (potential n - potential (n+1)) := by
  have hx := size_ge n
  have hx0 := size_pos n
  have hy : 0 < size n + 1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hx0)
  rw [Real.log_div hy.ne' hx0.ne'] at hlog
  have hd := mul_le_mul_of_nonneg_left hlog hx0.le
  rw [mul_sub (size n) (_ / _), mul_div_cancel₀ _ hx0.ne', mul_one] at hd
  have h1 := mul_nonneg (sub_nonneg.mpr hx) (Real.log_nonneg hx)
  have h2 := mul_le_mul_of_nonneg_left hd hx0.le
  have hs : size (n+1) = size n + 1 := by simp only [size, Nat.cast_succ]; ring
  unfold potential
  rw [hs]
  rw [div_mul_eq_mul_div, one_mul, div_sub_div _ _ hx0.ne' hy.ne', ← mul_div_assoc,
    div_le_div_iff (pow_pos hx0 2) (mul_pos hx0 hy)]
  linarith only [mul_nonneg hx0.le h1, mul_le_mul_of_nonneg_left h2 hx0.le]

theorem log_sum (N : ℕ) :
    ∑ k : Fin N, 1 / size k.val ^ 2 * Real.log (size k.val) ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => 1 / size n ^ 2 * Real.log (size n)) N]
  calc
    _ ≤ ∑ n ∈ range N, 2 * (potential n - potential (n+1)) := sum_le_sum fun n _ => log_step n
    _ ≤ _ := by
      rw [← mul_sum, sum_range_sub']
      have hp : 0 ≤ potential N := div_nonneg
        (add_nonneg zero_le_one (Real.log_nonneg (size_ge N))) (size_pos N).le
      have hz : potential 0 = 1 := by simp [potential, size]
      linarith

end Groups


open Groups
variable {N : ℕ} [Nonempty I]

/-- The specialized schedule includes every integer from 0 to N - 1.
The proportionality constant is determined by the law's normalization. -/
structure Schedule (T : Table I (Fin N) Y) : Prop where
  tag : ∀ i, (T.tag i).val = ⌊T.D i⌋₊
  budget : ∀ k, T.ξ k = 1 / (8 * size k.val)
  weights : ∃ c : ℝ, ∀ k, T.weights.p k = c * (1 / size k.val ^ 2)

namespace Schedule
variable {T : Table I (Fin N) Y} (H : Schedule T)

theorem weight_le (k : Fin N) : T.weights.p k ≤ 1 / size k.val ^ 2 := by
  obtain ⟨c, hc⟩ := H.weights
  let z : Fin N := ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩
  have h0 : c ≤ 1 := by
    have hz := T.weights.le_one z
    rw [hc] at hz
    simpa [z, size] using hz
  rw [hc]
  exact mul_le_of_le_one_left (one_div_nonneg.mpr (sq_nonneg _)) h0

theorem log_guess (i : I) : ∑ k, (T.guess i).p k * Real.log (size k.val) ≤
    Real.log (1 + T.D i) + 1/4 := by
  have htag : Real.log (size (T.tag i).val) ≤ Real.log (1 + T.D i) := by
    apply Real.log_le_log (size_pos _)
    rw [size, H.tag]
    exact add_le_add_left (Nat.floor_le (T.D_nonneg i)) _
  calc
    _ ≤ ∑ k : Fin N, ((if k = T.tag i then Real.log (size k.val) else 0) +
        1/8 * (1 / size k.val ^ 2 * Real.log (size k.val))) := by
      apply sum_le_sum
      intro k _
      have hl := Real.log_nonneg (size_ge k.val)
      by_cases hk : k = T.tag i
      · rw [if_pos hk]
        exact (mul_le_of_le_one_left hl ((T.guess i).le_one k)).trans
          (le_add_of_nonneg_right (mul_nonneg (by norm_num)
            (mul_nonneg (one_div_nonneg.mpr (sq_nonneg _)) hl)))
      · rw [if_neg hk, zero_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((T.false_group i k hk).trans
          (mul_le_mul_of_nonneg_left (H.weight_le k) (by norm_num))) hl
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), ← mul_sum]
      linarith only [htag, log_sum N]

theorem log_accuracy (k : Fin N) :
    Real.log (1 / T.ξ k) = Real.log 8 + Real.log (size k.val) := by
  rw [H.budget, one_div_div, div_one, Real.log_mul (by norm_num) (size_pos _).ne']

theorem scale (i : I) : T.ξ (T.tag i) * T.D i < 1/8 := by
  have hpos : 0 < 8 * size (T.tag i).val := mul_pos (by norm_num) (size_pos _)
  rw [H.budget, div_mul_eq_mul_div, one_mul, div_lt_iff hpos, size, H.tag]
  linarith only [Nat.lt_floor_add_one (T.D i)]

/-- The extra leading search price after restarts is at most g/3. -/
theorem leading (i : I) {g : ℝ} (hg : 0 ≤ g) :
    T.q i * g * T.D i / T.s i ≤ g * T.D i + g / 3 := by
  have h : T.D i ≤ (T.D i + 1/3) * (1 - 2 * T.ξ (T.tag i)) := by
    linarith only [H.scale i, (T.accuracy (T.tag i)).2]
  apply (div_le_iff (T.s_pos i)).mpr
  unfold Table.s
  have hq : 0 ≤ T.q i := (T.guess i).nn _
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hq hg)]

end Schedule


namespace Search
variable {T : Table I (Fin N) Y} (S : Search T Ω)

theorem failure_log (H : Schedule T) (i : I) :
    (∑ k, S.reject i k * Real.log (1 / T.ξ k)) ≤
    (1 - T.s i) * Real.log 8 + Real.log (1 + T.D i) + 1/4 := by
  have hmass : ∑ k, S.reject i k = 1 - T.s i := S.lose_total i
  have h : (∑ k, S.reject i k * Real.log (size k.val)) ≤
      ∑ k, (T.guess i).p k * Real.log (size k.val) :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (S.reject_le i k)
      (Real.log_nonneg (size_ge k.val))
  simp only [H.log_accuracy, mul_add, sum_add_distrib, ← sum_mul, hmass]
  linarith only [h, H.log_guess i]

/-- Explicit algebra behind (5). E stands for remaining one-trial
charges in divergence units. This bounds the displayed price expression
itself. Establishing the physical call prices is a separate problem. -/
theorem price_bound (H : Schedule T) (i : I) {ρ g E : ℝ} (hρ : 0 ≤ ρ)
    (hg : 0 ≤ g) (hE : 0 ≤ E) :
    (T.q i * g * T.D i + S.mean i (S.binaryPrice ρ i) + E) / T.s i ≤
    T.L i + (g - 1) * T.D i + g / 3 + Real.log 9 +
      32/21 * ((1 - T.s i) * Real.log 8 + Real.log (1 + T.D i) + 1/4 + 2 * ρ + E) := by
  let B := (1 - T.s i) * Real.log 8 + Real.log (1 + T.D i) + 1/4 + 2 * ρ + E
  have hf := S.failure_log H i
  have hc := S.correction_bound ρ i
  rw [T.success_log i] at hc
  have hb : 0 ≤ B := by
    have hs := sub_nonneg.mpr ((T.s_bounds i).2.trans (T.q_bounds i).2)
    have h8 := mul_nonneg hs (Real.log_nonneg (show (1:ℝ) ≤ 8 by norm_num))
    have hd := Real.log_nonneg (le_add_of_nonneg_right (T.D_nonneg i) : 1 ≤ 1 + T.D i)
    dsimp only [B]
    linarith only [h8, hd, hρ, hE]
  have hdiv : B / T.s i ≤ 32/21 * B := by
    apply (div_le_iff (T.s_pos i)).mpr
    linarith only [mul_le_mul_of_nonneg_right (T.s_bounds i).1 hb]
  calc
    _ ≤ (T.q i * g * T.D i +
        T.s i * (T.L i - T.D i + Real.log 9) + B) / T.s i := by
      apply div_le_div_of_nonneg_right _ (T.s_pos i).le
      dsimp only [B]
      linarith only [hf, hc]
    _ = T.q i * g * T.D i / T.s i + (T.L i - T.D i + Real.log 9) + B / T.s i := by
      rw [add_div, add_div, mul_div_cancel_left₀ _ (T.s_pos i).ne']
    _ ≤ _ := by
      change _ ≤ _ + 32/21 * B
      linarith only [H.leading i hg, hdiv]

end Search


/-! ## Failure of a tempting change to (17)

A fair target, one row, one group. The public seed specifies the proposed
label before noise. Using the search law conditional on that same seed
in the denominator would request an impossible Bernoulli parameter.
-/
namespace Counterexample

def unitLaw : Law Unit where
  p _ := 1
  nn _ := zero_le_one
  total := by simp

def fair : Law Bool where
  p _ := 1/2
  nn _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

def table : Table Unit Unit Bool :=
  exampleTable (fun _ => fair) (by intros; norm_num [fair]) unitLaw
    (fun _ => ()) unitLaw (fun _ => 1/8) (by intros; norm_num)

def search := exampleSearch table

theorem seed_conditioning_fails :
    let a : Unit → Bool := fun _ => false
    (search.seed ()).p a = 1/2 ∧
    (search.draw () a ()).p true = 1/16 ∧
    table.share () () true / (search.draw () a ()).p true = 6 ∧
    (search.Q () ()).p true = 1/2 ∧ search.v () () true = 3/4 := by
  have hm : table.M.p true = 1/2 := by
    norm_num [Table.M, table, exampleTable, Law.mix, unitLaw, fair]
  have hseed : (search.seed ()).p (fun _ => false) = 1/2 := by
    norm_num [search, exampleSearch, Law.independent, Table.R, table, exampleTable, fair]
  have hdraw : (search.draw () (fun _ => false) ()).p true = 1/16 := by
    simp only [search, exampleSearch, Law.noisy, hm]
    norm_num [table, exampleTable]
  have hshare : table.share () () true = 3/8 := by
    norm_num [Table.share, Table.s, Table.q, table, exampleTable, Law.noisy, unitLaw, fair]
  have hQ : (search.Q () ()).p true = 1/2 := by
    rw [search, example_proposal, hm, Table.R, if_pos (Subsingleton.elim _ _)]
    norm_num [table, exampleTable, fair]
  refine ⟨hseed, hdraw, ?_, hQ, ?_⟩
  · rw [hshare, hdraw]
    norm_num
  · rw [Search.v, hshare, hQ]
    norm_num

end Counterexample

-- Kernel dependency audit of the principal results.
#print axioms Law.averaged_bounds
#print axioms Table.s_bounds
#print axioms Search.proposal_bounds
#print axioms Search.formula17
#print axioms Search.feasible
#print axioms Search.wrong_share
#print axioms Search.win_letter
#print axioms Search.lose_total
#print axioms Search.charge_split
#print axioms Search.correction_bound
#print axioms Search.paths_affine
#print axioms Search.stop_letter
#print axioms Search.termination
#print axioms Search.answer
#print axioms Search.J_ratio
#print axioms exampleTable
#print axioms exampleSearch
#print axioms Schedule.log_guess
#print axioms Search.price_bound
#print axioms Counterexample.seed_conditioning_fails

end NoisyRepair
