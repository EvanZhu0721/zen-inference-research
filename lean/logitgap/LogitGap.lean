import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# A global gap for weighted tournament scores

For any finite type of letters, rank them by increasing marginal value per
unit length. This order maximizes the linear term in the exponential bound
one pair at a time. No joint distribution of the matches is needed.
-/

open Finset Real
open scoped BigOperators

noncomputable section
namespace LogitGap

/-! ## The exponential remainder in both directions -/

/-- Moving to the left needs a different bound from the positive Taylor tail.
For `0 ≤ u ≤ 1` use the upper remainder estimate at order three. -/
private lemma backward_remainder {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / 2 ≤ 1 + (u - 1) * exp u := by
  rcases le_total u 1 with h | h
  · have upper := Real.exp_bound' hu h (n := 3) (by norm_num)
    repeat erw [Finset.sum_range_succ] at upper
    norm_num [Nat.factorial] at upper
    have coarse : exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 2 := by
      linarith only [upper, pow_nonneg hu 3]
    linarith only [mul_le_mul_of_nonpos_left coarse (sub_nonpos.mpr h), sq_nonneg (u ^ 2)]
  · linarith only [mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hu)
      (sub_nonneg.mpr h), pow_nonneg hu 3]

/-- The exponential has curvature at least one between nonnegative endpoints. -/
theorem exp_remainder {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    exp x * (y - x) + (y - x) ^ 2 / 2 ≤ exp y - exp x := by
  rcases le_total x y with h | h
  · have ht := Real.quadratic_le_exp_of_nonneg (sub_nonneg.mpr h)
    have he : exp y = exp x * exp (y - x) := by rw [← exp_add, add_sub_cancel]
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left ht (exp_pos x).le,
      mul_le_mul_of_nonneg_right (Real.one_le_exp hx) (sq_nonneg (y - x))]
  · have ht := backward_remainder (sub_nonneg.mpr h)
    have he : exp x = exp y * exp (x - y) := by rw [← exp_add, add_sub_cancel]
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left ht (exp_pos y).le,
      mul_le_mul_of_nonneg_right (Real.one_le_exp hy) (sq_nonneg (x - y))]

/-! ## Data and the ordering -/

variable {ι : Type*}

/-- Fractional outcomes. An off-diagonal entry is automatically at most one. -/
structure IsTournament (t : ι → ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ t i j
  diag : ∀ i, t i i = 0
  pair : ∀ i j, i ≠ j → t i j + t j i = 1

variable [Fintype ι]

/-- A rank assigns each letter a distinct position, starting at zero. -/
abbrev Ranking (ι : Type*) [Fintype ι] := ι ≃ Fin (Fintype.card ι)

/-- Ties impose no restriction on the order of the tied letters. -/
def OrderedBy (r : Ranking ι) (a : ι → ℝ) : Prop :=
  ∀ i j, r i < r j → a i ≤ a j

theorem exists_ranking (a : ι → ℝ) : ∃ r : Ranking ι, OrderedBy r a := by
  let e := Fintype.equivFin ι
  let f := a ∘ e.symm
  refine ⟨e.trans (Tuple.sort f).symm, ?_⟩
  intro i j hij
  have h := Tuple.monotone_sort f hij.le
  simpa [Function.comp, Equiv.trans_apply, f] using h

def S (h : ι → ℝ) (t : ι → ι → ℝ) (j : ι) : ℝ :=
  ∑ k, h k * t j k

def d (h : ι → ℝ) (j : ι) : ℝ := exp (h j) - 1

def z (h : ι → ℝ) (t : ι → ι → ℝ) (j : ι) : ℝ :=
  d h j * exp (S h t j) / h j

def U (h : ι → ℝ) (t : ι → ι → ℝ) : ℝ :=
  ∑ j, d h j * exp (S h t j)

def prefixSum (J : Finset ι) (h : ι → ℝ) (r : Ranking ι) (j : ι) : ℝ :=
  ∑ k ∈ J, if r k < r j then h k else 0

def R (h : ι → ℝ) (r : Ranking ι) (j : ι) : ℝ :=
  prefixSum univ h r j

variable {h : ι → ℝ} {t : ι → ι → ℝ} {r : Ranking ι} {a : ι → ℝ}

theorem d_pos (hh : ∀ i, 0 < h i) (i : ι) : 0 < d h i :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (hh i))

theorem S_nonneg (hh : ∀ i, 0 < h i) (ht : IsTournament t) (i : ι) :
    0 ≤ S h t i :=
  sum_nonneg fun k _ => mul_nonneg (hh k).le (ht.nonneg i k)

theorem R_nonneg (hh : ∀ i, 0 < h i) (r : Ranking ι) (i : ι) :
    0 ≤ R h r i :=
  sum_nonneg fun k _ => ite_nonneg (hh k).le le_rfl

/-! ## Telescoping along any ranking -/

/-- Removing the last letter leaves every earlier prefix unchanged. -/
theorem telescope (J : Finset ι) (h : ι → ℝ) (r : Ranking ι) :
    ∑ i ∈ J, d h i * exp (prefixSum J h r i) = exp (∑ i ∈ J, h i) - 1 := by
  classical
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with hJ | hJ
    · simp [hJ]
    obtain ⟨i, hi, hmax⟩ := J.exists_max_image r hJ
    have earlier (k : ι) (hk : k ∈ J.erase i) : r k < r i :=
      lt_of_le_of_ne (hmax k (mem_erase.mp hk).2)
        (fun he => (mem_erase.mp hk).1 (r.injective he))
    have last : prefixSum J h r i = ∑ k ∈ J.erase i, h k := by
      unfold prefixSum
      rw [← add_sum_erase J _ hi, if_neg (lt_irrefl _), zero_add]
      exact sum_congr rfl fun k hk => if_pos (earlier k hk)
    have keep (j : ι) (hj : j ∈ J.erase i) :
        prefixSum J h r j = prefixSum (J.erase i) h r j := by
      unfold prefixSum
      rw [← add_sum_erase J _ hi, if_neg (not_lt.mpr (earlier j hj).le), zero_add]
    have rest : ∑ j ∈ J.erase i, d h j * exp (prefixSum J h r j) =
        exp (∑ k ∈ J.erase i, h k) - 1 := by
      rw [← ih _ (erase_ssubset hi)]
      exact sum_congr rfl fun j hj => by rw [keep j hj]
    rw [← add_sum_erase J _ hi, last, rest, ← add_sum_erase J h hi, exp_add]
    unfold d
    ring

/-! ## Pairwise maximization of the linear term -/

/-- Weighted share won by the earlier letter against the later one. -/
def upsetMass (h : ι → ℝ) (t : ι → ι → ℝ) (r : Ranking ι) (i j : ι) : ℝ :=
  if r i < r j then h i * h j * t i j else 0

/-- Replacing the fractional outcomes by the ranking transfers this share
from the earlier letter to the later one. -/
theorem score_balance (ht : IsTournament t) (h : ι → ℝ) (r : Ranking ι) (i : ι) :
    h i * (R h r i - S h t i) =
      ∑ k, (upsetMass h t r k i - upsetMass h t r i k) := by
  unfold R prefixSum S
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro k _
  unfold upsetMass
  rcases lt_trichotomy (r k) (r i) with hki | heq | hik
  · have hne : i ≠ k := fun he => hki.ne (congrArg r he.symm)
    simp only [if_pos hki, if_neg hki.not_lt, eq_sub_of_add_eq (ht.pair i k hne)]
    ring
  · obtain rfl := r.injective heq
    simp [ht.diag]
  · simp only [if_neg hik.not_lt, if_pos hik]
    ring

/-- Exact gain for arbitrary coefficients, before any sign assumptions. -/
theorem linear_identity (ht : IsTournament t) (h a : ι → ℝ) (r : Ranking ι) :
    ∑ i, h i * a i * (R h r i - S h t i) =
      ∑ i, ∑ j, upsetMass h t r i j * (a j - a i) := by
  calc
    _ = ∑ i, ∑ j, (upsetMass h t r j i * a i - upsetMass h t r i j * a i) := by
      refine sum_congr rfl ?_
      intro i _
      rw [mul_right_comm, score_balance ht, sum_mul]
      exact sum_congr rfl fun j _ => sub_mul _ _ _
    _ = _ := by
      simp only [mul_sub, sum_sub_distrib]
      rw [sum_comm (f := fun i j => upsetMass h t r j i * a i)]

lemma pair_gain_nonneg (hh : ∀ i, 0 < h i) (ht : IsTournament t)
    (ha : OrderedBy r a) (i j : ι) :
    0 ≤ upsetMass h t r i j * (a j - a i) := by
  unfold upsetMass
  split
  · rename_i hij
    exact mul_nonneg (mul_nonneg (mul_pos (hh i) (hh j)).le (ht.nonneg i j))
      (sub_nonneg.mpr (ha i j hij))
  · rw [zero_mul]

theorem linear_nonneg (hh : ∀ i, 0 < h i) (ht : IsTournament t)
    (ha : OrderedBy r a) :
    0 ≤ ∑ i, h i * a i * (R h r i - S h t i) := by
  rw [linear_identity ht]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => pair_gain_nonneg hh ht ha i j

/-! ## The global inequality -/

variable {D : ℝ}

/-- The bound with its signed linear term holds even for an unsorted order. -/
theorem gap_with_linear (hh : ∀ i, 0 < h i) (ht : IsTournament t)
    (hD : ∑ j, h j = D) (r : Ranking ι) :
    (∑ j, h j * z h t j * (R h r j - S h t j)) +
      (1 / 2 : ℝ) * (∑ j, d h j * (R h r j - S h t j) ^ 2) ≤
        exp D - 1 - U h t := by
  have tel : ∑ j, d h j * exp (R h r j) = exp D - 1 := by
    rw [← hD]
    exact telescope univ h r
  unfold U
  rw [← tel, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro j _
  unfold z
  rw [mul_div_cancel₀ _ (hh j).ne']
  have he := exp_remainder (S_nonneg hh ht j) (R_nonneg hh r j)
  linarith only [mul_le_mul_of_nonneg_left he (d_pos hh j).le]

/-- Lemma 4, equation (9), for every resolution of ties. -/
theorem logit_gap (hh : ∀ j, 0 < h j) (ht : IsTournament t)
    (hD : ∑ j, h j = D) (hs : OrderedBy r (z h t)) :
    (1 / 2 : ℝ) * (∑ j, d h j * (R h r j - S h t j) ^ 2) ≤
      exp D - 1 - U h t :=
  (le_add_of_nonneg_left (linear_nonneg hh ht hs)).trans (gap_with_linear hh ht hD r)

/-- A sorted witness exists on every finite type, including the empty one. -/
theorem exists_logit_gap (hh : ∀ j, 0 < h j) (ht : IsTournament t)
    (hD : ∑ j, h j = D) :
    ∃ r : Ranking ι, OrderedBy r (z h t) ∧
      (1 / 2 : ℝ) * (∑ j, d h j * (R h r j - S h t j) ^ 2) ≤ exp D - 1 - U h t := by
  obtain ⟨r, hs⟩ := exists_ranking (z h t)
  exact ⟨r, hs, logit_gap hh ht hD hs⟩

theorem U_le (hh : ∀ j, 0 < h j) (ht : IsTournament t) (hD : ∑ j, h j = D) :
    U h t ≤ exp D - 1 := by
  obtain ⟨r, _, bound⟩ := exists_logit_gap hh ht hD
  apply sub_nonneg.mp
  exact le_trans (mul_nonneg (by norm_num)
    (sum_nonneg fun j _ => mul_nonneg (d_pos hh j).le (sq_nonneg _))) bound

/-- Unweighted stability with an explicit constant and no small-gap assumption. -/
theorem stability (ht : IsTournament t) (hD : ∑ j, h j = D)
    {η : ℝ} (hη : 0 < η) (hmin : ∀ j, η ≤ h j) :
    ∃ r : Ranking ι, OrderedBy r (z h t) ∧
      (∑ j, (S h t j - R h r j) ^ 2) ≤ 2 / (exp η - 1) * (exp D - 1 - U h t) := by
  obtain ⟨r, hs, bound⟩ := exists_logit_gap (fun j => hη.trans_le (hmin j)) ht hD
  refine ⟨r, hs, ?_⟩
  have hb : 0 < exp η - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hη)
  rw [div_mul_eq_mul_div, le_div_iff hb, mul_comm _ (exp η - 1), mul_sum]
  refine le_trans ?_ (show (∑ j, d h j * (R h r j - S h t j) ^ 2) ≤
      2 * (exp D - 1 - U h t) by linarith only [bound])
  refine sum_le_sum ?_
  intro j _
  rw [← neg_sub (R h r j) (S h t j), neg_sq]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_right (Real.exp_le_exp.mpr (hmin j)) 1) (sq_nonneg _)

/-! ## The equality case -/

/-- Once the scores agree with the prefixes, test the linear identity again
with strictly increasing rank numbers. This also resolves ties in the original
coefficients without any probabilistic independence assumption. -/
theorem outcomes_of_scores (hh : ∀ j, 0 < h j) (ht : IsTournament t)
    (he : ∀ j, S h t j = R h r j) :
    ∀ i j, t i j = if r j < r i then 1 else 0 := by
  let a : ι → ℝ := fun i => (r i).val
  have strict (i j : ι) (hij : r i < r j) : a i < a j :=
    Nat.cast_lt.mpr (Fin.lt_def.mp hij)
  have ha : OrderedBy r a := fun i j hij => (strict i j hij).le
  have total : ∑ i, ∑ j, upsetMass h t r i j * (a j - a i) = 0 := by
    rw [← linear_identity ht]
    simp [he]
  have lose (i j : ι) (hij : r i < r j) : t i j = 0 := by
    have row := (sum_eq_zero_iff_of_nonneg fun k _ =>
      sum_nonneg fun l _ => pair_gain_nonneg hh ht ha k l).mp total i (mem_univ i)
    have pair := (sum_eq_zero_iff_of_nonneg fun l _ =>
      pair_gain_nonneg hh ht ha i l).mp row j (mem_univ j)
    rw [upsetMass, if_pos hij] at pair
    have zero := (mul_eq_zero.mp pair).resolve_right (sub_pos.mpr (strict i j hij)).ne'
    exact (mul_eq_zero.mp zero).resolve_left (mul_pos (hh i) (hh j)).ne'
  intro i j
  rcases lt_trichotomy (r j) (r i) with hji | heq | hij
  · have hne : i ≠ j := fun e => hji.ne (congrArg r e.symm)
    rw [if_pos hji, eq_sub_of_add_eq (ht.pair i j hne), lose j i hji, sub_zero]
  · obtain rfl := r.injective heq
    simp [ht.diag]
  · rw [if_neg hij.not_lt, lose i j hij]

/-- When the gap vanishes, every sorted ranking dictates the outcomes. -/
theorem outcomes_of_equality (hh : ∀ j, 0 < h j) (ht : IsTournament t)
    (hD : ∑ j, h j = D) (hs : OrderedBy r (z h t)) (he : U h t = exp D - 1) :
    ∀ i j, t i j = if r j < r i then 1 else 0 := by
  have bound := logit_gap hh ht hD hs
  rw [he, sub_self] at bound
  have hn (j : ι) : 0 ≤ d h j * (R h r j - S h t j) ^ 2 :=
    mul_nonneg (d_pos hh j).le (sq_nonneg _)
  have zero : ∑ j, d h j * (R h r j - S h t j) ^ 2 = 0 :=
    le_antisymm (by linarith only [bound]) (sum_nonneg fun j _ => hn j)
  apply outcomes_of_scores hh ht
  intro j
  have hz := (sum_eq_zero_iff_of_nonneg fun k _ => hn k).mp zero j (mem_univ j)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hz).resolve_left (d_pos hh j).ne'))).symm

/-- The converse only needs some deterministic ranking, with no sort premise. -/
theorem equality_iff (hh : ∀ j, 0 < h j) (ht : IsTournament t) (hD : ∑ j, h j = D) :
    U h t = exp D - 1 ↔ ∃ r : Ranking ι, ∀ i j, t i j = if r j < r i then 1 else 0 := by
  constructor
  · intro he
    obtain ⟨r, hs⟩ := exists_ranking (z h t)
    exact ⟨r, outcomes_of_equality hh ht hD hs he⟩
  · rintro ⟨r, wins⟩
    have he (i : ι) : S h t i = prefixSum univ h r i := by
      simp [S, wins, mul_ite, prefixSum]
    unfold U
    simp only [he]
    rw [← hD]
    exact telescope univ h r

/-! ## Stress test for the unweighted conclusion -/

/-- Even at total length one, no uniform positive error threshold and
constant work for the unweighted estimate with arbitrarily short letters. -/
theorem no_uniform_stability {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ (h : Bool → ℝ) (t : Bool → Bool → ℝ),
      (∀ j, 0 < h j) ∧ IsTournament t ∧ (∑ j, h j) = 1 ∧
      0 < exp 1 - 1 - U h t ∧ exp 1 - 1 - U h t < δ ∧
      ∀ r : Ranking Bool, C * (exp 1 - 1 - U h t) < ∑ j, (S h t j - R h r j) ^ 2 := by
  let cut := min δ (1 / 16 / C)
  have hcut : 0 < cut := lt_min hδ (div_pos (by norm_num) hC)
  obtain ⟨s, hs, hs'⟩ := exists_between
    (lt_min (show (0 : ℝ) < 1 / 2 by norm_num) (div_pos hcut (exp_pos 1)))
  have half : s < 1 / 2 := hs'.trans_le (min_le_left _ _)
  let h : Bool → ℝ := fun i => if i then s else 1 - s
  let t : Bool → Bool → ℝ := fun i j => if i = j then 0 else 1 / 2
  have hh : ∀ i, 0 < h i := by
    intro i
    cases i <;> simp [h] <;> linarith
  have ht : IsTournament t := by
    constructor
    · intro i j
      exact ite_nonneg le_rfl (by norm_num)
    · intro i
      simp [t]
    · intro i j hij
      norm_num [t, hij, Ne.symm hij]
  have hD : ∑ i, h i = 1 := by simp [Fintype.sum_bool, h]
  refine ⟨h, t, hh, ht, hD, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := exists_ranking (z h t)
    apply sub_pos.mpr
    refine lt_of_le_of_ne (U_le hh ht hD) ?_
    intro he
    have hw := outcomes_of_equality hh ht hD hr he false true
    by_cases hlt : r true < r false <;> norm_num [t, hlt] at hw
  -- The long letter alone contributes at least exp (1 - s) - 1.
  have lower : exp (1 - s) - 1 ≤ U h t := by
    rw [U, Fintype.sum_bool]
    refine le_trans ?_ (le_add_of_nonneg_left
      (mul_nonneg (d_pos hh true).le (exp_pos _).le))
    exact le_mul_of_one_le_right (d_pos hh false).le (Real.one_le_exp (S_nonneg hh ht false))
  have small : exp 1 - 1 - U h t < cut := by
    have tail : exp 1 * (-s + 1) ≤ exp (1 - s) := by
      rw [sub_eq_add_neg, exp_add]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le
    have hsCut : s * exp 1 < cut :=
      (lt_div_iff (exp_pos 1)).mp (hs'.trans_le (min_le_right _ _))
    linarith only [tail, lower, hsCut]
  refine ⟨small.trans_le (min_le_left _ _), ?_⟩
  intro r
  have scaled : C * (exp 1 - 1 - U h t) < 1 / 16 := by
    rw [mul_comm]
    exact (lt_div_iff hC).mp (small.trans_le (min_le_right _ _))
  -- In either order the short letter misses its prefix by (1 - s) / 2.
  rw [Fintype.sum_bool]
  refine scaled.trans_le (le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _)))
  have score : S h t true = (1 - s) / 2 := by
    simp [S, Fintype.sum_bool, h, t]
    ring
  have posn : R h r true = if r false < r true then 1 - s else 0 := by
    simp [R, prefixSum, Fintype.sum_bool, h]
  rw [score, posn]
  split <;> linarith only [sq_nonneg (s - 1 / 2), half]

#print axioms logit_gap
#print axioms exists_logit_gap
#print axioms U_le
#print axioms stability
#print axioms equality_iff
#print axioms no_uniform_stability

end LogitGap
