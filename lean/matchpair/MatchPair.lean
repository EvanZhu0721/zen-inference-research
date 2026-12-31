import FloorProd
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential bounds for a pair of weighted tournaments

The forward estimate needs only a pairwise upper bound. The reverse
estimate uses full allocation on every off-diagonal pair. No ordering
or triangle inequality is assumed for the scores.
-/

open Finset Real

namespace MatchPair

variable {J : Type*} [Fintype J]

/-- The length-weighted score of a row. -/
noncomputable def score (h : J → ℝ) (T : J → J → ℝ) (j : J) : ℝ :=
  ∑ k, h k * T j k

/-- The unnormalized mass of all rows. -/
noncomputable def mass (h : J → ℝ) (T : J → J → ℝ) : ℝ :=
  ∑ j, (exp (h j) - 1) * exp (score h T j)

/-- The forward bound allows zero lengths and unallocated pair weight. -/
theorem match_bound (h : J → ℝ) (T : J → J → ℝ)
    (hh : ∀ j, 0 ≤ h j) (ht : ∀ j k, 0 ≤ T j k) (diag : ∀ j, T j j = 0)
    (pairs : ∀ j k, T j k + T k j ≤ 1) :
    mass h T ≤ exp (∑ k, h k) - 1 := by
  classical
  let x (k : J) := exp (h k) - 1
  have hx (k) : 0 ≤ x k := sub_nonneg.mpr (Real.one_le_exp (hh k))
  have base (k) : 1 + x k = exp (h k) := by dsimp [x]; ring
  have chord (j k) : exp (h k * T j k) ≤ 1 + T j k * x k := by
    have ht1 : T j k ≤ 1 := (le_add_of_nonneg_right (ht k j)).trans (pairs j k)
    have hc := FloorProd.exp_chord (ht j k) ht1 (hx k)
    rwa [base, Real.log_exp, mul_comm (T j k) (h k)] at hc
  have row (j) : exp (score h T j) ≤ ∏ k ∈ univ.erase j, (1 + T j k * x k) := by
    rw [score, Real.exp_sum]
    have drop := prod_erase_mul univ (fun k => 1 + T j k * x k) (mem_univ j)
    simp only [diag, zero_mul, add_zero, mul_one] at drop
    rw [drop]
    exact prod_le_prod (fun k _ => (Real.exp_pos _).le) (fun k _ => chord j k)
  have graph := FloorProd.graph_bound univ T ht pairs (fun _ => 1) x
    (fun _ => zero_le_one) hx
  simp only [prod_const_one, base, ← Real.exp_sum] at graph
  rw [le_sub_iff_add_le, add_comm]
  exact (add_le_add_left (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (row j) (hx j)) 1).trans graph

private theorem pair_le_of_full {T : J → J → ℝ} (diag : ∀ j, T j j = 0)
    (full : ∀ j k, j ≠ k → T j k + T k j = 1) (j k : J) :
    T j k + T k j ≤ 1 := by
  by_cases e : j = k
  · subst k
    simp [diag]
  · exact (full j k e).le

/-- The two scores partition the length outside the chosen row. -/
theorem score_complement (h : J → ℝ) (T : J → J → ℝ)
    (diag : ∀ j, T j j = 0) (full : ∀ j k, j ≠ k → T j k + T k j = 1) (j : J) :
    score h (Function.swap T) j = (∑ k, h k) - h j - score h T j := by
  classical
  rw [eq_sub_iff_add_eq, score, score, ← sum_add_distrib]
  calc
    _ = ∑ k, (h k - if k = j then h j else 0) := by
      refine sum_congr rfl fun k _ => ?_
      change h k * T k j + h k * T j k = _
      by_cases e : k = j
      · subst k
        simp [diag]
      · rw [if_neg e, sub_zero, ← mul_add, full k j e, mul_one]
    _ = _ := by simp [sum_sub_distrib]

/-- Apply the forward estimate to the transposed tournament at scale β. -/
theorem transpose_bound (h : J → ℝ) (T : J → J → ℝ) (β : ℝ)
    (hh : ∀ j, 0 ≤ h j) (ht : ∀ j k, 0 ≤ T j k) (diag : ∀ j, T j j = 0)
    (full : ∀ j k, j ≠ k → T j k + T k j = 1) (hβ : 0 ≤ β) :
    (∑ j, (exp (β * h j) - 1) * exp (β * ((∑ k, h k) - h j - score h T j)))
      ≤ exp (β * ∑ k, h k) - 1 := by
  have rev := match_bound (fun k => β * h k) (Function.swap T)
    (fun k => mul_nonneg hβ (hh k)) (fun j k => ht k j) diag
    (fun j k => pair_le_of_full diag full k j)
  have rescale (j) : score (fun k => β * h k) (Function.swap T) j =
      β * ((∑ k, h k) - h j - score h T j) := by
    rw [← score_complement h T diag full j]
    simp only [score, mul_sum, mul_assoc]
  simpa only [mass, rescale, ← mul_sum] using rev

/-- Removing the common exponential gives the factor used in the moment. -/
theorem reverse_bound (h : J → ℝ) (T : J → J → ℝ) (β : ℝ)
    (hh : ∀ j, 0 ≤ h j) (ht : ∀ j k, 0 ≤ T j k) (diag : ∀ j, T j j = 0)
    (full : ∀ j k, j ≠ k → T j k + T k j = 1) (hβ : 0 ≤ β) :
    (∑ j, (1 - exp (-β * h j)) * exp (-β * score h T j))
      ≤ 1 - exp (-β * ∑ k, h k) := by
  have cancel (d a s : ℝ) :
      exp (-d) * ((exp a - 1) * exp (d - a - s)) = (1 - exp (-a)) * exp (-s) := by
    rw [sub_mul, one_mul, mul_sub, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      show -d + (a + (d - a - s)) = -s by ring,
      show -d + (d - a - s) = -a + -s by ring, Real.exp_add, sub_mul, one_mul]
  have scaled := mul_le_mul_of_nonneg_left (transpose_bound h T β hh ht diag full hβ)
    (Real.exp_pos (-(β * ∑ k, h k))).le
  rw [mul_sub, ← Real.exp_add, add_left_neg, Real.exp_zero, mul_one, mul_sum] at scaled
  simpa only [mul_sub β, cancel, neg_mul] using scaled

/-- Normalize the row masses. Positivity and normalization on a nonempty
alphabet follow from positive lengths alone. -/
noncomputable def prob (h : J → ℝ) (T : J → J → ℝ) (j : J) : ℝ :=
  (exp (h j) - 1) * exp (score h T j) / mass h T

theorem prob_law [Nonempty J] (h : J → ℝ) (T : J → J → ℝ) (hh : ∀ j, 0 < h j) :
    0 < mass h T ∧ (∀ j, 0 < prob h T j) ∧ (∑ j, prob h T j) = 1 := by
  have pos (j) : 0 < (exp (h j) - 1) * exp (score h T j) :=
    mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (hh j))) (Real.exp_pos _)
  have hm : 0 < mass h T := sum_pos (fun j _ => pos j) univ_nonempty
  refine ⟨hm, fun j => div_pos (pos j) hm, ?_⟩
  simp only [prob, ← sum_div]
  exact div_self hm.ne'

/-- The row mass cancels against its own normalized probability. This
identity uses no pair condition and allows any real exponent. -/
theorem moment_factorization (h : J → ℝ) (T : J → J → ℝ) (β : ℝ)
    (hh : ∀ j, 0 < h j) :
    (∑ j, (exp (h j) - 1) ^ β * (1 - exp (-β * h j)) * prob h T j ^ (-β)) =
      mass h T ^ β * ∑ j, (1 - exp (-β * h j)) * exp (-β * score h T j) := by
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  letI : Nonempty J := ⟨j⟩
  obtain ⟨hm, hp, _⟩ := prob_law h T hh
  have hx : 0 < exp (h j) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (hh j))
  have ratio : (exp (h j) - 1) / prob h T j = mass h T * exp (-score h T j) := by
    rw [prob, div_div_eq_mul_div, mul_comm (exp (h j) - 1) (mass h T),
      mul_comm (exp (h j) - 1) (exp (score h T j)), mul_div_mul_right _ _ hx.ne',
      div_eq_mul_inv, Real.exp_neg]
  rw [mul_right_comm, Real.rpow_neg (hp j).le, ← div_eq_mul_inv,
    ← Real.div_rpow hx.le (hp j).le β, ratio, Real.mul_rpow hm.le (Real.exp_pos _).le,
    ← Real.exp_mul, show -score h T j * β = -β * score h T j by ring]
  ring

/-- The two inequalities of the paired estimate, with the actual
normalizing mass retained in the middle. The powers have real exponents. -/
theorem moment_bound (h : J → ℝ) (T : J → J → ℝ) (β : ℝ)
    (hh : ∀ j, 0 < h j) (ht : ∀ j k, 0 ≤ T j k) (diag : ∀ j, T j j = 0)
    (full : ∀ j k, j ≠ k → T j k + T k j = 1) (hβ : 0 < β) :
    (∑ j, (exp (h j) - 1) ^ β * (1 - exp (-β * h j)) * prob h T j ^ (-β))
        ≤ mass h T ^ β * (1 - exp (-β * ∑ k, h k)) ∧
    mass h T ^ β * (1 - exp (-β * ∑ k, h k))
        ≤ (exp (∑ k, h k) - 1) ^ β * (1 - exp (-β * ∑ k, h k)) := by
  have hn (j) := (hh j).le
  have hm : 0 ≤ mass h T := sum_nonneg fun j _ =>
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (hn j))) (Real.exp_pos _).le
  have hf := match_bound h T hn ht diag (pair_le_of_full diag full)
  have hr := reverse_bound h T β hn ht diag full hβ.le
  have hd : 0 ≤ ∑ k, h k := sum_nonneg fun k _ => hn k
  have hc : 0 ≤ 1 - exp (-β * ∑ k, h k) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hβ.le) hd))
  rw [moment_factorization h T β hh]
  exact ⟨mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hm β),
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm hf hβ.le) hc⟩

/-- Equation (3) for one law in reverse.md, conditional on the log-odds
envelope and balanced lengths (2). We derive the scores and identify
the normalized row masses with the given law. -/
theorem moment_of_balance [Nonempty J] (h P : J → ℝ) (L : J → J → ℝ) (D c β : ℝ)
    (hh : ∀ j, 0 < h j) (hD : 0 < D) (hsum : (∑ k, h k) = D)
    (hP : ∀ j, 0 < P j) (norm : (∑ j, P j) = 1)
    (env : ∀ j k, log (P k) - log (P j) ≤ L j k) (diag : ∀ j, L j j = 0)
    (pairs : ∀ j k, j ≠ k → L j k + L k j = D)
    (balance : ∀ j, (exp (h j) - 1) * exp (∑ k, h k / D * L j k) = c)
    (hβ : 0 < β) :
    (∑ j, (exp (h j) - 1) ^ β * (1 - exp (-β * h j)) * P j ^ (-β))
      ≤ (exp D - 1) ^ β * (1 - exp (-β * D)) := by
  let T (j k : J) := (log (P j) - log (P k) + L j k) / D
  let r := ∑ k, h k / D * log (P k)
  let a (j : J) := ∑ k, h k / D * L j k
  have ht (j k) : 0 ≤ T j k :=
    div_nonneg (by linarith only [env j k]) hD.le
  have dt (j) : T j j = 0 := by simp [T, diag]
  have full (j k) (e : j ≠ k) : T j k + T k j = 1 := by
    dsimp only [T]
    rw [← add_div, div_eq_iff hD.ne']
    linarith only [pairs j k e]
  have hs (j) : score h T j = log (P j) - r + a j := by
    calc
      _ = ∑ k, (h k / D * log (P j) - h k / D * log (P k) + h k / D * L j k) := by
        refine sum_congr rfl fun k _ => ?_
        dsimp only [T]
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, hsum, div_self hD.ne', one_mul]
  have row (j) : (exp (h j) - 1) * exp (score h T j) = c * exp (-r) * P j := by
    rw [hs, Real.exp_add, Real.exp_sub, Real.exp_log (hP j), ← balance j,
      Real.exp_neg, div_eq_mul_inv]
    dsimp only [a]
    ring
  have hm : mass h T = c * exp (-r) := by
    simp only [mass, row, ← mul_sum, norm, mul_one]
  have hp (j) : prob h T j = P j := by
    rw [prob, row, ← hm, mul_div_cancel_left₀ _ (prob_law h T hh).1.ne']
  obtain ⟨first, second⟩ := moment_bound h T β hh ht dt full hβ
  simpa only [hp, hsum] using first.trans second

/-- With both directions unallocated on two vertices, the middle
bound is strictly false for every pair of positive lengths. -/
theorem incomplete_pair_fails (h : Bool → ℝ) (β : ℝ)
    (hh : ∀ j, 0 < h j) (hβ : 0 < β) :
    let T : Bool → Bool → ℝ := fun _ _ => 0
    (∀ j k, 0 ≤ T j k) ∧ (∀ j, T j j = 0) ∧ (∀ j k, T j k + T k j ≤ 1) ∧
    mass h T ^ β * (1 - exp (-β * ∑ k, h k)) <
      ∑ j, (exp (h j) - 1) ^ β * (1 - exp (-β * h j)) * prob h T j ^ (-β) := by
  intro T
  refine ⟨fun _ _ => le_rfl, fun _ => rfl, fun _ _ => by simp [T], ?_⟩
  rw [moment_factorization h T β hh]
  apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos (prob_law h T hh).1 β)
  have pos (j) : 0 < 1 - exp (-β * h j) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) (hh j)))
  simp only [Fintype.sum_bool, score, T, mul_zero, add_zero, Real.exp_zero, mul_one,
    mul_add, Real.exp_add]
  linarith only [mul_pos (pos true) (pos false)]

#print axioms match_bound
#print axioms score_complement
#print axioms transpose_bound
#print axioms reverse_bound

#print axioms prob_law
#print axioms moment_factorization
#print axioms moment_bound
#print axioms moment_of_balance

#print axioms incomplete_pair_fails

end MatchPair
