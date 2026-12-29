import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# A finite comparison principle for anchored log pieces

For a nonempty support of size m, only the m-th derivatives need to be compared.
Each use of the mean value theorem removes one coordinate. No series or
interchange of infinite sums is involved.
-/

noncomputable section

namespace PieceMix

open Finset

variable {ι : Type*}

/-- The anchored Möbius piece, with one increment per address. -/
def piece (S : Finset ι) (z : ι → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * f (∑ i ∈ T, z i)

/-- A forward difference with a possibly negative step. -/
def step (u : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x + u) - f x

@[simp] theorem piece_empty (z : ι → ℝ) (f : ℝ → ℝ) : piece ∅ z f = f 0 := by
  simp [piece]

/-- Pair a subset omitting the new address with the same subset including it. -/
theorem piece_insert [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∉ S)
    (z : ι → ℝ) (f : ℝ → ℝ) :
    piece (insert a S) z f = piece S z (step (z a) f) := by
  unfold piece
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  have hsub := mem_powerset.mp hT
  have haT : a ∉ T := fun h => ha (hsub h)
  rw [card_insert_of_not_mem ha, card_insert_of_not_mem haT,
    Nat.add_sub_add_right, Nat.sub_add_comm (card_le_card hsub), pow_succ,
    sum_insert haT, add_comm (z a)]
  unfold step
  ring

@[simp] theorem piece_singleton (a : ι) (z : ι → ℝ) (f : ℝ → ℝ) :
    piece {a} z f = f (z a) - f 0 := by
  classical
  rw [show ({a} : Finset ι) = insert a ∅ from rfl,
    piece_insert (not_mem_empty a), piece_empty]
  simp [step]

private theorem endpoint_le {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f' t) : f 0 ≤ f 1 := by
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    (fun t h => (hd t h).continuousAt.continuousWithinAt)
    (fun t h => hd t (Set.Ioo_subset_Icc_self h))
  have h := hn t (Set.Ioo_subset_Icc_self ht)
  rwa [hs, sub_zero, div_one, sub_nonneg] at h

/-- Compare two paths through their derivatives on the unit interval. -/
theorem abs_increment_le {f f' g g' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f' t| ≤ g' t) :
    |f 1 - f 0| ≤ g 1 - g 0 := by
  have hsub := endpoint_le (f := fun t => g t - f t) (f' := fun t => g' t - f' t)
    (fun t ht => (hg t ht).sub (hf t ht))
    (fun t ht => sub_nonneg.mpr (abs_le.mp (h t ht)).2)
  have hadd := endpoint_le (f := fun t => g t + f t) (f' := fun t => g' t + f' t)
    (fun t ht => (hg t ht).add (hf t ht))
    (fun t ht => neg_le_iff_add_nonneg'.mp (abs_le.mp (h t ht)).1)
  dsimp only at hsub hadd
  exact abs_le.mpr ⟨by linarith only [hadd], by linarith only [hsub]⟩

/-- A derivative comparison on radius r yields a difference comparison
on radius r - v, even when the signed increment u is negative. -/
theorem abs_step_le {f f' g g' : ℝ → ℝ} {r u v x y : ℝ}
    (hf : ∀ t, |t| < r → HasDerivAt f (f' t) t)
    (hg : ∀ t, |t| < r → HasDerivAt g (g' t) t)
    (h : ∀ p q, |p| ≤ q → q < r → |f' p| ≤ g' q)
    (hu : |u| ≤ v) (hx : |x| ≤ y) (hy : y < r - v) :
    |step u f x| ≤ step v g y := by
  have hv := (abs_nonneg u).trans hu
  have hy0 := (abs_nonneg x).trans hx
  have path (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |x + t * u| ≤ y + t * v ∧ y + t * v < r := by
    constructor
    · refine (abs_add _ _).trans (add_le_add hx ?_)
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left hu ht.1
    · exact (add_le_add_left (mul_le_of_le_one_left hv ht.2) y).trans_lt
        (lt_sub_iff_add_lt.mp hy)
  have hF (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => f (x + s * u)) (f' (x + t * u) * u) t := by
    obtain ⟨hp, hq⟩ := path t ht
    simpa [Function.comp_def] using
      (hf _ (hp.trans_lt hq)).comp t (((hasDerivAt_id' t).mul_const u).const_add x)
  have hG (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => g (y + s * v)) (g' (y + t * v) * v) t := by
    have hq : |y + t * v| < r := by
      rw [abs_of_nonneg (add_nonneg hy0 (mul_nonneg ht.1 hv))]
      exact (path t ht).2
    simpa [Function.comp_def] using
      (hg _ hq).comp t (((hasDerivAt_id' t).mul_const v).const_add y)
  have hD (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |f' (x + t * u) * u| ≤ g' (y + t * v) * v := by
    obtain ⟨hp, hq⟩ := path t ht
    have hc := h _ _ hp hq
    rw [abs_mul]
    exact mul_le_mul hc hu (abs_nonneg _) ((abs_nonneg _).trans hc)
  simpa [step] using abs_increment_le hF hG hD

/-- A chain of n differentiations on the open interval (-r, r).
Values at orders above n carry no conditions. -/
def Derivatives (r : ℝ) (n : ℕ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ k < n, ∀ x, |x| < r → HasDerivAt (F k) (F (k + 1) x) x

theorem Derivatives.diff {r u v : ℝ} {n : ℕ} {F : ℕ → ℝ → ℝ}
    (hF : Derivatives r n F) (hu : |u| ≤ v) :
    Derivatives (r - v) n (fun k => step u (F k)) := by
  intro k hk x hx
  have hv := (abs_nonneg u).trans hu
  have hxu : |x + u| < r :=
    (abs_add x u).trans_lt ((add_le_add_left hu _).trans_lt (lt_sub_iff_add_lt.mp hx))
  have hxr := hx.trans_le (sub_le_self r hv)
  simpa [Function.comp_def, step] using
    ((hF k hk _ hxu).comp x ((hasDerivAt_id' x).add_const u)).sub (hF k hk x hxr)

/-- It suffices to compare the derivatives of order exactly S.card.
For the empty support the top-order comparison is a comparison of values. -/
theorem abs_piece_le_of_derivatives {S : Finset ι} {z b : ι → ℝ} {r : ℝ}
    {F G : ℕ → ℝ → ℝ}
    (hz : ∀ i ∈ S, |z i| ≤ b i) (hr : ∑ i ∈ S, b i < r)
    (hF : Derivatives r S.card F) (hG : Derivatives r S.card G)
    (h : ∀ x y, |x| ≤ y → y < r → |F S.card x| ≤ G S.card y) :
    |piece S z (F 0)| ≤ piece S b (G 0) := by
  classical
  induction S using Finset.induction_on generalizing r F G with
  | empty =>
    rw [sum_empty] at hr
    simpa using h 0 0 (le_of_eq (abs_zero)) hr
  | @insert a S ha ih =>
    have ha' := hz a (mem_insert_self a S)
    have hb := (abs_nonneg (z a)).trans ha'
    rw [sum_insert ha, add_comm] at hr
    rw [card_insert_of_not_mem ha] at hF hG h
    rw [piece_insert ha, piece_insert ha]
    refine ih (fun i hi => hz i (mem_insert_of_mem hi)) (lt_sub_iff_add_lt.mpr hr)
      (F := fun k => step (z a) (F k)) (G := fun k => step (b a) (G k)) ?_ ?_ ?_
    · exact fun k hk => hF.diff ha' k (Nat.lt_succ_of_lt hk)
    · exact fun k hk => hG.diff (le_of_eq (abs_of_nonneg hb)) k (Nat.lt_succ_of_lt hk)
    · exact fun _ _ hx hy => abs_step_le (hF _ (Nat.lt_succ_self _))
        (hG _ (Nat.lt_succ_self _)) h ha' hx hy

/-- The log residual after removal of the linear term. -/
def R (x : ℝ) : ℝ := Real.log (1 + x) - x

/-- The reflected, sign-reversed residual. -/
def C (x : ℝ) : ℝ := -Real.log (1 - x) - x

@[simp] theorem R_zero : R 0 = 0 := by simp [R]

@[simp] theorem C_zero : C 0 = 0 := by simp [C]

/-- The residual is a reflection of the majorant, including the affine term. -/
theorem piece_R_eq (S : Finset ι) (z : ι → ℝ) :
    piece S z R = -piece S (fun i => -z i) C := by
  unfold piece
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_neg_distrib]
  simp only [R, C, sub_neg_eq_add]
  ring

/-- Explicit derivative formula. At order one the correction is essential. -/
def cDeriv : ℕ → ℝ → ℝ
  | 0 => C
  | 1 => fun x => (1 - x)⁻¹ - 1
  | n + 2 => fun x => (↑(n + 1).factorial : ℝ) * ((1 - x)⁻¹) ^ (n + 2)

private theorem reciprocal_deriv {x : ℝ} (hx : 0 < 1 - x) :
    HasDerivAt (fun t => (1 - t)⁻¹) (((1 - x)⁻¹) ^ 2) x := by
  simpa [one_div, inv_pow] using ((hasDerivAt_id' x).const_sub 1).inv hx.ne'

theorem derivatives_C (n : ℕ) : Derivatives 1 n cDeriv := by
  intro k _ x hx
  have hpos := sub_pos.mpr ((le_abs_self x).trans_lt hx)
  match k with
  | 0 =>
    simpa [cDeriv, neg_div, one_div] using
      (((hasDerivAt_id' x).const_sub 1).log hpos.ne').neg.sub (hasDerivAt_id' x)
  | 1 =>
    simpa [cDeriv] using (reciprocal_deriv hpos).sub_const 1
  | k + 2 =>
    have hd := ((reciprocal_deriv hpos).pow (k + 2)).const_mul
      (↑(k + 1).factorial : ℝ)
    change HasDerivAt (fun t => (↑(k + 1).factorial : ℝ) * ((1 - t)⁻¹) ^ (k + 2))
      ((↑(k + 2).factorial : ℝ) * ((1 - x)⁻¹) ^ (k + 2 + 1)) x
    convert hd using 1
    rw [Nat.factorial_succ (k + 1), Nat.cast_mul]
    simp only [Nat.add_succ_sub_one, pow_succ]
    ring

/-- On the comparison interval the reciprocal is positive and increasing.
The first derivative retains a factor x, unlike higher derivatives. -/
theorem abs_cDeriv_le {k : ℕ} (hk : 0 < k) {x y : ℝ}
    (hx : |x| ≤ y) (hy : y < 1) : |cDeriv k x| ≤ cDeriv k y := by
  have hxy := (le_abs_self x).trans hx
  have hpy := sub_pos.mpr hy
  have hpx := sub_pos.mpr (hxy.trans_lt hy)
  have hinv : (1 - x)⁻¹ ≤ (1 - y)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hpy (sub_le_sub_left hxy 1)
  have hi := (inv_pos.mpr hpx).le
  have h₁ (t : ℝ) (ht : 0 < 1 - t) : cDeriv 1 t = t * (1 - t)⁻¹ := by
    calc
      cDeriv 1 t = (1 - (1 - t)) * (1 - t)⁻¹ := by
        rw [sub_mul, one_mul, mul_inv_cancel ht.ne']
        rfl
      _ = t * (1 - t)⁻¹ := by rw [sub_sub_cancel]
  match k with
  | 0 => exact (lt_irrefl _ hk).elim
  | 1 =>
    rw [h₁ x hpx, h₁ y hpy, abs_mul, abs_of_nonneg hi]
    exact mul_le_mul hx hinv hi ((abs_nonneg x).trans hx)
  | k + 2 =>
    simp only [cDeriv]
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hi _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left hi hinv _) (Nat.cast_nonneg _)

/-- The support budget alone suffices, with no conditions outside S. -/
theorem abs_piece_C_le {S : Finset ι} {z b : ι → ℝ}
    (hz : ∀ i ∈ S, |z i| ≤ b i) (hd : ∑ i ∈ S, b i < 1) :
    |piece S z C| ≤ piece S b C := by
  by_cases he : S = ∅
  · simp [he]
  have hk : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  exact abs_piece_le_of_derivatives hz hd (derivatives_C _) (derivatives_C _)
    (fun _ _ hx hy => abs_cDeriv_le hk hx hy)

/-- Main local bound for the log residual, including empty and singleton supports. -/
theorem abs_piece_R_le {S : Finset ι} {z b : ι → ℝ}
    (hz : ∀ i ∈ S, |z i| ≤ b i) (hd : ∑ i ∈ S, b i < 1) :
    |piece S z R| ≤ piece S b C := by
  rw [piece_R_eq, abs_neg]
  exact abs_piece_C_le (fun i hi => by rw [abs_neg]; exact hz i hi) hd

theorem subset_budget {I S : Finset ι} {z b : ι → ℝ}
    (hz : ∀ i ∈ I, |z i| ≤ b i) (hd : ∑ i ∈ I, b i < 1) (hS : S ⊆ I) :
    ∑ i ∈ S, b i < 1 := by
  have hle : ∑ i ∈ S, b i ≤ ∑ i ∈ I, b i :=
    sum_le_sum_of_subset_of_nonneg hS (fun i hi _ => (abs_nonneg _).trans (hz i hi))
  exact hle.trans_lt hd

/-- Every log argument in the alternating sums is strictly positive. -/
theorem log_arguments_pos {I T : Finset ι} {z b : ι → ℝ}
    (hz : ∀ i ∈ I, |z i| ≤ b i) (hd : ∑ i ∈ I, b i < 1) (hT : T ⊆ I) :
    0 < 1 + ∑ i ∈ T, z i ∧ 0 < 1 - ∑ i ∈ T, b i := by
  have ht := subset_budget hz hd hT
  have ha : |∑ i ∈ T, z i| < 1 :=
    (abs_sum_le_sum_abs z T).trans_lt
      ((sum_le_sum (fun i hi => hz i (hT hi))).trans_lt ht)
  exact ⟨neg_lt_iff_pos_add'.mp (abs_lt.mp ha).1, sub_pos.mpr ht⟩

/-- A finite row may live inside any address type. -/
theorem abs_piece_R_le_of_subset {I S : Finset ι} {z b : ι → ℝ}
    (hz : ∀ i ∈ I, |z i| ≤ b i) (hd : ∑ i ∈ I, b i < 1) (hS : S ⊆ I) :
    |piece S z R| ≤ piece S b C :=
  abs_piece_R_le (fun i hi => hz i (hS hi)) (subset_budget hz hd hS)

/-- Whole-row formulation with the same d for every S. -/
theorem abs_piece_R_le_of_total [Fintype ι] {z b : ι → ℝ} {d : ℝ}
    (hz : ∀ i, |z i| ≤ b i) (hd : ∑ i, b i = d) (hlt : d < 1) (S : Finset ι) :
    |piece S z R| ≤ piece S b C :=
  abs_piece_R_le_of_subset (fun i _ => hz i) (hd.trans_lt hlt) (subset_univ S)

/-- The singleton case with the affine correction visible on both sides. -/
theorem singleton_bound {x y : ℝ} (hx : |x| ≤ y) (hy : y < 1) :
    |Real.log (1 + x) - x| ≤ -Real.log (1 - y) - y := by
  have h := abs_piece_R_le (S := {()}) (z := fun _ => x) (b := fun _ => y)
    (fun _ _ => hx) (by simpa using hy)
  simpa only [piece_singleton, R_zero, C_zero, sub_zero] using h

/-- The same corner of the input box attains every absolute bound. -/
theorem abs_piece_R_at_neg {S : Finset ι} {b : ι → ℝ}
    (hb : ∀ i ∈ S, 0 ≤ b i) (hd : ∑ i ∈ S, b i < 1) :
    |piece S (fun i => -b i) R| = piece S b C := by
  have h : ∀ i ∈ S, |b i| ≤ b i := fun i hi => (abs_of_nonneg (hb i hi)).le
  have hn := (abs_nonneg _).trans (abs_piece_C_le h hd)
  rw [piece_R_eq, abs_neg]
  simpa only [neg_neg] using abs_of_nonneg hn

/-- Optimality over the full box of independently bounded increments. -/
theorem isGreatest_abs_piece_R {S : Finset ι} {b : ι → ℝ}
    (hb : ∀ i ∈ S, 0 ≤ b i) (hd : ∑ i ∈ S, b i < 1) :
    IsGreatest {a : ℝ | ∃ z : ι → ℝ, (∀ i ∈ S, |z i| ≤ b i) ∧ |piece S z R| = a}
      (piece S b C) := by
  constructor
  · exact ⟨fun i => -b i, fun i hi => by rw [abs_neg, abs_of_nonneg (hb i hi)],
      abs_piece_R_at_neg hb hd⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact abs_piece_R_le hz hd

/-- At unit budget the ordinary log is singular. Even with mathlib's
total log, the proposed closed-budget bound fails on a singleton. -/
theorem closed_budget_fails :
    ∃ z b : Unit → ℝ, (∀ i, |z i| ≤ b i) ∧ (∑ i, b i) = 1 ∧
      piece {()} b C < |piece {()} z R| := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [C]

#print axioms abs_piece_le_of_derivatives
#print axioms log_arguments_pos
#print axioms abs_piece_R_le
#print axioms abs_piece_R_le_of_subset
#print axioms abs_piece_R_le_of_total
#print axioms singleton_bound
#print axioms abs_piece_R_at_neg
#print axioms isGreatest_abs_piece_R
#print axioms closed_budget_fails

end PieceMix
