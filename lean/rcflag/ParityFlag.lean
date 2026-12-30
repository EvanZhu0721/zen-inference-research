import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A single parity block

The two rows are literal fibres of a finite cube. The input to the calculation
is a pair of strictly positive likelihoods per site. A pair can have equal
entries. The noisy-reply and column constructors below give concrete instances.
-/

noncomputable section

namespace ParityFlag

open Finset

/-- The physical signs are encoded by true for +1 and false for -1. -/
def sign (z : Bool) : ℝ := if z then 1 else -1

def align (b z : Bool) : ℝ := sign b * sign z

lemma sign_self (z : Bool) : sign z * sign z = 1 := by
  cases z <;> simp [sign]

lemma align_self (b z : Bool) : align b z * align b z = 1 := by
  cases b <;> cases z <;> simp [align, sign]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def parity (a : ι → Bool) : ℝ := ∏ i, sign (a i)

def fibre (ι : Type*) [Fintype ι] [DecidableEq ι] (v : Bool) : Finset (ι → Bool) :=
  univ.filter fun a => parity a = sign v

def side (b : ι → Bool) (v : Bool) : ℝ := sign v * parity b

lemma parity_self (a : ι → Bool) : parity a * parity a = 1 := by
  simp [parity, ← prod_mul_distrib, sign_self]

lemma side_cases (b : ι → Bool) (v : Bool) : side b v = 1 ∨ side b v = -1 := by
  have h : side b v * side b v = 1 := by
    unfold side
    rw [mul_mul_mul_comm, sign_self, parity_self, one_mul]
  have hz : (side b v - 1) * (side b v + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hz with h' | h'
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

lemma side_flip (b : ι → Bool) (v : Bool) : side b (!v) = -side b v := by
  cases v <;> simp [side, sign]

/-- Fourier projection onto the requested parity, with arbitrary orientation. -/
theorem sum_fibre (b : ι → Bool) (v : Bool) (F : (ι → Bool) → ℝ) :
    ∑ a ∈ fibre ι v, F a =
      ((∑ a, F a) + side b v * ∑ a, F a * ∏ i, align (b i) (a i)) / 2 := by
  unfold fibre
  rw [sum_filter, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun a _ => ?_
  have hp : (∏ i, align (b i) (a i)) = parity b * parity a := by
    simp only [align, parity, prod_mul_distrib]
  have hm : side b v * (F a * ∏ i, align (b i) (a i)) =
      F a * (sign v * parity a) := by
    rw [hp, side]
    calc
      _ = F a * (sign v * parity a) * (parity b * parity b) := by ring
      _ = _ := by rw [parity_self, mul_one]
  rw [hm]
  by_cases h : parity a = sign v
  · rw [if_pos h, h, sign_self]
    ring
  · have he : (parity a - sign v) * (parity a + sign v) = 0 := by
      linarith [parity_self a, sign_self v]
    have hn := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h)
    have ha : parity a = -sign v := by linarith
    rw [if_neg h, ha, mul_neg, sign_self]
    ring

/-- Insert one test function into an otherwise unrestricted product sum. -/
theorem sum_site (W : ι → Bool → ℝ) (i : ι) (g : Bool → ℝ) :
    (∑ a : ι → Bool, (∏ j, W j (a j)) * g (a i)) =
      (∑ z, W i z * g z) * ∏ j ∈ univ.erase i, ∑ z, W j z := by
  let V := fun (j : ι) (z : Bool) => W j z * if i = j then g z else 1
  calc
    _ = ∑ a : ι → Bool, ∏ j, V j (a j) := by
      refine sum_congr rfl fun a _ => ?_
      simp only [V, prod_mul_distrib]
      rw [prod_ite_eq univ i (fun j => g (a j)), if_pos (mem_univ i)]
    _ = ∏ j, ∑ z, V j z := (Fintype.prod_sum V).symm
    _ = _ := by
      rw [← mul_prod_erase univ (fun j => ∑ z, V j z) (mem_univ i)]
      congr 1
      · simp [V]
      · refine prod_congr rfl fun j hj => ?_
        simp [V, (mem_erase.mp hj).1.symm]

/-- Site likelihoods at a fixed observation. Either orientation is legal at a tie. -/
structure Block (ι : Type*) where
  L : ι → Bool → ℝ
  pos : ∀ i z, 0 < L i z
  b : ι → Bool
  fav : ∀ i, L i (!b i) ≤ L i (b i)

namespace Block

variable (B : Block ι)

def scale (i : ι) : ℝ := ∑ z, B.L i z

def t (i : ι) : ℝ := Real.log (B.L i (B.b i) / B.L i (!B.b i))

def u (i : ι) : ℝ := (B.L i (B.b i) - B.L i (!B.b i)) / B.scale i

def r : ℝ := ∏ i, B.u i

def others (i : ι) : ℝ := ∏ j ∈ univ.erase i, B.u j

def Z : ℝ := ∏ i, B.scale i

def weight (a : ι → Bool) : ℝ := ∏ i, B.L i (a i)

def evidence (a : ι → Bool) : ℝ := ∑ i, B.t i * align (B.b i) (a i)

def mass (v : Bool) : ℝ := ∑ a ∈ fibre ι v, B.weight a

lemma scale_eq (i : ι) : B.scale i = B.L i (B.b i) + B.L i (!B.b i) := by
  rw [scale, Fintype.sum_bool]
  cases B.b i <;> simp [add_comm]

lemma scale_pos (i : ι) : 0 < B.scale i := by
  rw [scale_eq]
  exact add_pos (B.pos i _) (B.pos i _)

lemma Z_pos : 0 < B.Z := prod_pos fun i _ => B.scale_pos i

lemma weight_pos (a : ι → Bool) : 0 < B.weight a := prod_pos fun i _ => B.pos i _

lemma t_nonneg (i : ι) : 0 ≤ B.t i :=
  Real.log_nonneg ((one_le_div (B.pos i _)).mpr (B.fav i))

lemma u_nonneg (i : ι) : 0 ≤ B.u i :=
  div_nonneg (sub_nonneg.mpr (B.fav i)) (B.scale_pos i).le

lemma u_lt_one (i : ι) : B.u i < 1 := by
  apply (div_lt_one (B.scale_pos i)).mpr
  rw [scale_eq]
  linarith [B.pos i (!B.b i)]

lemma r_nonneg : 0 ≤ B.r := prod_nonneg fun i _ => B.u_nonneg i

lemma r_eq (i : ι) : B.r = B.u i * B.others i :=
  (mul_prod_erase univ B.u (mem_univ i)).symm

lemma r_lt_one (hs : 0 < Fintype.card ι) : B.r < 1 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hs
  have h : B.others i ≤ 1 :=
    prod_le_one (fun j _ => B.u_nonneg j) fun j _ => (B.u_lt_one j).le
  rw [B.r_eq i]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (B.u_nonneg i) h) (B.u_lt_one i)

lemma denom_pos (hs : 0 < Fintype.card ι) (v : Bool) : 0 < 1 + side B.b v * B.r := by
  rcases side_cases B.b v with h | h <;> rw [h] <;> linarith [B.r_nonneg, B.r_lt_one hs]

lemma sum_align (i : ι) :
    (∑ z, B.L i z * align (B.b i) z) = B.scale i * B.u i := by
  rw [u, mul_div_cancel₀ _ (B.scale_pos i).ne', Fintype.sum_bool]
  cases B.b i <;> simp [align, sign] <;> ring

lemma weight_sum : (∑ a, B.weight a) = B.Z := (Fintype.prod_sum B.L).symm

theorem mass_eq (v : Bool) :
    B.mass v = B.Z * (1 + side B.b v * B.r) / 2 := by
  rw [mass, sum_fibre B.b, weight_sum]
  have h : (∑ a, B.weight a * ∏ i, align (B.b i) (a i)) = B.Z * B.r := by
    simp only [weight, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i z => B.L i z * align (B.b i) z)]
    simp only [sum_align, prod_mul_distrib, Z, r]
  rw [h]
  ring

lemma mass_pos (hs : 0 < Fintype.card ι) (v : Bool) : 0 < B.mass v := by
  rw [mass_eq]
  exact half_pos (mul_pos B.Z_pos (B.denom_pos hs v))

/-! The numerator for a marked site needs the product over all *other*
sites. This identity has no divisions by local biases. -/

theorem site_mass (v : Bool) (i : ι) :
    (∑ a ∈ fibre ι v, B.weight a * align (B.b i) (a i)) =
      B.Z * (B.u i + side B.b v * B.others i) / 2 := by
  rw [sum_fibre B.b]
  have hZ : B.scale i * (∏ j ∈ univ.erase i, B.scale j) = B.Z :=
    mul_prod_erase univ B.scale (mem_univ i)
  have h₁ : (∑ a, B.weight a * align (B.b i) (a i)) = B.Z * B.u i := by
    rw [show (∑ a, B.weight a * align (B.b i) (a i)) = _ from
      sum_site B.L i (align (B.b i)), B.sum_align]
    rw [mul_right_comm, ← hZ]
    rfl
  let V := fun (j : ι) (z : Bool) => B.L j z * align (B.b j) z
  have h₂ : (∑ a, B.weight a * align (B.b i) (a i) * ∏ j, align (B.b j) (a j))
      = B.Z * B.others i := by
    calc
      _ = ∑ a : ι → Bool, (∏ j, V j (a j)) * align (B.b i) (a i) := by
        simp only [V, prod_mul_distrib, weight]
        exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
      _ = _ := by
        rw [sum_site]
        simp only [V, mul_assoc, align_self, mul_one, sum_align, prod_mul_distrib]
        rw [← hZ, others, mul_assoc]
        rfl
  rw [h₁, h₂]
  ring

/-- Constant likelihoods allow the same two sums to count the fibre and
to check the unweighted sign average. -/
def flat (b : ι → Bool) : Block ι where
  L := fun _ _ => 1
  pos := fun _ _ => one_pos
  b := b
  fav := fun _ => le_rfl

lemma flat_u (b : ι → Bool) (i : ι) : (flat b).u i = 0 := by
  simp [u, flat]

lemma flat_r (b : ι → Bool) (hs : 0 < Fintype.card ι) : (flat b).r = 0 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hs
  exact prod_eq_zero (mem_univ i) (flat_u b i)

theorem fibre_size (hs : 0 < Fintype.card ι) (v : Bool) :
    ((fibre ι v).card : ℝ) = 2 ^ Fintype.card ι / 2 := by
  let b : ι → Bool := fun _ => true
  have h := (flat b).mass_eq v
  rw [flat_r b hs] at h
  simpa [mass, weight, Z, scale, flat, Fintype.sum_bool, one_add_one_eq_two] using h

lemma uniform_site_zero (b : ι → Bool) (hs : 2 ≤ Fintype.card ι) (v : Bool) (i : ι) :
    (∑ a ∈ fibre ι v, align (b i) (a i)) = 0 := by
  have hc : 0 < (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i), card_univ]
    exact Nat.sub_pos_of_lt hs
  obtain ⟨j, hj⟩ := card_pos.mp hc
  have h₀ : (flat b).others i = 0 := prod_eq_zero hj (flat_u b j)
  have h := (flat b).site_mass v i
  rw [flat_u, h₀] at h
  simpa [weight, flat] using h

/-- Average likelihood under the uniform prior restricted to the row. -/
def p (v : Bool) : ℝ := B.mass v / (fibre ι v).card

/-- Posterior probability of the parity before being told the row. -/
def parityProb (v : Bool) : ℝ := B.mass v / ∑ a, B.weight a

theorem parityProb_eq (v : Bool) :
    B.parityProb v = (1 + side B.b v * B.r) / 2 := by
  rw [parityProb, B.mass_eq, B.weight_sum, div_right_comm,
    mul_div_cancel_left₀ _ B.Z_pos.ne']

theorem p_eq (hs : 0 < Fintype.card ι) (v : Bool) :
    B.p v = B.Z / 2 ^ Fintype.card ι * (1 + side B.b v * B.r) := by
  rw [p, B.mass_eq, fibre_size hs]
  have h : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

lemma p_pos (hs : 0 < Fintype.card ι) (v : Bool) : 0 < B.p v := by
  rw [B.p_eq hs]
  exact mul_pos (div_pos B.Z_pos (pow_pos two_pos _)) (B.denom_pos hs v)

/-- The conditional law on the entire cube after learning both row and observation. -/
def posterior (v : Bool) (a : ι → Bool) : ℝ :=
  if a ∈ fibre ι v then B.weight a / B.mass v else 0

lemma posterior_nonneg (hs : 0 < Fintype.card ι) (v : Bool) (a : ι → Bool) :
    0 ≤ B.posterior v a := by
  unfold posterior
  split
  · exact (div_pos (B.weight_pos a) (B.mass_pos hs v)).le
  · exact le_rfl

theorem posterior_sum (hs : 0 < Fintype.card ι) (v : Bool) :
    (∑ a, B.posterior v a) = 1 := by
  simp only [posterior, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
  exact div_self (B.mass_pos hs v).ne'

def mean (v : Bool) (F : (ι → Bool) → ℝ) : ℝ :=
  ∑ a, B.posterior v a * F a

theorem mean_eq (v : Bool) (F : (ι → Bool) → ℝ) :
    B.mean v F = (∑ a ∈ fibre ι v, B.weight a * F a) / B.mass v := by
  simp only [mean, posterior, ite_mul, zero_mul, div_mul_eq_mul_div, ← sum_filter,
    filter_mem_eq_inter, univ_inter, sum_div]

theorem mean_align (hs : 0 < Fintype.card ι) (v : Bool) (i : ι) :
    B.mean v (fun a => align (B.b i) (a i)) =
      (B.u i + side B.b v * B.others i) / (1 + side B.b v * B.r) := by
  rw [B.mean_eq, B.site_mass, B.mass_eq]
  have hz := B.Z_pos.ne'
  have hd := (B.denom_pos hs v).ne'
  field_simp
  ring

/-- Signed evidence averaged under the actual posterior. -/
def J (v : Bool) : ℝ := B.mean v B.evidence

theorem J_eq (hs : 0 < Fintype.card ι) (v : Bool) :
    B.J v = (∑ i, B.t i * (B.u i + side B.b v * B.others i)) /
      (1 + side B.b v * B.r) := by
  unfold J mean evidence
  simp only [mul_sum]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_div_assoc, ← B.mean_align hs v i, mean, mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

/-! Link the algebraic biases to the parameters used in the text. -/

theorem u_eq_tanh (i : ι) : B.u i = Real.tanh (B.t i / 2) := by
  have hq := div_pos (B.pos i (B.b i)) (B.pos i (!B.b i))
  have he : Real.exp (B.t i) = B.L i (B.b i) / B.L i (!B.b i) := Real.exp_log hq
  have hb := (B.pos i (!B.b i)).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    ← mul_div_mul_right _ _ (Real.exp_pos (B.t i / 2)).ne',
    div_mul_eq_mul_div, div_mul_eq_mul_div, sub_mul, add_mul,
    ← Real.exp_add, ← Real.exp_add, add_left_neg, Real.exp_zero, add_halves, he,
    u, scale_eq]
  field_simp

theorem t_eq_log (i : ι) :
    B.t i = Real.log ((1 + B.u i) / (1 - B.u i)) := by
  have hb := (B.pos i (!B.b i)).ne'
  have hc := (B.scale_pos i).ne'
  have hu := (sub_pos.mpr (B.u_lt_one i)).ne'
  unfold t
  congr 1
  apply (div_eq_div_iff hb hu).mpr
  rw [u]
  field_simp
  rw [scale_eq]
  ring

theorem J_plus (hs : 0 < Fintype.card ι) {v : Bool} (hv : side B.b v = 1) :
    B.J v = (∑ i, B.t i * (B.u i + B.others i)) / (1 + B.r) := by
  simp only [J_eq B hs, hv, one_mul]

theorem J_minus (hs : 0 < Fintype.card ι) {v : Bool} (hv : side B.b v = -1) :
    B.J v = (∑ i, B.t i * (B.u i - B.others i)) / (1 - B.r) := by
  simp only [J_eq B hs, hv, neg_one_mul, sub_eq_add_neg]

/-- The quotient form is used only when every bias is nonzero. -/
theorem J_quotient (hs : 0 < Fintype.card ι) (hr : 0 < B.r) (v : Bool) :
    B.J v = (∑ i, Real.log ((1 + B.u i) / (1 - B.u i)) *
      (B.u i + side B.b v * (B.r / B.u i))) / (1 + side B.b v * B.r) := by
  rw [B.J_eq hs]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hi := prod_ne_zero_iff.mp hr.ne' i (mem_univ i)
  rw [B.t_eq_log i, B.r_eq i, mul_div_cancel_left₀ _ hi]

lemma r_zero_iff : B.r = 0 ↔ ∃ i, B.u i = 0 := by
  simp [r, prod_eq_zero_iff]

lemma u_zero_iff (i : ι) : B.u i = 0 ↔ B.t i = 0 := by
  constructor
  · intro hu
    rw [B.t_eq_log, hu]
    simp
  · intro ht
    rw [B.u_eq_tanh, ht]
    simp

/-- The entire cross term vanishes at a tie. For the tied site its
coefficient is zero, even if the product over the other sites is not. -/
theorem J_zero_bias (hs : 0 < Fintype.card ι) (hr : B.r = 0) (v : Bool) :
    B.J v = ∑ i, B.t i * B.u i := by
  rw [B.J_eq hs, hr, mul_zero, add_zero, div_one]
  refine sum_congr rfl fun i _ => ?_
  rw [B.r_eq i] at hr
  rcases mul_eq_zero.mp hr with hi | hi
  · simp [(B.u_zero_iff i).mp hi]
  · simp [hi]

/-! A direct proof of nonnegativity. The likelihood is a common positive
constant times the exponential of half the signed evidence. Under the
uniform fibre measure the latter evidence has mean zero for two or more
sites, so subtracting the constant costs nothing in the first moment. -/

def center : ℝ := ∑ i, (Real.log (B.L i true) + Real.log (B.L i false)) / 2

theorem log_weight (a : ι → Bool) :
    Real.log (B.weight a) = B.center + B.evidence a / 2 := by
  rw [weight, Real.log_prod _ _ (fun i _ => (B.pos i _).ne'), center, evidence,
    sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [t, Real.log_div (B.pos i _).ne' (B.pos i _).ne']
  cases B.b i <;> cases a i <;> simp [align, sign] <;> ring

theorem weight_eq (a : ι → Bool) :
    B.weight a = Real.exp B.center * Real.exp (B.evidence a / 2) := by
  rw [← Real.exp_add, ← B.log_weight, Real.exp_log (B.weight_pos a)]

/-- Flip every input sign to read off the signed log likelihood ratio. -/
theorem evidence_log_ratio (a : ι → Bool) :
    B.evidence a = Real.log (B.weight a) - Real.log (B.weight (fun i => !a i)) := by
  have he : B.evidence (fun i => !a i) = -B.evidence a := by
    unfold evidence
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases ha : a i <;> simp [ha, align, sign]
  rw [B.log_weight, B.log_weight, he]
  ring

lemma uniform_zero (hs : 2 ≤ Fintype.card ι) (v : Bool) :
    (∑ a ∈ fibre ι v, B.evidence a) = 0 := by
  unfold evidence
  rw [sum_comm]
  exact sum_eq_zero fun i _ => by rw [← mul_sum, uniform_site_zero B.b hs v i, mul_zero]

lemma centered_nonneg (a : ι → Bool) :
    0 ≤ (B.weight a - Real.exp B.center) * B.evidence a := by
  have hw : B.weight a = Real.exp (B.center + B.evidence a / 2) := by
    rw [B.weight_eq, Real.exp_add]
  rw [hw]
  rcases le_total 0 (B.evidence a) with ha | ha
  · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) ha
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))) ha

theorem J_nonneg (hs : 2 ≤ Fintype.card ι) (v : Bool) : 0 ≤ B.J v := by
  rw [J, mean_eq]
  apply div_nonneg _ (B.mass_pos (by omega) v).le
  have h := sum_nonneg (s := fibre ι v) fun a _ => B.centered_nonneg a
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, B.uniform_zero hs v, mul_zero, sub_zero] at h
  exact h

theorem J_le (hs : 0 < Fintype.card ι) (v : Bool) : B.J v ≤ ∑ i, B.t i := by
  have he (a : ι → Bool) : B.evidence a ≤ ∑ i, B.t i := by
    refine sum_le_sum fun i _ => mul_le_of_le_one_right (B.t_nonneg i) ?_
    cases B.b i <;> cases a i <;> simp [align, sign]
  rw [J, mean]
  calc
    _ ≤ ∑ a, B.posterior v a * ∑ i, B.t i :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (he a) (B.posterior_nonneg hs v a)
    _ = _ := by rw [← sum_mul, B.posterior_sum hs v, one_mul]

/-- For one site the negative row forces the wrong sign, regardless of the tilt. -/
theorem J_singleton_minus (hs : Fintype.card ι = 1) (i : ι) {v : Bool}
    (hv : side B.b v = -1) : B.J v = -B.t i := by
  have hu : (univ : Finset ι) = {i} :=
    (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hs, card_singleton])).symm
  rw [B.J_minus (by omega) hv]
  simp only [r, others, hu, sum_singleton, prod_singleton, erase_singleton, prod_empty]
  apply (div_eq_iff (sub_pos.mpr (B.u_lt_one i)).ne').mpr
  ring

/-! Posterior on a physical word, including the support constraint. -/

lemma L_eq (i : ι) (z : Bool) :
    B.L i z = B.scale i * ((1 + B.u i * align (B.b i) z) / 2) := by
  rw [← mul_div_assoc, mul_add, ← mul_assoc, u, mul_div_cancel₀ _ (B.scale_pos i).ne',
    scale_eq]
  cases B.b i <;> cases z <;> simp [align, sign] <;> ring

theorem posterior_eq (v : Bool) (a : ι → Bool) :
    B.posterior v a = if parity a = sign v then
      (∏ i, (1 + B.u i * align (B.b i) (a i)) / 2) / ((1 + side B.b v * B.r) / 2)
    else 0 := by
  have hw : B.weight a = B.Z * ∏ i, (1 + B.u i * align (B.b i) (a i)) / 2 := by
    unfold weight Z
    simp only [B.L_eq, prod_mul_distrib]
  simp only [posterior, fibre, mem_filter, mem_univ, true_and]
  rw [hw, B.mass_eq, mul_div_assoc B.Z (1 + side B.b v * B.r),
    mul_div_mul_left _ _ B.Z_pos.ne']

/-- Posterior chance that site i agrees with its local favourite. -/
theorem match_prob (hs : 0 < Fintype.card ι) (v : Bool) (i : ι) :
    (∑ a, if a i = B.b i then B.posterior v a else 0) =
      (1 + (B.u i + side B.b v * B.others i) / (1 + side B.b v * B.r)) / 2 := by
  rw [← B.mean_align hs v i, ← B.posterior_sum hs v, mean, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun a _ => ?_
  cases a i <;> cases B.b i <;> simp [align, sign]

/-! The minimum split at one fixed history. The event here is "already
revealed", which is different from a transition on an unread branch. -/

def unread : ℝ := min (B.p true) (B.p false)

def flag (v : Bool) : ℝ := (B.p v - B.unread) / B.p v

theorem flag_eq (hs : 0 < Fintype.card ι) (v : Bool) :
    B.flag v = 1 - B.unread / B.p v := by
  rw [flag, sub_div, div_self (B.p_pos hs v).ne']

theorem unread_eq (hs : 0 < Fintype.card ι) :
    B.unread = B.Z / 2 ^ Fintype.card ι * (1 - B.r) := by
  have hflip : side B.b false = -side B.b true := side_flip B.b true
  have hz := div_pos B.Z_pos (pow_pos (show (0 : ℝ) < 2 from two_pos) (Fintype.card ι))
  have hle := mul_le_mul_of_nonneg_left (show 1 - B.r ≤ 1 + B.r by
    linarith [B.r_nonneg]) hz.le
  rw [unread, B.p_eq hs, B.p_eq hs, hflip]
  rcases side_cases B.b true with h | h
  · rw [h, one_mul, neg_one_mul, ← sub_eq_add_neg, min_eq_right hle]
  · rw [h, neg_neg, one_mul, neg_one_mul, ← sub_eq_add_neg, min_eq_left hle]

theorem flag_plus (hs : 0 < Fintype.card ι) {v : Bool} (hv : side B.b v = 1) :
    B.flag v = 2 * B.r / (1 + B.r) := by
  rw [B.flag_eq hs, B.unread_eq hs, B.p_eq hs, hv, one_mul,
    mul_div_mul_left _ _ (div_pos B.Z_pos (pow_pos two_pos _)).ne']
  have hr := (add_pos_of_pos_of_nonneg one_pos B.r_nonneg).ne'
  field_simp
  ring

theorem flag_minus (hs : 0 < Fintype.card ι) {v : Bool} (hv : side B.b v = -1) :
    B.flag v = 0 := by
  rw [flag, B.unread_eq hs, B.p_eq hs, hv, neg_one_mul, ← sub_eq_add_neg, sub_self, zero_div]

theorem flag_zero_bias (hs : 0 < Fintype.card ι) (hr : B.r = 0) (v : Bool) :
    B.flag v = 0 := by
  rcases side_cases B.b v with h | h
  · rw [B.flag_plus hs h, hr, mul_zero, zero_div]
  · exact B.flag_minus hs h

theorem flag_bounds (hs : 0 < Fintype.card ι) (v : Bool) :
    0 ≤ B.flag v ∧ B.flag v < 1 := by
  have hp := B.p_pos hs v
  have hg : 0 < B.unread := lt_min (B.p_pos hs true) (B.p_pos hs false)
  have hle : B.unread ≤ B.p v := by
    cases v
    · exact min_le_right _ _
    · exact min_le_left _ _
  exact ⟨div_nonneg (sub_nonneg.mpr hle) hp.le,
    (div_lt_one hp).mpr (sub_lt_self _ hg)⟩

end Block

/-! Concrete likelihoods. A history is the specified list of replies at
each site, with no multiplicity factor for permutations of the replies. -/

structure Channel where
  bias : ℝ
  pos : 0 < bias
  lt : bias < 1

namespace Channel

variable (C : Channel)

def ell : ℝ := Real.log ((1 + C.bias) / (1 - C.bias))

def reply (a y : Bool) : ℝ := (1 + C.bias * sign a * sign y) / 2

lemma ell_pos : 0 < C.ell := by
  apply Real.log_pos
  exact (one_lt_div (sub_pos.mpr C.lt)).mpr (by linarith [C.pos])

lemma reply_pos (a y : Bool) : 0 < C.reply a y := by
  cases a <;> cases y <;> simp [reply, sign] <;> linarith [C.pos, C.lt]

theorem reply_law (a : Bool) :
    (∑ y, C.reply a y) = 1 ∧ (∑ y, C.reply a y * sign y) = C.bias * sign a := by
  simp only [Fintype.sum_bool, reply, sign]
  constructor <;> norm_num <;> ring

lemma reply_log (b y : Bool) :
    Real.log (C.reply b y) - Real.log (C.reply (!b) y) =
      C.ell * sign b * sign y := by
  have he : C.ell = Real.log ((1 + C.bias) / 2) - Real.log ((1 - C.bias) / 2) := by
    rw [← Real.log_div (half_pos (add_pos one_pos C.pos)).ne'
      (half_pos (sub_pos.mpr C.lt)).ne', ell]
    congr 1
    have h := (sub_pos.mpr C.lt).ne'
    field_simp
  rw [he]
  cases b <;> cases y <;> simp [reply, sign, sub_eq_add_neg]

variable {n : ι → ℕ} (y : (i : ι) → Fin (n i) → Bool)

def S (i : ι) : ℝ := ∑ k, sign (y i k)

def site (i : ι) (a : Bool) : ℝ := ∏ k, C.reply a (y i k)

lemma site_pos (i : ι) (a : Bool) : 0 < C.site y i a :=
  prod_pos fun _ _ => C.reply_pos _ _

theorem site_log (i : ι) (b : Bool) :
    Real.log (C.site y i b) - Real.log (C.site y i (!b)) =
      C.ell * sign b * S y i := by
  unfold site S
  rw [Real.log_prod _ _ (fun _ _ => (C.reply_pos _ _).ne'),
    Real.log_prod _ _ (fun _ _ => (C.reply_pos _ _).ne'), ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => C.reply_log _ _

/-- Either tie choice gives a compatible orientation. -/
def direction (tie : ι → Bool) (i : ι) : Bool :=
  if S y i = 0 then tie i else if 0 < S y i then true else false

theorem direction_eq (tie : ι → Bool) (i : ι) :
    sign (direction y tie i) * S y i = |S y i| := by
  unfold direction
  split
  · rename_i h
    simp [h]
  · split
    · rename_i h
      simp [sign, abs_of_pos h]
    · rename_i h
      simp [sign, abs_of_nonpos (le_of_not_gt h)]

def block (tie : ι → Bool) : Block ι where
  L := C.site y
  pos := C.site_pos y
  b := direction y tie
  fav := by
    intro i
    apply (Real.log_le_log_iff (C.site_pos y _ _) (C.site_pos y _ _)).mp
    apply sub_nonneg.mp
    rw [C.site_log, mul_assoc, direction_eq]
    exact mul_nonneg C.ell_pos.le (abs_nonneg _)

variable (tie : ι → Bool)

theorem block_weight (a : ι → Bool) :
    (C.block y tie).weight a = ∏ i, ∏ k, C.reply (a i) (y i k) := rfl

theorem block_t (i : ι) : (C.block y tie).t i = C.ell * |S y i| := by
  change Real.log (C.site y i (direction y tie i) / C.site y i (!(direction y tie i))) = _
  rw [Real.log_div (C.site_pos y _ _).ne' (C.site_pos y _ _).ne',
    C.site_log, mul_assoc, direction_eq]

theorem block_evidence (a : ι → Bool) :
    (C.block y tie).evidence a = ∑ i, C.ell * S y i * sign (a i) := by
  refine sum_congr rfl fun i _ => ?_
  rw [C.block_t, ← direction_eq y tie i, align]
  change C.ell * (sign (direction y tie i) * S y i) *
    (sign (direction y tie i) * sign (a i)) = _
  calc
    _ = C.ell * S y i * sign (a i) *
        (sign (direction y tie i) * sign (direction y tie i)) := by ring
    _ = _ := by rw [sign_self, mul_one]

theorem tie_zero {i : ι} (hi : S y i = 0) :
    (C.block y tie).r = 0 := by
  apply (C.block y tie).r_zero_iff.mpr
  exact ⟨i, ((C.block y tie).u_zero_iff i).mpr (by rw [block_t, hi, abs_zero, mul_zero])⟩

end Channel

/-! The unnormalised column kernel has exactly the same local theorem. -/

def column (b : ι → Bool) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) : Block ι where
  L := fun i z => if z = b i then 1 else Real.exp (-t i)
  pos := by
    intro i z
    dsimp only
    split
    · exact one_pos
    · exact Real.exp_pos _
  b := b
  fav := by
    intro i
    have h : (!b i) ≠ b i := by cases b i <;> decide
    dsimp only
    rw [if_neg h, if_pos rfl]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ht i))

section

variable (b : ι → Bool) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)

theorem column_t (i : ι) : (column b t ht).t i = t i := by
  have h : (!b i) ≠ b i := by cases b i <;> decide
  simp [Block.t, column, h, Real.log_inv, Real.log_exp]

theorem column_weight (a : ι → Bool) :
    (column b t ht).weight a =
      Real.exp (-(∑ i ∈ univ.filter (fun i => a i ≠ b i), t i)) := by
  rw [sum_filter, ← sum_neg_distrib, Real.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : a i = b i <;> simp [column, h]

end

/-! A local check of the minimum simulator. q z v is the child likelihood
for reply z and row v. Only the pooled revealed branch can carry zero
mass in a full-support block. On that branch use a fair dummy kernel. -/

namespace Split

abbrev Rows := Bool → ℝ

def common (p : Rows) : ℝ := min (p true) (p false)

def total (q : Bool → Rows) : ℝ := common (q true) + common (q false)

def parts (p : Rows) (v f : Bool) : ℝ :=
  if f then p v - common p else common p

def reveal (p : Rows) (q : Bool → Rows) : ℝ := 1 - total q / common p

def kernel (p : Rows) (q : Bool → Rows) (v f z : Bool) : ℝ :=
  if f then
    if p v = total q then 1 / 2 else (q z v - common (q z)) / (p v - total q)
  else common (q z) / total q

/-- First transfer newly revealed mass, then draw the reply in each pool. -/
def step (p : Rows) (q : Bool → Rows) (v z : Bool) (old : Bool → ℝ) (f : Bool) : ℝ :=
  (if f then old true + old false * reveal p q else old false * (1 - reveal p q)) *
    kernel p q v f z

variable {p : Rows} {q : Bool → Rows}

lemma common_le (p : Rows) (v : Bool) : common p ≤ p v := by
  cases v
  · exact min_le_right _ _
  · exact min_le_left _ _

/-- Coherence of a single observed request. -/
structure Fork (p : Rows) (q : Bool → Rows) : Prop where
  positive : ∀ z v, 0 < q z v
  add : ∀ v, q true v + q false v = p v

namespace Fork

variable (H : Fork p q)

lemma child_pos (z : Bool) : 0 < common (q z) :=
  lt_min (H.positive z true) (H.positive z false)

lemma total_pos : 0 < total q := add_pos (H.child_pos true) (H.child_pos false)

lemma total_le (v : Bool) : total q ≤ p v :=
  (add_le_add (common_le (q true) v) (common_le (q false) v)).trans_eq (H.add v)

lemma total_le_common : total q ≤ common p := le_min (H.total_le true) (H.total_le false)

lemma common_pos : 0 < common p := H.total_pos.trans_le H.total_le_common

theorem reveal_bounds : 0 ≤ reveal p q ∧ reveal p q < 1 :=
  ⟨sub_nonneg.mpr ((div_le_one H.common_pos).mpr H.total_le_common),
    sub_lt_self _ (div_pos H.total_pos H.common_pos)⟩

theorem kernel_nonneg (v f z : Bool) : 0 ≤ kernel p q v f z := by
  cases f
  · exact (div_pos (H.child_pos z) H.total_pos).le
  · simp only [kernel, if_true]
    split
    · exact (half_pos one_pos).le
    · exact div_nonneg (sub_nonneg.mpr (common_le _ _)) (sub_nonneg.mpr (H.total_le v))

theorem kernel_sum (v f : Bool) : (∑ z, kernel p q v f z) = 1 := by
  rw [Fintype.sum_bool]
  cases f
  · simp only [kernel, Bool.false_eq_true, if_false, ← add_div]
    exact div_self H.total_pos.ne'
  · simp only [kernel, if_true]
    by_cases h : p v = total q
    · rw [if_pos h, if_pos h, add_halves]
    · rw [if_neg h, if_neg h, ← add_div]
      have hsum : q true v - common (q true) + (q false v - common (q false)) =
          p v - total q := by unfold total; linarith [H.add v]
      rw [hsum, div_self (sub_ne_zero.mpr h)]

lemma no_residual (v : Bool) (h : p v = total q) (z : Bool) : q z v = common (q z) := by
  unfold total at h
  cases z <;> linarith [H.add v, common_le (q true) v, common_le (q false) v]

theorem preserve (v z : Bool) :
    step p q v z (parts p v) = parts (q z) v := by
  have hr : common p * reveal p q = common p - total q := by
    rw [reveal, mul_sub, mul_one, mul_div_cancel₀ _ H.common_pos.ne']
  funext f
  cases f
  · simp only [step, parts, kernel, Bool.false_eq_true, if_false]
    rw [mul_sub, mul_one, hr, sub_sub_cancel, mul_div_cancel₀ _ H.total_pos.ne']
  · simp only [step, parts, kernel, Bool.false_eq_true, if_false, if_true, hr,
      sub_add_sub_cancel]
    split
    · rename_i h
      rw [h, sub_self, zero_mul, H.no_residual v h z, sub_self]
    · rename_i h
      rw [mul_div_cancel₀ _ (sub_ne_zero.mpr h)]

end Fork
end Split

namespace Channel

variable (C : Channel) (B : Block ι)

/-- Multiply in a single new likelihood factor. Ties here use +1. -/
def update (i : ι) (z : Bool) : Block ι :=
  let W := fun j x => B.L j x * if i = j then C.reply x z else 1
  { L := W
    pos := by
      intro j x
      apply mul_pos (B.pos j x)
      by_cases h : i = j
      · rw [if_pos h]
        exact C.reply_pos _ _
      · rw [if_neg h]
        exact one_pos
    b := fun j => if W j false ≤ W j true then true else false
    fav := by
      intro j
      by_cases h : W j false ≤ W j true
      · simp only [h, if_true, Bool.not_true]
      · simp only [if_neg h, Bool.not_false]
        exact le_of_not_ge h }

theorem update_weight (i : ι) (z : Bool) (a : ι → Bool) :
    (C.update B i z).weight a = B.weight a * C.reply (a i) z := by
  simp only [Block.weight, update, prod_mul_distrib]
  rw [prod_ite_eq univ i (fun j => C.reply (a j) z), if_pos (mem_univ i)]

theorem update_fork (hs : 0 < Fintype.card ι) (i : ι) :
    Split.Fork B.p (fun z => (C.update B i z).p) where
  positive := fun _ _ => Block.p_pos _ hs _
  add := by
    intro v
    simp only [Block.p, Block.mass, ← add_div, ← sum_add_distrib, update_weight]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    have hr := (C.reply_law (a i)).1
    rw [Fintype.sum_bool] at hr
    rw [← mul_add, hr, mul_one]

/-- Follow a fixed list of requests and replies in chronological order. -/
def after (B : Block ι) : List (ι × Bool) → Block ι
  | [] => B
  | (i, z) :: xs => after (C.update B i z) xs

/-- Propagate the two joint masses using the simulation kernels. -/
def run (B : Block ι) (v : Bool) (old : Bool → ℝ) : List (ι × Bool) → Bool → ℝ
  | [] => old
  | (i, z) :: xs =>
    let q := fun y => (C.update B i y).p
    run (C.update B i z) v (Split.step B.p q v z old) xs

theorem after_weight (xs : List (ι × Bool)) (a : ι → Bool) :
    (C.after B xs).weight a =
      B.weight a * (xs.map fun e => C.reply (a e.1) e.2).prod := by
  induction xs generalizing B with
  | nil => simp [after]
  | cons e xs ih =>
    rcases e with ⟨i, z⟩
    rw [after, ih, update_weight]
    simp [mul_assoc]

theorem run_parts (hs : 0 < Fintype.card ι) (v : Bool) (xs : List (ι × Bool)) :
    C.run B v (Split.parts B.p v) xs = Split.parts (C.after B xs).p v := by
  induction xs generalizing B with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨i, z⟩
    rw [run, after]
    dsimp only
    rw [(C.update_fork B hs i).preserve v z, ih]

def initial (ι : Type*) : Block ι := Block.flat fun _ => true

lemma initial_p (hs : 0 < Fintype.card ι) (v : Bool) : (initial ι).p v = 1 := by
  rw [Block.p_eq _ hs]
  unfold initial
  rw [Block.flat_r _ hs]
  simp [Block.Z, Block.flat, Block.scale, Fintype.sum_bool, one_add_one_eq_two]

/-- Joint probability of this history and final flag when initially unread. -/
def joint (v : Bool) (xs : List (ι × Bool)) : Bool → ℝ :=
  C.run (initial ι) v (fun f => if f then 0 else 1) xs

theorem joint_eq (hs : 0 < Fintype.card ι) (v : Bool) (xs : List (ι × Bool)) :
    C.joint v xs = Split.parts (C.after (initial ι) xs).p v := by
  have h : (fun f : Bool => if f then (0 : ℝ) else 1) = Split.parts (initial ι).p v := by
    funext f
    simp [Split.parts, Split.common, initial_p hs]
  rw [joint, h, run_parts _ _ hs]

theorem joint_total (hs : 0 < Fintype.card ι) (v : Bool) (xs : List (ι × Bool)) :
    (∑ f, C.joint v xs f) = (C.after (initial ι) xs).p v := by
  rw [C.joint_eq hs, Fintype.sum_bool]
  simp [Split.parts]

theorem conditional_flag (hs : 0 < Fintype.card ι) (v : Bool) (xs : List (ι × Bool)) :
    C.joint v xs true / (∑ f, C.joint v xs f) = (C.after (initial ι) xs).flag v := by
  rw [C.joint_total hs, C.joint_eq hs]
  rfl

theorem update_evidence (B : Block ι) (i : ι) (z : Bool) (a : ι → Bool) :
    (C.update B i z).evidence a = B.evidence a + C.ell * sign (a i) * sign z := by
  rw [Block.evidence_log_ratio, Block.evidence_log_ratio, update_weight, update_weight,
    Real.log_mul (B.weight_pos _).ne' (C.reply_pos _ _).ne',
    Real.log_mul (B.weight_pos _).ne' (C.reply_pos _ _).ne', ← C.reply_log]
  ring

/-- The same chronological transcript used to compute the flag yields
the signed sum of the individual noisy increments. -/
theorem after_evidence (B : Block ι) (xs : List (ι × Bool)) (a : ι → Bool) :
    (C.after B xs).evidence a =
      B.evidence a + (xs.map fun e => C.ell * sign (a e.1) * sign e.2).sum := by
  induction xs generalizing B with
  | nil => simp [after]
  | cons e xs ih =>
    rcases e with ⟨i, z⟩
    rw [after, ih, update_evidence]
    simp [add_assoc]

theorem flag_formula (hs : 0 < Fintype.card ι) (v : Bool) (xs : List (ι × Bool)) :
    let A := C.after (initial ι) xs
    C.joint v xs true / (∑ f, C.joint v xs f) =
      if side A.b v = 1 then 2 * A.r / (1 + A.r) else 0 := by
  intro A
  rw [C.conditional_flag hs]
  rcases side_cases A.b v with h | h
  · rw [if_pos h]
    exact A.flag_plus hs h
  · rw [if_neg (show side A.b v ≠ 1 by rw [h]; norm_num)]
    exact A.flag_minus hs h

end Channel

/-! Boundary tests. The first obstruction already occurs at one site.
The second occurs with two sites and holds on both rows. -/

theorem one_site_obstruction :
    ∃ A : Block Unit, A.J false < 0 := by
  let A := column (fun _ : Unit => true) (fun _ => 1) (fun _ => zero_le_one)
  have hv : side A.b false = -1 := by simp [A, column, side, parity, sign]
  refine ⟨A, ?_⟩
  rw [A.J_singleton_minus (by simp) () hv]
  dsimp only [A]
  rw [column_t]
  exact neg_lt_zero.mpr one_pos

theorem two_site_obstruction :
    ∃ A : Block Bool, A.r = 0 ∧ ∀ v, A.flag v = 0 ∧ 0 < A.J v := by
  let goal : Bool → ℝ := fun i => if i then 1 else 0
  have hg : ∀ i, 0 ≤ goal i := by intro i; cases i <;> simp [goal]
  let A := column (fun _ : Bool => true) goal hg
  have ht (i : Bool) : A.t i = goal i := column_t _ _ _ i
  have hr : A.r = 0 :=
    A.r_zero_iff.mpr ⟨false, (A.u_zero_iff false).mpr (by rw [ht]; rfl)⟩
  have hs : 0 < Fintype.card Bool := by simp
  have hu : 0 < A.u true := lt_of_le_of_ne (A.u_nonneg true) (by
    intro he
    have h := (A.u_zero_iff true).mp he.symm
    simp [ht, goal] at h)
  refine ⟨A, hr, fun v => ⟨A.flag_zero_bias hs hr v, ?_⟩⟩
  rw [A.J_zero_bias hs hr v, Fintype.sum_bool, ht, ht]
  simpa [goal] using hu

end ParityFlag

/-! Dependency audit of the main identities, simulator and boundary tests. -/

#print axioms ParityFlag.Block.parityProb_eq
#print axioms ParityFlag.Block.p_eq
#print axioms ParityFlag.Block.posterior_sum
#print axioms ParityFlag.Block.posterior_eq
#print axioms ParityFlag.Block.match_prob
#print axioms ParityFlag.Block.u_eq_tanh
#print axioms ParityFlag.Block.weight_eq
#print axioms ParityFlag.Block.J_plus
#print axioms ParityFlag.Block.J_minus
#print axioms ParityFlag.Block.J_quotient
#print axioms ParityFlag.Block.J_zero_bias
#print axioms ParityFlag.Block.J_nonneg
#print axioms ParityFlag.Block.J_le
#print axioms ParityFlag.Block.J_singleton_minus
#print axioms ParityFlag.Block.flag_eq
#print axioms ParityFlag.Block.flag_plus
#print axioms ParityFlag.Block.flag_minus
#print axioms ParityFlag.Block.flag_zero_bias
#print axioms ParityFlag.Block.flag_bounds
#print axioms ParityFlag.Channel.block_weight
#print axioms ParityFlag.Channel.block_t
#print axioms ParityFlag.Channel.block_evidence
#print axioms ParityFlag.Channel.tie_zero
#print axioms ParityFlag.column_weight
#print axioms ParityFlag.column_t
#print axioms ParityFlag.Split.Fork.reveal_bounds
#print axioms ParityFlag.Split.Fork.kernel_nonneg
#print axioms ParityFlag.Split.Fork.kernel_sum
#print axioms ParityFlag.Split.Fork.preserve
#print axioms ParityFlag.Channel.after_weight
#print axioms ParityFlag.Channel.after_evidence
#print axioms ParityFlag.Channel.joint_total
#print axioms ParityFlag.Channel.flag_formula
#print axioms ParityFlag.one_site_obstruction
#print axioms ParityFlag.two_site_obstruction
