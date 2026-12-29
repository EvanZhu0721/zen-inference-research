import PieceMix
import PieceBudget

/-!
# Fixed paths of affine likelihood ratios

Rows are indexed by positions, so repeated rows remain separate. A path
fixes its public data, while a single private vector varies across inputs.
Every group is evaluated on the same decomposition. Logarithms are natural.
-/

noncomputable section

namespace Zen.MixJoin

open Finset PieceBudget

variable {ι τ : Type*}

/-- The alternating sum in (13) is exactly the transform inverted by PieceBudget. -/
theorem piece_eq_mobius (s : ι → ℝ) (f : ℝ → ℝ) (S : Finset ι) :
    PieceMix.piece S s f = mobius (fun T => f (∑ i ∈ T, s i)) S := rfl

/-- The two definitions of the public coefficient agree, including at ∅. -/
theorem piece_C_eq_weight (b : ι → ℝ) (S : Finset ι) :
    PieceMix.piece S b PieceMix.C = weight b S := rfl

theorem recover (s : ι → ℝ) (f : ℝ → ℝ) (K : Finset ι) :
    ∑ S ∈ K.powerset, PieceMix.piece S s f = f (∑ i ∈ K, s i) :=
  sum_mobius (fun T => f (∑ i ∈ T, s i)) K

/-- Deleting a group leaves exactly the subsets disjoint from it. -/
theorem sum_touching [DecidableEq ι] (I A : Finset ι) (f : Finset ι → ℝ) :
    ∑ S ∈ I.powerset.filter (fun S => (S ∩ A).Nonempty), f S =
      (∑ S ∈ I.powerset, f S) - ∑ S ∈ (I \ A).powerset, f S := by
  have h := sum_filter_add_sum_filter_not I.powerset (fun S => (S ∩ A).Nonempty) f
  have hdisj : I.powerset.filter (fun S => ¬(S ∩ A).Nonempty) = (I \ A).powerset := by
    ext S
    simp only [mem_filter, mem_powerset, subset_sdiff, not_nonempty_iff_eq_empty,
      disjoint_iff_inter_eq_empty]
  rw [hdisj] at h
  exact eq_sub_iff_add_eq.mpr h

/-- Public data of a single path in (6). No independence or centering along
the path is required. We allow d = 0 and use d ≤ 1/2 only for the final constants. -/
structure Path (τ ι : Type*) where
  rows : Finset τ
  I : Finset ι
  d : ℝ
  μ : ι → ℝ
  x : τ → ι → ℝ
  hd0 : 0 ≤ d
  hd : d < 1
  hμ : ∀ i ∈ I, 0 ≤ μ i
  prob : ∑ i ∈ I, μ i = 1
  hx : ∀ t ∈ rows, ∀ i ∈ I, |x t i| ≤ 1

namespace Path

variable (D : Path τ ι) {θ φ : ι → ℝ} {t : τ} {i : ι} {S K A : Finset ι}

def Box (θ : ι → ℝ) : Prop := ∀ i ∈ D.I, |θ i| ≤ 1

def mass (A : Finset ι) : ℝ := ∑ i ∈ A, D.μ i

def b (i : ι) : ℝ := D.d * D.μ i

def s (θ : ι → ℝ) (t : τ) (i : ι) : ℝ := D.b i * θ i * D.x t i

def g (i : ι) : ℝ := ∑ t ∈ D.rows, D.x t i

def u (θ : ι → ℝ) (i : ι) : ℝ := D.b i * θ i * D.g i

def v (θ : ι → ℝ) (t : τ) (S : Finset ι) : ℝ :=
  PieceMix.piece S (D.s θ t) PieceMix.R

/-- Restricting the addresses to K sets the other increments to zero. -/
def factor (θ : ι → ℝ) (t : τ) (K : Finset ι) : ℝ :=
  1 + ∑ i ∈ K, D.s θ t i

def ratio (θ : ι → ℝ) (K : Finset ι) : ℝ := ∏ t ∈ D.rows, D.factor θ t K

theorem factor_affine (θ : ι → ℝ) (t : τ) (K : Finset ι) :
    D.factor θ t K = 1 + D.d * ∑ i ∈ K, D.μ i * θ i * D.x t i := by
  simp only [factor, s, b, mul_sum, mul_assoc]

theorem b_nonneg (hi : i ∈ D.I) : 0 ≤ D.b i := mul_nonneg D.hd0 (D.hμ i hi)

theorem sum_b : ∑ i ∈ D.I, D.b i = D.d := by
  unfold b
  rw [← mul_sum, D.prob, mul_one]

theorem abs_s_le (hθ : D.Box θ) (ht : t ∈ D.rows) (hi : i ∈ D.I) :
    |D.s θ t i| ≤ D.b i := by
  rw [s, abs_mul, abs_mul, abs_of_nonneg (D.b_nonneg hi)]
  exact (mul_le_of_le_one_right (mul_nonneg (D.b_nonneg hi) (abs_nonneg _))
    (D.hx t ht i hi)).trans (mul_le_of_le_one_right (D.b_nonneg hi) (hθ i hi))

/-- Covers both logarithms, even for the inner subsets of an alternating sum. -/
theorem domain (hθ : D.Box θ) (ht : t ∈ D.rows) (hK : K ⊆ D.I) :
    0 < D.factor θ t K ∧ 0 < 1 - ∑ i ∈ K, D.b i :=
  PieceMix.log_arguments_pos (fun _ hi => D.abs_s_le hθ ht hi)
    (D.sum_b.trans_lt D.hd) hK

theorem ratio_pos (hθ : D.Box θ) (hK : K ⊆ D.I) : 0 < D.ratio θ K :=
  prod_pos fun _ ht => (D.domain hθ ht hK).1

/-- The residual reads only private coordinates in its own support. -/
theorem v_local (t : τ) (h : ∀ i ∈ S, θ i = φ i) : D.v θ t S = D.v φ t S := by
  unfold v PieceMix.piece
  refine sum_congr rfl fun T hT => ?_
  have heq : ∑ i ∈ T, D.s θ t i = ∑ i ∈ T, D.s φ t i :=
    sum_congr rfl fun i hi => by rw [s, s, h i (mem_powerset.mp hT hi)]
  rw [heq]

@[simp] theorem v_empty (θ : ι → ℝ) (t : τ) : D.v θ t ∅ = 0 := by simp [v]

@[simp] theorem weight_empty (b : ι → ℝ) : weight b ∅ = 0 := by
  rw [← piece_C_eq_weight, PieceMix.piece_empty, PieceMix.C_zero]

/-- (14) and (15) below refer to exactly the same coefficient. -/
theorem abs_v_le (hθ : D.Box θ) (ht : t ∈ D.rows) (hS : S ⊆ D.I) :
    |D.v θ t S| ≤ weight D.b S := by
  rw [← piece_C_eq_weight]
  exact PieceMix.abs_piece_R_le_of_subset (fun _ hi => D.abs_s_le hθ ht hi)
    (D.sum_b.trans_lt D.hd) hS

theorem weight_nonneg (hS : S ⊆ D.I) : 0 ≤ weight D.b S := by
  have h : ∀ i ∈ D.I, |D.b i| ≤ D.b i := fun _ hi => (abs_of_nonneg (D.b_nonneg hi)).le
  exact (abs_nonneg _).trans (PieceMix.abs_piece_C_le (fun i hi => h i (hS hi))
    (PieceMix.subset_budget h (D.sum_b.trans_lt D.hd) hS))

theorem weight_total : ∑ S ∈ D.I.powerset, weight D.b S = C D.d := by
  rw [sum_weight, D.sum_b]

theorem row_abs_le (hθ : D.Box θ) (ht : t ∈ D.rows) :
    ∑ S ∈ D.I.powerset, |D.v θ t S| ≤ C D.d :=
  (sum_le_sum fun _ hS => D.abs_v_le hθ ht (mem_powerset.mp hS)).trans_eq D.weight_total

theorem containing [DecidableEq ι] (hi : i ∈ D.I) :
    (∑ S ∈ D.I.powerset.filter (fun S => i ∈ S), weight D.b S =
      C D.d - C (D.d - D.b i)) ∧
    C D.d - C (D.d - D.b i) ≤ D.b i * D.d / (1 - D.d) :=
  ⟨by rw [sum_weight_containing D.b hi, D.sum_b], C_sub_le D.hd (D.b_nonneg hi)⟩

/-- Reconstruct the whole log ratio on any restriction, keeping exactly
one linear term per address after summing the rows. -/
theorem log_ratio (hθ : D.Box θ) (hK : K ⊆ D.I) :
    Real.log (D.ratio θ K) =
      (∑ i ∈ K, D.u θ i) + ∑ t ∈ D.rows, ∑ S ∈ K.powerset, D.v θ t S := by
  have row (t : τ) : Real.log (D.factor θ t K) =
      (∑ i ∈ K, D.s θ t i) + ∑ S ∈ K.powerset, D.v θ t S := by
    unfold v
    rw [recover, PieceMix.R, factor, add_sub_cancel]
  rw [ratio, Real.log_prod _ _ (fun t ht => (D.domain hθ ht hK).1.ne')]
  simp_rw [row]
  rw [sum_add_distrib, sum_comm]
  simp only [u, g, mul_sum, s]

theorem log_path (hθ : D.Box θ) :
    Real.log (D.ratio θ D.I) =
      (∑ i ∈ D.I, D.u θ i) + ∑ t ∈ D.rows, ∑ S ∈ D.I.powerset, D.v θ t S :=
  D.log_ratio hθ (Subset.refl _)

/-- Link separately supplied transition values on this reference path to
the product of the affine factors. No path-level equality is assumed. -/
theorem pq_eq (hθ : D.Box θ) (p q : τ → ℝ) (hq : ∀ t ∈ D.rows, 0 < q t)
    (ha : ∀ t ∈ D.rows, p t / q t = 1 + D.d * ∑ i ∈ D.I, D.μ i * θ i * D.x t i) :
    0 < (∏ t ∈ D.rows, p t) ∧ 0 < (∏ t ∈ D.rows, q t) ∧
    (∏ t ∈ D.rows, p t) / (∏ t ∈ D.rows, q t) = D.ratio θ D.I := by
  have heq (t : τ) (ht : t ∈ D.rows) : p t / q t = D.factor θ t D.I :=
    (ha t ht).trans (D.factor_affine θ t D.I).symm
  refine ⟨prod_pos ?_, prod_pos hq, ?_⟩
  · intro t ht
    rw [(div_eq_iff (hq t ht).ne').mp (heq t ht)]
    exact mul_pos (D.domain hθ ht (Subset.refl _)).1 (hq t ht)
  · rw [← prod_div_distrib]
    exact prod_congr rfl heq

/-- (11) for the given rows, with the zero support explicitly removed. -/
theorem log_pq [DecidableEq ι] (hθ : D.Box θ) (p q : τ → ℝ) (hq : ∀ t ∈ D.rows, 0 < q t)
    (ha : ∀ t ∈ D.rows, p t / q t = 1 + D.d * ∑ i ∈ D.I, D.μ i * θ i * D.x t i) :
    Real.log ((∏ t ∈ D.rows, p t) / (∏ t ∈ D.rows, q t)) =
      (∑ i ∈ D.I, D.d * D.μ i * θ i * (∑ t ∈ D.rows, D.x t i)) +
      ∑ t ∈ D.rows, ∑ S ∈ D.I.powerset.erase ∅, D.v θ t S := by
  rw [(D.pq_eq hθ p q hq ha).2.2, D.log_path hθ]
  refine congrArg ((∑ i ∈ D.I, D.u θ i) + ·) (sum_congr rfl ?_)
  intro t _
  rw [← add_sum_erase _ (D.v θ t) (show ∅ ∈ D.I.powerset from mem_powerset.mpr (empty_subset _)),
    D.v_empty, zero_add]

/-- The linear radius retains the cancellation across rows. -/
def R (A : Finset ι) : ℝ := D.d * ∑ i ∈ A, D.μ i * |D.g i|

theorem abs_u_le (hθ : D.Box θ) (hi : i ∈ D.I) :
    |D.u θ i| ≤ D.b i * |D.g i| := by
  rw [u, abs_mul, abs_mul, abs_of_nonneg (D.b_nonneg hi)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (D.b_nonneg hi) (hθ i hi))
    (abs_nonneg _)

/-- At either sign of the score the two endpoints supply both extrema. -/
theorem u_endpoints (i : ι) :
    ∃ ε : ℝ, |ε| = 1 ∧ D.u (fun _ => ε) i = D.b i * |D.g i| ∧
      D.u (fun _ => -ε) i = -(D.b i * |D.g i|) := by
  rcases le_total 0 (D.g i) with h | h
  · exact ⟨1, abs_one, by simp [u, abs_of_nonneg h], by simp [u, abs_of_nonneg h]⟩
  · exact ⟨-1, by simp, by simp [u, abs_of_nonpos h], by simp [u, abs_of_nonpos h]⟩

theorem linear_width (A : Finset ι) :
    ∑ i ∈ A, 2 * (D.b i * |D.g i|) = 2 * D.R A := by
  simp only [b, R, mul_sum, mul_assoc]

/-- Both the upper sum and the negative lower sum in the symmetric enclosure. -/
theorem total_radius :
    (∑ i ∈ D.I, D.b i * |D.g i|) +
      (∑ _t ∈ D.rows, ∑ S ∈ D.I.powerset, weight D.b S) =
    D.R D.I + D.rows.card * C D.d := by
  rw [D.weight_total, sum_const, nsmul_eq_mul]
  simp only [b, R, mul_sum, mul_assoc]

theorem path_abs_le (hθ : D.Box θ) :
    ∑ t ∈ D.rows, ∑ S ∈ D.I.powerset, |D.v θ t S| ≤ D.rows.card * C D.d := by
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := D.rows) fun _ ht => D.row_abs_le hθ ht)

variable [DecidableEq ι]

/-- The public width charged once per support touching A. -/
def J (A : Finset ι) : ℝ :=
  ∑ _t ∈ D.rows, ∑ S ∈ D.I.powerset.filter (fun S => (S ∩ A).Nonempty), 2 * weight D.b S

/-- The public width charged once per address in the intersection. -/
def H (A : Finset ι) : ℝ :=
  ∑ _t ∈ D.rows, ∑ S ∈ D.I.powerset, ((S ∩ A).card : ℝ) * (2 * weight D.b S)

/-- The exact once-per-support charge uses only the group's total mass. -/
theorem J_eq (hA : A ⊆ D.I) :
    D.J A = 2 * D.rows.card * (C D.d - C (D.d - D.d * D.mass A)) := by
  have hb : ∑ i ∈ A, D.b i = D.d * D.mass A := by rw [mass, mul_sum]; rfl
  rw [J, sum_const, nsmul_eq_mul, ← mul_sum, sum_touching, D.weight_total,
    sum_weight, sum_sdiff_eq_sub hA, D.sum_b, hb, mul_left_comm, ← mul_assoc]

/-- Charge every occurrence in an intersection, including shared supports. -/
theorem H_eq (hA : A ⊆ D.I) :
    D.H A = 2 * D.rows.card * ∑ i ∈ A, (C D.d - C (D.d - D.b i)) := by
  have hrow : ∑ S ∈ D.I.powerset, ((S ∩ A).card : ℝ) * weight D.b S =
      ∑ i ∈ A, (C D.d - C (D.d - D.b i)) := by
    unfold weight
    rw [PieceBudget.sum_card_inter]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_erase_eq_sub (hA hi), D.sum_b]
  rw [H, sum_const, nsmul_eq_mul, ← hrow, mul_assoc, mul_left_comm (2 : ℝ)]
  refine congrArg ((D.rows.card : ℝ) * ·) ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem J_le_H (A : Finset ι) : D.J A ≤ D.H A := by
  unfold J H
  refine sum_le_sum fun _ _ => ?_
  rw [sum_filter]
  refine sum_le_sum fun S hS => ?_
  have hw := mul_nonneg zero_le_two (D.weight_nonneg (mem_powerset.mp hS))
  split
  · next h =>
    exact le_mul_of_one_le_left hw (by exact_mod_cast card_pos.mpr h)
  · exact mul_nonneg (Nat.cast_nonneg _) hw

theorem H_le (hA : A ⊆ D.I) :
    D.H A ≤ 2 * D.mass A * D.rows.card * D.d ^ 2 / (1 - D.d) := by
  rw [D.H_eq hA]
  have h := sum_le_sum (s := A) fun i hi => (D.containing (hA hi)).2
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two (Nat.cast_nonneg _))).trans_eq ?_
  unfold b mass
  rw [← Finset.sum_div, ← sum_mul, ← mul_sum]
  ring

/-- The constants following (15), all evaluated on the original path. -/
theorem budgets (hd : D.d ≤ 1 / 2) (hA : A ⊆ D.I) :
    (D.rows.card : ℝ) * C D.d ≤ D.rows.card * D.d ^ 2 ∧
    D.J A ≤ D.H A ∧
    D.H A ≤ 2 * D.mass A * D.rows.card * D.d ^ 2 / (1 - D.d) ∧
    2 * D.mass A * D.rows.card * D.d ^ 2 / (1 - D.d) ≤
      4 * D.mass A * D.rows.card * D.d ^ 2 := by
  have h := row_budgets D.hμ D.prob D.hd0 hd D.rows.card hA
  exact ⟨h.1, D.J_le_H A, D.H_le hA, h.2.2⟩

/-- The signed nonlinear change when all addresses of A are switched off. -/
def change (θ : ι → ℝ) (A : Finset ι) : ℝ :=
  Real.log (D.ratio θ D.I) - Real.log (D.ratio θ (D.I \ A)) - ∑ i ∈ A, D.u θ i

/-- A sum of absolute contributions, before any cancellation. -/
def errorMass (θ : ι → ℝ) (A : Finset ι) : ℝ :=
  ∑ t ∈ D.rows, ∑ S ∈ D.I.powerset.filter (fun S => (S ∩ A).Nonempty), |D.v θ t S|

theorem change_eq (hθ : D.Box θ) (hA : A ⊆ D.I) :
    D.change θ A =
      ∑ t ∈ D.rows, ∑ S ∈ D.I.powerset.filter (fun S => (S ∩ A).Nonempty), D.v θ t S := by
  unfold change
  rw [D.log_path hθ, D.log_ratio hθ sdiff_subset, sum_sdiff_eq_sub hA]
  simp_rw [sum_touching, sum_sub_distrib]
  ring

/-- A symmetric width is twice its absolute error budget. -/
theorem group_error (hθ : D.Box θ) (hA : A ⊆ D.I) :
    |D.change θ A| ≤ D.errorMass θ A ∧ D.errorMass θ A ≤ D.J A / 2 := by
  constructor
  · rw [D.change_eq hθ hA]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
  · rw [le_div_iff' zero_lt_two]
    unfold errorMass J
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [mul_sum]
    exact sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
      (D.abs_v_le hθ ht (mem_powerset.mp (mem_filter.mp hS).1)) zero_le_two

theorem incidence_error (hθ : D.Box θ) (A : Finset ι) :
    ∑ t ∈ D.rows, ∑ S ∈ D.I.powerset, ((S ∩ A).card : ℝ) * |D.v θ t S| ≤ D.H A / 2 := by
  rw [le_div_iff' zero_lt_two, mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [mul_sum]
  refine sum_le_sum fun S hS => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (D.abs_v_le hθ ht (mem_powerset.mp hS)) zero_le_two) (Nat.cast_nonneg _)

/-- If only A varies, subtracting the designated terms leaves at most
one full width per touched support, irrespective of other addresses in it. -/
theorem vary_group (hθ : D.Box θ) (hφ : D.Box φ) (hA : A ⊆ D.I)
    (hoff : ∀ i ∈ D.I \ A, θ i = φ i) :
    |Real.log (D.ratio θ D.I) - Real.log (D.ratio φ D.I) -
      ∑ i ∈ A, (D.u θ i - D.u φ i)| ≤ D.J A := by
  have heq : D.ratio θ (D.I \ A) = D.ratio φ (D.I \ A) := by
    unfold ratio factor
    refine prod_congr rfl fun t _ => congrArg (1 + ·) (sum_congr rfl ?_)
    intro i hi
    rw [s, s, hoff i hi]
  have hdiff : Real.log (D.ratio θ D.I) - Real.log (D.ratio φ D.I) -
      ∑ i ∈ A, (D.u θ i - D.u φ i) = D.change θ A - D.change φ A := by
    unfold change
    rw [sum_sub_distrib, heq]
    ring
  have h₁ := D.group_error hθ hA
  have h₂ := D.group_error hφ hA
  rw [hdiff]
  exact (abs_sub _ _).trans ((add_le_add (h₁.1.trans h₁.2) (h₂.1.trans h₂.2)).trans_eq
    (add_halves _))

end Path

/-- A lower bound on the public budget, needed for a *relative* charge.
Use the same finite-difference comparison as (14), with a quadratic minorant. -/
theorem quadratic_le_C {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1) : d ^ 2 / 2 ≤ C d := by
  have hf (x : ℝ) (_ : |x| < 1) : HasDerivAt (fun t => t ^ 2 / 2) x x := by
    convert ((hasDerivAt_id' x).pow 2).div_const (2 : ℝ) using 1
    norm_num
  have hg (x : ℝ) (hx : |x| < 1) :
      HasDerivAt PieceMix.C ((1 - x)⁻¹ - 1) x :=
    PieceMix.derivatives_C 1 0 Nat.zero_lt_one x hx
  have cmp (p q : ℝ) (hp : |p| ≤ q) (hq : q < 1) : |p| ≤ (1 - q)⁻¹ - 1 := by
    refine hp.trans ?_
    rw [le_sub_iff_add_le, ← one_div, le_div_iff (sub_pos.mpr hq)]
    nlinarith only [sq_nonneg q]
  have h := PieceMix.abs_step_le (r := 1) (u := d) (v := d) (x := 0) (y := 0)
    hf hg cmp (abs_of_nonneg hd0).le (by simp) (sub_pos.mpr hd)
  simpa only [PieceMix.step, zero_add, zero_pow (by decide : 2 ≠ 0), zero_div,
    PieceMix.C_zero, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg d) zero_le_two)] using h

namespace Path

variable (D : Path τ ι) {θ : ι → ℝ} {A : Finset ι} [DecidableEq ι]

theorem J_full : D.J D.I = 2 * D.rows.card * C D.d := by
  rw [D.J_eq (Subset.refl _), mass, D.prob, mul_one, sub_self]
  simp [C]

/-- Switching off the entire address set leaves a product of ones. -/
theorem change_full (θ : ι → ℝ) :
    D.change θ D.I = Real.log (D.ratio θ D.I) - ∑ i ∈ D.I, D.u θ i := by
  simp [change, ratio, factor]

theorem errorMass_full (θ : ι → ℝ) :
    D.errorMass θ D.I = ∑ t ∈ D.rows, ∑ S ∈ D.I.powerset, |D.v θ t S| := by
  unfold errorMass
  simp_rw [sum_touching, sdiff_self]
  simp

theorem path_error (hθ : D.Box θ) :
    |Real.log (D.ratio θ D.I) - ∑ i ∈ D.I, D.u θ i| ≤ D.rows.card * C D.d := by
  have h := (D.group_error hθ (Subset.refl _)).1
  rw [D.change_full, D.errorMass_full] at h
  exact h.trans (D.path_abs_le hθ)

theorem J_le_full (A : Finset ι) : D.J A ≤ D.J D.I := by
  unfold J
  refine sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro S hS
    obtain ⟨hSI, i, hi⟩ := mem_filter.mp hS
    have his := (mem_inter.mp hi).1
    exact mem_filter.mpr ⟨hSI, i, mem_inter.mpr ⟨his, mem_powerset.mp hSI his⟩⟩
  · intro S hS _
    exact mul_nonneg zero_le_two (D.weight_nonneg (mem_powerset.mp (mem_filter.mp hS).1))

/-- Normalize by the full symmetric public width, never by the realized
residual. The incidence charge counts multiplicities and can exceed one. -/
theorem width_share (hn : D.rows.Nonempty) (hd : 0 < D.d) (hA : A ⊆ D.I) :
    0 < 2 * D.rows.card * C D.d ∧
    D.J A / (2 * D.rows.card * C D.d) ≤ D.H A / (2 * D.rows.card * C D.d) ∧
    D.H A / (2 * D.rows.card * C D.d) ≤ 2 * D.mass A / (1 - D.d) := by
  have hc := quadratic_le_C D.hd0 D.hd
  have hn' : 0 < (D.rows.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  have hn2 := mul_pos zero_lt_two hn'
  have hpos := mul_pos hn2 ((div_pos (pow_pos hd 2) zero_lt_two).trans_le hc)
  have hm : 0 ≤ D.mass A := sum_nonneg fun i hi => D.hμ i (hA hi)
  refine ⟨hpos, div_le_div_of_nonneg_right (D.J_le_H A) hpos.le, ?_⟩
  rw [div_le_iff hpos]
  refine (D.H_le hA).trans ?_
  calc
    _ = (2 * D.mass A / (1 - D.d)) * (2 * D.rows.card * (D.d ^ 2 / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hn2.le)
      (div_nonneg (mul_nonneg zero_le_two hm) (sub_nonneg.mpr D.hd.le))

/-- The denominator on the left is the public absolute budget n G(d).
The realized total can be much smaller, as shown by realized_share_one. -/
theorem group_share (hθ : D.Box θ) (hn : D.rows.Nonempty) (hd : 0 < D.d)
    (hhalf : D.d ≤ 1 / 2) (hA : A ⊆ D.I) :
    D.errorMass θ A / (D.rows.card * C D.d) ≤ D.J A / D.J D.I ∧
    D.J A / D.J D.I ≤ min 1 (4 * D.mass A) := by
  obtain ⟨hpos, hj, hh⟩ := D.width_share hn hd hA
  have hm : 0 ≤ D.mass A := sum_nonneg fun i hi => D.hμ i (hA hi)
  have hden : 0 < (D.rows.card : ℝ) * C D.d :=
    pos_of_mul_pos_right (by rwa [← mul_assoc] : 0 < 2 * (D.rows.card * C D.d)) zero_le_two
  rw [D.J_full]
  refine ⟨?_, le_min ((div_le_one hpos).mpr (D.J_full ▸ D.J_le_full A)) (hj.trans (hh.trans ?_))⟩
  · refine (div_le_div_of_nonneg_right (D.group_error hθ hA).2 hden.le).trans_eq ?_
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  · rw [div_le_iff (sub_pos.mpr D.hd)]
    nlinarith only [mul_nonneg hm (sub_nonneg.mpr hhalf)]

/-- A compact interface for a path and every group at once. -/
theorem decomposition (hθ : D.Box θ) :
    Real.log (D.ratio θ D.I) =
      (∑ i ∈ D.I, D.u θ i) + (∑ t ∈ D.rows, ∑ S ∈ D.I.powerset, D.v θ t S) ∧
    (∑ t ∈ D.rows, ∑ S ∈ D.I.powerset, |D.v θ t S| ≤ D.rows.card * C D.d) ∧
    ∀ A ⊆ D.I, |D.change θ A| ≤ D.errorMass θ A ∧ D.errorMass θ A ≤ D.J A / 2 ∧
      D.J A ≤ D.H A ∧ D.H A ≤ 2 * D.mass A * D.rows.card * D.d ^ 2 / (1 - D.d) := by
  refine ⟨D.log_path hθ, D.path_abs_le hθ, fun A hA => ?_⟩
  have h := D.group_error hθ hA
  exact ⟨h.1, h.2, D.J_le_H A, D.H_le hA⟩

end Path

/-- A group of arbitrarily small positive mass can account for the entire
realized residual, even if we sum absolute values before forming the share.
There is only one active direction. -/
theorem realized_share_one {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ (D : Path Unit Bool) (θ : Bool → ℝ),
      D.d = 1 / 2 ∧ D.Box θ ∧ {true} ⊆ D.I ∧ D.mass {true} = p ∧
      0 < |D.change θ D.I| ∧ |D.change θ {true}| / |D.change θ D.I| = 1 ∧
      0 < D.errorMass θ D.I ∧ D.errorMass θ {true} / D.errorMass θ D.I = 1 := by
  let D : Path Unit Bool := {
    rows := {()}
    I := {true, false}
    d := 1 / 2
    μ := fun i => if i then p else 1 - p
    x := fun _ i => if i then -1 else 0
    hd0 := by norm_num
    hd := by norm_num
    hμ := by intro i _; cases i <;> simp [hp.le, hp1]
    prob := by simp
    hx := by intro t _ i _; cases i <;> simp }
  let θ : Bool → ℝ := fun _ => 1
  have hθ : D.Box θ := fun _ _ => (abs_one (α := ℝ)).le
  have hA : ({true} : Finset Bool) ⊆ D.I := by simp [D]
  have hdrop : D.I \ {true} = {false} := by
    ext i
    cases i <;> simp [D]
  have hzero (t : Unit) : D.v θ t {false} = 0 := by
    simp [Path.v, PieceMix.piece_singleton, Path.s, D]
  have same (f : Finset Bool → ℝ) (hf : f {false} = 0) :
      ∑ S ∈ D.I.powerset.filter (fun S => (S ∩ {true}).Nonempty), f S =
      ∑ S ∈ D.I.powerset.filter (fun S => (S ∩ D.I).Nonempty), f S := by
    rw [sum_touching, sum_touching, hdrop, sdiff_self]
    congr 1
    rw [show ({false} : Finset Bool) = insert false ∅ from rfl,
      sum_powerset_insert (not_mem_empty false)]
    simp [hf]
  have hs : D.change θ {true} = D.change θ D.I := by
    rw [D.change_eq hθ hA, D.change_eq hθ (Subset.refl _)]
    exact sum_congr rfl fun t _ => same _ (hzero t)
  have he : D.errorMass θ {true} = D.errorMass θ D.I := by
    exact sum_congr rfl fun t _ => same (fun S => |D.v θ t S|) (by simp [hzero])
  have hval : D.change θ {true} = -C (1 / 2 * p) := by
    rw [Path.change, hdrop]
    simp [D, θ, Path.ratio, Path.factor, Path.u, Path.g, Path.s, Path.b, C, sub_eq_add_neg]
    exact add_comm _ _
  have hp' : 0 < 1 / 2 * p := mul_pos (by norm_num) hp
  have hc := (div_pos (pow_pos hp' 2) zero_lt_two).trans_le
    (quadratic_le_C hp'.le (by linarith only [hp1]))
  have hpos : 0 < |D.change θ D.I| := by rwa [← hs, hval, abs_neg, abs_of_pos hc]
  have hmass := hpos.trans_le (D.group_error hθ (Subset.refl _)).1
  exact ⟨D, θ, rfl, hθ, hA, by simp [Path.mass, D], hpos, by rw [hs, div_self hpos.ne'],
    hmass, by rw [he, div_self hmass.ne']⟩

#print axioms piece_eq_mobius
#print axioms piece_C_eq_weight
#print axioms recover
#print axioms sum_touching
#print axioms Path.domain
#print axioms Path.ratio_pos
#print axioms Path.v_local
#print axioms Path.abs_v_le
#print axioms Path.weight_total
#print axioms Path.containing
#print axioms Path.log_ratio
#print axioms Path.log_pq
#print axioms Path.abs_u_le
#print axioms Path.u_endpoints
#print axioms Path.linear_width
#print axioms Path.total_radius
#print axioms Path.J_eq
#print axioms Path.H_eq
#print axioms Path.budgets
#print axioms Path.change_eq
#print axioms Path.group_error
#print axioms Path.incidence_error
#print axioms Path.vary_group
#print axioms quadratic_le_C
#print axioms Path.J_full
#print axioms Path.change_full
#print axioms Path.errorMass_full
#print axioms Path.path_error
#print axioms Path.width_share
#print axioms Path.group_share
#print axioms Path.decomposition
#print axioms realized_share_one

end Zen.MixJoin
