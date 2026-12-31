import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reversing a finite channel and composing its negative power means

All laws have full support. A channel is indexed by the same hidden input
throughout a reply. Real powers use the convention of Mathlib, with explicit
positivity where cancellation or order requires it.
-/

noncomputable section

namespace ReverseGrid

open Finset

variable {I J : Type} [Fintype I] [Fintype J]

/-- A strictly positive probability vector on a finite type. -/
structure Law (I : Type) [Fintype I] where
  mass : I → ℝ
  pos : ∀ i, 0 < mass i
  total : ∑ i, mass i = 1

/-- The first index selects a row. -/
abbrev Channel (I J : Type) [Fintype J] := I → Law J

theorem Law.nonempty (π : Law I) : Nonempty I := by
  by_contra he
  have hu : (univ : Finset I) = ∅ :=
    eq_empty_of_forall_not_mem (fun i _ => he ⟨i⟩)
  have h := π.total
  rw [hu, sum_empty] at h
  exact zero_ne_one h

def Law.normalize (f : I → ℝ) (hf : ∀ i, 0 < f i) (hs : 0 < ∑ i, f i) : Law I where
  mass i := f i / ∑ k, f k
  pos i := div_pos (hf i) hs
  total := by rw [← sum_div, div_self hs.ne']

variable (b : ℝ) (π : Law I) (P : Channel I J)

/-- The inner sum in the definition of Z. -/
def H (j : J) : ℝ := ∑ i, π.mass i * (P i).mass j ^ (-b)

/-- Unnormalized mass of one branch. -/
def weight (j : J) : ℝ := H b π P j ^ (-b⁻¹)

def Z : ℝ := ∑ j, weight b π P j

theorem H_pos (j : J) : 0 < H b π P j := by
  letI := π.nonempty
  exact sum_pos (fun i _ => mul_pos (π.pos i) (Real.rpow_pos_of_pos ((P i).pos j) _))
    univ_nonempty

theorem weight_pos (j : J) : 0 < weight b π P j :=
  Real.rpow_pos_of_pos (H_pos b π P j) _

theorem Z_pos : 0 < Z b π P := by
  letI := (P π.nonempty.some).nonempty
  exact sum_pos (fun j _ => weight_pos b π P j) univ_nonempty

/-- F is also the change of prior after taking branch j. -/
def reverse : Channel J I := fun j =>
  Law.normalize (fun i => π.mass i * (P i).mass j ^ (-b))
    (fun i => mul_pos (π.pos i) (Real.rpow_pos_of_pos ((P i).pos j) _)) (H_pos b π P j)

/-- Input distribution p for the reversed channel. -/
def prior : Law J := Law.normalize (weight b π P) (weight_pos b π P) (Z_pos b π P)

theorem reverse_mass (j : J) (i : I) :
    (reverse b π P j).mass i = π.mass i * (P i).mass j ^ (-b) / H b π P j := rfl

theorem prior_mass (j : J) : (prior b π P).mass j = weight b π P j / Z b π P := rfl

theorem reverse_laws (j : J) :
    (∀ i, 0 < (reverse b π P j).mass i) ∧ ∑ i, (reverse b π P j).mass i = 1 :=
  ⟨(reverse b π P j).pos, (reverse b π P j).total⟩

theorem prior_law :
    (∀ j, 0 < (prior b π P).mass j) ∧ ∑ j, (prior b π P).mass j = 1 :=
  ⟨(prior b π P).pos, (prior b π P).total⟩

section Swap

variable {b}

theorem cancel_powers {x : ℝ} (hx : 0 < x) (hb : 0 < b) :
    (x ^ (-b)) ^ (-b⁻¹) = x := by
  rw [← Real.rpow_mul hx.le, neg_mul_neg, mul_inv_cancel hb.ne', Real.rpow_one]

/-- The cancellation before summing in the reversed H. -/
theorem swap_term (hb : 0 < b) (i : I) (j : J) :
    (prior b π P).mass j * (reverse b π P j).mass i ^ (-b⁻¹) =
      π.mass i ^ (-b⁻¹) / Z b π P * (P i).mass j := by
  have hx := (P i).pos j
  have hy := Real.rpow_pos_of_pos hx (-b)
  rw [prior_mass, reverse_mass,
    Real.div_rpow (mul_pos (π.pos i) hy).le (H_pos b π P j).le,
    Real.mul_rpow (π.pos i).le hy.le, cancel_powers hx hb]
  change weight b π P j / Z b π P * (_ / weight b π P j) = _
  have hw := (weight_pos b π P j).ne'
  have hz := (Z_pos b π P).ne'
  field_simp
  ring

theorem swap_H (hb : 0 < b) (i : I) :
    H b⁻¹ (prior b π P) (reverse b π P) i = π.mass i ^ (-b⁻¹) / Z b π P := by
  unfold H
  simp_rw [swap_term π P hb]
  rw [← mul_sum, (P i).total, mul_one]

theorem swap_weight (hb : 0 < b) (i : I) :
    weight b⁻¹ (prior b π P) (reverse b π P) i = π.mass i * Z b π P ^ b := by
  unfold weight
  rw [swap_H π P hb, inv_inv,
    Real.div_rpow (Real.rpow_pos_of_pos (π.pos i) _).le (Z_pos b π P).le,
    ← Real.rpow_mul (π.pos i).le, neg_mul_neg, inv_mul_cancel hb.ne', Real.rpow_one,
    Real.rpow_neg (Z_pos b π P).le, div_inv_eq_mul]

/-- The exact reciprocal-order identity in rate.md. -/
theorem swap_Z (hb : 0 < b) :
    Z b⁻¹ (prior b π P) (reverse b π P) = Z b π P ^ b := by
  unfold Z
  simp_rw [swap_weight π P hb]
  rw [← sum_mul, π.total, one_mul]
  rfl

/-- The ordered cross ratio, with the two diagonal entries upstairs. -/
def ratio (P : Channel I J) (i k : I) (j l : J) : ℝ :=
  (P i).mass j * (P k).mass l / ((P i).mass l * (P k).mass j)

theorem ratio_pos (i k : I) (j l : J) : 0 < ratio P i k j l :=
  div_pos (mul_pos ((P i).pos j) ((P k).pos l)) (mul_pos ((P i).pos l) ((P k).pos j))

def Bounded (R : ℝ) (P : Channel I J) : Prop := ∀ i k j l, ratio P i k j l ≤ R

/-- Keeping the original order gives the negative power. -/
theorem reverse_ratio (b : ℝ) (j l : J) (i k : I) :
    ratio (reverse b π P) j l i k = ratio P i k j l ^ (-b) := by
  unfold ratio
  simp_rw [reverse_mass]
  rw [Real.div_rpow (mul_pos ((P i).pos j) ((P k).pos l)).le
    (mul_pos ((P i).pos l) ((P k).pos j)).le,
    Real.mul_rpow ((P i).pos j).le ((P k).pos l).le,
    Real.mul_rpow ((P i).pos l).le ((P k).pos j).le]
  have hi := (π.pos i).ne'
  have hk := (π.pos k).ne'
  have hj := (H_pos b π P j).ne'
  have hl := (H_pos b π P l).ne'
  have hil := (Real.rpow_pos_of_pos ((P i).pos l) (-b)).ne'
  have hkj := (Real.rpow_pos_of_pos ((P k).pos j) (-b)).ne'
  field_simp
  ring

/-- Exchanging the two letters restores the positive power. -/
theorem reverse_ratio_swapped (b : ℝ) (j l : J) (i k : I) :
    ratio (reverse b π P) j l i k = ratio P i k l j ^ b := by
  rw [reverse_ratio, Real.rpow_neg (ratio_pos P i k j l).le,
    ← Real.inv_rpow (ratio_pos P i k j l).le]
  unfold ratio
  rw [inv_div]

theorem reverse_bounded_iff (hb : 0 < b) {R : ℝ} (hR : 0 < R) :
    Bounded (R ^ b) (reverse b π P) ↔ Bounded R P := by
  constructor
  · intro h i k j l
    have ht := h l j i k
    rw [reverse_ratio_swapped] at ht
    exact (Real.rpow_le_rpow_iff (ratio_pos P i k j l).le hR.le hb).mp ht
  · intro h j l i k
    rw [reverse_ratio_swapped]
    exact Real.rpow_le_rpow (ratio_pos P i k l j).le (h i k l j) hb.le

theorem reverse_diameter_iff (hb : 0 < b) (D : ℝ) :
    Bounded (Real.exp (b * D)) (reverse b π P) ↔ Bounded (Real.exp D) P := by
  rw [mul_comm b D, Real.exp_mul]
  exact reverse_bounded_iff π P hb (Real.exp_pos D)

end Swap

section Composition

variable {K : J → Type} [∀ j, Fintype (K j)]

/-- Split a sum over a dependent alphabet at its first letter. -/
theorem branch_sum (f : (Σ j, K j) → ℝ) :
    ∑ w, f w = ∑ j, ∑ k, f ⟨j, k⟩ :=
  Finset.sum_sigma univ (fun j => (univ : Finset (K j))) f

/-- The same input i selects both the root row and the continuation row.
The set of suffixes K j and the kernel Q j may depend on j. -/
def compose (P : Channel I J) (Q : ∀ j, Channel I (K j)) : Channel I (Σ j, K j) :=
  fun i =>
    { mass := fun w => (P i).mass w.1 * (Q w.1 i).mass w.2
      pos := fun w => mul_pos ((P i).pos w.1) ((Q w.1 i).pos w.2)
      total := by
        rw [branch_sum]
        simp only [← mul_sum, Law.total, mul_one] }

variable (Q : ∀ j, Channel I (K j))

theorem compose_mass (i : I) (j : J) (k : K j) :
    (compose P Q i).mass ⟨j,k⟩ = (P i).mass j * (Q j i).mass k := rfl

/-- The prefix factor comes out of the sum over the *shared* input. -/
theorem compose_H (j : J) (k : K j) :
    H b π (compose P Q) ⟨j,k⟩ = H b π P j * H b (reverse b π P j) (Q j) k := by
  have hj := (H_pos b π P j).ne'
  unfold H
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [compose_mass, Real.mul_rpow ((P i).pos j).le ((Q j i).pos k).le, reverse_mass]
  change _ = H b π P j * (_ / H b π P j * _)
  rw [← mul_assoc (H b π P j), mul_div_cancel₀ _ hj, mul_assoc]

theorem compose_weight (j : J) (k : K j) :
    weight b π (compose P Q) ⟨j,k⟩ =
      weight b π P j * weight b (reverse b π P j) (Q j) k := by
  unfold weight
  rw [compose_H, Real.mul_rpow (H_pos b π P j).le (H_pos b (reverse b π P j) (Q j) k).le]

/-- Exact recursion. In particular, the prior in a child is F j. -/
theorem compose_Z :
    Z b π (compose P Q) =
      ∑ j, weight b π P j * Z b (reverse b π P j) (Q j) := by
  unfold Z
  rw [branch_sum]
  simp_rw [compose_weight, mul_sum]

/-- A lower bound shared by the children factors out once. -/
theorem compose_Z_lower {c : ℝ}
    (h : ∀ j, c ≤ Z b (reverse b π P j) (Q j)) :
    Z b π P * c ≤ Z b π (compose P Q) := by
  rw [compose_Z]
  change (∑ j, weight b π P j) * c ≤ _
  rw [sum_mul]
  exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (weight_pos b π P j).le)

end Composition

section Minimum

variable [Nonempty I]

/-- Sum of the pointwise minima of the full word probabilities. -/
def commonMass (P : Channel I J) : ℝ :=
  ∑ j, univ.inf' univ_nonempty (fun i => (P i).mass j)

theorem card_pos (I : Type) [Fintype I] [Nonempty I] : 0 < (Fintype.card I : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

def uniform (I : Type) [Fintype I] [Nonempty I] : Law I where
  mass _ := (Fintype.card I : ℝ)⁻¹
  pos _ := inv_pos.mpr (card_pos I)
  total := by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel (card_pos I).ne']

variable {b}

/-- If all prior atoms are at least 1/c, one global factor suffices. -/
theorem scaled_Z_le_common (hb : 0 < b) {c : ℝ} (hc : 0 < c)
    (hπ : ∀ i, 1 ≤ c * π.mass i) :
    c ^ (-b⁻¹) * Z b π P ≤ commonMass P := by
  unfold Z commonMass
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  apply le_inf'
  intro i hi
  have hx := (P i).pos j
  have hy := Real.rpow_pos_of_pos hx (-b)
  have hterm : π.mass i * (P i).mass j ^ (-b) ≤ H b π P j :=
    single_le_sum (f := fun k => π.mass k * (P k).mass j ^ (-b))
      (fun k _ => (mul_pos (π.pos k) (Real.rpow_pos_of_pos ((P k).pos j) _)).le) hi
  have hsum : (P i).mass j ^ (-b) ≤ c * H b π P j := by
    calc
      _ = 1 * (P i).mass j ^ (-b) := (one_mul _).symm
      _ ≤ c * π.mass i * (P i).mass j ^ (-b) := mul_le_mul_of_nonneg_right (hπ i) hy.le
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hterm hc.le
  unfold weight
  rw [← Real.mul_rpow hc.le (H_pos b π P j).le]
  exact (Real.rpow_le_rpow_of_nonpos hy hsum
    (neg_nonpos.mpr (inv_pos.mpr hb).le)).trans_eq (cancel_powers hx hb)

theorem uniform_Z_le_common (hb : 0 < b) :
    (Fintype.card I : ℝ) ^ (-b⁻¹) * Z b (uniform I) P ≤ commonMass P := by
  apply scaled_Z_le_common _ P hb (card_pos I)
  intro _
  exact (mul_inv_cancel (card_pos I).ne').ge

end Minimum

section Local

/-- Attainable Z values with exactly r output letters and unrestricted
finite hidden alphabet. The bound is on all ordered cross ratios. -/
def values (r : ℕ) (D b : ℝ) : Set ℝ :=
  {z | ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (p : Law X) (Q : Channel X Y),
    Fintype.card Y = r ∧ Bounded (Real.exp D) Q ∧ Z b p Q = z}

/-- The actual one-step infimum. No closed form is built into this definition. -/
def oneStep (r : ℕ) (D b : ℝ) : ℝ := sInf (values r D b)

theorem value_pos {r : ℕ} {D b z : ℝ} (hz : z ∈ values r D b) : 0 < z := by
  obtain ⟨_, _, _, _, p, Q, _, _, rfl⟩ := hz
  exact Z_pos _ p Q

theorem oneStep_nonneg (r : ℕ) (D b : ℝ) : 0 ≤ oneStep r D b :=
  Real.sInf_nonneg _ (fun _ hz => (value_pos hz).le)

theorem oneStep_le_Z {D : ℝ} (h : Bounded (Real.exp D) P) :
    oneStep (Fintype.card J) D b ≤ Z b π P :=
  csInf_le (s := values (Fintype.card J) D b) ⟨0, fun _ hz => (value_pos hz).le⟩
    ⟨I, J, inferInstance, inferInstance, π, P, rfl, h, rfl⟩

/-- Row normalization turns a cross-ratio bound into a coordinate bound. -/
theorem row_compare {R : ℝ} (h : Bounded R P) (i k : I) (j : J) :
    (P i).mass j ≤ R * (P k).mass j := by
  have ht : ∀ l, (P i).mass j * (P k).mass l ≤ R * (P k).mass j * (P i).mass l := by
    intro l
    rw [mul_assoc, mul_comm ((P k).mass j)]
    exact (div_le_iff (mul_pos ((P i).pos l) ((P k).pos j))).mp (h i k j l)
  have hs := sum_le_sum (s := univ) (fun l _ => ht l)
  rw [← mul_sum, ← mul_sum, (P k).total, (P i).total, mul_one, mul_one] at hs
  exact hs

variable {b}

/-- A direct, coarse positive lower bound to check nonvacuity of the infimum. -/
theorem exp_lower_Z (hb : 0 < b) {D : ℝ} (h : Bounded (Real.exp D) P) :
    Real.exp (-D) ≤ Z b π P := by
  let k := π.nonempty.some
  have hR := Real.exp_pos D
  calc
    _ = ∑ j, (P k).mass j / Real.exp D := by
      rw [← sum_div, (P k).total, one_div, Real.exp_neg]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      have hx := div_pos ((P k).pos j) hR
      have hH : H b π P j ≤ ((P k).mass j / Real.exp D) ^ (-b) := by
        calc
          _ ≤ ∑ i, π.mass i * ((P k).mass j / Real.exp D) ^ (-b) := by
            apply sum_le_sum
            intro i _
            apply mul_le_mul_of_nonneg_left _ (π.pos i).le
            apply Real.rpow_le_rpow_of_nonpos hx _ (neg_nonpos.mpr hb.le)
            rw [div_le_iff hR, mul_comm]
            exact row_compare P h k i j
          _ = _ := by rw [← sum_mul, π.total, one_mul]
      exact (cancel_powers hx hb).symm.trans_le
        (Real.rpow_le_rpow_of_nonpos (H_pos b π P j) hH (neg_nonpos.mpr (inv_pos.mpr hb).le))

theorem exp_lower_oneStep {r : ℕ} {D : ℝ} (hb : 0 < b) (hne : (values r D b).Nonempty) :
    Real.exp (-D) ≤ oneStep r D b := by
  apply le_csInf hne
  rintro _ ⟨_, _, _, _, p, Q, _, h, rfl⟩
  exact exp_lower_Z p Q hb h

/-- The alphabet reduction uses the reciprocal-order problem when the number
of hidden inputs is smaller. A pair (V,D) describes a level of the tree. -/
def factor (n : ℕ) (b : ℝ) (s : ℕ × ℝ) : ℝ :=
  if s.1 ≤ n then oneStep s.1 s.2 b
  else oneStep n (b * s.2) b⁻¹ ^ b⁻¹

theorem factor_nonneg (n : ℕ) (b : ℝ) (s : ℕ × ℝ) : 0 ≤ factor n b s := by
  unfold factor
  split
  · exact oneStep_nonneg _ _ _
  · exact Real.rpow_nonneg (oneStep_nonneg _ _ _) _

theorem factor_le_Z (hb : 0 < b) {D : ℝ} (h : Bounded (Real.exp D) P) :
    factor (Fintype.card I) b (Fintype.card J, D) ≤ Z b π P := by
  unfold factor
  split
  · exact oneStep_le_Z b π P h
  · have hf := (reverse_diameter_iff π P hb D).mpr h
    have hs := oneStep_le_Z b⁻¹ (prior b π P) (reverse b π P) hf
    rw [swap_Z π P hb] at hs
    exact (Real.rpow_le_rpow (oneStep_nonneg _ _ _) hs (inv_pos.mpr hb).le).trans_eq
      (Real.rpow_rpow_inv (Z_pos b π P).le hb.ne')

end Local

section Iteration

/-- A finite reply with a common schedule of alphabet sizes and diameter
budgets. Both the row probabilities and the types of suffixes may vary by
prefix. The unique empty suffix is represented by Unit. -/
inductive Reply {I : Type} :
    {W : Type} → [Fintype W] → Channel I W → List (ℕ × ℝ) → Prop where
  | stop : Reply (fun _ : I => uniform Unit) []
  | step {J : Type} [Fintype J] {K : J → Type} [∀ j, Fintype (K j)]
      (P : Channel I J) (Q : ∀ j, Channel I (K j))
      {D : ℝ} {tail : List (ℕ × ℝ)}
      (bound : Bounded (Real.exp D) P) (children : ∀ j, Reply (Q j) tail) :
      Reply (compose P Q) ((Fintype.card J, D) :: tail)

theorem stop_Z : Z b π (fun _ : I => uniform Unit) = 1 := by
  simp [Z, weight, H, uniform, π.total]

variable {b} {W : Type} [Fintype W] {T : Channel I W} {levels : List (ℕ × ℝ)}

/-- Generic composition rule for a nonnegative local lower bound. Only
levels that occur in the schedule need to be checked. -/
theorem reply_Z_of (b : ℝ) (tree : Reply T levels) (f : ℕ × ℝ → ℝ)
    (hf : ∀ s, 0 ≤ f s)
    (check : ∀ {Y : Type} [Fintype Y] (p : Law I) (Q : Channel I Y) (D : ℝ),
      (Fintype.card Y, D) ∈ levels → Bounded (Real.exp D) Q →
      f (Fintype.card Y, D) ≤ Z b p Q) :
    (levels.map f).prod ≤ Z b π T := by
  induction tree generalizing π with
  | stop => rw [List.map_nil, List.prod_nil, stop_Z]
  | @step J _ K _ P Q D tail bound children ih =>
    rw [List.map_cons, List.prod_cons]
    have ht : 0 ≤ (tail.map f).prod := by
      clear children check ih
      induction tail with
      | nil => exact zero_le_one
      | cons s _ hind =>
        rw [List.map_cons, List.prod_cons]
        exact mul_nonneg (hf s) hind
    have hP := check π P D (List.mem_cons_self _ _) bound
    refine (mul_le_mul_of_nonneg_right hP ht).trans (compose_Z_lower b π P Q ?_)
    intro j
    apply ih j (reverse b π P j)
    intro Y _ p R d hd
    exact check p R d (List.mem_cons_of_mem _ hd)

/-- Iteration for an arbitrary initial prior with the actual one-step infima. -/
theorem reply_Z (hb : 0 < b) (tree : Reply T levels) :
    (levels.map (factor (Fintype.card I) b)).prod ≤ Z b π T := by
  apply reply_Z_of π b tree _ (factor_nonneg _ _)
  intro Y _ p Q _ _ h
  exact factor_le_Z p Q hb h

/-- Structural form of (6). The cost of the shared index is paid once. -/
theorem reply_common [Nonempty I] (hb : 0 < b) (tree : Reply T levels) :
    (Fintype.card I : ℝ) ^ (-b⁻¹) * (levels.map (factor (Fintype.card I) b)).prod ≤
      commonMass T :=
  (mul_le_mul_of_nonneg_left (reply_Z (uniform I) hb tree)
    (Real.rpow_pos_of_pos (card_pos I) _).le).trans (uniform_Z_le_common T hb)

end Iteration

section Moments

/-- The local moment in reverse.md (1). The center may have zero entries. -/
def moment (b : ℝ) (q : J → ℝ) (row : Law J) : ℝ :=
  ∑ j, q j ^ (1 + b) * row.mass j ^ (-b)

variable {b}

theorem prior_power (hb : 0 < b) (j : J) :
    (prior b π P).mass j ^ (-b) = H b π P j * Z b π P ^ b := by
  rw [prior_mass, Real.div_rpow (weight_pos b π P j).le (Z_pos b π P).le,
    Real.rpow_neg (Z_pos b π P).le, div_inv_eq_mul]
  unfold weight
  rw [← Real.rpow_mul (H_pos b π P j).le, neg_mul_neg, inv_mul_cancel hb.ne',
    Real.rpow_one]

private theorem perspective {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (b : ℝ) :
    p * (x / p) ^ (1 + b) = p ^ (-b) * x ^ (1 + b) := by
  rw [Real.div_rpow hx hp.le, Real.rpow_add hp, Real.rpow_one, mul_comm p (p ^ b),
    div_mul_eq_div_div, mul_div_cancel₀ _ hp.ne', Real.rpow_neg hp.le, div_eq_mul_inv,
    mul_comm]

/-- Jensen at p_j = H_j^(-1/b) / Z, followed by exchange of the finite sums.
No optimization or existence of a good center is required. -/
theorem moment_lower (hb : 0 < b) (q : J → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hq1 : ∑ j, q j = 1) :
    Z b π P ^ (-b) ≤ ∑ i, π.mass i * moment b q (P i) := by
  let p := prior b π P
  have hm : ∑ j, p.mass j * (q j / p.mass j) = 1 := by
    simp_rw [fun j => mul_div_cancel₀ (q j) (p.pos j).ne']
    exact hq1
  have hj := (convexOn_rpow (show (1 : ℝ) ≤ 1 + b from le_add_of_nonneg_right hb.le)).map_sum_le
    (p := fun j => q j / p.mass j) (fun j _ => (p.pos j).le) p.total
    (fun j _ => div_nonneg (hq j) (p.pos j).le)
  simp only [smul_eq_mul, hm, Real.one_rpow] at hj
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (Z_pos b π P) b)
  rw [Real.rpow_neg (Z_pos b π P).le,
    mul_inv_cancel (Real.rpow_pos_of_pos (Z_pos b π P) b).ne']
  refine hj.trans_eq ?_
  simp only [moment, mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_congr rfl
  intro j _
  rw [perspective (p.pos j) (hq j)]
  dsimp only [p]
  rw [prior_power π P hb, H, sum_mul, sum_mul]
  apply sum_congr rfl
  intro i _
  ring

end Moments

section Grid

/-- The sinh expression of reverse.md, with its continuous value at zero. -/
def A (r : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.sinh (t / 2) / ((r : ℝ) * Real.sinh (t / (2 * (r : ℝ))))

private theorem sinh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self hx))) zero_le_two

theorem A_nonneg (r : ℕ) (t : ℝ) : 0 ≤ A r t := by
  unfold A
  split
  · exact zero_le_one
  · have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hs : ∀ x : ℝ, 0 ≤ x →
        0 ≤ Real.sinh (x / 2) / ((r : ℝ) * Real.sinh (x / (2 * (r : ℝ)))) :=
      fun _ hx => div_nonneg (sinh_nonneg (div_nonneg hx zero_le_two))
        (mul_nonneg hr (sinh_nonneg (div_nonneg hx (mul_nonneg zero_le_two hr))))
    rcases le_total 0 t with ht | ht
    · exact hs t ht
    · simpa only [neg_div, Real.sinh_neg, mul_neg, div_neg, neg_neg] using
        hs (-t) (neg_nonneg.mpr ht)

/-- The proposed local factor. Its optimality is not assumed. -/
def L (r : ℕ) (D b : ℝ) : ℝ := (A r D)⁻¹ * A r (b * D) ^ (-b⁻¹)

theorem L_nonneg (r : ℕ) (D b : ℝ) : 0 ≤ L r D b :=
  mul_nonneg (inv_nonneg.mpr (A_nonneg _ _)) (Real.rpow_nonneg (A_nonneg _ _) _)

variable {b}

theorem L_power (r : ℕ) (D : ℝ) (hb : 0 < b) :
    L r D b ^ (-b) = A r D ^ b * A r (b * D) := by
  rw [L, Real.mul_rpow (inv_nonneg.mpr (A_nonneg _ _)) (Real.rpow_nonneg (A_nonneg _ _) _),
    Real.inv_rpow (A_nonneg _ _), Real.rpow_neg (A_nonneg _ _), inv_inv,
    ← Real.rpow_mul (A_nonneg _ _), neg_mul_neg, inv_mul_cancel hb.ne', Real.rpow_one]

theorem L_swap (r : ℕ) (D : ℝ) (hb : 0 < b) :
    L r (b * D) b⁻¹ = L r D b ^ b := by
  unfold L
  rw [inv_mul_cancel_left₀ hb.ne', inv_inv,
    Real.mul_rpow (inv_nonneg.mpr (A_nonneg _ _)) (Real.rpow_nonneg (A_nonneg _ _) _),
    Real.inv_rpow (A_nonneg _ _), ← Real.rpow_mul (A_nonneg _ _), neg_mul,
    inv_mul_cancel hb.ne', Real.rpow_neg_one, Real.rpow_neg (A_nonneg _ _), mul_comm]

/-- If Z falls below L then *every* probability vector violates the proposed
moment cap in some row, including vectors on the boundary of the simplex. -/
theorem moment_failure (hb : 0 < b) {D : ℝ}
    (hz : Z b π P < L (Fintype.card J) D b)
    (q : J → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) :
    ∃ i, A (Fintype.card J) D ^ b * A (Fintype.card J) (b * D) < moment b q (P i) := by
  have hlt := Real.rpow_lt_rpow_of_neg (Z_pos b π P) hz (neg_lt_zero.mpr hb)
  rw [L_power _ _ hb] at hlt
  by_contra h
  apply (hlt.trans_le (moment_lower π P hb q hq hq1)).not_le
  calc
    _ ≤ ∑ i, π.mass i * (A (Fintype.card J) D ^ b * A (Fintype.card J) (b * D)) :=
      sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (le_of_not_gt (fun hi => h ⟨i, hi⟩)) (π.pos i).le)
    _ = _ := by rw [← sum_mul, π.total, one_mul]

end Grid

section Reduction

/-- The factor on the right of (6). -/
def proposed (n : ℕ) (b : ℝ) (s : ℕ × ℝ) : ℝ := L (min n s.1) s.2 b

/-- A witness against both the one-step power-mean bound (4) and the
existence of a center in (1), with the exact two alphabet sizes. -/
def Violation (m r : ℕ) (D b : ℝ) : Prop :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (p : Law X) (Q : Channel X Y),
    Fintype.card X = m ∧ Fintype.card Y = r ∧ Bounded (Real.exp D) Q ∧
    Z b p Q < L r D b ∧
    ∀ q : Y → ℝ, (∀ j, 0 ≤ q j) → ∑ j, q j = 1 →
      ∃ i, A r D ^ b * A r (b * D) < moment b q (Q i)

/-- Which local problem must fail at a level of the reply. -/
def violationAt (n : ℕ) (b : ℝ) (s : ℕ × ℝ) : Prop :=
  if s.1 ≤ n then Violation n s.1 s.2 b else Violation s.1 n (b * s.2) b⁻¹

variable {b}

theorem local_violation (hb : 0 < b) {D : ℝ} (hd : Bounded (Real.exp D) P)
    (hz : Z b π P < L (Fintype.card J) D b) :
    Violation (Fintype.card I) (Fintype.card J) D b :=
  ⟨I, J, inferInstance, inferInstance, π, P, rfl, rfl, hd, hz, moment_failure π P hb hz⟩

theorem oriented_violation (hb : 0 < b) {D : ℝ} (hd : Bounded (Real.exp D) P)
    (hz : Z b π P < proposed (Fintype.card I) b (Fintype.card J, D)) :
    violationAt (Fintype.card I) b (Fintype.card J, D) := by
  change Z b π P < L (min (Fintype.card I) (Fintype.card J)) D b at hz
  unfold violationAt
  split
  · next h =>
      rw [min_eq_right h] at hz
      exact local_violation π P hb hd hz
  · next h =>
      rw [min_eq_left (le_of_not_ge h)] at hz
      apply local_violation (prior b π P) (reverse b π P) (inv_pos.mpr hb)
        ((reverse_diameter_iff π P hb D).mpr hd)
      rw [swap_Z π P hb, L_swap _ _ hb]
      exact Real.rpow_lt_rpow (Z_pos b π P).le hz hb

/-- A channel of diameter zero has identical rows. -/
theorem zero_width_Z (hb : 0 < b) (h : Bounded (Real.exp 0) P) : Z b π P = 1 := by
  rw [Real.exp_zero] at h
  have he : ∀ i k j, (P i).mass j = (P k).mass j := by
    intro i k j
    exact le_antisymm (by simpa using row_compare P h i k j)
      (by simpa using row_compare P h k i j)
  let k := π.nonempty.some
  refine Eq.trans ?_ (P k).total
  apply sum_congr rfl
  intro j _
  unfold weight H
  simp_rw [fun i => he i k j]
  rw [← sum_mul, π.total, one_mul, cancel_powers ((P k).pos j) hb]

theorem A_one (t : ℝ) : A 1 t = 1 := by
  unfold A
  split
  · rfl
  · next ht =>
      rw [Nat.cast_one, mul_one, one_mul]
      apply div_self
      rw [Real.sinh_eq]
      apply div_ne_zero _ two_ne_zero
      apply sub_ne_zero.mpr
      intro h
      apply ht
      calc
        t = t / 2 + t / 2 := by ring
        _ = 0 := eq_neg_iff_add_eq_zero.mp (Real.exp_injective h)

private theorem ratio_diag (i k : I) (j : J) : ratio P i k j j = 1 :=
  div_self (mul_pos ((P i).pos j) ((P k).pos j)).ne'

/-- A failure must be in the stated domain of (1), even if the original
reply allows a singleton alphabet or a zero budget. -/
theorem Violation.interior {m r : ℕ} {D : ℝ} (hb : 0 < b) (bad : Violation m r D b) :
    2 ≤ r ∧ 0 < D := by
  obtain ⟨X, Y, _, _, p, Q, _, rfl, hd, hz, _⟩ := bad
  let i := p.nonempty.some
  letI : Nonempty Y := (Q i).nonempty
  constructor
  · by_contra hn
    have hc : Fintype.card Y = 1 :=
      le_antisymm (Nat.le_of_lt_succ (not_le.mp hn)) Fintype.card_pos
    have h0 : Bounded (Real.exp 0) Q := by
      intro a c j l
      rw [Fintype.card_le_one_iff.mp hc.le j l, ratio_diag, Real.exp_zero]
    rw [zero_width_Z p Q hb h0, hc, L, A_one, A_one, inv_one, Real.one_rpow, one_mul] at hz
    exact lt_irrefl _ hz
  · let j := (Q i).nonempty.some
    have hd' := hd i i j j
    rw [ratio_diag, Real.one_le_exp_iff] at hd'
    apply lt_of_le_of_ne hd'
    rintro rfl
    rw [zero_width_Z p Q hb hd] at hz
    simp [L, A] at hz

/-- A counterexample to the explicit (6) forces a counterexample to (1)
at one of its levels. Neither (1) nor (4) is a hypothesis. -/
theorem equation_six_failure [Nonempty I] {W : Type} [Fintype W]
    {T : Channel I W} {levels : List (ℕ × ℝ)} (hb : 0 < b) (tree : Reply T levels)
    (failure : commonMass T <
      (Fintype.card I : ℝ) ^ (-b⁻¹) * (levels.map (proposed (Fintype.card I) b)).prod) :
    ∃ s ∈ levels, violationAt (Fintype.card I) b s := by
  by_contra h
  apply failure.not_le
  refine le_trans ?_ (uniform_Z_le_common T hb)
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos (card_pos I) _).le
  apply reply_Z_of (uniform I) b tree _ (fun _ => L_nonneg _ _ _)
  intro Y _ p Q D hs hd
  exact le_of_not_gt (fun hz => h ⟨_, hs, oriented_violation p Q hb hd hz⟩)

end Reduction

namespace FrozenPrior

/-- A binary distribution with mass x/8 on false. -/
def coin (x : ℝ) (hx : 0 < x) (hx' : x < 8) : Law Bool where
  mass j := if j then (8 - x) / 8 else x / 8
  pos j := by
    cases j
    · exact div_pos hx (by norm_num)
    · exact div_pos (sub_pos.mpr hx') (by norm_num)
  total := by
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    ring

def root : Channel Bool Bool := fun i =>
  if i then coin 5 (by norm_num) (by norm_num) else coin 3 (by norm_num) (by norm_num)

def nextRow (j : Bool) : Channel Bool Bool := fun i =>
  if i = j then coin 3 (by norm_num) (by norm_num) else coin 7 (by norm_num) (by norm_num)

/-- An exact counterexample to freezing the prior at both children.
The first equality evaluates Z directly on the four complete words. -/
theorem overestimate :
    Z 1 (uniform Bool) (compose (K := fun _ => Bool) root nextRow) = 15 / 22 ∧
    (∑ j, weight 1 (uniform Bool) root j * Z 1 (uniform Bool) (nextRow j)) = 11 / 16 ∧
    (11 : ℝ) / 16 - 15 / 22 = 1 / 176 := by
  constructor
  · unfold Z
    rw [branch_sum]
    norm_num [Fintype.sum_bool, weight, H, uniform, compose_mass, root, nextRow, coin,
      Real.rpow_neg_one]
  · norm_num [Fintype.sum_bool, Z, weight, H, uniform, root, nextRow, coin, Real.rpow_neg_one]

end FrozenPrior

/- Kernel dependency audit for the main results. -/
#print axioms reverse_laws
#print axioms prior_law
#print axioms swap_H
#print axioms swap_Z
#print axioms reverse_ratio
#print axioms reverse_bounded_iff
#print axioms reverse_diameter_iff
#print axioms compose_H
#print axioms compose_Z
#print axioms scaled_Z_le_common
#print axioms uniform_Z_le_common
#print axioms exp_lower_oneStep
#print axioms factor_le_Z
#print axioms reply_Z_of
#print axioms reply_Z
#print axioms reply_common
#print axioms moment_lower
#print axioms L_swap
#print axioms oriented_violation
#print axioms Violation.interior
#print axioms equation_six_failure
#print axioms FrozenPrior.overestimate

end ReverseGrid
end
