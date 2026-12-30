import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact prices on the linear probe grid

The parameter of the construction is a natural number. A label `i : Fin r`
represents the paper's index `idx i = i.val + 1`. All score values, weights
and expectations are real. A finite index n denotes the ratio 2^(-n).
-/

noncomputable section
namespace QASmall

open Finset

variable {r : ℕ}

def M (r : ℕ) : ℕ := 16 * r
def e : ℝ := 1 / 64
def d (r : ℕ) : ℝ := 1 / (4 * (r : ℝ))
def α (r : ℕ) : ℝ := e * d r / (M r : ℝ)
def q (r : ℕ) : ℝ := α r / (1 + α r)

def idx (i : Fin r) : ℕ := i.val + 1
def a (i : Fin r) : ℕ := 2 * r + idx i
def k (j : Fin r) : ℕ := 8 * r - idx j

abbrev inA (r n : ℕ) := 2 * r < n ∧ n ≤ 3 * r
abbrev inK (r n : ℕ) := 7 * r ≤ n ∧ n < 8 * r
abbrev band (r n : ℕ) := 9 * r < n ∧ n < 11 * r ∧ n ≠ 10 * r

/-- Equation (1), with 3r + z = n - 7r in the punctured band. -/
def f (r n : ℕ) : ℝ :=
  if inA r n ∨ inK r n then 2
  else if band r n then
    4 + d r + (d r / (M r : ℝ)) * ((n : ℝ) - 7 * r + 2 * e)
  else 3

/-- The second argument is a one-based label. -/
def h (r j : ℕ) : ℝ := 2 + d r + d r * ((r - j : ℕ) : ℝ) / (M r : ℝ)

/-- Scores on the finite-index rays and on the ratio-zero ray ω. -/
structure Score where
  val : ℕ → ℝ
  pole : ℝ

/-- After the cutoff, the distance from the pole halves at every step. -/
def grid (m : ℕ) (b : ℕ → ℝ) (w : ℝ) : Score where
  val n := if n = 0 then 0
           else if n ≤ m then (n : ℝ) + e * b n
           else w + ((m : ℝ) + e * b m - w) * (1 / 2 : ℝ) ^ (n - m)
  pole := w

def H (r : ℕ) : Score := grid (M r) (f r) ((M r : ℝ) + 3 / 2)

def bU (i : Fin r) (n : ℕ) : ℝ :=
  if inA r n then 3 / 2
  else if inK r n then h r (8 * r - n) + d r * (H r).val (a i) / (M r : ℝ)
  else 5 / 2

def bV (j : Fin r) (n : ℕ) : ℝ :=
  if inA r n then (if n = a j then 3 / 2 else 2 + 2 * d r)
  else if inK r n then 3 / 2
  else 5 / 2

def U (i : Fin r) : Score :=
  grid (M r - a i) (bU i) ((H r).pole - (H r).val (a i))

def V (j : Fin r) : Score := grid (M r) (bV j) (H r).pole

/-- Translation of a score by a finite prefix, including the pole. -/
def gain (F : Score) (l : ℕ) : Score where
  val n := F.val (l + n) - F.val l
  pole := F.pole - F.val l

section Geometry

theorem a_mem (i : Fin r) : inA r (a i) := by
  unfold inA a idx
  omega

theorem k_mem (j : Fin r) : inK r (k j) := by
  unfold inK k idx
  omega

theorem sum_location (i j : Fin r) :
    a i + k j + idx j = 10 * r + idx i ∧
    9 * r < a i + k j ∧ a i + k j < 11 * r := by
  unfold a k idx
  omega

theorem diagonal_iff (i j : Fin r) : a i + k j = 10 * r ↔ i = j := by
  have hl := (sum_location i j).1
  unfold idx at hl
  omega

theorem band_iff (i j : Fin r) : band r (a i + k j) ↔ i ≠ j := by
  obtain ⟨_, h₁, h₂⟩ := sum_location i j
  simp only [band, h₁, h₂, true_and, ne_eq, diagonal_iff]

private theorem grid_val {m n : ℕ} (b : ℕ → ℝ) (w : ℝ) (hn : 0 < n) (hm : n ≤ m) :
    (grid m b w).val n = (n : ℝ) + e * b n := by
  simp only [grid, if_neg (Nat.ne_of_gt hn), if_pos hm]

theorem H_a (i : Fin r) : (H r).val (a i) = (a i : ℝ) + 2 * e := by
  have ha := a_mem i
  unfold H M
  rw [grid_val _ _ (by unfold inA at ha; omega) (by unfold inA at ha; omega)]
  rw [f, if_pos (Or.inl ha), mul_comm e]

theorem H_k (j : Fin r) : (H r).val (k j) = (k j : ℝ) + 2 * e := by
  have hk := k_mem j
  unfold H M
  rw [grid_val _ _ (by unfold inK at hk; omega) (by unfold inK at hk; omega)]
  rw [f, if_pos (Or.inr hk), mul_comm e]

theorem U_a (i t : Fin r) : (U i).val (a t) = (a t : ℝ) + e * (3 / 2) := by
  have hi := a_mem i
  have ht := a_mem t
  unfold inA at hi ht
  unfold U M
  rw [grid_val _ _ (by omega) (by omega), bU, if_pos (a_mem t)]

theorem U_k (i j : Fin r) :
    (U i).val (k j) = (k j : ℝ) + e * h r (idx j) + α r * (H r).val (a i) := by
  have ha := a_mem i
  have hk := k_mem j
  have hj : 8 * r - k j = idx j := by unfold k idx; omega
  unfold inA at ha
  unfold inK at hk
  have hn : ¬inA r (k j) := by unfold inA; omega
  unfold U
  rw [grid_val _ _ (by omega) (by unfold M; omega), bU, if_neg hn, if_pos (k_mem j), hj]
  unfold α
  ring

theorem V_a (j t : Fin r) :
    (V j).val (a t) = (a t : ℝ) + e * bV j (a t) := by
  have ht := a_mem t
  unfold inA at ht
  unfold V M
  rw [grid_val _ _ (by omega) (by omega)]

theorem V_k (t j : Fin r) : (V t).val (k j) = (k j : ℝ) + e * (3 / 2) := by
  have hk := k_mem j
  unfold inK at hk
  have hn : ¬inA r (k j) := by unfold inA; omega
  unfold V M
  rw [grid_val _ _ (by omega) (by omega), bV, if_neg hn, if_pos (k_mem j)]

/-- Equation (2), with both branches computed from the same grid. -/
theorem matrix (i j : Fin r) :
    (H r).val (a i + k j) - (H r).val (a i) =
      if i = j then (k j : ℝ) + e
      else (k j : ℝ) + e * h r (idx j) + α r * (H r).val (a i) := by
  obtain ⟨_, hlo, hhi⟩ := sum_location i j
  have hn : ¬(inA r (a i + k j) ∨ inK r (a i + k j)) := by
    unfold inA inK
    omega
  rw [H_a, H, grid_val _ _ (by omega) (by unfold M; omega), f, if_neg hn]
  simp only [band_iff]
  rw [Nat.cast_add]
  by_cases hij : i = j
  · rw [if_neg (not_not.mpr hij), if_pos hij]
    ring
  · rw [if_pos hij, if_neg hij]
    have hk : (k j : ℝ) = 7 * (r : ℝ) + ((r - idx j : ℕ) : ℝ) := by
      have he : k j = 7 * r + (r - idx j) := by unfold k idx; omega
      rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hk]
    unfold h α
    ring

end Geometry

section Weights

theorem e_pos : 0 < e := by norm_num [e]

theorem r_pos (hr : 3 ≤ r) : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)

theorem d_pos (hr : 3 ≤ r) : 0 < d r :=
  one_div_pos.mpr (mul_pos (by norm_num) (r_pos hr))

theorem M_pos (hr : 3 ≤ r) : 0 < (M r : ℝ) :=
  Nat.cast_pos.mpr (by unfold M; omega)

theorem alpha_pos (hr : 3 ≤ r) : 0 < α r :=
  div_pos (mul_pos e_pos (d_pos hr)) (M_pos hr)

theorem alpha_value (r : ℕ) : α r = 1 / (4096 * (r : ℝ)^2) := by
  simp only [α, e, d, M, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem q_value (hr : 3 ≤ r) : q r = 1 / (1 + 4096 * (r : ℝ)^2) := by
  have ht : 0 < 1 + α r := by linarith [alpha_pos hr]
  rw [q, div_eq_iff ht.ne', alpha_value]
  have hd : 0 < 1 + 4096 * (r : ℝ)^2 := by nlinarith [sq_nonneg (r : ℝ)]
  field_simp [(r_pos hr).ne', hd.ne']
  ring

theorem q_bounds (hr : 3 ≤ r) : 0 < q r ∧ q r < 1 := by
  have ha := alpha_pos hr
  have ht : 0 < 1 + α r := by linarith
  exact ⟨div_pos ha ht, (div_lt_one ht).mpr (by linarith)⟩

theorem h_gt_two (hr : 3 ≤ r) (j : Fin r) : 2 < h r (idx j) := by
  have hd := d_pos hr
  have hn := div_nonneg (mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) (r - idx j)))
    (M_pos hr).le
  unfold h
  linarith

theorem H_a_pos (i : Fin r) : 0 < (H r).val (a i) := by
  rw [H_a]
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (mul_pos (by norm_num) e_pos)

/-- The unique solution to the balance equation for the two rays. -/
theorem balance_iff (hr : 3 ≤ r) (t : ℝ) :
    (1 - t) * α r = t ↔ t = q r := by
  have ht : 0 < 1 + α r := by linarith [alpha_pos hr]
  rw [q, eq_div_iff ht.ne']
  constructor <;> intro h <;> linarith only [h]

theorem balance (hr : 3 ≤ r) : (1 - q r) * α r = q r :=
  (balance_iff hr _).mpr rfl

def mix (t x w : ℝ) : ℝ := (1 - t) * x + t * w

theorem cancellation (hr : 3 ≤ r) (x w y : ℝ) :
    mix (q r) (x + α r * y) (w - y) = mix (q r) x w := by
  unfold mix
  rw [mul_add, ← mul_assoc (1 - q r) (α r), balance hr]
  ring

/-- A nonzero displacement makes the revelation weight identifiable. -/
theorem cancellation_iff (hr : 3 ≤ r) (t x w y : ℝ) (hy : y ≠ 0) :
    mix t (x + α r * y) (w - y) = mix t x w ↔ t = q r := by
  rw [← balance_iff hr t, ← sub_eq_zero, ← sub_eq_zero (a := (1 - t) * α r)]
  have he : mix t (x + α r * y) (w - y) - mix t x w =
      ((1 - t) * α r - t) * y := by unfold mix; ring
  rw [he, mul_eq_zero, or_iff_left hy]

end Weights

/-- The score family used for the price functional. -/
def family (r : ℕ) : Set Score :=
  {F | F = H r ∨ (∃ i : Fin r, F = U i) ∨ (∃ j : Fin r, F = V j)}

def P (r : ℕ) (offer : Score → ℝ) : ℝ := sSup (offer '' family r)

private theorem price_of {offer : Score → ℝ} {p : ℝ}
    (hatt : ∃ F ∈ family r, offer F = p)
    (hh : offer (H r) ≤ p) (hu : ∀ i : Fin r, offer (U i) ≤ p)
    (hv : ∀ j : Fin r, offer (V j) ≤ p) : P r offer = p := by
  apply IsGreatest.csSup_eq
  refine ⟨hatt, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  rcases hF with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact hh
  · exact hu i
  · exact hv j

section SecondOffer

def J (j : Fin r) (F : Score) : ℝ := mix (q r) (F.val (k j)) F.pole

def ask (j : Fin r) : ℝ :=
  mix (q r) ((k j : ℝ) + e * h r (idx j)) (H r).pole

/-- Every U row attains the same price, even on the diagonal. -/
theorem J_U (hr : 3 ≤ r) (i j : Fin r) : J j (U i) = ask j := by
  rw [J, U_k]
  exact cancellation hr _ _ _

private theorem below_ask (hr : 3 ≤ r) (j : Fin r) (b : ℝ) (hb : b ≤ 2) :
    mix (q r) ((k j : ℝ) + e * b) (H r).pole < ask j := by
  unfold ask mix
  have he := mul_lt_mul_of_pos_left (lt_of_le_of_lt hb (h_gt_two hr j)) e_pos
  exact add_lt_add_right
    (mul_lt_mul_of_pos_left (add_lt_add_left he _) (sub_pos.mpr (q_bounds hr).2)) _

theorem J_H_lt (hr : 3 ≤ r) (j : Fin r) : J j (H r) < ask j := by
  rw [J, H_k, mul_comm 2 e]
  exact below_ask hr j 2 le_rfl

theorem J_V_lt (hr : 3 ≤ r) (t j : Fin r) : J j (V t) < ask j := by
  rw [J, V_k]
  exact below_ask hr j (3 / 2) (by norm_num)

theorem P_J (hr : 3 ≤ r) (j : Fin r) : P r (J j) = ask j := by
  apply price_of ⟨U j, Or.inr (Or.inl ⟨j, rfl⟩), J_U hr j j⟩ (J_H_lt hr j).le
  · exact fun i => (J_U hr i j).le
  · exact fun t => (J_V_lt hr t j).le

/-- The exact shortfall of the diagonal purchase. -/
def loss (i : Fin r) : ℝ :=
  (1 - q r) * (e * (h r (idx i) - 1) + α r * (H r).val (a i))

theorem loss_pos (hr : 3 ≤ r) (i : Fin r) : 0 < loss i := by
  have ht : 0 < h r (idx i) - 1 := by linarith [h_gt_two hr i]
  exact mul_pos (sub_pos.mpr (q_bounds hr).2)
    (add_pos (mul_pos e_pos ht) (mul_pos (alpha_pos hr) (H_a_pos i)))

/-- The pole terms agree with U_i. Only the finite letter can leave slack. -/
theorem J_gap (hr : 3 ≤ r) (i j : Fin r) :
    P r (J j) - J j (gain (H r) (a i)) = if i = j then loss i else 0 := by
  rw [P_J hr, ← J_U hr i j, J, J, U_k]
  change mix _ _ ((H r).pole - (H r).val (a i)) -
    mix _ ((H r).val (a i + k j) - (H r).val (a i)) ((H r).pole - (H r).val (a i)) = _
  rw [matrix]
  by_cases he : i = j
  · subst j
    rw [if_pos rfl, if_pos rfl]
    unfold loss mix
    ring
  · rw [if_neg he, if_neg he, sub_self]

theorem J_diagonal_lt (hr : 3 ≤ r) (i : Fin r) :
    J i (gain (H r) (a i)) < P r (J i) := by
  rw [← sub_pos, J_gap hr, if_pos rfl]
  exact loss_pos hr i

theorem J_tight_iff (hr : 3 ≤ r) (i j : Fin r) :
    J j (gain (H r) (a i)) = P r (J j) ↔ i ≠ j := by
  rw [eq_comm, ← sub_eq_zero, J_gap hr]
  by_cases he : i = j <;> simp [he, (loss_pos hr j).ne']

end SecondOffer

section FirstOffer

/-- Uniform positive-row mean on the r labelled first replies. -/
def mean (x : Fin r → ℝ) : ℝ := (∑ i, x i) / (r : ℝ)

def I (r : ℕ) (F : Score) : ℝ := mean (fun i : Fin r => F.val (a i))

def center (r : ℕ) : ℝ := mean (fun i : Fin r => (a i : ℝ))

theorem mean_const (hr : 3 ≤ r) (x : ℝ) : mean (fun _ : Fin r => x) = x := by
  simp only [mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (div_eq_iff (r_pos hr).ne').mpr (mul_comm _ _)

theorem mean_affine (x y : Fin r → ℝ) (t : ℝ) :
    mean (fun i => x i + t * y i) = mean x + t * mean y := by
  unfold mean
  rw [sum_add_distrib, ← mul_sum]
  ring

/-- Count the single exceptional term by summing an indicator. -/
theorem V_coeff_sum (j : Fin r) :
    ∑ i : Fin r, bV j (a i) = ((r : ℝ) - 1) * (2 + 2 * d r) + 3 / 2 := by
  let B := 2 + 2 * d r
  have he (i : Fin r) :
      bV j (a i) = B - (if i = j then B - 3 / 2 else 0) := by
    rw [bV, if_pos (a_mem i)]
    have ha : a i = a j ↔ i = j := by unfold a idx; omega
    by_cases hij : i = j
    · rw [if_pos (ha.mpr hij), if_pos hij]
      ring
    · rw [if_neg (mt ha.mp hij), if_neg hij, sub_zero]
  simp only [he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, if_true]
  ring

theorem V_coeff_gap (hr : 3 ≤ r) (j : Fin r) :
    2 - mean (fun i : Fin r => bV j (a i)) = 1 / (2 * (r : ℝ)^2) := by
  rw [mean, V_coeff_sum]
  unfold d
  field_simp [(r_pos hr).ne']
  ring

theorem V_coeff_lt (hr : 3 ≤ r) (j : Fin r) :
    mean (fun i : Fin r => bV j (a i)) < 2 := by
  rw [← sub_pos, V_coeff_gap hr]
  exact one_div_pos.mpr (mul_pos (by norm_num) (pow_pos (r_pos hr) 2))

theorem I_H (hr : 3 ≤ r) : I r (H r) = center r + e * 2 := by
  unfold I center
  simp only [H_a, mul_comm 2 e]
  rw [mean_affine (fun i : Fin r => (a i : ℝ)) (fun _ => 2) e, mean_const hr]

theorem I_U (hr : 3 ≤ r) (i : Fin r) : I r (U i) = center r + e * (3 / 2) := by
  unfold I center
  simp only [U_a]
  rw [mean_affine (fun t : Fin r => (a t : ℝ)) (fun _ => 3 / 2) e, mean_const hr]

theorem I_V (j : Fin r) :
    I r (V j) = center r + e * mean (fun i : Fin r => bV j (a i)) := by
  unfold I center
  simp only [V_a]
  exact mean_affine _ _ _

theorem I_U_lt (hr : 3 ≤ r) (i : Fin r) : I r (U i) < I r (H r) := by
  rw [I_U hr, I_H hr]
  linarith only [e_pos]

theorem I_V_gap (hr : 3 ≤ r) (j : Fin r) :
    I r (H r) - I r (V j) = 1 / (128 * (r : ℝ)^2) := by
  rw [I_H hr, I_V, add_sub_add_left_eq_sub, ← mul_sub, V_coeff_gap hr]
  unfold e
  ring

theorem I_V_lt (hr : 3 ≤ r) (j : Fin r) : I r (V j) < I r (H r) := by
  rw [← sub_pos, I_V_gap hr]
  exact one_div_pos.mpr (mul_pos (by norm_num) (pow_pos (r_pos hr) 2))

theorem P_I (hr : 3 ≤ r) : P r (I r) = I r (H r) := by
  apply price_of ⟨H r, Or.inl rfl, rfl⟩ le_rfl
  · exact fun i => (I_U_lt hr i).le
  · exact fun j => (I_V_lt hr j).le

private theorem sum_successors (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem P_I_value (hr : 3 ≤ r) : P r (I r) = (5 * (r : ℝ) + 1) / 2 + 1 / 32 := by
  have hs : ∑ i : Fin r, ((i.val : ℝ) + 1) = (r : ℝ) * (r + 1) / 2 :=
    (Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) + 1) r).trans (sum_successors r)
  rw [P_I hr, I_H hr]
  simp only [center, mean, a, idx, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
    sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs ⊢
  rw [hs]
  unfold e
  field_simp [(r_pos hr).ne']
  ring

end FirstOffer

section FiniteSums

/-- Weights are allowed to carry an arbitrary common scale. -/
def bundle (w : Fin r → ℝ) (F : Score) : ℝ := ∑ j, w j * J j F

theorem bundle_U (hr : 3 ≤ r) (w : Fin r → ℝ) (i : Fin r) :
    bundle w (U i) = ∑ j, w j * P r (J j) := by
  simp only [bundle, J_U hr, P_J hr]

/-- A common maximizing row gives additivity on this cone of offers. -/
theorem P_bundle (hr : 3 ≤ r) (w : Fin r → ℝ) (hw : ∀ j, 0 ≤ w j) :
    P r (bundle w) = ∑ j, w j * P r (J j) := by
  let i : Fin r := ⟨0, by omega⟩
  apply price_of ⟨U i, Or.inr (Or.inl ⟨i, rfl⟩), bundle_U hr w i⟩
  · simp only [bundle, P_J hr]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (J_H_lt hr j).le (hw j)
  · exact fun t => (bundle_U hr w t).le
  · intro t
    simp only [bundle, P_J hr]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (J_V_lt hr t j).le (hw j)

theorem bundle_gap (hr : 3 ≤ r) (w : Fin r → ℝ) (hw : ∀ j, 0 ≤ w j) (i : Fin r) :
    P r (bundle w) - bundle w (gain (H r) (a i)) = w i * loss i := by
  rw [P_bundle hr w hw, bundle, ← sum_sub_distrib]
  simp only [← mul_sub, J_gap hr, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]

theorem bundle_tight_iff (hr : 3 ≤ r) (w : Fin r → ℝ) (hw : ∀ j, 0 ≤ w j) (i : Fin r) :
    bundle w (gain (H r) (a i)) = P r (bundle w) ↔ w i = 0 := by
  rw [eq_comm, ← sub_eq_zero, bundle_gap hr w hw, mul_eq_zero,
      or_iff_left (loss_pos hr i).ne']

/-- No nonzero bundle of these second offers is tight at all first replies. -/
theorem all_tight_iff (hr : 3 ≤ r) (w : Fin r → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∀ i : Fin r, bundle w (gain (H r) (a i)) = P r (bundle w)) ↔ w = 0 := by
  simp only [bundle_tight_iff hr w hw]
  exact ⟨fun hz => funext hz, fun hz i => by rw [hz]; rfl⟩

end FiniteSums

end QASmall

#print axioms QASmall.matrix
#print axioms QASmall.alpha_value
#print axioms QASmall.q_value
#print axioms QASmall.q_bounds
#print axioms QASmall.balance_iff
#print axioms QASmall.balance
#print axioms QASmall.cancellation
#print axioms QASmall.cancellation_iff
#print axioms QASmall.J_H_lt
#print axioms QASmall.J_V_lt
#print axioms QASmall.J_U
#print axioms QASmall.P_J
#print axioms QASmall.loss_pos
#print axioms QASmall.J_gap
#print axioms QASmall.J_diagonal_lt
#print axioms QASmall.J_tight_iff
#print axioms QASmall.V_coeff_sum
#print axioms QASmall.V_coeff_gap
#print axioms QASmall.V_coeff_lt
#print axioms QASmall.I_U_lt
#print axioms QASmall.I_V_gap
#print axioms QASmall.I_V_lt
#print axioms QASmall.P_I
#print axioms QASmall.P_I_value
#print axioms QASmall.P_bundle
#print axioms QASmall.bundle_gap
#print axioms QASmall.bundle_tight_iff
#print axioms QASmall.all_tight_iff
