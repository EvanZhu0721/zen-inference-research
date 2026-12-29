import Common
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The collision estimate in critical.md (3)

`κ` is a family of common-marginal plans and `z` is the normalized slack.
`equation_three` proves the two comparisons in the text. `doubled_bound`
uses centering to count the negative collision contribution twice.
-/

noncomputable section
open Finset
namespace Matched.CriticalCollision

variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]

/-- Real cardinality, so that subtraction and division below are real operations. -/
abbrev size (A : Type) [Fintype A] : ℝ := Fintype.card A

def row (κ : Y → I → J → ℝ) (y : Y) (i : I) : ℝ := ∑ j, κ y i j

def col (κ : Y → I → J → ℝ) (y : Y) (j : J) : ℝ := ∑ i, κ y i j

/-- The reference label can be chosen freely for a common plan. -/
def mu (κ : Y → I → J → ℝ) (a : Y) (x : I × J) : ℝ :=
  row κ a x.1 * col κ a x.2

def S (z : Y → I → J → ℝ) (x : I × J) : ℝ := ∑ y, z y x.1 x.2

def center (z : Y → I → J → ℝ) (x : I × J) (y : Y) : ℝ :=
  z y x.1 x.2 - S z x / size Y

def w (κ : Y → I → J → ℝ) (x : I × J) (y : Y) (v : I × J) : ℝ :=
  κ y x.1 v.2 * κ y v.1 x.2 / size Y

def c (z : Y → I → J → ℝ) (x : I × J) (y : Y) (v : I × J) : ℝ :=
  center z x y + center z v y

def expect (κ : Y → I → J → ℝ) (f : I × J → Y → I × J → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ v, w κ x y v * f x y v

def M (κ z : Y → I → J → ℝ) : ℝ := expect κ (fun x y v => |c z x y v|)

variable {κ z : Y → I → J → ℝ}

theorem size_pos (A : Type) [Fintype A] [Nonempty A] : 0 < size A := by
  exact_mod_cast Fintype.card_pos (α := A)

theorem w_nonneg (hκ : Common κ) (x : I × J) (y : Y) (v : I × J) :
    0 ≤ w κ x y v :=
  div_nonneg (mul_nonneg (hκ.1 _ _ _) (hκ.1 _ _ _)) (Nat.cast_nonneg _)

theorem w_symm (κ : Y → I → J → ℝ) (x v : I × J) (y : Y) :
    w κ x y v = w κ v y x := by
  unfold w
  rw [mul_comm]

theorem c_symm (z : Y → I → J → ℝ) (x v : I × J) (y : Y) :
    c z x y v = c z v y x := add_comm _ _

theorem marginal (hκ : Common κ) (a : Y) (x : I × J) (y : Y) :
    ∑ v, w κ x y v = mu κ a x / size Y := by
  unfold w mu row col
  rw [Fintype.sum_prod_type, ← hκ.2.2.1 y a, ← hκ.2.2.2 y a]
  simp only [← sum_div, ← sum_mul, ← mul_sum]

theorem marginal_right (hκ : Common κ) (a : Y) (v : I × J) (y : Y) :
    ∑ x, w κ x y v = mu κ a v / size Y := by
  simp_rw [fun x => w_symm κ x v y]
  exact marginal hκ a v y

theorem mu_nonneg (hκ : Common κ) (a : Y) (x : I × J) : 0 ≤ mu κ a x :=
  mul_nonneg (sum_nonneg (fun j _ => hκ.1 a x.1 j)) (sum_nonneg (fun i _ => hκ.1 a i x.2))

theorem mu_independent (hκ : Common κ) (a b : Y) (x : I × J) :
    mu κ a x = mu κ b x := by
  unfold mu row col
  rw [hκ.2.2.1 a b, hκ.2.2.2 a b]

theorem mu_sum (hκ : Common κ) (a : Y) : ∑ x, mu κ a x = 1 := by
  have hc : ∑ j, col κ a j = 1 := by
    unfold col
    rw [sum_comm, hκ.2.1]
  unfold mu
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, hc, mul_one]
  exact hκ.2.1 a

theorem label_mass (hκ : Common κ) (y : Y) :
    ∑ x, ∑ v, w κ x y v = 1 / size Y := by
  simp_rw [marginal hκ y]
  rw [← sum_div, mu_sum hκ]

theorem w_sum [Nonempty Y] (hκ : Common κ) :
    ∑ x, ∑ y, ∑ v, w κ x y v = 1 := by
  rw [sum_comm]
  simp_rw [label_mass hκ]
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (size_pos Y).ne'

theorem center_sum (z : Y → I → J → ℝ) (x : I × J) :
    ∑ y, center z x y = 0 := by
  cases isEmpty_or_nonempty Y with
  | inl h => exact sum_of_isEmpty _
  | inr h =>
    unfold center
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ (S z x) (size_pos Y).ne').symm

/-- Reversing the endpoints preserves expectations, including on the diagonal. -/
theorem reverse (κ : Y → I → J → ℝ) (f : I × J → Y → I × J → ℝ) :
    expect κ (fun x y v => f v y x) = expect κ f := by
  unfold expect
  rw [sum_comm, sum_comm (s := (univ : Finset (I × J))) (t := (univ : Finset Y))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => by rw [w_symm]

theorem mean_zero (hκ : Common κ) (z : Y → I → J → ℝ) : expect κ (c z) = 0 := by
  have h : expect κ (fun x y _ => center z x y) = 0 := by
    unfold expect
    refine sum_eq_zero fun x _ => ?_
    cases isEmpty_or_nonempty Y with
    | inl _ => exact sum_of_isEmpty _
    | inr ha =>
      obtain ⟨a⟩ := ha
      simp_rw [← sum_mul, marginal hκ a]
      rw [← mul_sum, center_sum, mul_zero]
  have hr := reverse κ (fun x y _ => center z x y)
  rw [h] at hr
  unfold expect at *
  simp only [c, mul_add, sum_add_distrib, h, hr, add_zero]

theorem abs_center_le (hz : ∀ y i j, 0 ≤ z y i j) (hS : ∀ x, S z x ≤ 1)
    (x : I × J) (y : Y) : |center z x y| ≤ 1 := by
  haveI : Nonempty Y := ⟨y⟩
  have hk : 1 ≤ size Y := by exact_mod_cast Fintype.card_pos (α := Y)
  have hzS : z y x.1 x.2 ≤ S z x :=
    single_le_sum (f := fun a => z a x.1 x.2) (fun a _ => hz a _ _) (mem_univ y)
  have h₀ := hz y x.1 x.2
  have h₁ := div_nonneg (h₀.trans hzS) (size_pos Y).le
  have h₂ : S z x / size Y ≤ 1 := (div_le_one (size_pos Y)).mpr ((hS x).trans hk)
  unfold center
  rw [abs_le]
  constructor <;> linarith [hS x]

theorem abs_c_le (hz : ∀ y i j, 0 ≤ z y i j) (hS : ∀ x, S z x ≤ 1)
    (x : I × J) (y : Y) (v : I × J) : |c z x y v| ≤ 2 := by
  refine (abs_add _ _).trans ?_
  linarith [abs_center_le hz hS x y, abs_center_le hz hS v y]

/-- Convert a product form of complementary slackness to the support form. -/
theorem support_zero (h : ∀ y i j, κ y i j * z y i j = 0) :
    ∀ y i j, 0 < κ y i j → z y i j = 0 :=
  fun y i j hp => (mul_eq_zero.mp (h y i j)).resolve_left hp.ne'

/-- Complementarity concerns the two *crossed* cells on an arbitrary positive edge. -/
theorem swap_zero (hκ : Common κ) (hzκ : ∀ y i j, 0 < κ y i j → z y i j = 0)
    {x v : I × J} {y : Y} (hw : 0 < w κ x y v) :
    z y x.1 v.2 = 0 ∧ z y v.1 x.2 = 0 := by
  have hn : κ y x.1 v.2 * κ y v.1 x.2 ≠ 0 := by
    intro h
    simp [w, h] at hw
  exact ⟨hzκ _ _ _ (lt_of_le_of_ne (hκ.1 _ _ _) (left_ne_zero_of_mul hn).symm),
    hzκ _ _ _ (lt_of_le_of_ne (hκ.1 _ _ _) (right_ne_zero_of_mul hn).symm)⟩

theorem collision_score (hκ : Common κ) (hzκ : ∀ y i j, 0 < κ y i j → z y i j = 0)
    {x v : I × J} {y : Y} (hw : 0 < w κ x y v) (he : v.1 = x.1) :
    c z x y v = -(S z x / size Y) - S z v / size Y := by
  obtain ⟨hx, hv⟩ := swap_zero hκ hzκ hw
  rw [he] at hv
  unfold c center
  rw [he, hx, hv]
  ring

open scoped Classical in
/-- Restriction of the edge law, without renormalizing. -/
def sameRowWeight (κ : Y → I → J → ℝ) (x : I × J) (y : Y) (v : I × J) : ℝ :=
  if v.1 = x.1 then w κ x y v else 0

theorem sameRow_marginal (κ : Y → I → J → ℝ) (x : I × J) (y : Y) :
    ∑ v, sameRowWeight κ x y v = row κ y x.1 * κ y x.1 x.2 / size Y := by
  classical
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [sameRowWeight, w, row, sum_ite_eq', mem_univ, if_true, ← sum_div, ← sum_mul]

theorem sameRow_label (κ : Y → I → J → ℝ) (y : Y) :
    ∑ x, ∑ v, sameRowWeight κ x y v = (∑ i, row κ y i ^ 2) / size Y := by
  rw [Fintype.sum_prod_type]
  simp_rw [sameRow_marginal]
  simp only [← sum_div, ← mul_sum, pow_two, row]

theorem collision_mass (hκ : Common κ) (a : Y) :
    ∑ x, ∑ y, ∑ v, sameRowWeight κ x y v = ∑ i, row κ a i ^ 2 := by
  haveI : Nonempty Y := ⟨a⟩
  have hr (y : Y) : row κ y = row κ a := funext (hκ.2.2.1 y a)
  rw [sum_comm]
  simp_rw [sameRow_label, hr]
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (size_pos Y).ne'

/-- A finite second-moment bound, with no positivity condition on individual rows. -/
theorem one_div_le_sum_sq [Nonempty I] {r : I → ℝ} (hr : ∑ i, r i = 1) :
    1 / size I ≤ ∑ i, r i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ r (fun _ => (1 : ℝ))
  rw [div_le_iff (size_pos I)]
  simpa only [mul_one, hr, one_pow, sum_const, card_univ, nsmul_eq_mul] using h

theorem collision_mass_ge [Nonempty I] (hκ : Common κ) (a : Y) :
    1 / size I ≤ ∑ x, ∑ y, ∑ v, sameRowWeight κ x y v := by
  rw [collision_mass hκ a]
  exact one_div_le_sum_sq (hκ.2.1 a)

/-- For a centered score its absolute moment is twice its expected negative part. -/
theorem abs_moment_identity (hκ : Common κ) (z : Y → I → J → ℝ) :
    M κ z = expect κ (fun x y v => |c z x y v| - c z x y v) := by
  have h := mean_zero hκ z
  unfold M expect at *
  simp only [mul_sub, sum_sub_distrib, h, sub_zero]

/-- Strict comparison on a positive-mass part of a finite sum. -/
private theorem strict_on_mass {A : Type} [Fintype A] {p g : A → ℝ} {d : ℝ}
    (hm : 0 < ∑ a, p a) (hp : ∀ a, 0 ≤ p a) (hg : ∀ a, 0 ≤ g a)
    (h : ∀ a, 0 < p a → d * p a < g a) : d * (∑ a, p a) < ∑ a, g a := by
  rw [mul_sum]
  apply sum_lt_sum
  · intro a _
    rcases (hp a).eq_or_lt with ha | ha
    · rw [← ha, mul_zero]
      exact hg a
    · exact (h a ha).le
  · obtain ⟨a, ha, hn⟩ := exists_ne_zero_of_sum_ne_zero hm.ne'
    exact ⟨a, ha, h a (lt_of_le_of_ne (hp a) hn.symm)⟩

theorem mu_pos_of_edge (hκ : Common κ) (a : Y) {x v : I × J} {y : Y}
    (hw : 0 < w κ x y v) : 0 < mu κ a x := by
  haveI : Nonempty Y := ⟨a⟩
  have hm : 0 < ∑ u, w κ x y u :=
    hw.trans_le (single_le_sum (fun u _ => w_nonneg hκ x y u) (mem_univ v))
  rw [marginal hκ a, lt_div_iff (size_pos Y), zero_mul] at hm
  exact hm

/-- At a positive row collision each endpoint contributes strictly less than -d.
The factor four counts two endpoints and uses the zero mean. -/
theorem row_moment [Nonempty I] (hκ : Common κ)
    (hzκ : ∀ y i j, 0 < κ y i j → z y i j = 0) (a : Y) {d : ℝ}
    (hd : ∀ x, 0 < mu κ a x → d < S z x / size Y) :
    4 * d * (∑ i, row κ a i ^ 2) < M κ z := by
  classical
  have hm := (one_div_pos.mpr (size_pos I)).trans_le (collision_mass_ge hκ a)
  rw [← collision_mass hκ a, abs_moment_identity hκ z]
  unfold expect
  simp only [← Fintype.sum_prod_type'] at hm ⊢
  refine strict_on_mass hm ?_ ?_ ?_
  · rintro ⟨x, y, v⟩
    exact ite_nonneg (w_nonneg hκ x y v) le_rfl
  · rintro ⟨x, y, v⟩
    exact mul_nonneg (w_nonneg hκ x y v) (sub_nonneg.mpr (le_abs_self _))
  · rintro ⟨x, y, v⟩ h
    change 0 < sameRowWeight κ x y v at h
    by_cases he : v.1 = x.1
    · rw [sameRowWeight, if_pos he] at h
      have hx := hd x (mu_pos_of_edge hκ a h)
      have hv := hd v (mu_pos_of_edge hκ a ((w_symm κ x v y) ▸ h))
      have hc := collision_score hκ hzκ h he
      change 4 * d * sameRowWeight κ x y v < w κ x y v * (|c z x y v| - c z x y v)
      rw [sameRowWeight, if_pos he, mul_comm (4 * d)]
      apply mul_lt_mul_of_pos_left _ h
      linarith [neg_le_abs (c z x y v)]
    · simp [sameRowWeight, he] at h

theorem row_bound [Nonempty I] (hκ : Common κ)
    (hzκ : ∀ y i j, 0 < κ y i j → z y i j = 0) (a : Y) {b : ℝ} (hb : 0 ≤ b)
    (hS : ∀ x, 0 < mu κ a x → b < S z x) :
    4 * b / (size Y * size I) < M κ z := by
  haveI : Nonempty Y := ⟨a⟩
  have hk := size_pos Y
  calc
    4 * b / (size Y * size I) = 4 * (b / size Y) * (1 / size I) := by ring
    _ ≤ 4 * (b / size Y) * (∑ i, row κ a i ^ 2) :=
      mul_le_mul_of_nonneg_left (one_div_le_sum_sq (hκ.2.1 a))
        (mul_nonneg (by norm_num) (div_nonneg hb hk.le))
    _ < M κ z := row_moment hκ hzκ a (fun x hx => div_lt_div_of_pos_right (hS x hx) hk)

/-- Swap the address alphabets while keeping the label fixed. -/
def transpose (p : Y → I → J → ℝ) (y : Y) (j : J) (i : I) := p y i j

theorem common_transpose (hκ : Common κ) : Common (transpose κ) := by
  refine ⟨fun y j i => hκ.1 y i j, ?_, hκ.2.2.2, hκ.2.2.1⟩
  intro y
  unfold transpose
  rw [sum_comm, hκ.2.1]

theorem mu_transpose (κ : Y → I → J → ℝ) (a : Y) (x : J × I) :
    mu (transpose κ) a x = mu κ a x.swap := mul_comm _ _

theorem M_transpose (κ z : Y → I → J → ℝ) :
    M (transpose κ) (transpose z) = M κ z := by
  unfold M expect
  refine Fintype.sum_equiv (Equiv.prodComm J I) _ _ fun x => ?_
  refine sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (Equiv.prodComm J I) _ _ fun v => ?_
  unfold w transpose
  rw [mul_comm (κ y v.2 x.1)]
  rfl

/-- The smaller alphabet gives the stronger collision guarantee. -/
theorem min_bound [Nonempty I] [Nonempty J] (hκ : Common κ)
    (hzκ : ∀ y i j, 0 < κ y i j → z y i j = 0) (a : Y) {b : ℝ} (hb : 0 ≤ b)
    (hS : ∀ x, 0 < mu κ a x → b < S z x) :
    4 * b / (size Y * min (size I) (size J)) < M κ z := by
  rcases le_total (size I) (size J) with hij | hji
  · rw [min_eq_left hij]
    exact row_bound hκ hzκ a hb hS
  · rw [min_eq_right hji, ← M_transpose κ z]
    apply row_bound (common_transpose hκ) (fun y j i => hzκ y i j) a hb
    intro x hx
    rw [mu_transpose] at hx
    exact hS x.swap hx

/-- Twice the first lower bound in (3), even if the threshold is required
only on the product support. -/
theorem doubled_bound [Nonempty I] [Nonempty J] (hκ : Common κ)
    (hzκ : ∀ y i j, 0 < κ y i j → z y i j = 0) (a : Y) (hk : 3 ≤ Fintype.card Y)
    (hS : ∀ x, 0 < mu κ a x → (size Y - 2) / (2 * size Y) < S z x) :
    2 * (size Y - 2) / (size Y ^ 2 * min (size I) (size J)) < M κ z := by
  have hk' : 3 ≤ size Y := by exact_mod_cast hk
  have hb : 0 ≤ (size Y - 2) / (2 * size Y) :=
    div_nonneg (by linarith) (by linarith)
  calc
    _ = 4 * ((size Y - 2) / (2 * size Y)) / (size Y * min (size I) (size J)) := by ring
    _ < M κ z := min_bound hκ hzκ a hb hS

/-- Arithmetic for the two constants in (3). -/
theorem constants {k m : ℝ} (hk : 3 ≤ k) (hm : 0 < m) :
    1 / (3 * k * m) ≤ (k - 2) / (k ^ 2 * m) ∧
    (k - 2) / (k ^ 2 * m) ≤ 2 * (k - 2) / (k ^ 2 * m) := by
  have hk₀ : 0 < k := by linarith
  have hden := (mul_pos (sq_pos_of_pos hk₀) hm).le
  constructor
  · calc
      1 / (3 * k * m) = (k / 3) / (k ^ 2 * m) := by
        rw [div_eq_div_iff (mul_pos (mul_pos (by norm_num) hk₀) hm).ne'
          (mul_pos (sq_pos_of_pos hk₀) hm).ne']
        ring
      _ ≤ (k - 2) / (k ^ 2 * m) := div_le_div_of_nonneg_right (by linarith) hden
  · exact div_le_div_of_nonneg_right (by linarith) hden

/-- Both comparisons in critical.md (3). Marginals may have zeros.
The common plan supplies a witness in each address alphabet. -/
theorem equation_three (hκ : Common κ)
    (hzκ : ∀ y i j, 0 < κ y i j → z y i j = 0) (a : Y) (hk : 3 ≤ Fintype.card Y)
    (hS : ∀ x, 0 < mu κ a x → (size Y - 2) / (2 * size Y) < S z x) :
    1 / (3 * size Y * min (size I) (size J)) ≤
      (size Y - 2) / (size Y ^ 2 * min (size I) (size J)) ∧
    (size Y - 2) / (size Y ^ 2 * min (size I) (size J)) < M κ z := by
  have hμ : (∑ x, mu κ a x) ≠ 0 := by rw [mu_sum hκ a]; exact one_ne_zero
  obtain ⟨x, _, _⟩ := exists_ne_zero_of_sum_ne_zero hμ
  haveI : Nonempty I := ⟨x.1⟩
  haveI : Nonempty J := ⟨x.2⟩
  have hk' : 3 ≤ size Y := by exact_mod_cast hk
  obtain ⟨h₁, h₂⟩ := constants hk' (lt_min (size_pos I) (size_pos J))
  exact ⟨h₁, h₂.trans_lt (doubled_bound hκ hzκ a hk hS)⟩

/-- All-cell version of the last strict inequality in (3). -/
theorem critical_collision (hκ : Common κ)
    (hzκ : ∀ y i j, 0 < κ y i j → z y i j = 0) (hk : 3 ≤ Fintype.card Y)
    (hS : ∀ x, (size Y - 2) / (2 * size Y) < S z x) :
    1 / (3 * size Y * min (size I) (size J)) < M κ z := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Y by omega)
  obtain ⟨h₁, h₂⟩ := equation_three hκ hzκ a hk (fun x _ => hS x)
  exact h₁.trans_lt h₂

/-- Without complementarity, uniform slack gives zero score even at S = 1.
One cell suffices, for every admissible number of labels. -/
theorem uniform_obstruction (Y : Type) [Fintype Y] (hk : 3 ≤ Fintype.card Y) :
    ∃ κ z : Y → Unit → Unit → ℝ, Common κ ∧
      (∀ y i j, 0 ≤ z y i j) ∧ (∀ x, S z x = 1) ∧
      (∀ x, (size Y - 2) / (2 * size Y) < S z x) ∧
      (¬ ∀ y i j, 0 < κ y i j → z y i j = 0) ∧ M κ z = 0 := by
  have hk' : 3 ≤ size Y := by exact_mod_cast hk
  have hk₀ : 0 < size Y := by linarith
  let z : Y → Unit → Unit → ℝ := fun _ _ _ => 1 / size Y
  have hs (x : Unit × Unit) : S z x = 1 := by
    change ∑ _ : Y, (1 : ℝ) / size Y = 1
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hk₀.ne'
  refine ⟨fun _ _ _ => 1, z, by simp [Common],
    fun _ _ _ => (one_div_pos.mpr hk₀).le, hs, ?_, ?_, ?_⟩
  · intro x
    rw [hs, div_lt_iff (by linarith : 0 < 2 * size Y)]
    linarith
  · intro h
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Y by omega)
    exact (one_div_pos.mpr hk₀).ne' (h a () () zero_lt_one)
  · have hc (x : Unit × Unit) (y : Y) : center z x y = 0 := by
      rw [center, hs]
      exact sub_self _
    simp [M, expect, c, hc]

#print axioms mu_nonneg
#print axioms mu_independent
#print axioms mu_sum
#print axioms w_nonneg
#print axioms marginal
#print axioms marginal_right
#print axioms w_sum
#print axioms w_symm
#print axioms c_symm
#print axioms mean_zero
#print axioms abs_c_le
#print axioms support_zero
#print axioms swap_zero
#print axioms collision_score
#print axioms collision_mass
#print axioms row_moment
#print axioms doubled_bound
#print axioms equation_three
#print axioms critical_collision
#print axioms uniform_obstruction

end Matched.CriticalCollision
