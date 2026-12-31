import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deletion bounds for the quadratic decision table

A cell (i, k) records i ones and k zeros. All counts are natural numbers.
The real arguments of 'eval' allow algebra before specializing to a grid.
The deletion operator ignores impossible predecessors by zero weights.
-/

namespace TwoGuard

noncomputable section

structure Quad where
  h : ℝ
  c : ℝ
  a : ℝ

namespace Quad

variable (p : Quad)

/-- The quadratic Bernstein coefficient in falling factorial form. -/
def eval (n x : ℝ) : ℝ :=
  p.h + p.c * (p.a ^ 2 + (x * (x - 1) - 2 * p.a * x * (n - 1)) / (n * (n - 1)))

def G (j i : ℕ) : ℝ := p.eval j i

def flip : Quad := ⟨p.h, p.c, 1 - p.a⟩

def cap : ℝ := max (p.h + p.c * p.a ^ 2) (p.h + p.c * (1 - p.a) ^ 2)

def gap (M l : ℕ) : ℝ := (l : ℝ) - 1 - (M - 2) * p.a

@[simp] theorem flip_flip : p.flip.flip = p := by
  simp [flip]

theorem coefficient (j i : ℕ) (hj : 2 ≤ j) :
    p.G j i = p.h + p.c * ((i : ℝ) / j - p.a) ^ 2 -
      p.c * ((i : ℝ) / j) * (1 - (i : ℝ) / j) / (j - 1) := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hd : (0 : ℝ) < j - 1 := by linarith
  unfold G eval
  field_simp
  ring

theorem reflected (j i : ℕ) (hj : 2 ≤ j) (hi : i ≤ j) :
    p.flip.G j (j - i) = p.G j i := by
  rw [coefficient _ _ _ hj, coefficient _ _ _ hj, Nat.cast_sub hi]
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hd : (0 : ℝ) < j - 1 := by linarith
  simp only [flip]
  field_simp
  ring

theorem gap_flip (M l : ℕ) (hl : l ≤ M) :
    p.flip.gap M (M - l) = -p.gap M l := by
  simp only [gap, flip, Nat.cast_sub hl]
  ring

theorem difference (j i : ℕ) (hj : 2 ≤ j) :
    p.G j (i + 1) - p.G j i =
      2 * p.c * (i - ((j : ℝ) - 1) * p.a) / (j * ((j : ℝ) - 1)) := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hd : (0 : ℝ) < j - 1 := by linarith
  simp only [G, eval, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

end Quad

/-- The hypotheses refer only to the quadratic and its terminal grid. -/
structure Binding (p : Quad) (M l : ℕ) : Prop where
  degree : 2 ≤ M
  scale : 0 < p.c
  interior : 0 < p.a ∧ p.a < 1
  index : l ≤ M
  nonneg : ∀ i, i ≤ M → 0 ≤ p.G M i
  zero : p.G M l = 0

namespace Binding

variable {p : Quad} {M l : ℕ} (H : Binding p M l)

theorem mirror : Binding p.flip M (M - l) := by
  refine ⟨H.degree, H.scale, ?_, Nat.sub_le _ _, ?_, ?_⟩
  · simp only [Quad.flip]
    constructor <;> linarith [H.interior.1, H.interior.2]
  · intro i hi
    have e := p.reflected M (M - i) H.degree (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hi] at e
    rw [e]
    exact H.nonneg _ (Nat.sub_le _ _)
  · rw [p.reflected M l H.degree H.index, H.zero]

theorem location_lo : ((M : ℝ) - 1) * p.a ≤ l := by
  have hM : (2 : ℝ) ≤ M := by exact_mod_cast H.degree
  rcases H.index.eq_or_lt with rfl | h
  · nlinarith [H.interior.2]
  have w := H.nonneg (l + 1) h
  have e := p.difference M l H.degree
  rw [H.zero, sub_zero] at e
  rw [e] at w
  have hd : (0 : ℝ) < M * ((M : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hn := (le_div_iff hd).mp w
  have hc := H.scale
  by_contra! bad
  have := mul_neg_of_pos_of_neg (show 0 < 2 * p.c by positivity) (sub_neg.mpr bad)
  linarith

theorem location : ((M : ℝ) - 1) * p.a ≤ l ∧
    (l : ℝ) ≤ ((M : ℝ) - 1) * p.a + 1 := by
  have e := H.mirror.location_lo
  simp only [Quad.flip, Nat.cast_sub H.index] at e
  exact ⟨H.location_lo, by linarith⟩

theorem positive_index : 0 < l := by
  have hM : (2 : ℝ) ≤ M := by exact_mod_cast H.degree
  have ht : (0 : ℝ) < l :=
    lt_of_lt_of_le (mul_pos (by linarith) H.interior.1) H.location_lo
  exact_mod_cast ht

theorem interior_index : 0 < l ∧ l < M :=
  ⟨H.positive_index, by have := H.mirror.positive_index; omega⟩

theorem displacement : |(l : ℝ) - p.a * M| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [H.location.1, H.location.2, H.interior.1, H.interior.2]

end Binding

namespace Quad

variable (p : Quad)

/-- Factoring at the penultimate grid makes the sign test sharp. -/
def factor (j M i : ℕ) : ℝ :=
  p.c * i * ((M : ℝ) - j) /
    ((j : ℝ) * M * (j - 1 : ℝ) * (M - 1 : ℝ))

theorem comparison (j M i : ℕ) (hj : 2 ≤ j) (hM : j < M) :
    p.G j i - p.G M i = p.factor j M i *
      (((M : ℝ) + j - 1) * p.gap M i + p.a * M * ((M : ℝ) - 1 - j)) := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hM' : (j : ℝ) < M := by exact_mod_cast hM
  have hd : (0 : ℝ) < j - 1 := by linarith
  have he : (0 : ℝ) < M - 1 := by linarith
  have hm : (0 : ℝ) < M := by linarith
  unfold G eval factor gap
  field_simp
  ring

theorem factor_pos {j M i : ℕ} (hc : 0 < p.c) (hj : 2 ≤ j) (hM : j < M) (hi : 0 < i) :
    0 < p.factor j M i := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hM' : (j : ℝ) < M := by exact_mod_cast hM
  have hd : (0 : ℝ) < j - 1 := by linarith
  have he : (0 : ℝ) < M - 1 := by linarith
  have hf : (0 : ℝ) < M - j := by linarith
  have hm : (0 : ℝ) < M := by linarith
  unfold factor
  positivity

end Quad

namespace Binding

variable {p : Quad} {M l : ℕ} (H : Binding p M l)

/-- A reserve of two needs no sign test. A reserve of one needs the gap. -/
def side (p : Quad) (M l r : ℕ) : Prop := 2 ≤ r ∨ 0 ≤ p.gap M l

theorem tail {j i r : ℕ} (hj : 2 ≤ j) (hM : j < M) (hi : i ≤ j)
    (hr : 1 ≤ r) (hs : side p M l r) (ht : l + r ≤ i + 1) :
    0 ≤ p.G j i := by
  have ha := H.interior.1
  have hx : 0 < i := by have := H.positive_index; omega
  have hg : 0 ≤ p.gap M i := by
    unfold Quad.gap
    rcases hs with two | one
    · have hi' : (l : ℝ) + 1 ≤ i := by exact_mod_cast (show l + 1 ≤ i by omega)
      linarith [H.location_lo]
    · have hi' : (l : ℝ) ≤ i := by exact_mod_cast (show l ≤ i by omega)
      unfold Quad.gap at one
      linarith
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hM' : (j : ℝ) + 1 ≤ M := by exact_mod_cast (show j + 1 ≤ M from hM)
  have hd : (0 : ℝ) ≤ M - 1 - j := by linarith
  have he : (0 : ℝ) ≤ M + j - 1 := by linarith
  apply le_trans (H.nonneg i (hi.trans hM.le))
  rw [← sub_nonneg, p.comparison j M i hj hM]
  exact mul_nonneg (p.factor_pos H.scale hj hM hx).le
    (add_nonneg (mul_nonneg he hg) (mul_nonneg (by positivity) hd))

theorem penultimate_value (hm : 3 ≤ M) :
    ∃ w : ℝ, 0 < w ∧ p.G (M - 1) l = w * p.gap M l := by
  have hn : 2 ≤ M - 1 := by omega
  have hlt : M - 1 < M := by omega
  have e := p.comparison (M - 1) M l hn hlt
  rw [H.zero, sub_zero] at e
  have hcast : ((M - 1 : ℕ) : ℝ) = M - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hz : (M : ℝ) - 1 - ↑(M - 1 : ℕ) = 0 := by rw [hcast, sub_self]
  have hw : (0 : ℝ) < M + ↑(M - 1 : ℕ) - 1 := by
    have hm' : (3 : ℝ) ≤ M := by exact_mod_cast hm
    linarith
  rw [hz, mul_zero, add_zero, ← mul_assoc] at e
  exact ⟨_, mul_pos (p.factor_pos H.scale hn hlt H.positive_index) hw, e⟩

theorem penultimate_sign (hm : 3 ≤ M) :
    0 ≤ p.G (M - 1) l ↔ 0 ≤ p.gap M l := by
  obtain ⟨w, hw, he⟩ := H.penultimate_value hm
  rw [he, mul_nonneg_iff_of_pos_left hw]

theorem previous_zeros (hm : 3 ≤ M) :
    p.G (M - 1) (l - 1) = 0 ∧ p.G (M - 1) l = 0 ↔ p.gap M l = 0 := by
  have idx := H.interior_index
  obtain ⟨w, hw, he⟩ := H.penultimate_value hm
  obtain ⟨v, _, hf⟩ := H.mirror.penultimate_value hm
  rw [p.gap_flip _ _ H.index] at hf
  rw [← p.reflected (M - 1) (l - 1) (by omega) (by omega),
    show M - 1 - (l - 1) = M - l by omega, he, hf]
  constructor
  · intro h
    exact (mul_eq_zero.mp h.2).resolve_left hw.ne'
  · intro h
    simp [h]

theorem previous_grid (hm : 3 ≤ M) :
    (∀ i, i ≤ M - 1 → 0 ≤ p.G (M - 1) i) ↔ p.gap M l = 0 := by
  have hn : 2 ≤ M - 1 := by omega
  have hlt : M - 1 < M := by omega
  have idx := H.interior_index
  have eg := p.gap_flip M l H.index
  constructor
  · intro h
    have h₁ := (H.penultimate_sign hm).mp (h _ (by omega))
    have hi : M - l ≤ M - 1 := by omega
    have h₂ := h ((M - 1) - (M - l)) (Nat.sub_le _ _)
    rw [← p.reflected _ _ hn (Nat.sub_le _ _), Nat.sub_sub_self hi] at h₂
    have h₃ := (H.mirror.penultimate_sign hm).mp h₂
    linarith
  · intro h i hi
    by_cases hit : l ≤ i
    · exact H.tail hn hlt hi (r := 1) le_rfl (.inr h.ge) (by omega)
    rw [← p.reflected _ _ hn hi]
    exact H.mirror.tail hn hlt (Nat.sub_le _ _) (r := 1) le_rfl
      (.inr (by linarith)) (by omega)

end Binding

/-- Rows are indexed by the numbers of ones and zeros, respectively. -/
abbrev Table := ℕ → ℕ → ℝ

/-- Uniform deletion at a padded count. The first summand deletes a one. -/
def erase (F : Table) (i k : ℕ) : ℝ :=
  ((i : ℝ) * F (i - 1) k + k * F i (k - 1)) / ((i : ℝ) + k)

theorem erase_no_ones (F : Table) (k : ℕ) (hk : 0 < k) :
    erase F 0 k = F 0 (k - 1) := by
  simp only [erase, Nat.cast_zero, zero_mul, zero_add]
  field_simp

theorem erase_no_zeros (F : Table) (i : ℕ) (hi : 0 < i) :
    erase F i 0 = F (i - 1) 0 := by
  simp only [erase, Nat.cast_zero, zero_mul, add_zero]
  field_simp

/-- Only predecessors of positive weight enter the monotonicity test. -/
theorem erase_mono {F D : Table} {i k : ℕ}
    (hi : 0 < i → F (i - 1) k ≤ D (i - 1) k)
    (hk : 0 < k → F i (k - 1) ≤ D i (k - 1)) :
    erase F i k ≤ erase D i k := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply add_le_add
  · rcases Nat.eq_zero_or_pos i with h | h
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hi h) (by positivity)
  · rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hk h) (by positivity)

theorem erase_const (b : ℝ) {i k : ℕ} (h : 0 < i + k) :
    erase (fun _ _ => b) i k = b := by
  have hd : (0 : ℝ) < (i : ℝ) + k := by exact_mod_cast h
  unfold erase
  rw [div_eq_iff hd.ne']
  ring

namespace Quad

variable (p : Quad)

def signed : Table := fun i k => p.G (i + k) i

theorem signed_flip (i k : ℕ) (hn : 2 ≤ i + k) :
    p.flip.signed k i = p.signed i k := by
  unfold signed
  rw [Nat.add_comm k i, ← p.reflected _ _ hn (by omega : i ≤ i + k)]
  rw [Nat.add_sub_cancel_left]

/-- Algebraic degree elevation before restricting to integral counts. -/
theorem elevate (n x : ℝ) (hn : 3 ≤ n) :
    (x * p.eval (n - 1) (x - 1) + (n - x) * p.eval (n - 1) x) / n = p.eval n x := by
  have hn₁ : 0 < n - 1 := by linarith
  have hn₂ : 0 < n - 1 - 1 := by linarith
  unfold eval
  field_simp
  ring

theorem erase_signed (i k : ℕ) (hn : 3 ≤ i + k) :
    erase p.signed i k = p.signed i k := by
  have hy : (3 : ℝ) ≤ (i : ℝ) + k := by exact_mod_cast hn
  have e := p.elevate ((i : ℝ) + k) i hy
  rw [add_sub_cancel_left] at e
  have hi : (i : ℝ) * p.signed (i - 1) k =
      i * p.eval ((i : ℝ) + k - 1) (i - 1 : ℝ) := by
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [h]
    · simp only [signed, G, Nat.cast_add, Nat.cast_sub h, Nat.cast_one]
      rw [sub_add_eq_add_sub]
  have hk : (k : ℝ) * p.signed i (k - 1) =
      k * p.eval ((i : ℝ) + k - 1) i := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · simp only [signed, G, Nat.cast_add, Nat.cast_sub h, Nat.cast_one]
      rw [← add_sub_assoc]
  rw [erase, hi, hk, e, signed, G, Nat.cast_add]

/-- The endpoint maximum of the target quadratic bounds every coefficient. -/
theorem G_le_cap {j i : ℕ} (hc : 0 < p.c) (hj : 2 ≤ j) (hi : i ≤ j) :
    p.G j i ≤ p.cap := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0 : ℝ) < j := by linarith
  have hd : (0 : ℝ) < j - 1 := by linarith
  let x := (i : ℝ) / j
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hi)
  have ht : 0 ≤ p.c * x * (1 - x) / (j - 1 : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg hc.le hx) (sub_nonneg.mpr hx')) hd.le
  rw [p.coefficient _ _ hj]
  apply le_trans (sub_le_self _ ht)
  rcases le_total x p.a with h | h
  · apply le_max_of_le_left
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ hc.le
    change (x - p.a) ^ 2 ≤ p.a ^ 2
    nlinarith
  · apply le_max_of_le_right
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ hc.le
    change (x - p.a) ^ 2 ≤ (1 - p.a) ^ 2
    nlinarith

/-- Depth one is initialized at the cap. The terminal row closes explicitly. -/
def upper (M : ℕ) : Table := fun i k =>
  if i + k = 1 then p.cap
  else if i + k = M then p.signed i k else max (p.signed i k) 0

/-- The lower table commits the entire upper value on crossing either guard. -/
def lower (M l r s : ℕ) : Table := fun i k =>
  if i + k = 1 then 0
  else if i + k = M ∨ l + r ≤ i ∨ M - l + s ≤ k then p.upper M i k else 0

/-- All three deletion inequalities over the entire triangular grid. -/
def Compatible (M l r s : ℕ) : Prop :=
  ∀ i k, 2 ≤ i + k → i + k ≤ M →
    erase (p.lower M l r s) i k ≤ p.lower M l r s i k ∧
    p.lower M l r s i k ≤ p.upper M i k ∧
    p.upper M i k ≤ erase (p.upper M) i k

theorem initial {M l r s i k : ℕ} (h : i + k = 1) :
    p.lower M l r s i k = 0 ∧ p.upper M i k = p.cap := by
  simp [lower, upper, h]

theorem terminal {M l r s i k : ℕ} (hm : 2 ≤ M) (h : i + k = M) :
    p.lower M l r s i k = p.G M i ∧ p.upper M i k = p.G M i := by
  simp [lower, upper, signed, h, show M ≠ 1 by omega]

end Quad

namespace Binding

variable {p : Quad} {M l : ℕ} (H : Binding p M l)
variable {i k r s : ℕ}

theorem cap_pos : 0 < p.cap := by
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast H.degree
  have hd : (0 : ℝ) < M - 1 := by linarith
  have hs : p.G M (0 + 1) - p.G M 0 < 0 := by
    rw [p.difference _ _ H.degree, Nat.cast_zero, zero_sub]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (by norm_num) H.scale)
        (neg_neg_of_pos (mul_pos hd H.interior.1)))
      (mul_pos (by linarith) hd)
  exact lt_of_lt_of_le (lt_of_le_of_lt (H.nonneg _ (by have := H.degree; omega))
    (sub_neg.mp hs)) (p.G_le_cap H.scale H.degree (Nat.zero_le M))

theorem cap_nonneg : 0 ≤ p.cap := H.cap_pos.le

theorem upper_eq (hn : 2 ≤ i + k) :
    p.upper M i k = max (p.signed i k) 0 := by
  unfold Quad.upper
  rw [if_neg (by omega : i + k ≠ 1)]
  split
  · rename_i he
    have he' : 0 ≤ p.signed i k := by
      rw [Quad.signed, he]
      exact H.nonneg i (by omega)
    exact (max_eq_left he').symm
  · rfl

theorem bounds (r s : ℕ) (hn : 1 ≤ i + k) :
    0 ≤ p.lower M l r s i k ∧ p.lower M l r s i k ≤ p.upper M i k ∧
      p.upper M i k ≤ p.cap := by
  have hu : 0 ≤ p.upper M i k ∧ p.upper M i k ≤ p.cap := by
    rcases hn.eq_or_lt with he | ht
    · simp [Quad.upper, he.symm, H.cap_nonneg]
    · rw [H.upper_eq ht]
      exact ⟨le_max_right _ _, max_le (p.G_le_cap H.scale ht (by omega)) H.cap_nonneg⟩
  refine ⟨?_, ?_, hu.2⟩ <;> unfold Quad.lower <;> split_ifs <;>
    first | exact hu.1 | exact le_rfl

theorem upper_step (hn : 2 ≤ i + k) :
    p.upper M i k ≤ erase (p.upper M) i k := by
  rcases hn.eq_or_lt with he | ht
  · apply le_trans (H.bounds 2 2 (by omega : 1 ≤ i + k)).2.2
    rw [← erase_const p.cap (show 0 < i + k by omega)]
    apply erase_mono
    · intro hi
      simp [Quad.upper, show i - 1 + k = 1 by omega]
    · intro hk
      simp [Quad.upper, show i + (k - 1) = 1 by omega]
  · rw [H.upper_eq hn]
    apply max_le
    · rw [← p.erase_signed i k ht]
      apply erase_mono
      · intro hi
        rw [H.upper_eq (by omega : 2 ≤ i - 1 + k)]
        exact le_max_left _ _
      · intro hk
        rw [H.upper_eq (by omega : 2 ≤ i + (k - 1))]
        exact le_max_left _ _
    · rw [← erase_const 0 (show 0 < i + k by omega)]
      apply erase_mono
      · intro hi
        rw [H.upper_eq (by omega : 2 ≤ i - 1 + k)]
        exact le_max_right _ _
      · intro hk
        rw [H.upper_eq (by omega : 2 ≤ i + (k - 1))]
        exact le_max_right _ _

/-- Each predecessor is at most one count short of the guard just crossed. -/
theorem near_guard (hr : 1 ≤ r) (hs : 1 ≤ s)
    (right : side p M l r) (left : side p.flip M (M - l) s)
    (hn : 2 ≤ i + k) (hm : i + k < M)
    (hit : l + r ≤ i + 1 ∨ M - l + s ≤ k + 1) :
    p.lower M l r s i k ≤ p.signed i k := by
  have h : 0 ≤ p.signed i k := by
    rcases hit with h | h
    · exact H.tail hn hm (Nat.le_add_right i k) hr right h
    · rw [← p.signed_flip _ _ hn]
      exact H.mirror.tail (by omega : 2 ≤ k + i) (by omega) (Nat.le_add_right k i) hs left h
  have hu := (H.bounds r s (by omega : 1 ≤ i + k)).2.1
  rwa [H.upper_eq hn, max_eq_left h] at hu

theorem lower_step (hr : 1 ≤ r) (hs : 1 ≤ s)
    (right : side p M l r) (left : side p.flip M (M - l) s)
    (hn : 2 ≤ i + k) (hm : i + k ≤ M) :
    erase (p.lower M l r s) i k ≤ p.lower M l r s i k := by
  by_cases active : 3 ≤ i + k ∧ (l + r ≤ i ∨ M - l + s ≤ k)
  · have ht : p.lower M l r s i k = p.upper M i k := by
      rw [Quad.lower, if_neg (by omega : i + k ≠ 1), if_pos (Or.inr active.2)]
    rw [ht, H.upper_eq hn]
    apply le_trans _ (le_max_left _ _)
    rw [← p.erase_signed i k active.1]
    apply erase_mono
    · intro hi
      exact H.near_guard hr hs right left (by omega) (by omega) (by omega)
    · intro hk
      exact H.near_guard hr hs right left (by omega) (by omega) (by omega)
  · -- This includes all of depth two and terminal cells between the guards.
    apply le_trans _ (H.bounds r s (by omega : 1 ≤ i + k)).1
    rw [← erase_const 0 (show 0 < i + k by omega)]
    apply erase_mono
    · intro hi
      unfold Quad.lower
      split_ifs <;> first | exact le_rfl | omega
    · intro hk
      unfold Quad.lower
      split_ifs <;> first | exact le_rfl | omega

theorem compatible (hr : 1 ≤ r) (hs : 1 ≤ s)
    (right : side p M l r) (left : side p.flip M (M - l) s) :
    p.Compatible M l r s := by
  intro i k hn hm
  exact ⟨H.lower_step hr hs right left hn hm,
    (H.bounds r s (by omega : 1 ≤ i + k)).2.1, H.upper_step hn⟩

/-- Both reserves equal two. No gap, uniqueness or degree-three hypothesis. -/
theorem two_guard : p.Compatible M l 2 2 :=
  H.compatible (by decide) (by decide) (.inl le_rfl) (.inl le_rfl)

end Binding

/-- Strict comparison needs a single strict predecessor of positive weight. -/
theorem erase_strict {F D : Table} {i k : ℕ} (hi : 0 < i)
    (h₁ : F (i - 1) k < D (i - 1) k)
    (h₀ : 0 < k → F i (k - 1) ≤ D i (k - 1)) :
    erase F i k < erase D i k := by
  apply div_lt_div_of_pos_right _ (by positivity)
  apply add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ (by positivity))
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (h₀ h) (by positivity)

theorem erase_swap {F D : Table} {i k : ℕ}
    (h : ∀ x y, 1 ≤ x + y → D y x = F x y) (hn : 2 ≤ i + k) :
    erase D k i = erase F i k := by
  have hi : (i : ℝ) * D k (i - 1) = i * F (i - 1) k := by
    rcases Nat.eq_zero_or_pos i with e | e
    · simp [e]
    · rw [h _ _ (by omega)]
  have hk : (k : ℝ) * D (k - 1) i = k * F i (k - 1) := by
    rcases Nat.eq_zero_or_pos k with e | e
    · simp [e]
    · rw [h _ _ (by omega)]
  rw [erase, erase, hi, hk, add_comm ((k : ℝ) * _), add_comm (k : ℝ) i]

namespace Quad

variable (p : Quad) {M l r s i k : ℕ}

theorem upper_flip (M i k : ℕ) (hn : 1 ≤ i + k) :
    p.flip.upper M k i = p.upper M i k := by
  unfold upper
  rw [Nat.add_comm k i]
  rcases hn.eq_or_lt with h | h
  · have hc : p.flip.cap = p.cap := by simp [flip, cap, max_comm]
    rw [if_pos h.symm, if_pos h.symm, hc]
  · rw [if_neg (by omega : i + k ≠ 1), if_neg (by omega : i + k ≠ 1), p.signed_flip i k h]

theorem lower_flip (hl : l ≤ M) (r s i k : ℕ) (hn : 1 ≤ i + k) :
    p.flip.lower M (M - l) s r k i = p.lower M l r s i k := by
  unfold lower
  rw [Nat.add_comm k i, Nat.sub_sub_self hl, p.upper_flip _ _ _ hn]
  split_ifs <;> first | rfl | omega

end Quad

namespace Binding

variable {p : Quad} {M l : ℕ} (H : Binding p M l)

/-- If the right test fails, the very last step overfills the cell with l+1 ones.
The opposite reserve cannot repair it. -/
theorem right_excess (s : ℕ) (bad : p.gap M l < 0) :
    p.lower M l 1 s (l + 1) (M - (l + 1)) <
      erase (p.lower M l 1 s) (l + 1) (M - (l + 1)) := by
  have idx := H.interior_index
  have hm : 3 ≤ M := by
    by_contra! small
    have hm₂ : M = 2 := by omega
    have hl₁ : l = 1 := by omega
    norm_num [Quad.gap, hm₂, hl₁] at bad
  let k := M - (l + 1)
  have hn : l + 1 + k = M := Nat.add_sub_of_le idx.2
  have ht : p.lower M l 1 s (l + 1) k = p.signed (l + 1) k := by
    rw [(p.terminal H.degree hn).1, Quad.signed, hn]
  change p.lower M l 1 s (l + 1) k < erase (p.lower M l 1 s) (l + 1) k
  rw [ht, ← p.erase_signed _ _ (by omega : 3 ≤ l + 1 + k)]
  apply erase_strict (by omega)
  · have hneg : p.G (M - 1) l < 0 :=
      lt_of_not_ge (fun h => bad.not_le ((H.penultimate_sign hm).mp h))
    rw [Nat.add_sub_cancel]
    apply lt_of_lt_of_le _ (H.bounds 1 s (by omega : 1 ≤ l + k)).1
    rwa [Quad.signed, show l + k = M - 1 by omega]
  · intro _
    rw [Quad.lower, if_neg (by omega : l + 1 + (k - 1) ≠ 1),
      if_pos (Or.inr (Or.inl le_rfl)), H.upper_eq (by omega : 2 ≤ l + 1 + (k - 1))]
    exact le_max_left _ _

theorem left_excess (r : ℕ) (bad : 0 < p.gap M l) :
    p.lower M l r 1 (M - (M - l + 1)) (M - l + 1) <
      erase (p.lower M l r 1) (M - (M - l + 1)) (M - l + 1) := by
  have e := H.mirror.right_excess r (by rw [p.gap_flip M l H.index]; exact neg_neg_of_pos bad)
  have hm := H.degree
  have idx := H.interior_index
  have hn : 2 ≤ M - (M - l + 1) + (M - l + 1) := by omega
  rw [p.lower_flip H.index r 1 _ _ (by omega), erase_swap (p.lower_flip H.index r 1) hn] at e
  exact e

/-- Exact criterion for independently chosen positive reserves, including M = 2. -/
theorem compatible_iff {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    p.Compatible M l r s ↔
      (2 ≤ r ∨ 0 ≤ p.gap M l) ∧ (2 ≤ s ∨ p.gap M l ≤ 0) := by
  constructor
  · intro good
    have idx := H.interior_index
    constructor
    · rcases hr.eq_or_lt with he | ht
      · subst r
        right
        by_contra! bad
        exact (H.right_excess s bad).not_le
          (good (l + 1) (M - (l + 1)) (by omega) (by omega)).1
      · exact .inl ht
    · rcases hs.eq_or_lt with he | ht
      · subst s
        right
        by_contra! bad
        exact (H.left_excess r bad).not_le
          (good (M - (M - l + 1)) (M - l + 1) (by omega) (by omega)).1
      · exact .inl ht
  · rintro ⟨right, left⟩
    apply H.compatible hr hs right
    unfold side
    rw [p.gap_flip _ _ H.index, neg_nonneg]
    exact left

theorem right_iff : p.Compatible M l 1 2 ↔ 0 ≤ p.gap M l := by
  rw [H.compatible_iff le_rfl (by decide)]
  simp

theorem left_iff : p.Compatible M l 2 1 ↔ p.gap M l ≤ 0 := by
  rw [H.compatible_iff (by decide) le_rfl]
  simp

theorem either_side : p.Compatible M l 1 2 ∨ p.Compatible M l 2 1 := by
  rw [H.right_iff, H.left_iff]
  exact le_total _ _

theorem both_iff : p.Compatible M l 1 1 ↔ p.gap M l = 0 := by
  rw [H.compatible_iff le_rfl le_rfl]
  simp [and_comm, le_antisymm_iff]

theorem both_iff_previous (hm : 3 ≤ M) :
    p.Compatible M l 1 1 ↔ ∀ i, i ≤ M - 1 → 0 ≤ p.G (M - 1) i := by
  rw [H.both_iff, H.previous_grid hm]

/-- Reducing either reserve weakly decreases the continuing mass at every count. -/
theorem continuation_mono {r s r' s' i k : ℕ} (hr : r ≤ r') (hs : s ≤ s')
    (hn : 1 ≤ i + k) :
    p.upper M i k - p.lower M l r s i k ≤ p.upper M i k - p.lower M l r' s' i k := by
  have hu : 0 ≤ p.upper M i k :=
    le_trans (H.bounds r s hn).1 (H.bounds r s hn).2.1
  apply sub_le_sub_left
  unfold Quad.lower
  split_ifs <;> first | exact le_rfl | exact hu | omega

theorem zeros_adjacent {t : ℕ} (ht : t ≤ M) (hz : p.G M t = 0) :
    l ≤ t + 1 ∧ t ≤ l + 1 := by
  have H' : Binding p M t := { H with index := ht, zero := hz }
  have a : (l : ℝ) ≤ (t : ℝ) + 1 := by linarith [H.location.2, H'.location_lo]
  have b : (t : ℝ) ≤ (l : ℝ) + 1 := by linarith [H'.location.2, H.location_lo]
  exact_mod_cast And.intro a b

/-- At two zeros the shortened, compatible tables coincide for either choice. -/
theorem double_zero (hz : p.G M (l + 1) = 0) :
    p.Compatible M l 2 1 ∧ p.Compatible M (l + 1) 1 2 ∧
    ¬ p.Compatible M l 1 2 ∧ ¬ p.Compatible M (l + 1) 2 1 ∧
    p.lower M l 2 1 = p.lower M (l + 1) 1 2 := by
  have hl := H.interior_index.2
  have H' : Binding p M (l + 1) := { H with index := hl, zero := hz }
  have a := H'.location.2
  rw [Nat.cast_add, Nat.cast_one] at a
  have h₁ : p.gap M l < 0 := by
    unfold Quad.gap
    linarith [H.interior.2]
  have h₂ : 0 < p.gap M (l + 1) := by
    simp only [Quad.gap, Nat.cast_add, Nat.cast_one]
    linarith [H.interior.1, H.location_lo]
  rw [H.left_iff, H'.right_iff, H.right_iff, H'.left_iff]
  refine ⟨h₁.le, h₂.le, h₁.not_le, h₂.not_le, ?_⟩
  funext i k
  unfold Quad.lower
  split_ifs <;> first | rfl | omega

end Binding

/-- Local proportions for yes, no and continuation, in that order. -/
structure Actions where
  yes : ℝ
  no : ℝ
  more : ℝ

/-- Inputs are the incoming lower mass, new bounds and incoming upper mass.
When there is no survivor, there is no decision to randomize. -/
def actions (lo B U hi : ℝ) : Actions :=
  if hi = lo then ⟨0, 0, 0⟩ else
    ⟨(B - lo) / (hi - lo), (hi - U) / (hi - lo), (U - B) / (hi - lo)⟩

/-- Both the conditional proportions and the resulting unconditional masses. -/
structure Realizes (lo B U hi : ℝ) (d : Actions) : Prop where
  nonneg : 0 ≤ d.yes ∧ 0 ≤ d.no ∧ 0 ≤ d.more
  empty : hi = lo → B = lo ∧ U = lo ∧ d = ⟨0, 0, 0⟩
  total : lo < hi → d.yes + d.no + d.more = 1
  success : lo + (hi - lo) * d.yes = B
  failure : hi - (hi - lo) * d.no = U
  continuation : (hi - lo) * d.more = U - B

theorem realize_actions {lo B U hi : ℝ} (h₁ : lo ≤ B) (h₂ : B ≤ U) (h₃ : U ≤ hi) :
    Realizes lo B U hi (actions lo B U hi) := by
  rcases (h₁.trans (h₂.trans h₃)).eq_or_lt with h | h
  · have hb : B = lo := by linarith
    have hu : U = lo := by linarith
    subst B U hi
    constructor <;> simp [actions]
  · have hw := sub_pos.mpr h
    have hB := sub_nonneg.mpr h₁
    have hU := sub_nonneg.mpr h₃
    have hc := sub_nonneg.mpr h₂
    simp only [actions, if_neg h.ne']
    constructor
    · exact ⟨div_nonneg hB hw.le, div_nonneg hU hw.le, div_nonneg hc hw.le⟩
    · exact fun e => False.elim (h.ne' e)
    · intro _
      field_simp
      ring
    · field_simp
    · field_simp
    · field_simp

theorem Quad.Compatible.local_actions {p : Quad} {M l r s i k : ℕ}
    (good : p.Compatible M l r s) (hn : 2 ≤ i + k) (hm : i + k ≤ M) :
    let lo := erase (p.lower M l r s) i k
    let hi := erase (p.upper M) i k
    let B := p.lower M l r s i k
    let U := p.upper M i k
    Realizes lo B U hi (actions lo B U hi) := by
  obtain ⟨h₁, h₂, h₃⟩ := good i k hn hm
  exact realize_actions h₁ h₂ h₃

theorem Binding.two_guard_actions {p : Quad} {M l i k : ℕ}
    (H : Binding p M l) (hn : 2 ≤ i + k) (hm : i + k ≤ M) :
    let lo := erase (p.lower M l 2 2) i k
    let hi := erase (p.upper M) i k
    let B := p.lower M l 2 2 i k
    let U := p.upper M i k
    Realizes lo B U hi (actions lo B U hi) :=
  H.two_guard.local_actions hn hm

/-! The binomial transform below connects the grid to the target polynomial.
The deletion identity works for an arbitrary table and every real argument. -/

open Finset

def weight (t : ℝ) (n i : ℕ) : ℝ :=
  (n.choose i : ℝ) * t ^ i * (1 - t) ^ (n - i)

def bernstein (t : ℝ) (n : ℕ) (F : Table) : ℝ :=
  ∑ i ∈ range (n + 1), weight t n i * F i (n - i)

theorem weight_one (t : ℝ) (n i : ℕ) :
    weight t (n + 1) (i + 1) * ↑(i + 1 : ℕ) =
      ((n : ℝ) + 1) * t * weight t n i := by
  have e : (((n + 1).choose (i + 1) : ℕ) : ℝ) * ↑(i + 1 : ℕ) =
      ((n : ℝ) + 1) * (n.choose i : ℝ) := by
    exact_mod_cast (Nat.succ_mul_choose_eq n i).symm
  unfold weight
  rw [Nat.succ_sub_succ_eq_sub, pow_succ]
  calc
    _ = (((n + 1).choose (i + 1) : ℕ) : ℝ) * ↑(i + 1 : ℕ) *
        (t * t ^ i * (1 - t) ^ (n - i)) := by ring
    _ = _ := by rw [e]; ring

theorem weight_zero (t : ℝ) (n i : ℕ) (hi : i ≤ n) :
    weight t (n + 1) i * ↑(n + 1 - i : ℕ) =
      ((n : ℝ) + 1) * (1 - t) * weight t n i := by
  have e : (((n + 1).choose i : ℕ) : ℝ) * ↑(n + 1 - i : ℕ) =
      (n.choose i : ℝ) * (n + 1 : ℝ) := by
    exact_mod_cast (Nat.choose_mul_succ_eq n i).symm
  unfold weight
  rw [show (1 - t) ^ (n + 1 - i) = (1 - t) ^ (n - i) * (1 - t) by
    rw [show n + 1 - i = n - i + 1 by omega, pow_succ]]
  calc
    _ = (((n + 1).choose i : ℕ) : ℝ) * ↑(n + 1 - i : ℕ) *
        (t ^ i * (1 - t) ^ (n - i) * (1 - t)) := by ring
    _ = _ := by rw [e]; ring

theorem bernstein_erase (t : ℝ) (n : ℕ) (F : Table) :
    bernstein t (n + 1) (erase F) = bernstein t n F := by
  let A := fun i : ℕ => weight t (n + 1) i * i * F (i - 1) (n + 1 - i)
  let B := fun i : ℕ => weight t (n + 1) i * ↑(n + 1 - i : ℕ) * F i (n + 1 - i - 1)
  have hA : ∑ i ∈ range (n + 1 + 1), A i = ((n : ℝ) + 1) * t * bernstein t n F := by
    rw [sum_range_succ', show A 0 = 0 by simp [A], add_zero, bernstein, mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [A]
    rw [weight_one, Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub, mul_assoc]
  have hB : ∑ i ∈ range (n + 1 + 1), B i =
      ((n : ℝ) + 1) * (1 - t) * bernstein t n F := by
    rw [sum_range_succ, show B (n + 1) = 0 by simp [B], add_zero, bernstein, mul_sum]
    apply sum_congr rfl
    intro i hi
    have he : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    dsimp only [B]
    rw [weight_zero t n i he, show n + 1 - i - 1 = n - i by omega, mul_assoc]
  have hp : 0 < (n : ℝ) + 1 := by positivity
  apply mul_left_cancel₀ hp.ne'
  calc
    _ = (∑ i ∈ range (n + 1 + 1), A i) + ∑ i ∈ range (n + 1 + 1), B i := by
      rw [bernstein, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have he := mem_range.mp hi
      have hsum : (i : ℝ) + ↑(n + 1 - i : ℕ) = (n : ℝ) + 1 := by
        exact_mod_cast Nat.add_sub_of_le (Nat.le_of_lt_succ he)
      dsimp only [A, B, erase]
      rw [hsum]
      field_simp
      ring
    _ = _ := by rw [hA, hB]; ring

theorem Quad.bernstein_identity (p : Quad) (t : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    bernstein t n p.signed = p.h + p.c * (t - p.a) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [bernstein, sum_range_succ, weight, Nat.choose, signed, G, eval]
    ring
  | succ n hn ih =>
    rw [← ih, ← bernstein_erase t n p.signed]
    unfold bernstein
    apply sum_congr rfl
    intro i hi
    have he := mem_range.mp hi
    rw [p.erase_signed _ _ (by omega : 3 ≤ i + (n + 1 - i))]

end

#print axioms Quad.coefficient
#print axioms Quad.bernstein_identity
#print axioms Binding.location
#print axioms Binding.displacement
#print axioms Quad.erase_signed
#print axioms Binding.bounds
#print axioms Binding.two_guard
#print axioms Binding.two_guard_actions
#print axioms Binding.right_excess
#print axioms Binding.left_excess
#print axioms Binding.compatible_iff
#print axioms Binding.continuation_mono
#print axioms Binding.previous_zeros
#print axioms Binding.both_iff_previous
#print axioms Binding.double_zero

end TwoGuard
