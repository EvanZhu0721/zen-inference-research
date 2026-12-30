import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

/-!
# The finite certificate for recursive majority of three

The integer and real formulas use the same three minority positions.
A pair records the masses for labels zero and one, in that order.
-/

namespace Zen.M3Grid

section Formulas

-- Only the operations and literals are needed for computation. In particular,
-- the integer certificate can be checked without any axioms of arithmetic.
variable {R : Type} [Add R] [Sub R] [Mul R] [Max R]
variable [OfNat R 0] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 7]
variable [OfNat R 9] [OfNat R 50] [OfNat R 131]

def L (s : R) : R × R := (7 - s, 7 + s)

/-- In each row, the first components now select the bits of the minority
word and the second components select its complement. -/
def rows (f : R × R → R × R → R × R → R) (x y z : R × R) : R :=
  f x.swap y z + f x y.swap z + f x y z.swap

def mass₀ (x y z : R × R) : R :=
  rows (fun a b c => a.1 * b.1 * c.1) x y z

def mass₁ (x y z : R × R) : R :=
  rows (fun a b c => a.2 * b.2 * c.2) x y z

/-- In the term for one child both outside factors use the original word. -/
def charge (h : R → R → R) (a b c : R × R) : R :=
  h a.1 a.2 * (b.1 * c.1) +
  h b.1 b.2 * (a.1 * c.1) +
  h c.1 c.2 * (a.1 * b.1)

def score (a b : R) : R :=
  9 * max (b - a) 0 + 2 * max (3 * a - 4 * b) 0

def scaled (x y z : R × R) : R :=
  131 * score (mass₀ x y z) (mass₁ x y z) - 50 * rows (charge score) x y z

end Formulas

def payoff (x y z : ℤ) : ℤ := scaled (L x) (L y) (L z)

inductive Knot where
  | m7 | m1 | zero | p1 | p7

open Knot

def coord : Knot → ℤ
  | m7 => -7
  | m1 => -1
  | zero => 0
  | p1 => 1
  | p7 => 7

/-- The 35 entries of VALUES, keyed by their nondecreasing triples. -/
def entry : Knot → Knot → Knot → Option ℤ
  | m7, m7, m7 => some (-3704400)
  | m7, m7, m1 => some (-1368864)
  | m7, m7, zero => some (-979608)
  | m7, m7, p1 => some (-766752)
  | m7, m7, p7 => some (-312816)
  | m7, m1, m1 => some (-479808)
  | m7, m1, zero => some (-390432)
  | m7, m1, p1 => some (-308112)
  | m7, m1, p7 => some 149352
  | m7, zero, zero => some (-311052)
  | m7, zero, p1 => some (-231672)
  | m7, zero, p7 => some 226380
  | m7, p1, p1 => some (-155232)
  | m7, p1, p7 => some 303408
  | m7, p7, p7 => some 765576
  | m1, m1, m1 => some (-148752)
  | m1, m1, zero => some (-93576)
  | m1, m1, p1 => some (-40416)
  | m1, m1, p7 => some 272832
  | m1, zero, zero => some (-44100)
  | m1, zero, p1 => some 4200
  | m1, zero, p7 => some 293412
  | m1, p1, p1 => some 48456
  | m1, p1, p7 => some 313992
  | m1, p7, p7 => some 437472
  | zero, zero, zero => some 0
  | zero, zero, p1 => some 43512
  | zero, zero, p7 => some 304584
  | zero, p1, p1 => some 82404
  | zero, p1, p7 => some 315756
  | zero, p7, p7 => some 382788
  | p1, p1, p1 => some 115992
  | p1, p1, p7 => some 317520
  | p1, p7, p7 => some 328104
  | p7, p7, p7 => some 0
  | _, _, _ => none

private def orderPair (a b : Knot) : Knot × Knot :=
  if coord a ≤ coord b then (a, b) else (b, a)

def lookup (x y z : Knot) : Option ℤ :=
  let (a, b) := orderPair x y
  let (c, d) := orderPair b z
  let (e, f) := orderPair a c
  entry e f d

theorem covered (x y z : Knot) : (lookup x y z).isSome = true := by
  cases x <;> cases y <;> cases z <;> decide

def table (x y z : Knot) : ℤ := (lookup x y z).get (covered x y z)

/-- Two generating transpositions and agreement on the ordered triples. -/
theorem table_spec (x y z : Knot) :
    table x y z = table y x z ∧ table x y z = table x z y ∧
    (coord x ≤ coord y → coord y ≤ coord z → entry x y z = some (table x y z)) := by
  cases x <;> cases y <;> cases z <;> decide

section Conditions

variable {R : Type} [Add R] [Sub R] [Mul R] [LE R]

/-- The left endpoint gets the length of the right interval. -/
def Chord (p f : Knot → R) (a b c : Knot) : Prop :=
  let u := p c - p b
  let w := p b - p a
  u * f a + w * f c ≤ (u + w) * f b

def Slopes (p f : Knot → R) : Prop :=
  Chord p f m7 m1 zero ∧ Chord p f m1 zero p1 ∧ Chord p f zero p1 p7

def Lines (p : Knot → R) (v : Knot → Knot → Knot → R) (x y : Knot) : Prop :=
  Slopes p (fun t => v t x y) ∧
  Slopes p (fun t => v x t y) ∧
  Slopes p (fun t => v x y t)

structure Certificate [OfNat R 0] (p : Knot → R) (v : Knot → Knot → Knot → R)
    (g : R → R → R → R) : Prop where
  vertex (x y z : Knot) : g (p x) (p y) (p z) ≤ v x y z
  lines (x y : Knot) : Lines p v x y
  center : v zero zero zero = 0

end Conditions

theorem center : table zero zero zero = 0 := by decide

theorem vertex (x y z : Knot) :
    payoff (coord x) (coord y) (coord z) ≤ table x y z := by
  cases x <;> cases y <;> cases z <;> decide

theorem lines (x y : Knot) : Lines coord table x y := by
  unfold Lines Slopes Chord
  cases x <;> cases y <;> decide

theorem integerCertificate : Certificate coord table payoff :=
  ⟨vertex, lines, center⟩

#print axioms covered
#print axioms table_spec
#print axioms vertex
#print axioms lines
#print axioms center
#print axioms integerCertificate

noncomputable section

def H (a b : ℝ) : ℝ :=
  (3 / 5) * max (b - a) 0 + (2 / 5) * max (a - (4 / 3) * b) 0

def M₀ (x y z : ℝ × ℝ) : ℝ := mass₀ x y z / 3

def M₁ (x y z : ℝ × ℝ) : ℝ := mass₁ x y z / 3

def B (x y z : ℝ × ℝ) : ℝ := rows (charge H) x y z / 3

def gap (r : ℝ) (x y z : ℝ × ℝ) : ℝ :=
  r * H (M₀ x y z) (M₁ x y z) - B x y z

def GAt (r s t u : ℝ) : ℝ := 2250 * gap r (L s) (L t) (L u)

def G : ℝ → ℝ → ℝ → ℝ := GAt (131 / 50)

theorem score_eq (a b : ℝ) : score a b = 15 * H a b := by
  have h : max (3 * a - 4 * b) 0 = 3 * max (a - (4 / 3) * b) 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3), mul_zero]
    congr 1
    ring
  unfold score H
  rw [h]
  ring

theorem H_scale (r a b : ℝ) (hr : 0 ≤ r) : H (r * a) (r * b) = r * H a b := by
  unfold H
  rw [← mul_sub, show r * a - 4 / 3 * (r * b) = r * (a - 4 / 3 * b) by ring]
  have h (t : ℝ) : max (r * t) 0 = r * max t 0 := by
    rw [mul_max_of_nonneg _ _ hr, mul_zero]
  rw [h, h]
  ring

theorem bill_eq (x y z : ℝ × ℝ) : rows (charge score) x y z = 45 * B x y z := by
  have h (a b c : ℝ × ℝ) : charge score a b c = 15 * charge H a b c := by
    unfold charge
    rw [score_eq, score_eq, score_eq]
    ring
  unfold B rows
  rw [h, h, h]
  ring

theorem parent_eq (x y z : ℝ × ℝ) :
    score (mass₀ x y z) (mass₁ x y z) = 45 * H (M₀ x y z) (M₁ x y z) := by
  have h (a b : ℝ) : H (a / 3) (b / 3) = (1 / 3) * H a b := by
    rw [← H_scale _ _ _ (div_nonneg zero_le_one (by norm_num : (0 : ℝ) ≤ 3))]
    congr 1 <;> ring
  unfold M₀ M₁
  rw [h, score_eq]
  ring

theorem scaled_eq (s t u : ℝ) : scaled (L s) (L t) (L u) = G s t u := by
  unfold scaled G GAt gap
  rw [parent_eq, bill_eq]
  ring

/-- The integer computation has the paper's exact normalization, even off the grid. -/
theorem payoff_eq_G (s t u : ℤ) : (payoff s t u : ℝ) = G s t u := by
  rw [← scaled_eq]
  simp only [payoff, scaled, mass₀, mass₁, rows, charge, L, Prod.fst_swap, Prod.snd_swap,
    score, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_max, Int.cast_zero,
    Int.cast_ofNat]

def point (x : Knot) : ℝ := coord x

def value (x y z : Knot) : ℝ := table x y z

theorem cast_chord {p f : Knot → ℤ} {a b c : Knot} (h : Chord p f a b c) :
    Chord (fun t => (p t : ℝ)) (fun t => (f t : ℝ)) a b c := by
  simpa only [Chord, Int.cast_add, Int.cast_sub, Int.cast_mul] using
    (Int.cast_le (R := ℝ)).mpr h

theorem cast_slopes {p f : Knot → ℤ} (h : Slopes p f) :
    Slopes (fun t => (p t : ℝ)) (fun t => (f t : ℝ)) :=
  ⟨cast_chord h.1, cast_chord h.2.1, cast_chord h.2.2⟩

theorem realCertificate : Certificate point value G where
  vertex x y z := by
    unfold point value
    rw [← payoff_eq_G]
    exact Int.cast_le.mpr (vertex x y z)
  lines x y := by
    obtain ⟨hx, hy, hz⟩ := lines x y
    exact ⟨cast_slopes hx, cast_slopes hy, cast_slopes hz⟩
  center := by rw [value, center, Int.cast_zero]

/-! ## Normalization of a single transcript -/

def d (x : ℝ × ℝ) : ℝ := (x.1 + x.2) / 2

def signal (x : ℝ × ℝ) : ℝ := 7 * (x.2 - x.1) / (x.1 + x.2)

def stretch (a : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (a * x.1, a * x.2)

def Nonnegative (x : ℝ × ℝ) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2

theorem signal_bounds {x : ℝ × ℝ} (hx : Nonnegative x) :
    -7 ≤ signal x ∧ signal x ≤ 7 := by
  unfold signal
  rcases (add_nonneg hx.1 hx.2).eq_or_lt with h | h
  · norm_num [← h]
  · rw [le_div_iff h, div_le_iff h]
    constructor <;> apply sub_nonneg.mp
    · rw [show 7 * (x.2 - x.1) - -7 * (x.1 + x.2) = 14 * x.2 by ring]
      exact mul_nonneg (by norm_num) hx.2
    · rw [show 7 * (x.1 + x.2) - 7 * (x.2 - x.1) = 14 * x.1 by ring]
      exact mul_nonneg (by norm_num) hx.1

/-- If both masses vanish, the choice of signal disappears under scaling. -/
theorem recover {x : ℝ × ℝ} (hx : Nonnegative x) :
    stretch (d x / 7) (L (signal x)) = x := by
  have h : (x.1 + x.2) * signal x = 7 * (x.2 - x.1) := by
    by_cases hsum : x.1 + x.2 = 0
    · have ha := le_antisymm ((le_add_of_nonneg_right hx.2).trans hsum.le) hx.1
      have hb := le_antisymm ((le_add_of_nonneg_left hx.1).trans hsum.le) hx.2
      rw [hsum, ha, hb]
      ring
    · rw [signal, mul_comm, div_mul_cancel₀ _ hsum]
  have hs : d x / 7 * signal x = (x.2 - x.1) / 2 := by
    calc
      _ = ((x.1 + x.2) * signal x) / 14 := by unfold d; ring
      _ = _ := by rw [h]; ring
  apply Prod.ext <;> dsimp only [stretch, L]
  · rw [mul_sub, hs, d]
    ring
  · rw [mul_add, hs, d]
    ring

theorem gap_scale (r a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (x y z : ℝ × ℝ) :
    gap r (stretch a x) (stretch b y) (stretch c z) = (a * b * c) * gap r x y z := by
  have hm₀ : M₀ (stretch a x) (stretch b y) (stretch c z) = (a * b * c) * M₀ x y z := by
    simp only [M₀, mass₀, rows, stretch, Prod.fst_swap]
    ring
  have hm₁ : M₁ (stretch a x) (stretch b y) (stretch c z) = (a * b * c) * M₁ x y z := by
    simp only [M₁, mass₁, rows, stretch, Prod.snd_swap]
    ring
  have hB : B (stretch a x) (stretch b y) (stretch c z) = (a * b * c) * B x y z := by
    simp only [B, rows, charge, stretch, Prod.fst_swap, Prod.snd_swap,
      H_scale a _ _ ha, H_scale b _ _ hb, H_scale c _ _ hc]
    ring
  unfold gap
  rw [hm₀, hm₁, hB, H_scale _ _ _ (mul_nonneg (mul_nonneg ha hb) hc)]
  ring

/-- This pointwise identity includes a zero mass pair. No probability law is assumed. -/
theorem normalize_gap (r : ℝ) {x y z : ℝ × ℝ}
    (hx : Nonnegative x) (hy : Nonnegative y) (hz : Nonnegative z) :
    gap r x y z =
      d x * d y * d z * GAt r (signal x) (signal y) (signal z) / (2250 * 7 ^ 3) := by
  have hs {v : ℝ × ℝ} (hv : Nonnegative v) : 0 ≤ d v / 7 :=
    div_nonneg (div_nonneg (add_nonneg hv.1 hv.2) (by norm_num)) (by norm_num)
  have h := gap_scale r _ _ _ (hs hx) (hs hy) (hs hz)
    (L (signal x)) (L (signal y)) (L (signal z))
  rw [recover hx, recover hy, recover hz] at h
  rw [h, GAt]
  ring

/-! ## How far can this particular table go? -/

theorem GAt_mono {r r' : ℝ} (hr : r ≤ r') (s t u : ℝ) :
    GAt r s t u ≤ GAt r' s t u := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2250)
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_right hr
  exact add_nonneg (mul_nonneg (by norm_num) (le_max_right _ _))
    (mul_nonneg (by norm_num) (le_max_right _ _))

/-- This vertex is tight and its parent score is strictly positive. -/
theorem sharp_gap (r : ℝ) :
    GAt r (point m7) (point m7) (point m1) - value m7 m7 m1 =
      352800 * (r - 131 / 50) := by
  have tight : G (point m7) (point m7) (point m1) = value m7 m7 m1 := by
    unfold point value
    rw [← payoff_eq_G]
    exact congrArg (fun i : ℤ => (i : ℝ))
      (show payoff (coord m7) (coord m7) (coord m1) = table m7 m7 m1 by decide)
  let x := L (point m7)
  let z := L (point m1)
  have hp : H (M₀ x x z) (M₁ x x z) = 784 / 5 := by
    norm_num [H, M₀, M₁, mass₀, mass₁, rows, x, z, point, coord, L, max_def]
  rw [← tight]
  change 2250 * (r * H (M₀ x x z) (M₁ x x z) - B x x z) -
    2250 * (131 / 50 * H (M₀ x x z) (M₁ x x z) - B x x z) = _
  rw [hp]
  ring

/-- Only the coefficient varies. The witness and the score are fixed. -/
theorem fixed_table_iff (r : ℝ) :
    Certificate point value (GAt r) ↔ r ≤ 131 / 50 := by
  constructor
  · intro h
    have hw := sub_nonpos.mpr (h.vertex m7 m7 m1)
    rw [sharp_gap] at hw
    exact le_of_not_gt fun hgt => (not_lt_of_ge hw) (mul_pos (by norm_num) (sub_pos.mpr hgt))
  · intro hr
    exact ⟨fun x y z => (GAt_mono hr _ _ _).trans (realCertificate.vertex x y z),
      realCertificate.lines, realCertificate.center⟩

#print axioms scaled_eq
#print axioms payoff_eq_G
#print axioms realCertificate
#print axioms signal_bounds
#print axioms normalize_gap
#print axioms sharp_gap
#print axioms fixed_table_iff

end

end Zen.M3Grid
