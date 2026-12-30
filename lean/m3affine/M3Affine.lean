import Move
import TernaryGrid
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Fin.VecNotation

/-!
# The coordinate sections of the ternary payoff

The entry point is `M3Move.Ternary.G`. We compare its finite products with the
ordered triples in `Zen.M3Grid`, then work directly with the products to prove
convexity. All coordinates, likelihood entries and weights are real.
-/

noncomputable section

namespace M3Affine

open Finset M3Move M3Move.Ternary

/-! ## Matching rows before taking the score -/

/-- Select the bit and its complement, in that order. -/
def pair (l : Likelihood J) (i : J) (b : Bool := false) : ℝ × ℝ :=
  (l i b, l i (!b))

theorem mass_false (l : Likelihood J) :
    M false l = Zen.M3Grid.M₀ (pair l 0) (pair l 1) (pair l 2) := by
  simp only [M, Fin.sum_univ_three, Fin.prod_univ_three]
  rfl

theorem mass_true (l : Likelihood J) :
    M true l = Zen.M3Grid.M₁ (pair l 0) (pair l 1) (pair l 2) := by
  simp only [M, Fin.sum_univ_three, Fin.prod_univ_three]
  rfl

/-- Check one arbitrary word. The two outside factors retain their original bits. -/
theorem charge_row (l : Likelihood J) (y : J → Bool) :
    ∑ j, charge l y j = Zen.M3Grid.charge Zen.M3Grid.H
      (pair l 0 (y 0)) (pair l 1 (y 1)) (pair l 2 (y 2)) := by
  have e₀ : univ.erase (0 : J) = {1, 2} := by decide
  have e₁ : univ.erase (1 : J) = {0, 2} := by decide
  have e₂ : univ.erase (2 : J) = {0, 1} := by decide
  simp only [Fin.sum_univ_three, charge, e₀, e₁, e₂,
    prod_pair (by decide : (1 : J) ≠ 2), prod_pair (by decide : (0 : J) ≠ 2),
    prod_pair (by decide : (0 : J) ≠ 1)]
  rfl

theorem bill_eq (l : Likelihood J) :
    B l = Zen.M3Grid.B (pair l 0) (pair l 1) (pair l 2) := by
  rw [B, Fin.sum_univ_three, charge_row, charge_row, charge_row]
  rfl

/-- The grid's score takes unaveraged masses, whereas Move's score takes a
likelihood array. The factor 45 includes both the factor 15 and the row count. -/
theorem parent_score (l : Likelihood J) :
    Zen.M3Grid.score (Zen.M3Grid.mass₀ (pair l 0) (pair l 1) (pair l 2))
      (Zen.M3Grid.mass₁ (pair l 0) (pair l 1) (pair l 2)) = 45 * score l := by
  rw [Zen.M3Grid.parent_eq, score, mass_false, mass_true]
  rfl

theorem gap_eq (l : Likelihood J) :
    gap l = Zen.M3Grid.gap (131/50) (pair l 0) (pair l 1) (pair l 2) := by
  rw [gap, score, mass_false, mass_true, bill_eq]
  rfl

/-- Both sides already include 2250. This identity holds off the grid too. -/
theorem G_eq (s : J → ℝ) : G s = Zen.M3Grid.G (s 0) (s 1) (s 2) := by
  rw [G, gap_eq]
  rfl

theorem G_xyz (x y z : ℝ) : G ![x, y, z] = Zen.M3Grid.G x y z :=
  G_eq ![x, y, z]

open Zen.M3Grid (Knot point value)

theorem G_node (i j k : Knot) :
    G ![point i, point j, point k] = Zen.M3Grid.G (point i) (point j) (point k) :=
  G_xyz _ _ _

/-- Equality concerns the two payoffs. The certificate gives an inequality for the table. -/
theorem G_node_le (i j k : Knot) : G ![point i, point j, point k] ≤ value i j k :=
  (G_node i j k).trans_le (Zen.M3Grid.realCertificate.vertex i j k)

/-! ## Preservation of two-point means on a coordinate line -/

/-- This is the equality in Jensen's inequality. -/
def KeepsMeans (D : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a * x + b * y) = a * f x + b * f y

namespace KeepsMeans

variable {D : Set ℝ} {f g : ℝ → ℝ}

theorem affine (c d : ℝ) : KeepsMeans D (fun t => c * t + d) := by
  intro x _ y _ a b _ _ hab
  calc
    _ = c * (a * x + b * y) + (a + b) * d := by rw [hab, one_mul]
    _ = _ := by ring

theorem add (hf : KeepsMeans D f) (hg : KeepsMeans D g) :
    KeepsMeans D (fun t => f t + g t) := by
  intro x hx y hy a b ha hb hab
  simp only [hf x hx y hy a b ha hb hab, hg x hx y hy a b ha hb hab]
  ring

theorem scale (c : ℝ) (hf : KeepsMeans D f) :
    KeepsMeans D (fun t => c * f t) := by
  intro x hx y hy a b ha hb hab
  simp only [hf x hx y hy a b ha hb hab]
  ring

theorem sum {I : Type*} [Fintype I] {F : I → ℝ → ℝ}
    (h : ∀ i, KeepsMeans D (F i)) : KeepsMeans D (fun t => ∑ i, F i t) := by
  intro x hx y hy a b ha hb hab
  simp only [fun i => h i x hx y hy a b ha hb hab, sum_add_distrib, mul_sum]

/-- A single varying factor suffices. Outside factors can have either sign or vanish. -/
theorem prod {I : Type*} [Fintype I] [DecidableEq I] (j : I) (F : I → ℝ → ℝ)
    (hj : KeepsMeans D (F j)) (h : ∀ i, i ≠ j → ∀ t, F i t = F i 0) :
    KeepsMeans D (fun t => ∏ i, F i t) := by
  have split (t : ℝ) : ∏ i, F i t = (∏ i ∈ univ.erase j, F i 0) * F j t := by
    rw [← prod_erase_mul univ (fun i => F i t) (mem_univ j)]
    exact congrArg (· * F j t) (prod_congr rfl fun i hi => h i (mem_erase.mp hi).1 t)
  simp_rw [split]
  exact hj.scale _

/-- On either closed half-line an outer maximum with zero has a fixed branch. -/
theorem posPart (hf : KeepsMeans D f)
    (hs : (∀ t ∈ D, f t ≤ 0) ∨ (∀ t ∈ D, 0 ≤ f t)) :
    KeepsMeans D (fun t => max (f t) 0) := by
  intro x hx y hy a b ha hb hab
  simp only [hf x hx y hy a b ha hb hab]
  rcases hs with h | h
  · rw [max_eq_right (h x hx), max_eq_right (h y hy), mul_zero, mul_zero, add_zero,
      max_eq_right (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (h x hx))
        (mul_nonpos_of_nonneg_of_nonpos hb (h y hy)))]
  · rw [max_eq_left (h x hx), max_eq_left (h y hy),
      max_eq_left (add_nonneg (mul_nonneg ha (h x hx)) (mul_nonneg hb (h y hy)))]

theorem hinge {l u r : ℝ} (hr : u ≤ r ∨ r ≤ l) (c : ℝ) :
    KeepsMeans (Set.Icc l u) (fun t => max (c * (t - r)) 0) := by
  apply posPart
  · simpa only [sub_eq_add_neg, mul_add, mul_neg] using
      (affine (D := Set.Icc l u) c (-(c * r)))
  rcases hr with h | h <;> rcases le_total 0 c with hc | hc
  · exact Or.inl fun _ ht => mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (ht.2.trans h))
  · exact Or.inr fun _ ht => mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr (ht.2.trans h))
  · exact Or.inr fun _ ht => mul_nonneg hc (sub_nonneg.mpr (h.trans ht.1))
  · exact Or.inl fun _ ht => mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr (h.trans ht.1))

end KeepsMeans

/-- No breakpoint is strictly between the endpoints. A tie is allowed on either side. -/
def Uncut (l u : ℝ) : Prop :=
  (u ≤ -1 ∨ -1 ≤ l) ∧ (u ≤ 0 ∨ 0 ≤ l) ∧ (u ≤ 1 ∨ 1 ≤ l)

/-- The parameter itself fills slot j. All other coordinates stay fixed. -/
structure AxisPath (j : J) (s : ℝ → J → ℝ) : Prop where
  vary : ∀ t, s t j = t
  fixed : ∀ i, i ≠ j → ∀ t, s t i = s 0 i

namespace AxisPath

variable {j : J} {s : ℝ → J → ℝ} {l u : ℝ}

/-- Every likelihood entry in the moving slot is globally affine. -/
theorem entry (h : AxisPath j s) (D : Set ℝ) (b : Bool) :
    KeepsMeans D (fun t => shape 7 (s t) j b) := by
  cases b
  · simpa [shape, h.vary, sub_eq_add_neg, add_comm] using
      (KeepsMeans.affine (D := D) (-1) 7)
  · simpa [shape, h.vary, add_comm] using (KeepsMeans.affine (D := D) 1 7)

/-- Reversing the directed score moves the second breakpoint from -1 to +1. -/
theorem local_score (h : AxisPath j s) (hu : Uncut l u) (b : Bool) :
    KeepsMeans (Set.Icc l u) (fun t => H (shape 7 (s t) j b) (shape 7 (s t) j (!b))) := by
  rcases hu with ⟨hm, hz, hp⟩
  cases b
  · simp only [H, shape, h.vary, Bool.not_false, Bool.false_eq_true, if_false, if_true]
    have h₁ (t : ℝ) : 7 + t - (7 - t) = 2 * (t - 0) := by ring
    have h₂ (t : ℝ) : 7 - t - 4/3 * (7 + t) = (-7/3) * (t - -1) := by ring
    simp_rw [h₁, h₂]
    exact ((KeepsMeans.hinge hz 2).scale _).add ((KeepsMeans.hinge hm (-7/3)).scale _)
  · simp only [H, shape, h.vary, Bool.not_true, Bool.false_eq_true, if_false, if_true]
    have h₁ (t : ℝ) : 7 - t - (7 + t) = -2 * (t - 0) := by ring
    have h₂ (t : ℝ) : 7 + t - 4/3 * (7 - t) = (7/3) * (t - 1) := by ring
    simp_rw [h₁, h₂]
    exact ((KeepsMeans.hinge hz (-2)).scale _).add ((KeepsMeans.hinge hp (7/3)).scale _)

/-- Product across a word with no charge. -/
theorem word (h : AxisPath j s) (D : Set ℝ) (y : J → Bool) :
    KeepsMeans D (fun t => ∏ i, shape 7 (s t) i (y i)) := by
  apply KeepsMeans.prod j (fun i t => shape 7 (s t) i (y i)) (h.entry D (y j))
  intro i hi t
  simp only [shape, h.fixed i hi t]

theorem mass (h : AxisPath j s) (D : Set ℝ) (b : Bool) :
    KeepsMeans D (fun t => M b (shape 7 (s t))) := by
  simp only [M, div_eq_inv_mul]
  exact (KeepsMeans.sum (F := fun k t => ∏ i, shape 7 (s t) i (row k b i))
    (fun k => h.word D (row k b))).scale _

/-- Write the charged row as a product as well, so that even when the moving
index differs from the charged index only one factor varies. -/
def factor (a : Likelihood J) (y : J → Bool) (k i : J) : ℝ :=
  if i = k then H (a i (y i)) (a i (!y i)) else a i (y i)

theorem charge_prod (a : Likelihood J) (y : J → Bool) (k : J) :
    charge a y k = ∏ i, factor a y k i := by
  rw [← mul_prod_erase univ (factor a y k) (mem_univ k), charge]
  have hk : factor a y k k = H (a k (y k)) (a k (!y k)) := if_pos rfl
  rw [hk]
  exact congrArg (_ * ·) (prod_congr rfl fun i hi => (if_neg (mem_erase.mp hi).1).symm)

theorem charged_word (h : AxisPath j s) (hu : Uncut l u) (y : J → Bool) (k : J) :
    KeepsMeans (Set.Icc l u) (fun t => charge (shape 7 (s t)) y k) := by
  simp_rw [charge_prod]
  apply KeepsMeans.prod j (fun i t => factor (shape 7 (s t)) y k i)
  · by_cases he : j = k
    · simp only [factor, if_pos he]
      exact h.local_score hu (y j)
    · simp only [factor, if_neg he]
      exact h.entry _ (y j)
  · intro i hi t
    simp only [factor, shape, h.fixed i hi t]

theorem bill (h : AxisPath j s) (hu : Uncut l u) :
    KeepsMeans (Set.Icc l u) (fun t => B (shape 7 (s t))) := by
  simp only [B, div_eq_inv_mul]
  refine KeepsMeans.scale _ (KeepsMeans.sum
    (F := fun k t => ∑ i, charge (shape 7 (s t)) (row k false) i) fun k => ?_)
  exact KeepsMeans.sum (F := fun i t => charge (shape 7 (s t)) (row k false) i)
    (h.charged_word hu (row k false))

end AxisPath

/-! ## Convexity of the parent score -/

theorem positive_part_mix (x y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 :=
  max_le
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))

/-- Positive linear combinations suffice. The weights need not sum to one here. -/
theorem H_mix (x y z w : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    H (a * x + b * z) (a * y + b * w) ≤ a * H x y + b * H z w := by
  unfold H
  rw [show a*y + b*w - (a*x + b*z) = a*(y-x) + b*(w-z) by ring,
    show a*x + b*z - 4/3 * (a*y + b*w) = a*(x-4/3*y) + b*(z-4/3*w) by ring]
  linarith only [positive_part_mix (y-x) (w-z) ha hb,
    positive_part_mix (x-4/3*y) (z-4/3*w) ha hb]

/-- Jensen on any axis of the original posterior vector. No bounds on the fixed
coordinates or positivity of the shape entries are needed for this inequality. -/
theorem AxisPath.G_convex {j : J} {s : ℝ → J → ℝ} {l u : ℝ}
    (h : AxisPath j s) (hu : Uncut l u) :
    ConvexOn ℝ (Set.Icc l u) (fun t => G (s t)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hm (c : Bool) := h.mass _ c x hx y hy a b ha hb hab
  have hB := h.bill hu x hx y hy a b ha hb hab
  simp only [smul_eq_mul, G, gap, score, hm, hB]
  linarith only [H_mix (M false (shape 7 (s x))) (M true (shape 7 (s x)))
    (M false (shape 7 (s y))) (M true (shape 7 (s y))) ha hb]

/-- Direct vector form for updating a single posterior coordinate. -/
theorem G_update {l u : ℝ} (hu : Uncut l u) (s : J → ℝ) (j : J) :
    ConvexOn ℝ (Set.Icc l u) (fun t => G (Function.update s j t)) := by
  apply AxisPath.G_convex (j := j) _ hu
  exact ⟨fun t => Function.update_same j t s, fun i hi t =>
    (Function.update_noteq hi t s).trans (Function.update_noteq hi 0 s).symm⟩

/-! ## Closed cells, in x, y, z order -/

/-- Three curried tests in the order of the interpolation interface.
The other two coordinates range over all reals. -/
def ConvexLines (l u : ℝ) : Prop :=
  (∀ y z, ConvexOn ℝ (Set.Icc l u) (fun x => G ![x, y, z])) ∧
  (∀ x z, ConvexOn ℝ (Set.Icc l u) (fun y => G ![x, y, z])) ∧
  (∀ x y, ConvexOn ℝ (Set.Icc l u) (fun z => G ![x, y, z]))

theorem G_lines {l u : ℝ} (hu : Uncut l u) : ConvexLines l u := by
  have indices : ∀ i : J, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  refine ⟨fun _ _ => AxisPath.G_convex (j := 0) ?_ hu,
    fun _ _ => AxisPath.G_convex (j := 1) ?_ hu,
    fun _ _ => AxisPath.G_convex (j := 2) ?_ hu⟩
  all_goals
    refine ⟨fun _ => rfl, fun i hi t => ?_⟩
    rcases indices i with rfl | rfl | rfl <;> first | rfl | exact (hi rfl).elim

/-- An adjacent interval cannot straddle another node of an increasing grid. -/
theorem node_outside {n : ℕ} {k : ℕ → ℝ} (step : ∀ i, i < n → k i < k (i + 1))
    {r : ℝ} (hr : ∃ j, j ≤ n ∧ k j = r) (i : ℕ) (hi : i < n) :
    k (i + 1) ≤ r ∨ r ≤ k i := by
  obtain ⟨j, hj, rfl⟩ := hr
  have inc {a b : ℕ} (h : a ≤ b) (hb : b ≤ n) : k a ≤ k b := by
    induction b, h using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (ih (by omega)).trans (step b hb).le
  rcases le_or_gt j i with h | h
  · exact Or.inr (inc h hi.le)
  · exact Or.inl (inc h hj)

/-- Use with the step and breakpoint proofs of any one interpolation grid. -/
theorem G_cellwise {n : ℕ} {k : ℕ → ℝ} (step : ∀ i, i < n → k i < k (i + 1))
    (breaks : (∃ j, j ≤ n ∧ k j = -1) ∧ (∃ j, j ≤ n ∧ k j = 0) ∧ (∃ j, j ≤ n ∧ k j = 1))
    (i : ℕ) (hi : i < n) : ConvexLines (k i) (k (i + 1)) :=
  G_lines ⟨node_outside step breaks.1 i hi, node_outside step breaks.2.1 i hi,
    node_outside step breaks.2.2 i hi⟩

/-- Only indices 0 through 4 are used, in the same order as the real grid. -/
def node : ℕ → Knot
  | 0 => .m7
  | 1 => .m1
  | 2 => .zero
  | 3 => .p1
  | _ => .p7

theorem G_cells (i : ℕ) (hi : i < 4) :
    ConvexLines (point (node i)) (point (node (i + 1))) := by
  apply G_lines
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    norm_num [Uncut, node, point, Zen.M3Grid.coord]

/-! ## Sharpness on arbitrarily short intervals

A single axis detects every missed breakpoint. We compute it using the unaveraged
score, transporting the result to Move by the identity already proved above.
-/

section Sharpness

open Zen.M3Grid (L mass₀ mass₁ rows scaled)

private theorem scale_max (c x : ℝ) (hc : 0 ≤ c) :
    max (c * x) 0 = c * max x 0 := by
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

private theorem child_axis (x : ℝ) :
    Zen.M3Grid.score (7-x) (7+x) = 18 * max x 0 + 14 * max (-1-x) 0 := by
  rw [Zen.M3Grid.score, show 7+x-(7-x) = 2*x by ring,
    show 3*(7-x)-4*(7+x) = 7*(-1-x) by ring,
    scale_max 2 _ (by norm_num), scale_max 7 _ (by norm_num)]
  ring

private theorem parent_axis {x : ℝ} (hx : -3 ≤ x) :
    Zen.M3Grid.score (mass₀ (L x) (L 0) (L 0)) (mass₁ (L x) (L 0) (L 0)) =
      882 * max x 0 := by
  have h₀ : mass₀ (L x) (L 0) (L 0) = 49*(21-x) := by
    simp only [mass₀, rows, L, Prod.fst_swap]
    ring
  have h₁ : mass₁ (L x) (L 0) (L 0) = 49*(21+x) := by
    simp only [mass₁, rows, L, Prod.snd_swap]
    ring
  rw [h₀, h₁, Zen.M3Grid.score,
    show 49*(21+x) - 49*(21-x) = 98*x by ring,
    max_eq_right (show 3*(49*(21-x)) - 4*(49*(21+x)) ≤ 0 by linarith only [hx]),
    scale_max 98 _ (by norm_num)]
  ring

/-- The other parent hinge vanishes on this half-line. Each remaining positive
part has a negative coefficient. -/
theorem axis_formula {x : ℝ} (hx : -3 ≤ x) :
    G ![x, 0, 0] = 44100*x - 68600*max (-1-x) 0 - 16758*max x 0 - 34300*max (x-1) 0 := by
  have rev : Zen.M3Grid.score (7+x) (7-x) = 18 * max (-x) 0 + 14 * max (x-1) 0 := by
    rw [← show 7 - -x = 7+x by ring, ← show 7 + -x = 7-x by ring, child_axis,
      show -1 - -x = x - 1 by ring]
  have zero : Zen.M3Grid.score (7 : ℝ) 7 = 0 := by norm_num [Zen.M3Grid.score]
  have neg : max (-x) 0 = max x 0 - x := by
    rcases le_total 0 x with h | h
    · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h, sub_self]
    · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h, zero_sub]
  rw [G_xyz, ← Zen.M3Grid.scaled_eq, scaled, parent_axis hx]
  simp only [rows, Zen.M3Grid.charge, L, Prod.fst_swap, Prod.snd_swap,
    sub_zero, add_zero, zero, child_axis x, rev, neg]
  ring

/-- A strict violation at every radius from zero (excluded) to one (included). -/
theorem axis_bend {r d : ℝ} (hr : r = -1 ∨ r = 0 ∨ r = 1) (hd : 0 < d) (hu : d ≤ 1) :
    G ![r-d, 0, 0] + G ![r+d, 0, 0] < 2 * G ![r, 0, 0] := by
  have hl : -1 ≤ r := by rcases hr with rfl | rfl | rfl <;> norm_num
  rw [axis_formula (by linarith only [hl, hu] : -3 ≤ r-d),
    axis_formula (by linarith only [hl, hd] : -3 ≤ r+d),
    axis_formula (by linarith only [hl] : -3 ≤ r)]
  -- Each hinge has a nonnegative midpoint deficit, strictly positive at its origin.
  have weak (t : ℝ) : 2 * max t 0 ≤ max (t-d) 0 + max (t+d) 0 := by
    rw [← scale_max 2 _ (by norm_num)]
    apply max_le
    · linarith only [le_max_left (t-d) 0, le_max_left (t+d) 0]
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  have strict (t : ℝ) (ht : t = 0) : 2 * max t 0 < max (t-d) 0 + max (t+d) 0 := by
    rw [ht, max_self, zero_add, max_eq_left hd.le]
    linarith only [le_max_right ((0 : ℝ)-d) 0, hd]
  rw [show -1-(r-d) = -1-r+d by ring, show -1-(r+d) = -1-r-d by ring,
    show r-d-1 = r-1-d by ring, show r+d-1 = r-1+d by ring]
  rcases hr with h | h | h
  · linarith only [strict (-1-r) (by rw [h, sub_self]), weak r, weak (r-1)]
  · linarith only [weak (-1-r), strict r h, weak (r-1)]
  · linarith only [weak (-1-r), weak r, strict (r-1) (by rw [h, sub_self])]

theorem axis_uncut {l u : ℝ} (h : ConvexOn ℝ (Set.Icc l u) (fun t => G ![t, 0, 0])) :
    Uncut l u := by
  have cut (r : ℝ) (hr : r = -1 ∨ r = 0 ∨ r = 1) : u ≤ r ∨ r ≤ l := by
    by_contra! bad
    obtain ⟨hru, hlr⟩ := bad
    let d := min 1 (min (r-l) (u-r))
    have hd : 0 < d := lt_min zero_lt_one (lt_min (sub_pos.mpr hlr) (sub_pos.mpr hru))
    have h₁ : d ≤ 1 := min_le_left _ _
    have h₂ : d ≤ r-l := (min_le_right _ _).trans (min_le_left _ _)
    have h₃ : d ≤ u-r := (min_le_right _ _).trans (min_le_right _ _)
    have left : r-d ∈ Set.Icc l u := ⟨by linarith only [h₂], by linarith only [hd, hru]⟩
    have right : r+d ∈ Set.Icc l u := ⟨by linarith only [hd, hlr], by linarith only [h₃]⟩
    have hp : (0 : ℝ) ≤ 1/2 := by norm_num
    have mid := h.2 left right hp hp (by norm_num)
    simp only [smul_eq_mul, show 1/2 * (r-d) + 1/2 * (r+d) = r by ring] at mid
    linarith only [mid, axis_bend hr hd h₁]
  exact ⟨cut (-1) (Or.inl rfl), cut 0 (Or.inr (Or.inl rfl)), cut 1 (Or.inr (Or.inr rfl))⟩

/-- The three breakpoints are necessary even if the offending interval is tiny. -/
theorem G_lines_iff (l u : ℝ) : ConvexLines l u ↔ Uncut l u :=
  ⟨fun h => axis_uncut (h.1 0 0), G_lines⟩

end Sharpness

#print axioms parent_score
#print axioms gap_eq
#print axioms G_eq
#print axioms G_xyz
#print axioms G_node
#print axioms G_node_le
#print axioms AxisPath.G_convex
#print axioms G_update
#print axioms G_lines
#print axioms G_cellwise
#print axioms G_cells
#print axioms axis_formula
#print axioms axis_bend
#print axioms G_lines_iff

end M3Affine
end
