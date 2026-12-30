import GateModels

/-!
# Splitting one factor of the ternary correction

The product identity holds for arbitrary factor maps. For the correction
in GateModels the linear term cancels. The remaining gap measures how much
positive and negative evidence cancels at the one child that changes.
-/

namespace Unread
open Finset

/-- The other factors multiply the local gap exactly, including when one is zero.
No sign assumption or relation between the three values at `i` is needed. -/
theorem prod_gap_at {I X R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    {i : I} {m l r : I → X} (f : I → X → R)
    (hl : ∀ j, j ≠ i → l j = m j) (hr : ∀ j, j ≠ i → r j = m j) (p q : R) :
    p * (∏ j, f j (l j)) + q * (∏ j, f j (r j)) - (∏ j, f j (m j)) =
      (p * f i (l i) + q * f i (r i) - f i (m i)) *
        ∏ j ∈ univ.erase i, f j (m j) := by
  have pull (x : I → X) (h : ∀ j, j ≠ i → x j = m j) :
      (∏ j, f j (x j)) = f i (x i) * ∏ j ∈ univ.erase i, f j (m j) := by
    rw [← mul_prod_erase univ (fun j => f j (x j)) (mem_univ i)]
    congr 1
    exact prod_congr rfl fun j hj => congrArg (f j) (h j (mem_erase.mp hj).1)
  rw [pull l hl, pull r hr, pull m (fun _ _ => rfl), sub_mul, add_mul, mul_assoc, mul_assoc]

/-- The loss in taking a positive part after combining two scores. For
nonnegative weights this is the smaller of the two opposing totals. -/
theorem positive_part_gap (p q x y : ℝ) :
    p * max x 0 + q * max y 0 - max (p*x + q*y) 0 =
      min (p * max x 0 + q * max y 0) (p * max (-x) 0 + q * max (-y) 0) := by
  have negPart (t : ℝ) : max t 0 - t = max (-t) 0 := by
    rw [← max_sub_sub_right, sub_self, zero_sub, max_comm]
  rw [← min_sub_sub_left, sub_zero, min_comm, ← negPart x, ← negPart y]
  congr 1
  ring

/-- The parent minus the weighted children. Only the kink at the split
child can create slack. A zero sibling factor removes it altogether. -/
theorem D3_gap {i : Fin 3} {m l r : Fin 3 → V} {p q : ℝ}
    (s : Slice i m l r p q) (k A B : ℝ) (b : Bool) :
    let x := 2*l i b - l i (!b)
    let y := 2*r i b - r i (!b)
    D3 k A B m b - (p * D3 k A B l b + q * D3 k A B r b) =
      k * B / 3 * (min (p * max x 0 + q * max y 0) (p * max (-x) 0 + q * max (-y) 0) *
        ∏ j ∈ univ.erase i, max (2*m j b - m j (!b)) 0) := by
  have hlin := prod_gap_at (fun _ (v : V) => v b) s.left s.right p q
  rw [congrFun s.change b, combination, sub_self, zero_mul] at hlin
  let d (v : V) := 2*v b - v (!b)
  have hd : d (m i) = p * d (l i) + q * d (r i) := by
    rw [s.change]
    dsimp only [d, combination]
    ring
  have hpos := prod_gap_at (fun _ v => max (d v) 0) s.left s.right p q
  rw [hd, positive_part_gap] at hpos
  dsimp only [d] at hpos
  dsimp only [D3]
  rw [← hpos, ← sub_eq_zero.mp hlin]
  ring

private theorem weighted_parts_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (x y : ℝ) :
    0 ≤ p * max x 0 + q * max y 0 :=
  add_nonneg (mul_nonneg hp (le_max_right _ _)) (mul_nonneg hq (le_max_right _ _))

/-- Within either closed half of the child plane cut by the score line,
the correction is exactly linear in that child, for all coefficients. -/
theorem D3_same_side {i : Fin 3} {m l r : Fin 3 → V} {p q : ℝ}
    (s : Slice i m l r p q) (k A B : ℝ) (b : Bool)
    (h : (0 ≤ 2*l i b - l i (!b) ∧ 0 ≤ 2*r i b - r i (!b)) ∨
         (2*l i b - l i (!b) ≤ 0 ∧ 2*r i b - r i (!b) ≤ 0)) :
    p * D3 k A B l b + q * D3 k A B r b = D3 k A B m b := by
  symm
  rw [← sub_eq_zero, D3_gap s]
  have hn := weighted_parts_nonneg s.ha s.hb
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · simp only [max_eq_right (neg_nonpos.mpr hx), max_eq_right (neg_nonpos.mpr hy),
      mul_zero, add_zero, min_eq_right (hn _ _), zero_mul]
  · simp only [max_eq_right hx, max_eq_right hy,
      mul_zero, add_zero, min_eq_left (hn _ _), zero_mul]

private theorem unitSlice {I : Type} {m l r : I → V} {i : I} (h : Branch m l r i) :
    Slice i m l r 1 1 := by
  refine ⟨zero_le_one, zero_le_one, h.lhs, h.rhs, ?_, h.left, h.right⟩
  funext b
  simpa only [combination, one_mul] using (h.change b).symm

/-- At child zero the pairs (3/4, 1/4) and (1/4, 3/4) sum to (1, 1).
All entries are positive. The two scores have opposite signs. -/
theorem D3_crossing :
    ∃ l r : Fin 3 → V, Branch (fun _ _ => 1) l r 0 ∧
      (∀ j b, 0 < l j b ∧ 0 < r j b) ∧ ∀ k A B : ℝ,
      D3 k A B (fun _ _ => 1) false - (D3 k A B l false + D3 k A B r false) =
        k * B / 12 := by
  let m : Fin 3 → V := fun _ _ => 1
  let l : Fin 3 → V := fun j => if j = 0 then vec (3/4) (1/4) else m j
  let r : Fin 3 → V := fun j b => l j (!b)
  have hl : ∀ j b, 0 < l j b := by
    intro j b
    by_cases hj : j = 0 <;> cases b <;> norm_num [l, m, hj, vec]
  have h : Branch m l r 0 := by
    refine ⟨fun j b => (hl j b).le, fun j b => (hl j (!b)).le, ?_, ?_, ?_⟩
    · intro b
      cases b <;> norm_num [r, l, vec, m]
    · intro j hj
      simp [l, hj]
    · intro j hj
      simp [r, l, hj, m]
  refine ⟨l, r, h, fun j b => ⟨hl j b, hl j (!b)⟩, ?_⟩
  intro k A B
  have gap := D3_gap (unitSlice h) k A B false
  norm_num [r, l, m, vec] at gap
  rw [gap]
  ring

/-- The sign of the product of the two coefficients is the exact condition. -/
theorem D3_concave_iff (k A B : ℝ) : ConcaveEach (D3 k A B) ↔ 0 ≤ k * B := by
  constructor
  · intro h
    obtain ⟨l, r, hs, _, gap⟩ := D3_crossing
    have hg := sub_nonneg.mpr (h 0 _ l r 1 1 (unitSlice hs) false)
    rw [one_mul, one_mul, gap] at hg
    linarith only [hg]
  · intro h i m l r p q s b
    have hn := weighted_parts_nonneg s.ha s.hb
    rw [← sub_nonneg, D3_gap s]
    exact mul_nonneg (div_nonneg h (by norm_num))
      (mul_nonneg (le_min (hn _ _) (hn _ _)) (prod_nonneg fun _ _ => le_max_right _ _))

theorem D3_concave {k A B : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ B) : ConcaveEach (D3 k A B) :=
  (D3_concave_iff k A B).2 (mul_nonneg hk hb)

/-- Exact additivity for every branch is more restrictive than concavity. -/
theorem D3_linear_iff (k A B : ℝ) : LinearStep (D3 k A B) ↔ k * B = 0 := by
  constructor
  · intro h
    obtain ⟨l, r, hs, _, gap⟩ := D3_crossing
    have hg := sub_eq_zero.mpr (h _ l r 0 hs false).symm
    rw [gap] at hg
    linarith only [hg]
  · intro h m l r i hs b
    have gap := D3_gap (unitSlice hs) k A B b
    simp only [one_mul, h, zero_div, zero_mul] at gap
    exact (sub_eq_zero.mp gap).symm

theorem D3_linear (A B : ℝ) : LinearStep (D3 0 A B) :=
  (D3_linear_iff 0 A B).2 (zero_mul B)

/-- Product term in the signed measure calculation at zero curvature. -/
theorem D3_zero_product (A B : ℝ) (m : Fin 3 → V) (b : Bool) :
    D3 0 A B m b = (3 * A - nextA 0 A B) * ∏ j, m j b := by
  unfold D3 nextA
  ring

theorem D3_initial (k A B : ℝ) (b : Bool) :
    D3 k A B (fun _ _ => 1) b = (Fintype.card (Fin 3) : ℝ) * A - nextA k A B := by
  norm_num [D3, nextA, Fintype.card_fin]
  ring

#print axioms prod_gap_at
#print axioms positive_part_gap
#print axioms D3_gap
#print axioms D3_same_side
#print axioms D3_crossing
#print axioms D3_concave_iff
#print axioms D3_concave
#print axioms D3_linear_iff
#print axioms D3_linear
#print axioms D3_zero_product
#print axioms D3_initial

end Unread
