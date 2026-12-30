import JointBridge
import Mathlib.Algebra.BigOperators.Fin

/-!
# Pricing a common discount after freezing

Equation (4) prices a signed pair. Equation (7) first collects all three
minority placements at a fixed leaf, then prices each child's pair once.
-/

noncomputable section
namespace JointCost

open Finset M3Paid M3Paid.Tree M3Paid.Ternary

section Support

variable {u c d : ℝ} {x s : Pair}

theorem Fits.orient (hs : Fits u x s) (b : Bool) :
    Fits u (atSide b x) (atSide b s) := by
  cases b
  · exact hs
  · have hm : m x.swap = m x := min_comm _ _
    simp only [atSide, ↓reduceIte, Fits, hm, Prod.swap_swap]
    exact ⟨hs.2.2.1, hs.2.2.2, hs.1, hs.2.1⟩

private theorem support_ordered (hs : Fits u x s) (hx : NN x) (ho : x.2 ≤ x.1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : c * s.1 + d * s.2 ≤ F u c d x := by
  have he : e x.swap = 0 := by
    simp only [e, Prod.fst_swap, Prod.snd_swap, max_eq_right (sub_nonpos.mpr ho),
      min_eq_left hx.1]
  obtain ⟨h₀, h₀₁, h₁, _⟩ := hs
  simp only [F, he, mul_zero, add_zero] at h₀₁ h₁ ⊢
  -- Combine the joint inequality with one individual bound. In the
  -- second case double the objective to avoid division by two.
  rcases le_total (2*d) c with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left h₀₁ hd]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left h₀₁ hc,
      mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h)]

/-- Equation (4). No sign restriction on the discounts or on `u` is needed. -/
theorem Fits.support (hs : Fits u x s) (hx : NN x) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    c * s.1 + d * s.2 ≤ F u c d x := by
  rcases le_total x.2 x.1 with h | h
  · exact support_ordered hs hx h hc hd
  · have hf : F u d c x.swap = F u c d x := by
      simp only [F, Prod.swap_swap, show m x.swap = m x from min_comm _ _]
      rw [add_comm d c, add_comm (max (d - 2*c) 0 * e x.swap)]
    rw [add_comm, ← hf]
    exact support_ordered (x := x.swap) (s := s.swap)
      (hs.orient true) ⟨hx.2, hx.1⟩ h hd hc

/-- For nonnegative `u`, (4) is sharp over the four inequalities in `Fits`.
This does not assert that a maximizer extends to an accounted functional. -/
theorem support_maximum (hu : 0 ≤ u) (hx : NN x) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IsGreatest {v : ℝ | ∃ s : Pair, Fits u x s ∧ c * s.1 + d * s.2 = v}
      (F u c d x) := by
  have choose (z y : ℝ) (hy : 0 ≤ y) :
      let a := if 0 ≤ z then y else 0
      0 ≤ a ∧ a ≤ y ∧ z * a = max z 0 * y := by
    by_cases hz : 0 ≤ z
    · simp [hz, hy, max_eq_left hz]
    · simp [hz, hy, max_eq_right (le_of_not_ge hz)]
  have he : 0 ≤ u * e x :=
    mul_nonneg hu (le_min (le_max_right _ _) hx.2)
  have hf : 0 ≤ u * e x.swap :=
    mul_nonneg hu (le_min (le_max_right _ _) hx.1)
  -- Giving one coordinate a bonus costs twice that bonus in the other.
  let a := if 0 ≤ c-2*d then u * e x else 0
  let b := if 0 ≤ d-2*c then u * e x.swap else 0
  have ha : 0 ≤ a ∧ a ≤ u * e x ∧ (c-2*d) * a = max (c-2*d) 0 * (u * e x) :=
    choose _ _ he
  have hb : 0 ≤ b ∧ b ≤ u * e x.swap ∧ (d-2*c) * b = max (d-2*c) 0 * (u * e x.swap) :=
    choose _ _ hf
  constructor
  · refine ⟨(m x + a - 2*b, m x + b - 2*a), ?_, ?_⟩
    · simp only [Fits]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [ha.1, ha.2.1, hb.1, hb.2.1]
    · simp only [F]
      linarith only [ha.2.2, hb.2.2]
  · rintro v ⟨s, hs, rfl⟩
    exact hs.support hx hc hd

end Support

namespace Freeze

section Product

variable {I X Q : Type} [Fintype I] [DecidableEq I] [Fintype X]

/-- A functional of the full local predicate, summed over all leaves. -/
def total (bit : X → Q → Bool) (g : (X → Bool) → ℝ) (S : M3Paid.Tree Q) : ℝ :=
  ∑ t : S.Leaf, g (fun x => S.accepts (fun q b => bit x q == b) t)

/-- The local predicate retains the constraints on block `j` alone. -/
def localCut (bit : X → Q → Bool) (T : M3Paid.Tree (I × Q)) (t : T.Leaf) (j : I) :
    X → Bool := fun x => T.accepts (inside j bit x) t

/-- The sibling mass multiplies a value independent of the frozen strings.
Weights and functional values may both be signed in this identity. -/
theorem average_frozen (w : I → X → ℝ) (bit : X → Q → Bool)
    (T : M3Paid.Tree (I × Q)) (j : I) (g : (X → Bool) → ℝ) :
    (∑ z, product (siblings w j) z * total bit g (T.freeze j z bit)) =
      ∑ t : T.Leaf, g (localCut bit T t j) *
        ∏ k : Other j, localMass (w k.val) bit T t k.val := by
  unfold total
  simp_rw [sum_freeze j _ bit T g]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← outside_mass w bit T t j, mul_comm, mass, sum_mul]
  apply sum_congr rfl
  intro z _
  unfold localCut
  cases h : T.accepts (outside j z bit) t <;> simp [h]

/-- Transfer the child bounds to an arbitrary interleaving of independent
blocks. The constant term uses normalization of the sibling laws. -/
theorem account_product (scale : ℝ) (w : I → X → ℝ) (bit : X → Q → Bool)
    (g : I → (X → Bool) → ℝ) (hw : ∀ j x, 0 ≤ w j x) (ht : ∀ j, ∑ x, w j x = 1)
    (ih : ∀ j (S : M3Paid.Tree Q), scale * (1 - total bit (g j) S) ≤ cost (w j) bit S)
    (T : M3Paid.Tree (I × Q)) :
    scale * ((Fintype.card I : ℝ) - ∑ t : T.Leaf, ∑ j,
      g j (localCut bit T t j) * ∏ k : Other j, localMass (w k.val) bit T t k.val)
      ≤ cost (product w) (answers bit) T := by
  rw [cost_split, sum_comm (s := (univ : Finset T.Leaf)),
    show (Fintype.card I : ℝ) = ∑ _ : I, (1 : ℝ) by simp, ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro j _
  have htotal : (∑ z, product (siblings w j) z) = 1 := by
    rw [show (∑ z, product (siblings w j) z) = ∏ k, ∑ x, siblings w j k x from
      (Fintype.prod_sum (κ := fun _ : Other j => X) (siblings w j)).symm]
    simp [siblings, ht]
  rw [← average_frozen, ← htotal, ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro z _
  rw [← mul_one_sub, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ih j (T.freeze j z bit))
    (prod_nonneg (fun k _ => hw k.val (z k)))

end Product

section Collection

/-- The minority child is `i`. Only the two outside masses are multiplied. -/
def placed (b : Bool) (x s : J → Pair) (i : J) : ℝ :=
  ∑ j : J, pick (side b i j) (s j) *
    ∏ k : Other j, pick (side b i k.val) (x k.val)

def weighted (s y z : Pair) : ℝ := C y z * s.1 + D y z * s.2

/-- The inner sum of (7), before taking any upper bound. -/
def joint (b : Bool) (x s : J → Pair) : ℝ :=
  let a := fun j => atSide b (x j)
  let v := fun j => atSide b (s j)
  weighted (v 0) (a 1) (a 2) + weighted (v 1) (a 2) (a 0) + weighted (v 2) (a 0) (a 1)

private theorem outside_erase (b : Bool) (x : J → Pair) (i j : J) :
    (∏ k : Other j, pick (side b i k.val) (x k.val)) =
      ∏ k ∈ univ.erase j, pick (side b i k) (x k) :=
  (prod_subtype (p := fun k => k ≠ j) (univ.erase j) (by simp)
    (fun k => pick (side b i k) (x k))).symm

private theorem pick_side (b : Bool) (i j : J) (x : Pair) :
    pick (side b i j) x = if j = i then (atSide b x).2 else (atSide b x).1 := by
  cases b <;> by_cases h : j = i <;> simp [side, h, pick, atSide]

/-- Collect all nine contributions, with one fixed discount pair per child.
This is an identity for arbitrary real entries, including zero masses. -/
theorem collect (b : Bool) (x s : J → Pair) :
    (∑ i, placed b x s i) = joint b x s := by
  have h₀ : (univ : Finset J).erase 0 = {1, 2} := by decide
  have h₁ : (univ : Finset J).erase 1 = {0, 2} := by decide
  have h₂ : (univ : Finset J).erase 2 = {0, 1} := by decide
  simp only [placed, Fin.sum_univ_three, outside_erase, h₀, h₁, h₂]
  simp (config := { decide := true }) [pick_side, joint, weighted, C, D]
  ring

/-- Apply (4) to the combined coefficients, in the orientation of the parent. -/
theorem joint_le {u : ℝ} (b : Bool) (x s : J → Pair)
    (hx : ∀ j, NN (x j)) (hs : ∀ j, Fits u (x j) (s j)) :
    joint b x s ≤ JointCost.B u (atSide b (x 0)) (atSide b (x 1)) (atSide b (x 2)) := by
  have hn (j : J) : NN (atSide b (x j)) := by
    cases b
    · exact hx j
    · exact ⟨(hx j).2, (hx j).1⟩
  have step (j k l : J) :
      weighted (atSide b (s j)) (atSide b (x k)) (atSide b (x l)) ≤
        F u (C (atSide b (x k)) (atSide b (x l)))
          (D (atSide b (x k)) (atSide b (x l))) (atSide b (x j)) :=
    ((hs j).orient b).support (hn j)
      (add_nonneg (mul_nonneg (hn k).2 (hn l).1) (mul_nonneg (hn k).1 (hn l).2))
      (mul_nonneg (hn k).1 (hn l).1)
  exact add_le_add (add_le_add (step 0 1 2) (step 1 2 0)) (step 2 0 1)

end Collection

section Gate

variable {u r : ℝ} {h : ℕ} {g : (Input h → Bool) → Pair}

/-- This pair depends on the leaf and child, never on the minority placement. -/
def discounts (g : (Input h → Bool) → Pair) (T : M3Paid.Tree (J × Address h))
    (t : T.Leaf) (j : J) : Pair :=
  g (localCut (probe h) T t j)

private theorem localMass_pick (b : Bool) (T : M3Paid.Tree (J × Address h))
    (t : T.Leaf) (j : J) :
    localMass (law h b) (probe h) T t j = pick b (row T t j) := by
  cases b <;> rfl

private theorem row_nn (T : M3Paid.Tree (J × Address h)) (t : T.Leaf) (j : J) :
    NN (row T t j) := by
  have hn (b : Bool) : 0 ≤ localMass (law h b) (probe h) T t j := by
    apply sum_nonneg
    intro x _
    split
    · exact law_nonneg h b x
    · exact le_rfl
  exact ⟨hn false, hn true⟩

/-- Fix the minority placement. Each child uses the same `g` on both sides. -/
theorem account_placement (ha : Accounted r h g) (T : M3Paid.Tree (J × Address h))
    (b : Bool) (i : J) :
    r^h * (3 - ∑ t : T.Leaf, placed b (row T t) (discounts g T t) i) ≤
      cost (product (given (law h) b i)) (answers (probe h)) T := by
  have hp := account_product (r^h) (given (law h) b i) (probe h)
    (fun j p => pick (side b i j) (g p))
    (fun j => law_nonneg h (side b i j)) (fun j => law_total h (side b i j))
    (fun j S => ha S (side b i j)) T
  have hc : (Fintype.card J : ℝ) = 3 := by norm_num [J]
  simpa only [hc, given, localMass_pick, placed, discounts] using hp

/-- First inequality of (7), multiplied by `r^h` for children of height `h`.
Only accounting is used here. No local upper bounds have yet been applied. -/
theorem account_joint (ha : Accounted r h g) (T : M3Paid.Tree (J × Address h))
    (b : Bool) :
    r^h * (3 - (∑ t : T.Leaf, joint b (row T t) (discounts g T t))/3) ≤
      cost (law (h+1) b) (probe (h+1)) T := by
  change _ ≤ cost (M3Paid.Ternary.parent (law h) b) (answers (probe h)) T
  rw [cost_parent]
  calc
    _ = mean (fun i => r^h * (3 - ∑ t : T.Leaf,
        placed b (row T t) (discounts g T t) i)) := by
      simp_rw [← collect]
      unfold mean
      rw [sum_comm (s := (univ : Finset T.Leaf)), ← mul_sum, sum_sub_distrib,
        show (∑ _ : J, (3 : ℝ)) = 9 by norm_num [J]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum (fun i _ => account_placement ha T b i)) (by norm_num)

/-- Second inequality of (7) needs only a nonnegative scale. -/
theorem charge_of_scale (hr : 0 ≤ r^h) (hw : Witness u r h) : Charge u r h := by
  obtain ⟨g, hg, ha⟩ := hw
  intro T b
  refine le_trans ?_ (account_joint ha T b)
  apply mul_le_mul_of_nonneg_left _ hr
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro t _
  exact joint_le b (row T t) (discounts g T t) (row_nn T t)
    (fun j => hg (localCut (probe h) T t j))

end Gate

/-- A single physical probe refutes equality with separate pricing. For
child zero, the two placements with label zero each contribute (1,0)
and the remaining placement contributes (0,1) in coefficient space. -/
theorem separate_strict {u : ℝ} (hu : 0 < u) :
    ∃ (T : M3Paid.Tree (J × Address 1)) (t : T.Leaf),
      let x := row T t 0
      let y := row T t 1
      let z := row T t 2
      x = (2/3, 1/3) ∧ y = (1,1) ∧ z = (1,1) ∧
      2 * F u 1 0 x + F u 0 1 x - F u (C y z) (D y z) x = 2*u/3 ∧
      F u (C y z) (D y z) x < 2 * F u 1 0 x + F u 0 1 x := by
  let T : M3Paid.Tree (J × Address 1) := ask (0, (0, ())) stop stop
  let t : T.Leaf := Sum.inl ()
  have untouched (j : J) (hj : 0 ≠ j) : row T t j = (1,1) := by
    simp [row, localMass, mass, T, t, accepts, inside, hj, law_total]
  let S : M3Paid.Tree (J × Unit) := ask (0, ()) stop stop
  let s : S.Leaf := Sum.inl ()
  have hm (b : Bool) : localMass (law 1 b) (probe 1) T t 0 =
      M b (likelihood point (fun x _ => x) S s) :=
    terminal_parent point b (fun x _ => x) S s
  have hl : likelihood point (fun x _ => x) S s =
      fun j b => if j = 0 ∧ b = true then 0 else 1 := by
    funext j b
    unfold likelihood localMass
    rw [mass_point]
    have hj : ∀ i : J, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hj j with rfl | rfl | rfl <;> cases b <;> rfl
  have hx : row T t 0 = (2/3, 1/3) := by
    simp (config := { decide := true }) [row, hm, hl, M, mean, Fin.sum_univ_three,
      Fin.prod_univ_three, side]
    norm_num
  refine ⟨T, t, hx, untouched 1 (by decide), untouched 2 (by decide), ?_⟩
  rw [hx, untouched 1 (by decide), untouched 2 (by decide)]
  constructor <;> norm_num [F, C, D, m, e, min_def, max_def] <;> linarith

end Freeze

/-- Equation (7) for every child height and both parent labels. -/
theorem charge_of_witness (u r : ℝ) (h : ℕ) :
    Rates u r → Witness u r h → Charge u r h := by
  intro hr
  exact Freeze.charge_of_scale (pow_nonneg hr.2.2.1.le h)

#print axioms Fits.support
#print axioms support_maximum
#print axioms Freeze.account_product
#print axioms Freeze.collect
#print axioms Freeze.account_joint
#print axioms Freeze.separate_strict
#print axioms charge_of_witness

end JointCost
