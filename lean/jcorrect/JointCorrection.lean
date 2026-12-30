import JointBridge
import Mathlib.Algebra.BigOperators.Fin

/-!
# Correction on a physical query tree

A probe changes only one block. The exact product of local masses adds
across its two branches. For signed weights, clipping *each* local mass
at zero gives a product that can only increase in sum. This second fact
requires the tree structure even though the exact identity is linear.
-/

noncomputable section
namespace JointCost

open Finset M3Paid M3Paid.Tree M3Paid.Ternary

section Products

variable {I X Q : Type} [Fintype I] [DecidableEq I] [Fintype X]

/-- Conservation for arbitrary finite signed block weights. -/
theorem sum_local_products (w : I → X → ℝ) (bit : X → Q → Bool)
    (T : M3Paid.Tree (I × Q)) :
    (∑ t : T.Leaf, ∏ i, localMass (w i) bit T t i) = ∏ i, ∑ x, w i x := by
  classical
  simp_rw [← terminal_product, terminal_eq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  exact (Fintype.prod_sum (κ := fun _ : I => X) w).symm

/-- Restrict just the queried block to the indicated reply. -/
private def branch (w : I → X → ℝ) (bit : X → Q → Bool) (q : I × Q)
    (b : Bool) (i : I) (x : X) : ℝ :=
  if inside i bit x q b then w i x else 0

private theorem branch_mass (w : I → X → ℝ) (bit : X → Q → Bool) (q : I × Q)
    (b : Bool) (T : M3Paid.Tree (I × Q)) (t : T.Leaf) (i : I) :
    localMass (branch w bit q b i) bit T t i =
      mass (w i) (fun x => inside i bit x q b && T.accepts (inside i bit x) t) := by
  unfold localMass mass branch
  apply sum_congr rfl
  intro x _
  cases h : inside i bit x q b <;> simp [h]

/-- The untouched factors form the same nonnegative multiplier on both sides. -/
private theorem split_product (w : I → X → ℝ) (bit : X → Q → Bool) (q : I × Q) :
    (∏ i, max (∑ x, w i x) 0) ≤
      (∏ i, max (∑ x, branch w bit q false i x) 0) +
      (∏ i, max (∑ x, branch w bit q true i x) 0) := by
  let rest := ∏ i ∈ univ.erase q.1, max (∑ x, w i x) 0
  have hrest : 0 ≤ rest := prod_nonneg fun _ _ => le_max_right _ _
  have factor (b : Bool) :
      (∏ i, max (∑ x, branch w bit q b i x) 0) =
        max (∑ x, branch w bit q b q.1 x) 0 * rest := by
    rw [← mul_prod_erase _ _ (mem_univ q.1)]
    congr 1
    apply prod_congr rfl
    intro i hi
    simp [branch, inside, Ne.symm (mem_erase.mp hi).1]
  have split : (∑ x, w q.1 x) =
      (∑ x, branch w bit q false q.1 x) + ∑ x, branch w bit q true q.1 x := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    cases h : bit x q.2 <;> simp [branch, inside, h]
  rw [factor, factor, ← add_mul, ← mul_prod_erase _ _ (mem_univ q.1)]
  apply mul_le_mul_of_nonneg_right _ hrest
  rw [split]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

/-- For any adaptive finite tree, sum over all syntactic leaves, even
those with zero probability. No support or normalization conditions. -/
theorem le_sum_positive_products (w : I → X → ℝ) (bit : X → Q → Bool)
    (T : M3Paid.Tree (I × Q)) :
    (∏ i, max (∑ x, w i x) 0) ≤
      ∑ t : T.Leaf, ∏ i, max (localMass (w i) bit T t i) 0 := by
  induction T generalizing w with
  | stop =>
    change _ ≤ ∑ _ : Unit, ∏ i, max (mass (w i) (fun _ => true)) 0
    simp [mass]
  | ask q l r il ir =>
    rw [sum_ask]
    refine (split_product w bit q).trans (add_le_add ?_ ?_)
    · simpa only [branch_mass] using il (branch w bit q false)
    · simpa only [branch_mass] using ir (branch w bit q true)

end Products

section Correction

private theorem oriented_row {h : ℕ} (T : M3Paid.Tree (J × Address h))
    (t : T.Leaf) (b : Bool) (i : J) :
    atSide b (row T t i) =
      (localMass (law h b) (probe h) T t i, localMass (law h (!b)) (probe h) T t i) := by
  cases b <;> rfl

private theorem mass_diff {X : Type} [Fintype X] (a b : X → ℝ) (p : X → Bool) :
    mass (fun x => 2 * a x - b x) p = 2 * mass a p - mass b p := by
  unfold mass
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  cases h : p x <;> simp [h]

/-- The full bound before choosing a rate. Both sides use the same tree. -/
theorem sum_V_le (u : ℝ) (hu : 0 ≤ u) {h : ℕ}
    (T : M3Paid.Tree (J × Address h)) (b : Bool) :
    (∑ t : T.Leaf, apply3 (V u) b T t) ≤ 1 + 3*u/4 := by
  let a (t : T.Leaf) (i : J) := localMass (law h b) (probe h) T t i
  let d (t : T.Leaf) (i : J) := 2 * a t i - localMass (law h (!b)) (probe h) T t i
  have ha : (∑ t : T.Leaf, ∏ i, a t i) = 1 := by
    simpa only [a, law_total, prod_const_one] using
      sum_local_products (fun _ => law h b) (probe h) T
  have hd : 1 ≤ ∑ t : T.Leaf, ∏ i, max (d t i) 0 := by
    have hs := le_sum_positive_products
      (fun _ x => 2 * law h b x - law h (!b) x) (probe h) T
    simp only [show (∑ x, (2 * law h b x - law h (!b) x)) = 1 by
      rw [sum_sub_distrib, ← mul_sum, law_total, law_total]
      norm_num] at hs
    simpa only [max_eq_left zero_le_one, prod_const_one, d, a, localMass, mass_diff] using hs
  have expand (t : T.Leaf) :
      apply3 (V u) b T t = (1+u) * (∏ i, a t i) - u/4 * (∏ i, max (d t i) 0) := by
    simp only [apply3, V, oriented_row, a, d, J, Fin.prod_univ_three, mul_assoc]
  simp only [expand, sum_sub_distrib, ← mul_sum, ha]
  linarith only [mul_le_mul_of_nonneg_left hd hu]

/-- Stopping without querying attains the bound at every height. -/
theorem sum_V_stop (u : ℝ) (h : ℕ) (b : Bool) :
    (∑ t : (M3Paid.Tree.stop (Q := J × Address h)).Leaf,
      apply3 (h := h) (V u) b .stop t) = 1 + 3*u/4 := by
  have hs (i : J) : atSide b (row (h := h) .stop () i) = (1, 1) := by
    rw [oriented_row]
    simp [localMass, mass, accepts, law_total]
  change (∑ t : Unit, apply3 (h := h) (V u) b .stop t) = _
  rw [Fintype.sum_unique]
  change apply3 (h := h) (V u) b .stop () = _
  norm_num [apply3, hs, V]
  ring

/-- After (7), the root allowance uses only the first rate identity. -/
theorem correction (u r : ℝ) (h : ℕ) (hr : Rates u r) : Correction u r h := by
  intro T b
  linarith only [sum_V_le u hr.1 T b, hr.2.2.2.1]

end Correction

section Witnesses

private theorem overlap_fits {u : ℝ} (hu : 0 ≤ u) {x : Pair} (hx : NN x) :
    Fits u x (m x, m x) := by
  have h₀ := mul_nonneg hu (show 0 ≤ e x from le_min (le_max_right _ _) hx.2)
  have h₁ := mul_nonneg hu (show 0 ≤ e x.swap from le_min (le_max_right _ _) hx.1)
  unfold Fits
  dsimp only
  exact ⟨le_add_of_nonneg_right h₀, by linarith only [h₁],
    le_add_of_nonneg_right h₁, by linarith only [h₀]⟩

/-- At height zero charge each label the common mass. Any nonempty
tree pays for the first probe, even if later queries repeat it. -/
theorem witness_zero (u r : ℝ) (hr : Rates u r) : Witness u r 0 := by
  let x (p : Input 0 → Bool) : Pair := (mass (law 0 false) p, mass (law 0 true) p)
  have hx (p : Input 0 → Bool) : NN (x p) := by
    have hm (b : Bool) : 0 ≤ mass (law 0 b) p := by
      apply sum_nonneg
      intro y _
      split
      · exact law_nonneg 0 b y
      · exact le_rfl
    exact ⟨hm false, hm true⟩
  refine ⟨fun p => (m (x p), m (x p)), fun p => overlap_fits hr.1 (hx p), ?_⟩
  intro T b
  have hc : cost (law 0 b) (probe 0) T = T.probes (probe 0 b) := by
    change cost (point b) (probe 0) T = _
    simp [cost, point, ite_mul]
  have pick_m (z : ℝ) : pick b (z, z) = z := by cases b <;> rfl
  simp only [hc, pow_zero, one_mul, pick_m]
  cases T with
  | stop =>
    change 1 - (∑ _ : Unit, min (mass (point false) (fun _ => true))
      (mass (point true) (fun _ => true))) ≤ 0
    simp [mass_point]
  | ask q l r =>
    have hm (p : Input 0 → Bool) : 0 ≤ m (x p) := le_min (hx p).1 (hx p).2
    refine (sub_le_self _ (sum_nonneg fun _ _ => hm _)).trans ?_
    rw [probes, work]
    apply le_add_of_nonneg_right
    split <;> exact probes_nonneg _ _

/-- Combine the attached discounts with (7) and the tree correction.
No division by a leaf probability occurs. -/
theorem witness_succ (u r : ℝ) (h : ℕ) (hr : Rates u r)
    (ha : Attached u r h) (hb : Charge u r h) (hv : Correction u r h) :
    Witness u r (h+1) := by
  obtain ⟨g, allowed, attached⟩ := ha
  refine ⟨g, allowed, ?_⟩
  intro T b
  have hsum : 3*r * (∑ t : T.Leaf, pick b (g (cut (h := h+1) T t))) =
      (∑ t : T.Leaf, apply3 (B u) b T t) - ∑ t : T.Leaf, apply3 (V u) b T t := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => attached T t b
  refine le_trans ?_ (hb T b)
  rw [pow_succ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.2.2.1.le h)
  linarith only [hsum, hv T b]

end Witnesses

section Obstruction

open M3Paid.Ternary.Example

/-- A pointwise comparison with the signed product would fail. Follow
the path 001 in the actual stop-at-first-one tree, oriented to side one. -/
theorem signed_leaf_obstruction :
    let t : firstOne.Leaf := Sum.inl (Sum.inl (Sum.inr ()))
    let d := fun i => 2 * (row (h := 0) firstOne t i).2 - (row (h := 0) firstOne t i).1
    (∏ i, d i) = 2 ∧ (∏ i, max (d i) 0) = 0 := by
  have hp (b : Bool) (p : Input 0 → Bool) :
      mass (law 0 b) p = if p b then 1 else 0 := mass_point b p
  simp only [Fin.prod_univ_three, J, row, localMass, hp]
  norm_num (config := { decide := true }) [probe, firstOne, accepts, inside]

end Obstruction
end JointCost
end

#print axioms JointCost.sum_local_products
#print axioms JointCost.le_sum_positive_products
#print axioms JointCost.sum_V_le
#print axioms JointCost.sum_V_stop
#print axioms JointCost.correction
#print axioms JointCost.witness_zero
#print axioms JointCost.witness_succ
#print axioms JointCost.signed_leaf_obstruction
