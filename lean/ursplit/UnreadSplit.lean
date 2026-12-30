import Unread

/-!
# A single bit split in the correction recurrence

In (D), the coefficient of the queried block stays fixed. Every other
coefficient splits exactly because the queried mass occurs in its product
once. The proof isolates the two possible losses before using any sign.
-/

namespace Unread
open Finset

variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  {w : Law I} {μ : Law Q} {K : Mask Q → V} {D : (I → V) → V}

-- Pinning intersects the mask with a test, even when that test was made before.
private theorem inside_pin (M : Mask Q) (q : Q) (d : Bool) (x : Bits Q) :
    inside (pin M q d) x = true ↔ inside M x = true ∧ x q = d := by
  simp only [inside, decide_eq_true_eq]
  constructor
  · intro h
    have hq := h q
    simp [pin] at hq
    refine ⟨fun j => ?_, hq.2⟩
    by_cases hj : j = q
    · subst j
      exact hq.1
    · simpa [pin, hj] using h j
  · rintro ⟨h, hd⟩ j
    by_cases hj : j = q
    · subst j
      simpa [pin, hd] using h q
    · simpa [pin, hj] using h j

private theorem mass_pin (M : Mask Q) (q : Q) (b : Bool) :
    mass μ (pin M q false) b + mass μ (pin M q true) b = mass μ M b := by
  unfold mass M3Paid.mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases hx : x q <;> simp [inside_pin, hx]

private theorem mass_nonneg (hμ : Probability μ) (M : Mask Q) : NN (mass μ M) := by
  intro b
  refine sum_nonneg fun x _ => ?_
  split
  · exact hμ.nn b x
  · exact le_rfl

private theorem pin_row (M : Mask (I × Q)) (i : I) (q : Q) (d : Bool) :
    restrictTo (pin M (i, q) d) i = pin (restrictTo M i) q d := by
  funext j a
  simp [restrictTo, pin]

private theorem pin_other (M : Mask (I × Q)) {i j : I} (hj : j ≠ i) (q : Q) (d : Bool) :
    restrictTo (pin M (i, q) d) j = restrictTo M j := by
  funext k a
  simp [restrictTo, pin, hj]

private theorem pin_branch (hμ : Probability μ) (M : Mask (I × Q)) (i : I) (q : Q) :
    Branch (parts μ M) (parts μ (pin M (i, q) false)) (parts μ (pin M (i, q) true)) i := by
  refine ⟨fun _ => mass_nonneg hμ _, fun _ => mass_nonneg hμ _, ?_, ?_, ?_⟩
  · intro a
    simp only [parts, pin_row]
    exact mass_pin _ _ _
  · intro j hj
    simp only [parts, pin_other M hj]
  · intro j hj
    simp only [parts, pin_other M hj]

-- Factor out the queried coordinate only when it belongs to the product.
private theorem prod_unchanged {m l : I → V} {i : I} (h : ∀ j, j ≠ i → l j = m j)
    {s : Finset I} (hs : i ∉ s) (y : Bits I) :
    (∏ j ∈ s, l j (y j)) = ∏ j ∈ s, m j (y j) := by
  refine prod_congr rfl fun j hj => ?_
  rw [h j (fun e => hs (e ▸ hj))]

private theorem prod_split {m l r : I → V} {i : I} (h : Branch m l r i)
    {s : Finset I} (hs : i ∈ s) (y : Bits I) :
    (∏ j ∈ s, l j (y j)) + (∏ j ∈ s, r j (y j)) = ∏ j ∈ s, m j (y j) := by
  rw [← mul_prod_erase s (fun j => l j (y j)) hs,
      ← mul_prod_erase s (fun j => r j (y j)) hs,
      ← mul_prod_erase s (fun j => m j (y j)) hs,
      prod_unchanged h.left (not_mem_erase i s) y,
      prod_unchanged h.right (not_mem_erase i s) y, ← add_mul, h.change]

private theorem coef_unchanged {m l : I → V} {i : I}
    (h : ∀ j, j ≠ i → l j = m j) (b : Bool) :
    coef w l b i = coef w m b i := by
  funext a
  refine sum_congr rfl fun y _ => ?_
  rw [prod_unchanged h (not_mem_erase i univ) y]

private theorem coef_split {m l r : I → V} {i j : I} (h : Branch m l r i)
    (hj : j ≠ i) (b : Bool) : coef w l b j + coef w r b j = coef w m b j := by
  funext a
  simp only [Pi.add_apply, coef, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases ha : y j = a
  · rw [if_pos ha, if_pos ha, if_pos ha, ← mul_add,
        prod_split h (mem_erase.mpr ⟨Ne.symm hj, mem_univ i⟩) y]
  · simp only [if_neg ha, add_zero]

private theorem coef_nonneg (hw : Probability w) {m : I → V} (hm : ∀ j, NN (m j))
    (b : Bool) (i : I) : NN (coef w m b i) := by
  intro a
  refine sum_nonneg fun y _ => ?_
  split
  · exact mul_nonneg (hw.nn b y) (prod_nonneg fun j _ => hm j (y j))
  · exact le_rfl

private theorem inner_add_left (u v z : V) :
    inner u z + inner v z = inner (u + v) z := by
  simp only [inner, Pi.add_apply, add_mul]
  exact add_add_add_comm _ _ _ _

private theorem inner_loss (c u v z : V) :
    inner c u - (inner c v + inner c z) =
      inner c (fun a => u a - (v a + z a)) := by
  simp only [inner, mul_sub, mul_add]
  rw [add_add_add_comm (c false * v false), add_sub_add_comm]

/-- All sibling terms cancel. The remaining losses occur in the queried
block, at its original coefficient, and in the gate correction. -/
private theorem split_loss (M : Mask (I × Q)) (i : I) (q : Q) (b : Bool)
    (h : Branch (parts μ M) (parts μ (pin M (i, q) false)) (parts μ (pin M (i, q) true)) i) :
    liftK w μ K D M b -
        (liftK w μ K D (pin M (i, q) false) b + liftK w μ K D (pin M (i, q) true) b) =
      inner (coef w (parts μ M) b i) (fun a => K (restrictTo M i) a -
        (K (pin (restrictTo M i) q false) a + K (pin (restrictTo M i) q true) a)) +
      (D (parts μ M) b -
        (D (parts μ (pin M (i, q) false)) b + D (parts μ (pin M (i, q) true)) b)) := by
  unfold liftK
  rw [add_add_add_comm, add_sub_add_comm, ← sum_add_distrib, ← sum_sub_distrib,
      sum_eq_single_of_mem i (mem_univ i)]
  · rw [coef_unchanged h.left b, coef_unchanged h.right b, pin_row, pin_row, inner_loss]
  · intro j _ hj
    rw [pin_other M hj, pin_other M hj, inner_add_left, coef_split h hj b, sub_self]

/-- A gate with nonincreasing total correction preserves the split inequality. -/
theorem lift_decreases (hw : Probability w) (hμ : Probability μ) (hK : Decreases K)
    (hD : ∀ m l r i, Branch m l r i → ∀ b, D l b + D r b ≤ D m b) :
    Decreases (liftK w μ K D) := by
  rintro M ⟨i, q⟩ b
  have h := pin_branch hμ M i q
  have hc : NN (coef w (parts μ M) b i) :=
    coef_nonneg hw (fun j => mass_nonneg hμ (restrictTo M j)) b i
  have hk (a : Bool) := sub_nonneg.mpr (hK (restrictTo M i) q a)
  apply sub_nonneg.mp
  rw [split_loss M i q b h]
  exact add_nonneg
    (add_nonneg (mul_nonneg (hc false) (hk false)) (mul_nonneg (hc true) (hk true)))
    (sub_nonneg.mpr (hD _ _ _ i h b))

/-- With additive children, equality at this bit and label is equivalent
to equality for the gate on this particular pair of rows. -/
private theorem split_eq_iff (hK : Additive K) (M : Mask (I × Q)) (i : I) (q : Q) (b : Bool)
    (h : Branch (parts μ M) (parts μ (pin M (i, q) false)) (parts μ (pin M (i, q) true)) i) :
    liftK w μ K D (pin M (i, q) false) b + liftK w μ K D (pin M (i, q) true) b =
        liftK w μ K D M b ↔
      D (parts μ (pin M (i, q) false)) b + D (parts μ (pin M (i, q) true)) b =
        D (parts μ M) b := by
  rw [eq_comm, ← sub_eq_zero, split_loss M i q b h]
  simp only [inner, hK (restrictTo M i) q, sub_self, mul_zero, zero_add, sub_eq_zero]
  exact eq_comm

/-- Exact additivity propagates through the same gate, for every mask. -/
theorem lift_additive (hw : Probability w) (hμ : Probability μ) (hK : Additive K)
    (hD : LinearStep D) : Additive (liftK w μ K D) := by
  -- The common interface supplies hw. Exact cancellation works even for signed w.
  clear hw
  rintro M ⟨i, q⟩ b
  have h := pin_branch hμ M i q
  exact (split_eq_iff hK M i q b h).mpr (hD _ _ _ i h b)

#print axioms lift_decreases
#print axioms lift_additive

end Unread
