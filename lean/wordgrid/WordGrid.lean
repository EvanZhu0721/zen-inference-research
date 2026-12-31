import SharedReply
import CyclicLaw

/-!
# Attaining the common mass in §4 of Shared Inputs

A row is labelled by a complete word before generation starts. At every
position it uses the letter channel indexed by that word's next letter,
regardless of the emitted prefix. All minima are taken over whole rows.
-/

noncomputable section
open Finset Real ReverseGrid
namespace WordGrid

/-- Use exactly the output types of `Reply.stop` and `Reply.step`. -/
def Word (A : Type) : ℕ → Type
  | 0 => Unit
  | t + 1 => Σ _ : A, Word A t

instance wordFintype (A : Type) [Fintype A] : (t : ℕ) → Fintype (Word A t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t + 1 =>
    letI := wordFintype A t
    inferInstanceAs (Fintype (Σ _ : A, Word A t))

variable {A I : Type} [Fintype A]

theorem card_word (A : Type) [Fintype A] (T : ℕ) :
    Fintype.card (Word A T) = Fintype.card A ^ T := by
  induction T with
  | zero =>
    change Fintype.card Unit = _
    simp
  | succ t ih =>
    change Fintype.card (Σ _ : A, Word A t) = _
    rw [Fintype.card_sigma, sum_const, card_univ, smul_eq_mul, ih, pow_succ']

/-- The suffix label is a projection of the original assignment. -/
def grid (C : Channel A A) : (T : ℕ) → (I → Word A T) → Channel I (Word A T)
  | 0, _ => fun _ => uniform Unit
  | t + 1, a =>
    compose (K := fun _ : A => Word A t) (fun i => C (a i).1)
      (fun _ => grid C t (fun i => (a i).2))

variable {C : Channel A A} {D : ℝ}

theorem grid_reply (hC : Bounded (exp D) C) (T : ℕ) (a : I → Word A T) :
    Reply (grid C T a) (List.replicate T (Fintype.card A, D)) := by
  induction T with
  | zero => exact Reply.stop
  | succ t ih =>
    rw [List.replicate_succ]
    exact Reply.step (K := fun _ : A => Word A t) (fun i => C (a i).1)
      (fun _ => grid C t (fun i => (a i).2))
      (fun i k => hC (a i).1 (a k).1) (fun _ => ih _)

variable {b : ℝ}

/-- A lower bound for every input, even when some labels are missing. -/
theorem grid_lower (hb : 0 ≤ b) (h : ∀ i j, b ≤ (C i).mass j)
    (T : ℕ) (a : I → Word A T) (i : I) (w : Word A T) :
    b ^ T ≤ (grid C T a i).mass w := by
  induction T with
  | zero =>
    change b ^ 0 ≤ (uniform Unit).mass w
    simp [uniform]
  | succ t ih =>
    obtain ⟨j, u⟩ := w
    rw [pow_succ']
    exact mul_le_mul (h (a i).1 j) (ih (fun k => (a k).2) u)
      (pow_nonneg hb _) ((C (a i).1).pos j).le

/-- One fixed input realizes the diagonal product at its assigned word. -/
theorem grid_assigned (h : ∀ j, (C j).mass j = b)
    (T : ℕ) (a : I → Word A T) (i : I) :
    (grid C T a i).mass (a i) = b ^ T := by
  induction T with
  | zero =>
    change (uniform Unit).mass (a i) = b ^ 0
    simp [uniform]
  | succ t ih =>
    change (C (a i).1).mass (a i).1 *
      (grid C t (fun k => (a k).2) i).mass (a i).2 = _
    rw [h, ih (fun k => (a k).2), pow_succ']

variable [Fintype I] [Nonempty I] {T : ℕ} {a : I → Word A T}

/-- Surjectivity is used once per whole word, outside the induction. -/
theorem grid_minimum (hb : 0 ≤ b) (h : ∀ i j, b ≤ (C i).mass j)
    (hd : ∀ j, (C j).mass j = b) (ha : Function.Surjective a) (w : Word A T) :
    univ.inf' univ_nonempty (fun i => (grid C T a i).mass w) = b ^ T := by
  obtain ⟨i, rfl⟩ := ha w
  apply le_antisymm
  · exact (inf'_le _ (mem_univ i)).trans_eq (grid_assigned hd T a i)
  · exact le_inf' _ _ (fun k _ => grid_lower hb h T a k (a i))

theorem grid_commonMass (hb : 0 ≤ b) (h : ∀ i j, b ≤ (C i).mass j)
    (hd : ∀ j, (C j).mass j = b) (ha : Function.Surjective a) :
    commonMass (grid C T a) = ((Fintype.card A : ℝ) * b) ^ T := by
  unfold commonMass
  simp_rw [grid_minimum hb h hd ha]
  rw [sum_const, card_univ, card_word, nsmul_eq_mul, Nat.cast_pow, mul_pow]

/-! ## A cyclic channel with the prescribed one-letter floor -/

variable {V : ℕ}

/-- The constant in Theorem 2, in the paper's normalization. -/
def B (V : ℕ) (D : ℝ) : ℝ := V * (exp (D / V) - 1) / (exp D - 1)

theorem letter_floor (hV : 0 < V) (D : ℝ) :
    B V D / V = (exp (D / V) - 1) / (exp D - 1) := by
  rw [B, mul_div_assoc, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hV : (0 : ℝ) < V).ne']

private theorem excess_pos (hD : 0 < D) : 0 < exp D - 1 := by
  apply sub_pos.mpr
  simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hD

theorem letter_pos (hV : 0 < V) (hD : 0 < D) : 0 < B V D / V := by
  rw [letter_floor hV]
  exact div_pos (excess_pos (div_pos hD (Nat.cast_pos.mpr hV))) (excess_pos hD)

private theorem one_add_excess (x : ℝ) : 1 + (exp x - 1) = exp x := by
  rw [add_comm, sub_add_cancel]

/-- Each factor equals `exp (D / V)`, so one full turn multiplies by `exp D`. -/
theorem cyclic_product (hV : 0 < V) (hD : 0 < D) :
    (∏ _ : Fin V, (1 + (exp D - 1) * (B V D / V))) = 1 + (exp D - 1) := by
  have hv : (0 : ℝ) < V := Nat.cast_pos.mpr hV
  rw [prod_const, card_univ, Fintype.card_fin, letter_floor hV,
    mul_div_cancel₀ _ (excess_pos hD).ne', one_add_excess, one_add_excess,
    ← Real.exp_nat_mul, mul_div_cancel₀ _ hv.ne']

/-- Row `i` places the least mass on letter `i` and increases along the cycle. -/
def cyclic (hV : 0 < V) (hD : 0 < D) : Channel (Fin V) (Fin V) :=
  let m : Fin V → ℝ := fun _ => B V D / V
  have hm : ∀ j, 0 < m j := fun _ => letter_pos hV hD
  have hs := excess_pos hD
  fun i =>
    { mass := CyclicLaw.row m (exp D - 1) i
      pos := fun j => (hm j).trans_le (CyclicLaw.row_floor hm hs.le i j)
      total := CyclicLaw.row_sum hm hs.le
        ((CyclicLaw.product_eq m hs).mp (cyclic_product hV hD)) i }

theorem cyclic_lower (hV : 0 < V) (hD : 0 < D) (i j : Fin V) :
    B V D / V ≤ (cyclic hV hD i).mass j :=
  CyclicLaw.row_floor (fun _ => letter_pos hV hD) (excess_pos hD).le i j

theorem cyclic_diag (hV : 0 < V) (hD : 0 < D) (j : Fin V) :
    (cyclic hV hD j).mass j = B V D / V :=
  CyclicLaw.row_diag (fun _ => B V D / V) (exp D - 1) j

/-- Convert the multiplicative bound (1) into the ratio used by `Reply`. -/
theorem cyclic_bounded (hV : 0 < V) (hD : 0 < D) :
    Bounded (exp D) (cyclic hV hD) := by
  intro i k j l
  apply (div_le_iff (mul_pos ((cyclic hV hD i).pos l) ((cyclic hV hD k).pos j))).mpr
  have h := CyclicLaw.row_compatible (fun _ => letter_pos hV hD)
    (excess_pos hD).le (cyclic_product hV hD) i k
  rw [one_add_excess] at h
  exact h j l

/-! ## Attainment at and above the threshold -/

/-- Check the witness even for incomplete lists. In this cyclic construction
an input can hit the product floor only on its own complete label. -/
theorem word_hit_iff (hV : 0 < V) (hD : 0 < D) (T : ℕ)
    (labels : I → Word (Fin V) T) (i : I) (w : Word (Fin V) T) :
    (grid (cyclic hV hD) T labels i).mass w = (B V D / V) ^ T ↔ labels i = w := by
  refine ⟨?_, fun hw => hw ▸ grid_assigned (cyclic_diag hV hD) T labels i⟩
  have hb := letter_pos hV hD
  induction T with
  | zero =>
    intro _
    exact Subsingleton.elim (α := Unit) (labels i) w
  | succ t ih =>
    obtain ⟨j, u⟩ := w
    let tail : I → Word (Fin V) t := fun k => (labels k).2
    change (cyclic hV hD (labels i).1).mass j *
      (grid (cyclic hV hD) t tail i).mass u = _ → _
    rw [pow_succ']
    intro hw
    have hj : (labels i).1 = j := by
      by_contra ne
      have gap : B V D / V < (cyclic hV hD (labels i).1).mass j :=
        CyclicLaw.row_strict (fun _ => hb) (excess_pos hD) ne
      have lo := grid_lower hb.le (cyclic_lower hV hD) t tail i u
      exact hw.symm.not_lt ((mul_lt_mul_of_pos_right gap (pow_pos hb t)).trans_le
        (mul_le_mul_of_nonneg_left lo (hb.trans gap).le))
    rw [hj, cyclic_diag] at hw
    exact Sigma.ext hj (heq_of_eq (ih tail u (mul_left_cancel₀ hb.ne' hw)))

/-- Both positions separately cover the alphabet via the identity. The labels
`(i, i)` still leave every mixed word strictly above the product floor. -/
theorem repeated_label_gap (hV : 0 < V) (hD : 0 < D) {j k : Fin V} (hne : j ≠ k) :
    letI : Nonempty (Fin V) := ⟨j⟩
    let labels : Fin V → Word (Fin V) 2 := fun i => ⟨i, ⟨i, ()⟩⟩
    let w : Word (Fin V) 2 := ⟨j, ⟨k, ()⟩⟩
    (B V D / V) ^ 2 <
      univ.inf' univ_nonempty (fun i => (grid (cyclic hV hD) 2 labels i).mass w) := by
  intro labels w
  apply (lt_inf'_iff _).mpr
  intro i _
  apply lt_of_le_of_ne (grid_lower (letter_pos hV hD).le (cyclic_lower hV hD) 2 labels i w)
  intro heq
  have hw := (word_hit_iff hV hD 2 labels i w).mp heq.symm
  have hj : i = j := congrArg (fun x : Word (Fin V) 2 => x.1) hw
  have hk : i = k := congrArg (fun x : Word (Fin V) 2 => x.2.1) hw
  exact hne (hj.symm.trans hk)

theorem word_minimum (hV : 0 < V) (hD : 0 < D) {labels : I → Word (Fin V) T}
    (onto : Function.Surjective labels) (w : Word (Fin V) T) :
    univ.inf' univ_nonempty (fun i => (grid (cyclic hV hD) T labels i).mass w) =
      (B V D / V) ^ T :=
  grid_minimum (letter_pos hV hD).le (cyclic_lower hV hD) (cyclic_diag hV hD) onto w

/-- Any number of copies of each label is allowed, provided every word occurs. -/
theorem of_surjective (hV : 0 < V) (hD : 0 < D) {labels : I → Word (Fin V) T}
    (onto : Function.Surjective labels) :
    Reply (grid (cyclic hV hD) T labels) (List.replicate T (V, D)) ∧
      commonMass (grid (cyclic hV hD) T labels) = B V D ^ T := by
  constructor
  · simpa only [Fintype.card_fin] using grid_reply (cyclic_bounded hV hD) T labels
  · rw [grid_commonMass (letter_pos hV hD).le (cyclic_lower hV hD) (cyclic_diag hV hD) onto,
      Fintype.card_fin, mul_div_cancel₀ _ (Nat.cast_pos.mpr hV : (0 : ℝ) < V).ne']

/-- Embed the words into the input list and extend the inverse to the spare inputs. -/
theorem labels_of_card (hV : 0 < V) (hn : V ^ T ≤ Fintype.card I) :
    ∃ labels : I → Word (Fin V) T, Function.Surjective labels := by
  have hc : Fintype.card (Word (Fin V) T) = V ^ T := by
    rw [card_word, Fintype.card_fin]
  letI : Nonempty (Word (Fin V) T) :=
    Fintype.card_pos_iff.mp (hc.symm ▸ pow_pos hV T)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hc.le.trans hn)
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

/-- The sufficiency construction after (17), for any finite input type. -/
theorem attain (hV : 0 < V) (hD : 0 < D) (hn : V ^ T ≤ Fintype.card I) :
    ∃ P : Channel I (Word (Fin V) T),
      Reply P (List.replicate T (V, D)) ∧ commonMass P = B V D ^ T := by
  obtain ⟨labels, onto⟩ := labels_of_card hV hn
  exact ⟨grid (cyclic hV hD) T labels, of_surjective hV hD onto⟩

/-- For the paper's list of size `n`, nonemptiness follows from the threshold. -/
theorem attain_fin {n : ℕ} (hV : 0 < V) (hD : 0 < D) (hn : V ^ T ≤ n) :
    letI : Nonempty (Fin n) := ⟨⟨0, (pow_pos hV T).trans_le hn⟩⟩
    ∃ P : Channel (Fin n) (Word (Fin V) T),
      Reply P (List.replicate T (V, D)) ∧ commonMass P = B V D ^ T := by
  letI : Nonempty (Fin n) := ⟨⟨0, (pow_pos hV T).trans_le hn⟩⟩
  exact attain hV hD (by rw [Fintype.card_fin]; exact hn)

end WordGrid
end

#print axioms WordGrid.grid_reply
#print axioms WordGrid.grid_commonMass
#print axioms WordGrid.cyclic_bounded
#print axioms WordGrid.word_hit_iff
#print axioms WordGrid.repeated_label_gap
#print axioms WordGrid.word_minimum
#print axioms WordGrid.of_surjective
#print axioms WordGrid.attain
#print axioms WordGrid.attain_fin
