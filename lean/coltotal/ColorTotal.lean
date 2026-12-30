import GateHeight
import ColorAux
import ColorChoice
import ColorCell
import ColorCost

/-!
# Disjoint cells and their total width over all shifts

At each gate all three blocks use the same lower shift vector. On a hard
input the minority block supplies the only auxiliary term in the main
cost. Summing over the top shift first counts each requested color once.
-/

namespace Unread.Color
open Finset

/-- Both kinds of partition are stable after adjoining a gate. -/
theorem join_regular {Q : Type} {f : Bits Q → Bool} {P : Code Q}
    (h : Regular f P) (s : J) : Regular (gate f) (join f P s) := by
  obtain ⟨hit, same⟩ := cell_regular h s (admissible_iff s) (request_congr s)
  obtain ⟨has, keep⟩ := ext_regular h s (admissible_iff s)
  exact ⟨hit, same, has, keep⟩

/-- Coverage and stability hold on the full cube for every shift vector. -/
theorem family_regular (h : ℕ) (s : Addr 3 h) :
    Regular (root truth3 h) (family h s) := by
  induction h with
  | zero => exact leaf_regular
  | succ h ih =>
    change J × Addr 3 h at s
    exact join_regular (ih s.2) s.1

private theorem two_others (j : J) : ((univ.erase j).card : ℝ) = 2 := by
  rw [card_erase_of_mem (mem_univ j), card_univ]
  norm_num [J]

/-- The lower index ranges over an arbitrary finite family. Even the three
block totals can differ. The same index selects the code on every block. -/
theorem join_totals {Q S : Type} [Fintype Q] [Fintype S] {f : Bits Q → Bool}
    (P : S → Code Q) (x : Bits (J × Q)) (j : J)
    (hv : ∀ i, labels f x i = if i = j then !(gate f x) else gate f x) :
    let w := fun i => ∑ t, width ((P t).cell (block x i))
    let rest := ∑ i ∈ univ.erase j, w i
    (∑ p : J × S, width ((join f (P p.2) p.1).cell x)) =
      3 * rest + ∑ t, auxWidth (P t) f (block x j) ∧
    (∑ p : J × S, auxWidth (join f (P p.2) p.1) (gate f) x) =
      3 * (2 * rest + w j) := by
  constructor
  · have shift (t : S) := width_cell_sum (P t) x j hv
      (fun s => pick_split s _ _ j hv)
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [shift, sum_add_distrib, ← mul_sum]
    rw [sum_comm]
  · have size : (Fintype.card J : ℝ) = 3 := by simp [J]
    have ext (t : S) := width_ext_sum (P t) x j hv
    rw [Fintype.sum_prod_type]
    simp only [ext, sum_const, card_univ, nsmul_eq_mul, size, sum_add_distrib, ← mul_sum]
    rw [sum_comm]

/-- The second total sums opposite-bit extension widths over both shifts
and colors. Its normalization is the residual in the main recurrence. -/
theorem family_sums (h : ℕ) (x : Bits (Addr 3 h)) (hx : good h x) :
    (∑ s, width ((family h s).cell x)) = (3 : ℝ)^h * (seq3 0 h).1 ∧
    (∑ s, auxWidth (family h s) (root truth3 h) x) =
      (3 : ℝ)^h * (3 * (seq3 0 (h + 1)).1 - 6 * (seq3 0 h).1) := by
  induction h with
  | zero =>
    constructor
    · change (∑ _ : Unit, width (leaf.cell x)) = _
      simp [width_leaf]
    · change (∑ _ : Unit, auxWidth leaf bit x) = _
      norm_num [aux_leaf]
  | succ h ih =>
    change Hard (good h) (root truth3 h) x at hx
    obtain ⟨blocks, j, hv⟩ := hx
    have main (i : J) := (ih (block x i) (blocks i)).1
    have aux := (ih (block x j) (blocks j)).2
    have step := join_totals (family h) x j hv
    simp only [main, aux, sum_const, nsmul_eq_mul, two_others] at step
    constructor
    · refine step.1.trans ?_
      rw [pow_succ]
      ring
    · refine step.2.trans ?_
      rw [pow_succ, seq3_partition h]
      ring

/-- Summing the cell widths counts each shift vector once. -/
theorem family_sum (h : ℕ) (x : Bits (Addr 3 h)) (hx : good h x) :
    (∑ s, width ((family h s).cell x)) = (3 : ℝ)^h * (seq3 0 h).1 :=
  (family_sums h x hx).1

private theorem shift_count (h : ℕ) : Fintype.card (Addr 3 h) = 3^h := by
  induction h with
  | zero =>
    change Fintype.card Unit = _
    simp
  | succ h ih =>
    change Fintype.card (Fin 3 × Addr 3 h) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ']

/-- Uniform mean over vectors, retaining multiplicities of partitions. -/
theorem family_average_width (h : ℕ) (x : Bits (Addr 3 h)) (hx : good h x) :
    (∑ s, width ((family h s).cell x)) / Fintype.card (Addr 3 h) = (seq3 0 h).1 := by
  rw [family_sum h x hx, shift_count, Nat.cast_pow]
  norm_num

/-! ## Stress test outside the hard set

With three identical blocks the requested color always matches the tag.
The extension for the actual bit and tag uses all three main cells.
This is the product version of case 3 in the frozen definition.
-/

private theorem repeated_block {Q : Type} [Fintype Q] (f : Bits Q → Bool)
    (P : Code Q) (s : J) (y : Bits Q) :
    let x : Bits (J × Q) := fun p => y p.2
    let R := join f P s
    width (R.cell x) = 2 * width (P.cell y) + width (P.ext (f y) (P.tag y) y) ∧
    width (R.ext (gate f x) (R.tag x) x) = 3 * width (P.cell y) := by
  let x : Bits (J × Q) := fun p => y p.2
  let j := pick s (labels f x) (tags P x)
  have same (i : J) : block x i = y := rfl
  have hg : gate f x = f y := by simp [gate, truth3, labels, same]
  have hj : labels f x j = gate f x := hg.symm
  have valid := (admissible_iff s (labels f x) (tags P x) (gate f x) j).mpr ⟨rfl, rfl⟩
  have req : request s j (tags P x) = P.tag y :=
    (valid.2.resolve_left (not_not.mpr hj)).symm
  constructor
  · change width (bundle (mainCell f P s x)) = _
    rw [width_bundle, ← sum_erase_add univ _ (mem_univ j)]
    have rest : (∑ i ∈ univ.erase j, width (mainCell f P s x i)) =
        ∑ _i ∈ univ.erase j, width (P.cell y) := by
      refine sum_congr rfl fun i hi => ?_
      simp only [mainCell, if_neg (mem_erase.mp hi).1, same]
    rw [rest, sum_const, nsmul_eq_mul, two_others]
    simp only [mainCell, if_true, req, hg, same]
  · change width (bundle (extension f P (gate f x) j x)) = _
    rw [width_bundle]
    simp only [extension, hj, or_true, if_true, same]
    simp [J]

/-- On either constant input every shift gives the same width. The second
component now tracks a single matching extension, unlike the hard total. -/
theorem constant_widths (h : ℕ) (s : Addr 3 h) (b : Bool) :
    let x : Bits (Addr 3 h) := fun _ => b
    let P := family h s
    width (P.cell x) = (3 * (3 : ℝ)^h + (-1 : ℝ)^h) / 4 ∧
    width (P.ext (root truth3 h x) (P.tag x) x) =
      (3 * (3 : ℝ)^h - 3 * (-1 : ℝ)^h) / 4 := by
  induction h with
  | zero =>
    constructor
    · change width (leaf.cell (fun _ => b)) = _
      norm_num [width_leaf]
    · change width (leaf.ext b 0 (fun _ => b)) = _
      norm_num [width, free, leaf]
  | succ h ih =>
    change J × Addr 3 h at s
    have step := repeated_block (root truth3 h) (family h s.2) s.1 (fun _ => b)
    obtain ⟨hp, he⟩ := ih s.2
    constructor
    · refine step.1.trans ?_
      rw [hp, he, pow_succ, pow_succ (-1 : ℝ)]
      ring
    · refine step.2.trans ?_
      rw [hp, pow_succ, pow_succ (-1 : ℝ)]
      ring

/-- The uniform mean can exceed the hard-point price already at height three. -/
theorem constant_three (b : Bool) :
    (∑ s, width ((family 3 s).cell (fun _ => b))) / Fintype.card (Addr 3 3) = 20 ∧
      (seq3 0 3).1 = 166 / 9 ∧ (seq3 0 3).1 < 20 := by
  constructor
  · simp only [fun s => (constant_widths 3 s b).1, sum_const, card_univ,
      nsmul_eq_mul, shift_count]
    norm_num
  · rw [seq3_partition 1, seq3_two.1, seq3_one]
    norm_num

/-- The excess persists from height three on, even before averaging.
The two widths agree at height two. The constant and hard recurrences
use coefficients `3` and `5/3` respectively on the earlier term. -/
theorem constant_exceeds (h : ℕ) (s : Addr 3 h) (b : Bool) (hh : 3 ≤ h) :
    (seq3 0 h).1 < width ((family h s).cell (fun _ => b)) := by
  rw [(constant_widths h s b).1]
  let w (n : ℕ) := (3 * (3 : ℝ)^n + (-1 : ℝ)^n) / 4
  have step (n : ℕ) : w (n + 2) = 2 * w (n + 1) + 3 * w n := by
    simp only [w, pow_add]
    ring
  have bound (n : ℕ) :
      (seq3 0 (n + 2)).1 ≤ w (n + 2) ∧ (seq3 0 (n + 3)).1 < w (n + 3) := by
    induction n with
    | zero => norm_num [w, seq3_two.1, (constant_three b).2.1]
    | succ n ih =>
      refine ⟨ih.2.le, ?_⟩
      rw [seq3_partition (n + 2), step (n + 2)]
      have pos := (seq3_invariant (k := 0) le_rfl (by norm_num) (n + 2)).1
      linarith only [ih.1, ih.2, pos]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [Nat.add_comm 3 n]
  exact (bound n).2

#print axioms join_regular
#print axioms family_regular
#print axioms join_totals
#print axioms family_sums
#print axioms family_sum
#print axioms family_average_width
#print axioms constant_widths
#print axioms constant_three
#print axioms constant_exceeds

end Unread.Color
