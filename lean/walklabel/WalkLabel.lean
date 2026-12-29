import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Alternating labels for the two walks. Indices count steps, so a walk
with N positions has N - 1 indices. -/

namespace Matched

open Finset

/-- Use the same ordered pair throughout the walk, starting with its first label. -/
def walkLabel {Y : Type} (a b : Y) {n : ℕ} (i : Fin n) : Y :=
  if i.val % 2 = 0 then a else b

theorem walkLabel_adjacent {Y : Type} {a b : Y} (hab : a ≠ b)
    {n : ℕ} (i j : Fin n) (h : i.succ = j.castSucc) :
    walkLabel a b i ≠ walkLabel a b j := by
  have hij : i.val + 1 = j.val := congrArg Fin.val h
  unfold walkLabel
  split <;> split
  · omega
  · exact hab
  · exact hab.symm
  · omega

/-- At any fixed step, each label occurs once for each possible partner.
The sum ranges over ordered pairs of distinct labels. -/
theorem sum_walkLabel {Y : Type} [Fintype Y] [DecidableEq Y]
    (e : Y → ℝ) {n : ℕ} (i : Fin n) :
    ∑ p ∈ (univ : Finset Y).offDiag, e (walkLabel p.1 p.2 i) =
      ((Fintype.card Y : ℝ) - 1) * ∑ y, e y := by
  -- Subtract the diagonal, where either parity selects the same label.
  have mask (a b : Y) :
      (if a ≠ b then e (walkLabel a b i) else 0) =
        e (walkLabel a b i) - (if a = b then e a else 0) := by
    by_cases h : a = b
    · subst b
      simp [walkLabel]
    · simp [h]
  rw [offDiag, sum_filter, sum_product, sub_mul, one_mul]
  simp only [mask, sum_sub_distrib]
  by_cases hi : i.val % 2 = 0 <;>
    simp [walkLabel, hi, nsmul_eq_mul, ← mul_sum]

/-- A single ordered pair meets the uniform average even for scores that
vary from step to step. Both orders participate in the average. -/
theorem alternate_pair_le {Y : Type} [Fintype Y]
    (hk : 2 ≤ Fintype.card Y) {n : ℕ} (e : Fin n → Y → ℝ) :
    ∃ a b : Y, a ≠ b ∧
      (Fintype.card Y : ℝ) * (∑ i, e i (walkLabel a b i)) ≤ ∑ i, ∑ y, e i y := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hk
  have hp : (univ : Finset Y).offDiag.Nonempty :=
    ⟨(a, b), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hab⟩⟩
  -- Center each step's score without dividing by the number of labels.
  let d (i : Fin n) (y : Y) := (Fintype.card Y : ℝ) * e i y - ∑ z, e i z
  have hd (i : Fin n) : ∑ y, d i y = 0 := by
    simp [d, sum_sub_distrib, ← mul_sum, nsmul_eq_mul]
  have total : (∑ p ∈ (univ : Finset Y).offDiag, ∑ i, d i (walkLabel p.1 p.2 i)) =
      ∑ _p ∈ (univ : Finset Y).offDiag, (0 : ℝ) := by
    rw [sum_comm]
    simp only [sum_walkLabel, hd, mul_zero, sum_const_zero]
  obtain ⟨p, hmem, hle⟩ := exists_le_of_sum_le hp total.le
  refine ⟨p.1, p.2, (mem_offDiag.mp hmem).2.2, ?_⟩
  simpa only [d, sum_sub_distrib, ← mul_sum, sub_nonpos] using hle

/-- Choose alternating labels with total score at most n times the label mean. -/
theorem alternate_le {Y : Type} [Fintype Y]
    (hk : 2 ≤ Fintype.card Y) (e : Y → ℝ) (n : ℕ) :
    ∃ f : Fin n → Y, (∀ i j : Fin n, i.succ = j.castSucc → f i ≠ f j) ∧
      (Fintype.card Y : ℝ) * (∑ i, e (f i)) ≤ (n : ℝ) * ∑ y, e y := by
  obtain ⟨a, b, hab, hle⟩ := alternate_pair_le hk (fun _ : Fin n => e)
  refine ⟨walkLabel a b, fun i j => walkLabel_adjacent hab i j, ?_⟩
  simpa [nsmul_eq_mul] using hle

/-- A fixed nonempty schedule that omits a label cannot work for all scores.
Assign a cost change of -1 to that label alone. -/
theorem omitted_label_obstruction {Y : Type} [Fintype Y] {n : ℕ}
    (hn : 0 < n) (f : Fin n → Y) (z : Y) (hz : ∀ i, f i ≠ z) :
    ∃ e : Y → ℝ, (∀ y, e y ≤ 0) ∧
      (n : ℝ) * (∑ y, e y) < (Fintype.card Y : ℝ) * ∑ i, e (f i) := by
  classical
  refine ⟨fun y => if y = z then -1 else 0, ?_, ?_⟩
  · intro y
    by_cases hy : y = z <;> simp [hy]
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp [hz, hn']

#print axioms walkLabel_adjacent
#print axioms sum_walkLabel
#print axioms alternate_pair_le
#print axioms alternate_le
#print axioms omitted_label_obstruction

end Matched
