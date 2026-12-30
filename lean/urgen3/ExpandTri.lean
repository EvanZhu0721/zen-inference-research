import GateTables
import Mathlib.Algebra.BigOperators.Fin

/-!
# Three-child row mass and net price

Integrate against the three atoms of the row law. To express the price
in table coordinates, swap the two arguments' labels together.
-/

noncomputable section
namespace Unread.Table

private theorem sum_atom {I : Type} [Fintype I] [DecidableEq I] (z : Bits I) (f : Bits I → ℝ) :
    (∑ y, atom z y * f y) = f z := by
  classical
  simp [atom]

private theorem sum_w3 (b : Bool) (f : Bits (Fin 3) → ℝ) :
    (∑ y, w3 b y * f y) =
      (f ![!b,b,b] + f ![b,!b,b] + f ![b,b,!b]) / 3 := by
  simp only [w3, div_mul_eq_mul_div, add_mul, ← Finset.sum_div,
    Finset.sum_add_distrib, sum_atom]

-- Put the indicator inside the function integrated against the row law.
private theorem coef_sum (m : Fin 3 → V) (b : Bool) (i : Fin 3) (a : Bool) :
    coef w3 m b i a = ∑ y, w3 b y *
      (if y i = a then ∏ j ∈ Finset.univ.erase i, m j (y j) else 0) := by
  simp only [coef, mul_ite, mul_zero]

private def orient (b : Bool) (x : V) : V := if b then flip x else x

private theorem orient_false (b : Bool) (x : V) : orient b x false = x b := by
  cases b <;> rfl

private theorem orient_true (b : Bool) (x : V) : orient b x true = x (!b) := by
  cases b <;> rfl

private theorem price_orient (A B : ℝ) (b : Bool) (c x : V) :
    price3 A B c x = price3 A B (orient b c) (orient b x) := by
  cases b
  · rfl
  · simp [price3, hinge, orient, flip, min_comm, add_comm]

-- Only the denominator needs to be positive. The coefficients may have either sign.
private theorem price_div {r : ℝ} (hr : 0 < r) (A B u v : ℝ) (x : V) :
    price3 A B (vec (u/r) (v/r)) x = price3 A B (vec u v) x / r := by
  have scale (s t : ℝ) : max (s/r - 2*(t/r)) 0 = max (s - 2*t) 0 / r := by
    rw [← max_div_div_right hr.le, zero_div, sub_div, mul_div_assoc]
  simp [price3, hinge, vec, scale]
  ring

private theorem price_of_pair (A B : ℝ) (b : Bool) (c x y z : V)
    (same : c b = (y b * z (!b) + y (!b) * z b) / 3)
    (other : c (!b) = y b * z b / 3) :
    price3 A B c x = pay3 A B (orient b x) (orient b y) (orient b z) / 3 := by
  rw [price_orient A B b, pay3, ← price_div (by norm_num : (0 : ℝ) < 3)]
  congr 1
  funext a
  cases a <;> simp [vec, mixed, orient_false, orient_true, same, other]

private theorem expand_net (k A B : ℝ) (m : Fin 3 → V) (b : Bool) :
    net w3 (price3 A B) (D3 k A B) m b =
      n3 k A B (orient b (m 0)) (orient b (m 1)) (orient b (m 2)) / 3 := by
  -- The siblings are ordered cyclically, as in the three summands of n3.
  have e0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have e1 : Finset.univ.erase (1 : Fin 3) = {2, 0} := by decide
  have e2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  simp only [net, Fin.sum_univ_three, n3, D3, Fin.prod_univ_three,
    s3, orient_false, orient_true, sub_div, add_div, mul_assoc]
  -- The correction now agrees on both sides. Split the sum into child prices.
  congr 3
  all_goals
    apply price_of_pair
    all_goals
      rw [coef_sum, sum_w3]
      simp [e0, e1, e2, add_comm]

/-- Both table numerators use the same orientation and denominator. -/
theorem expand_three (k A B : ℝ) (m : Fin 3 → V) (b : Bool) :
    let x := if b then flip (m 0) else m 0
    let y := if b then flip (m 1) else m 1
    let z := if b then flip (m 2) else m 2
    rowMass w3 m b = p3 x y z / 3 ∧
      net w3 (price3 A B) (D3 k A B) m b = n3 k A B x y z / 3 := by
  refine ⟨?_, expand_net k A B m b⟩
  change rowMass w3 m b = p3 (orient b (m 0)) (orient b (m 1)) (orient b (m 2)) / 3
  rw [rowMass, sum_w3]
  simp [Fin.prod_univ_three, p3, orient_false, orient_true]

set_option linter.hashCommand false in
#print axioms expand_three

end Unread.Table
