import GateTables
import Mathlib.Algebra.BigOperators.Fin

/-!
# From the four-child row law to the two table entries

Evaluate the seven atoms once. A coefficient is the same mass with one
likelihood pair replaced by a coordinate vector. This calculation never
divides by a likelihood, so it also applies to impossible records.
-/

noncomputable section
namespace Unread.Table
open Finset

private def orient (b : Bool) (x : V) : V := if b then flip x else x

private theorem orient_zero (b : Bool) (x : V) : orient b x false = x b := by
  cases b <;> rfl

private theorem orient_one (b : Bool) (x : V) : orient b x true = x (!b) := by
  cases b <;> rfl

private theorem eval_atom {I : Type} [Fintype I] [DecidableEq I]
    (z : Bits I) (f : Bits I → ℝ) :
    (∑ y, atom z y * f y) = f z := by
  classical
  simp [atom, ite_mul]

private theorem eval_rows (b : Bool) (f : Bits (Fin 4) → ℝ) :
    (∑ y, w4 b y * f y) =
      (295 * f ![!b,b,b,b] +
       135 * (f ![b,b,!b,!b] + f ![b,!b,b,!b] + f ![b,!b,!b,b]) +
        42 * (f ![b,!b,b,b] + f ![b,b,!b,b] + f ![b,b,b,!b])) / 826 := by
  simp only [w4, div_mul_eq_mul_div, ← sum_div, add_mul, mul_assoc,
    sum_add_distrib, ← mul_sum, eval_atom]

private theorem prod_row (m : Fin 4 → V) (a b c d : Bool) :
    (∏ i, m i (![a,b,c,d] i)) = m 0 a * m 1 b * m 2 c * m 3 d :=
  Fin.prod_univ_four (fun i => m i (![a,b,c,d] i))

private theorem mass_four (m : Fin 4 → V) (b : Bool) :
    rowMass w4 m b =
      p4 (orient b (m 0)) (orient b (m 1)) (orient b (m 2)) (orient b (m 3)) / 826 := by
  unfold rowMass
  rw [eval_rows]
  simp only [prod_row, p4, yes, no, p3, flip, Bool.not_true, Bool.not_false,
    orient_zero, orient_one]
  ring

private def basis (a : Bool) : V := fun t => if t = a then 1 else 0

/-- Select the rows with bit `a` at child `i`, leaving the sibling product. -/
private theorem coef_as_mass {I : Type} [Fintype I] [DecidableEq I]
    (w : Law I) (m : I → V) (b : Bool) (i : I) (a : Bool) :
    coef w m b i a = rowMass w (fun j => if j = i then basis a else m j) b := by
  unfold coef rowMass
  refine sum_congr rfl ?_
  intro y _
  let f := fun j => (if j = i then basis a else m j) (y j)
  have siblings : ∏ j ∈ univ.erase i, f j = ∏ j ∈ univ.erase i, m j (y j) := by
    refine prod_congr rfl ?_
    intro j hj
    simp only [f, if_neg (mem_erase.mp hj).1]
  rw [← mul_prod_erase univ f (mem_univ i), siblings]
  simp [f, basis, ite_mul, mul_ite]

private theorem coef_four (m : Fin 4 → V) (b : Bool) (i : Fin 4) (a : Bool) :
    orient b (coef w4 m b i) a =
      p4 (if 0 = i then basis a else orient b (m 0))
         (if 1 = i then basis a else orient b (m 1))
         (if 2 = i then basis a else orient b (m 2))
         (if 3 = i then basis a else orient b (m 3)) / 826 := by
  have at_side : orient b (coef w4 m b i) a = coef w4 m b i (if b then !a else a) := by
    cases b <;> rfl
  have unit_side : orient b (basis (if b then !a else a)) = basis a := by
    funext t
    have reflect : ((!t) = !a) ↔ t = a := ⟨Bool.not_inj, congrArg Bool.not⟩
    cases b <;> simp [orient, flip, basis, reflect]
  rw [at_side, coef_as_mass, mass_four]
  simp only [apply_ite (orient b), unit_side]

/-- Only the common divisor of the two coefficients needs a sign condition. -/
private theorem hinge_div (d z A B W : ℝ) (hW : 0 ≤ W) (c x : V) :
    hinge d z A B (fun t => c t / W) x = hinge d z A B c x / W := by
  have slope (u v : ℝ) : max (u / W - d * (v / W)) 0 = max (u - d*v) 0 / W := by
    rw [← mul_div_assoc, ← sub_div, ← max_div_div_right hW, zero_div]
  simp only [hinge, slope]
  simp only [← add_div, ← mul_div_assoc, div_mul_eq_mul_div]

private theorem hinge_orient (d z A B : ℝ) (b : Bool) (c x : V) :
    hinge d z A B (orient b c) (orient b x) = hinge d z A B c x := by
  cases b
  · rfl
  · simp only [hinge, orient_zero, orient_one, Bool.not_true, min_comm (x true) (x false)]
    ring

private theorem charge (b : Bool) (c x : V) (u v : ℝ)
    (hc : ∀ a, orient b c a = vec u v a / 826) :
    price4 1 c x = price4 1 (vec u v) (orient b x) / 826 := by
  unfold price4
  rw [← hinge_orient _ _ _ _ b c x, show orient b c = fun a => vec u v a / 826 from funext hc]
  exact hinge_div _ _ _ _ _ (by norm_num) _ _

private theorem charges_four (m : Fin 4 → V) (b : Bool) :
    let h := orient b (m 0)
    let x := orient b (m 1)
    let y := orient b (m 2)
    let z := orient b (m 3)
    (∑ i, price4 1 (coef w4 m b i) (m i)) =
      (price4 1 (vec (yes x y z) (no x y z)) h +
       pay4 h x y z + pay4 h y z x + pay4 h z x y) / 826 := by
  dsimp only
  rw [Fin.sum_univ_four]
  simp only [pay4, add_div]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  all_goals
    apply charge
    intro a
    rw [coef_four]
    cases a <;> simp [basis, vec, p4, yes, no, p3, flip, mixed] <;> ring

private theorem tail_orient (b : Bool) (x y z : V) :
    tail4 (orient b x) (orient b y) (orient b z) = tail4 x y z := by
  cases b
  · rfl
  · have fixed (v : V) : near (orient true v) = near v := min_comm _ _
    have cross (v w : V) : mixed (orient true v) (orient true w) = mixed v w := add_comm _ _
    have total (v : V) : orient true v false + orient true v true = v false + v true :=
      add_comm _ _
    simp only [tail4, term4, fixed, cross, total]

/-- The row mass and signed net price use the same side and common denominator. -/
theorem expand_four (m : Fin 4 → V) (b : Bool) :
    let h := if b then flip (m 0) else m 0
    let x := if b then flip (m 1) else m 1
    let y := if b then flip (m 2) else m 2
    let z := if b then flip (m 3) else m 3
    rowMass w4 m b = p4 h x y z / 826 ∧
    net w4 (price4 1) D4 m b = n4 h x y z / 826 := by
  refine ⟨mass_four m b, ?_⟩
  change net w4 (price4 1) D4 m b =
    n4 (orient b (m 0)) (orient b (m 1)) (orient b (m 2)) (orient b (m 3)) / 826
  unfold net
  rw [charges_four, n4, sub_div]
  simp only [D4, orient_zero, orient_one, tail_orient]

/-- The all-zero record in §4 has zero mass on both sides but a negative net price. -/
private theorem zero_record :
    let m : Fin 4 → V := fun _ => vec 1 0
    rowMass w4 m false = 0 ∧ rowMass w4 m true = 0 ∧
      net w4 (price4 1) D4 m false = -(295 * (1 - 5/48)) / 826 := by
  intro m
  have free (c : V) : price4 1 c (vec 1 0) = 0 := by
    norm_num [price4, hinge, excess, vec, min_def, max_def]
  rw [(expand_four m false).1, (expand_four m true).1, (expand_four m false).2]
  simp only [m, if_true, Bool.false_eq_true, if_false, n4, pay4, free]
  norm_num [p4, yes, no, p3, tail4, term4, near, mixed, flip, vec, min_def]

set_option linter.hashCommand false in
#print axioms expand_four

end Unread.Table
