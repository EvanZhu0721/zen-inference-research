import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Escape of the majority-of-three bias

A bias here is the mass of `true` under a signed law of total mass one.
The two atoms may have either sign. All sums are finite and all scalars
are real. Iteration counts the number of outer gates along a root path.
-/

noncomputable section

namespace EscapeOrbit

/-- The cubic from the three-bit truth table below. -/
def P (z : ℝ) : ℝ := 3 * z ^ 2 - 2 * z ^ 3

section Escape

/-- An orbit that has reached magnitude `B` stays there or above and
dominates iterated powering. No continuity or monotonicity of `f` is used. -/
theorem escape (f : ℝ → ℝ) {d : ℕ} (hd : d ≠ 0) {B x : ℝ} (hB : 1 ≤ B)
    (step : ∀ y, B ≤ |y| → |y| ^ d ≤ |f y|) (hx : B ≤ |x|) (n : ℕ) :
    B ^ (d ^ n) ≤ |f^[n] x| := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have h : B ≤ |f^[n] x| := (le_self_pow hB (pow_ne_zero n hd)).trans ih
    rw [Function.iterate_succ_apply', pow_succ d n, pow_mul]
    exact (pow_le_pow_left (pow_nonneg (zero_le_one.trans hB) _) ih d).trans
      (step _ h)

/-- Start the comparison at any certified entry time `t`. -/
theorem escape_from (f : ℝ → ℝ) {d : ℕ} (hd : d ≠ 0) {B x : ℝ} (hB : 1 ≤ B)
    (step : ∀ y, B ≤ |y| → |y| ^ d ≤ |f y|) {t k : ℕ}
    (entry : B ≤ |f^[t] x|) (hk : t ≤ k) :
    B ^ (d ^ (k - t)) ≤ |f^[k] x| := by
  have h := escape f hd hB step entry (k - t)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk] at h
  exact h

theorem P_one : P (5 / 3) = -25 / 27 := by
  norm_num [P]

theorem P_two : P^[2] (5 / 3) = 81875 / 19683 := by
  change P (P (5 / 3)) = _
  rw [P_one]
  norm_num [P]

theorem P_entry : 4 < P^[2] (5 / 3) := by
  rw [P_two]
  norm_num

/-- The reverse triangle inequality gives a sufficient radius of three. -/
theorem P_step {z : ℝ} (hz : 3 ≤ |z|) : |z| ^ 3 ≤ |P z| := by
  have h : |z| ≤ |2 * z - 3| := by
    have ht := abs_sub_abs_le_abs_sub (2 * z) 3
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at ht
    apply le_trans _ ht
    rw [le_sub_iff_add_le, two_mul]
    exact add_le_add_left hz _
  have factor : P z = -(z ^ 2 * (2 * z - 3)) := by
    unfold P
    ring
  rw [factor, abs_neg, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg |z|)

/-- The lower bound with the two initial steps removed from the exponent. -/
theorem orbit_bound (k : ℕ) (hk : 2 ≤ k) :
    4 ^ (3 ^ (k - 2)) ≤ |P^[k] (5 / 3)| := by
  apply escape_from P (by decide : (3 : ℕ) ≠ 0) (by norm_num : (1 : ℝ) ≤ 4)
    _ (P_entry.le.trans (le_abs_self _)) hk
  exact fun _ h => P_step (le_trans (by norm_num : (3 : ℝ) ≤ 4) h)

/-- At depth one the bound fails even with truncated natural subtraction. -/
theorem orbit_fails_one : |P^[1] (5 / 3)| < 4 ^ (3 ^ (1 - 2 : ℕ)) := by
  change |P (5 / 3)| < _
  rw [P_one, abs_of_neg (by norm_num : (-25 : ℝ) / 27 < 0)]
  norm_num

end Escape

section Gate

/-- The Boolean gate, evaluated on all eight inputs in `gate_expansion`. -/
def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- Real-valued indicator of the true output. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- The two signed atom weights of a normalized Boolean law. -/
def atom (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The true mass of the majority of three independent signed bits. -/
def gateMass (p q r : ℝ) : ℝ :=
  ∑ a : Bool, atom p a * ∑ b : Bool, atom q b *
    ∑ c : Bool, atom r c * bit (majority a b c)

/-- Only 110, 101, 011 and 111 contribute. -/
theorem gate_expansion (p q r : ℝ) :
    gateMass p q r =
      p * q * (1 - r) + p * (1 - q) * r + (1 - p) * q * r + p * q * r := by
  simp [gateMass, Fintype.sum_bool, atom, bit, majority]
  ring

theorem gate_bias (p : ℝ) : gateMass p p p = P p := by
  rw [gate_expansion]
  unfold P
  ring

/-- Reusing one input gives all three positions the right marginal
but changes the result even at the specified starting bias. -/
theorem shared_bit_fails :
    (∑ a : Bool, atom (5 / 3) a * bit (majority a a a)) ≠
      gateMass (5 / 3) (5 / 3) (5 / 3) := by
  rw [gate_bias, P_one]
  norm_num [Fintype.sum_bool, atom, bit, majority]

end Gate

/-- A finite signed input space with a Boolean block output. -/
structure Block where
  Ω : Type
  [finite : Fintype Ω]
  weight : Ω → ℝ
  out : Ω → Bool

attribute [instance] Block.finite

namespace Block

def mass (X : Block) : ℝ := ∑ x : X.Ω, X.weight x

def integrate (X : Block) (g : X.Ω → ℝ) : ℝ :=
  ∑ x : X.Ω, X.weight x * g x

def eval (X : Block) (f : Bool → ℝ) : ℝ :=
  X.integrate (fun x => f (X.out x))

def bias (X : Block) : ℝ := X.eval bit

/-- Push a normalized law onto its two output bits, even when atoms
of either sign occur on the same side. -/
theorem eval_split (X : Block) (hX : X.mass = 1) (f : Bool → ℝ) :
    X.eval f = ∑ b : Bool, atom X.bias b * f b := by
  rw [Fintype.sum_bool]
  change X.eval f = X.bias * f true + (1 - X.bias) * f false
  rw [← hX]
  simp only [mass, bias, eval, integrate, ← Finset.sum_sub_distrib, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases X.out x <;> simp [bit]

/-- Use disjoint coordinates for the three blocks. The weight is the
product on the actual Cartesian product of the input spaces. -/
def triple (X Y Z : Block) : Block where
  Ω := X.Ω × Y.Ω × Z.Ω
  weight w := X.weight w.1 * (Y.weight w.2.1 * Z.weight w.2.2)
  out w := majority (X.out w.1) (Y.out w.2.1) (Z.out w.2.2)

theorem triple_mass (X Y Z : Block) :
    (triple X Y Z).mass = X.mass * (Y.mass * Z.mass) := by
  simp only [triple, mass, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

theorem triple_eval (X Y Z : Block) (f : Bool → ℝ) :
    (triple X Y Z).eval f =
      X.eval (fun a => Y.eval (fun b => Z.eval (fun c => f (majority a b c)))) := by
  simp only [triple, eval, integrate, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem triple_bias (X Y Z : Block) (hX : X.mass = 1) (hY : Y.mass = 1)
    (hZ : Z.mass = 1) :
    (triple X Y Z).bias = gateMass X.bias Y.bias Z.bias := by
  change (triple X Y Z).eval bit = _
  rw [triple_eval]
  simp only [eval_split X hX, eval_split Y hY, eval_split Z hZ, gateMass]

/-- A depth-`k` outer tree on disjoint copies of the inner block. -/
def tree (X : Block) : ℕ → Block
  | 0 => X
  | k + 1 => triple (tree X k) (tree X k) (tree X k)

theorem tree_mass (X : Block) (hX : X.mass = 1) (k : ℕ) :
    (X.tree k).mass = 1 := by
  induction k with
  | zero => exact hX
  | succ k ih => rw [tree, triple_mass, ih, one_mul, one_mul]

/-- The identity with the orbit is proved from the product, including
the case of an arbitrary real starting bias. -/
theorem tree_bias (X : Block) (hX : X.mass = 1) (k : ℕ) :
    (X.tree k).bias = P^[k] X.bias := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := X.tree_mass hX k
    rw [tree, triple_bias _ _ _ h h h, gate_bias, ih, Function.iterate_succ_apply']

theorem tree_bound (X : Block) (hX : X.mass = 1) (hp : X.bias = 5 / 3)
    (k : ℕ) (hk : 2 ≤ k) :
    4 ^ (3 ^ (k - 2)) ≤ |(X.tree k).bias| := by
  rw [tree_bias X hX, hp]
  exact orbit_bound k hk

/-- Sum of absolute atom weights on the full input space. -/
def variation (X : Block) : ℝ := ∑ x : X.Ω, |X.weight x|

theorem triple_variation (X Y Z : Block) :
    (triple X Y Z).variation = X.variation * (Y.variation * Z.variation) := by
  simp only [triple, variation, Fintype.sum_prod_type, abs_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]

theorem tree_variation (X : Block) (k : ℕ) :
    (X.tree k).variation = X.variation ^ (3 ^ k) := by
  induction k with
  | zero => simp [tree]
  | succ k ih =>
    rw [tree, triple_variation, ih, pow_succ (3 : ℕ) k, pow_mul]
    ring

/-- A pointwise approximation can depend on the complete input atom. -/
theorem approx_bound (X : Block) (g : X.Ω → ℝ) {ε : ℝ}
    (hg : ∀ x, |g x - bit (X.out x)| ≤ ε) :
    |X.bias| - ε * X.variation ≤ |X.integrate g| := by
  rw [sub_le_comm]
  calc
    |X.bias| - |X.integrate g| ≤ |X.bias - X.integrate g| :=
      abs_sub_abs_le_abs_sub _ _
    _ = |∑ x : X.Ω, X.weight x * (bit (X.out x) - g x)| := by
      simp only [bias, eval, integrate, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ x : X.Ω, |X.weight x * (bit (X.out x) - g x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ε * X.variation := by
      rw [variation, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, abs_sub_comm, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)

/-- The lower side of the witness inequality, in the text's `m / 9`
notation with `m = 3 ^ k`. No condition on the representation of `g`. -/
theorem witness (X : Block) (hX : X.mass = 1) (hp : X.bias = 5 / 3)
    (hv : X.variation ≤ 3) (k : ℕ) (hk : 2 ≤ k)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε * 3 ^ (3 ^ k) ≤ 1)
    (g : (X.tree k).Ω → ℝ) (hg : ∀ x, |g x - bit ((X.tree k).out x)| ≤ ε) :
    4 ^ (3 ^ k / 9 : ℕ) - 1 ≤ |(X.tree k).integrate g| := by
  have hd : (3 ^ k / 9 : ℕ) = 3 ^ (k - 2) := Nat.pow_div hk (by decide : 0 < 3)
  have hv0 : 0 ≤ X.variation := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he : ε * (X.tree k).variation ≤ 1 := by
    rw [tree_variation]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left hv0 hv _) hε).trans hsmall
  rw [hd]
  exact (sub_le_sub (X.tree_bound hX hp k hk) he).trans ((X.tree k).approx_bound g hg)

/-- A concrete signed law realizes the three scalar premises of
`witness`. This example makes no assertion about cylinder prices. -/
theorem seed_exists :
    ∃ X : Block, X.mass = 1 ∧ X.bias = 5 / 3 ∧ X.variation ≤ 3 := by
  refine ⟨{ Ω := Bool, weight := atom (5 / 3), out := id }, ?_⟩
  change (∑ a : Bool, atom (5 / 3) a) = 1 ∧
    (∑ a : Bool, atom (5 / 3) a * bit a) = 5 / 3 ∧
    (∑ a : Bool, |atom (5 / 3) a|) ≤ 3
  simp only [Fintype.sum_bool]
  rw [abs_of_pos (show 0 < atom (5 / 3) true by norm_num [atom]),
    abs_of_neg (show atom (5 / 3) false < 0 by norm_num [atom])]
  norm_num [atom, bit]

end Block

end EscapeOrbit

#print axioms EscapeOrbit.escape_from
#print axioms EscapeOrbit.orbit_bound
#print axioms EscapeOrbit.orbit_fails_one
#print axioms EscapeOrbit.gate_bias
#print axioms EscapeOrbit.shared_bit_fails
#print axioms EscapeOrbit.Block.tree_bias
#print axioms EscapeOrbit.Block.tree_bound
#print axioms EscapeOrbit.Block.witness
#print axioms EscapeOrbit.Block.seed_exists
