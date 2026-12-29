import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A five-answer obstruction to simultaneous optimality

Chapter 6, Theorem 4, lower-bound direction. First prove the root constraint
without assuming a particular channel. Then compute the prices of noisy boxes
and identify the five-answer channel as a pushforward of three independent bits.
-/

noncomputable section
namespace CubeEx

/-- Equation (3), applied to the set of possible completions. -/
def price {X Y : Type} [Fintype Y] (P : X → Y → ℝ) (S : Set X) : ℝ :=
  1 - ∑ y, sInf ((fun x => P x y) '' S)

theorem price_nonneg {X Y : Type} [Finite X] [Fintype Y] (P : X → Y → ℝ)
    (S : Set X) (x : X) (hx : x ∈ S) (norm : ∑ y, P x y = 1) : 0 ≤ price P S := by
  unfold price
  rw [sub_nonneg, ← norm]
  exact Finset.sum_le_sum fun y _ =>
    csInf_le ((Set.toFinite S).image _).bddBelow ⟨x, hx, rfl⟩

section Root

variable {X I Y : Type} [Fintype I] [Fintype Y]

/-- A finite summary of a run. A nonempty read trace is recorded by its
first address and the set of addresses read afterwards. All masses are
unconditional. We allow arbitrary dependence after the first read. -/
structure Runs (X I Y : Type) where
  stop : X → Y → ℝ
  step : X → I → Y → Finset I → ℝ
  stop_nonneg : ∀ x y, 0 ≤ stop x y
  step_nonneg : ∀ x i y s, 0 ≤ step x i y s

namespace Runs

variable (T : Runs X I Y)

def first (x : X) (i : I) : ℝ :=
  ∑ y, ∑ s, T.step x i y s

/-- The root either returns an answer or selects an address. -/
def Blind : Prop :=
  (∀ x x' y, T.stop x y = T.stop x' y) ∧
  (∀ x x' i, T.first x i = T.first x' i)

def Exact (P : X → Y → ℝ) : Prop :=
  ∀ x y, T.stop x y + ∑ i, ∑ s, T.step x i y s = P x y

open scoped Classical in
def hit (x : X) (A : Set I) : ℝ :=
  ∑ i, ∑ y, ∑ s : Finset I,
    if i ∈ A ∨ ∃ j ∈ s, j ∈ A then T.step x i y s else 0

theorem first_le_hit (x : X) (i : I) : T.first x i ≤ T.hit x {i} := by
  classical
  unfold hit
  refine le_trans ?_ (Finset.single_le_sum (f := fun k =>
    ∑ y, ∑ s : Finset I, if k ∈ ({i} : Set I) ∨ ∃ j ∈ s, j ∈ ({i} : Set I)
      then T.step x k y s else 0) ?_ (Finset.mem_univ i))
  · simp [first]
  · intro k _
    exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun s _ =>
      ite_nonneg (T.step_nonneg x k y s) le_rfl

theorem hit_univ (x : X) : T.hit x Set.univ = ∑ i, T.first x i := by
  simp [hit, first]

/-- Normalization of the run summary follows from exact output marginals. -/
theorem mass {P : X → Y → ℝ} (norm : ∀ x, ∑ y, P x y = 1)
    (exactP : T.Exact P) (x : X) :
    (∑ y, T.stop x y) + ∑ i, T.first x i = 1 := by
  unfold first
  rw [Finset.sum_comm (s := Finset.univ (α := I)), ← Finset.sum_add_distrib]
  rw [← norm x]
  exact Finset.sum_congr rfl fun y _ => exactP x y

/-- Different addresses may use different inputs in this inequality.
Only the root decisions have to be indistinguishable. -/
theorem root_bound {P : X → Y → ℝ} (norm : ∀ x, ∑ y, P x y = 1)
    (exactP : T.Exact P) (blind : T.Blind) (x₀ : X) (u : I → X) :
    price P Set.univ ≤ ∑ i, T.hit (u i) {i} := by
  have common : ∀ y, T.stop x₀ y ≤ sInf ((fun x => P x y) '' Set.univ) := by
    intro y
    refine le_csInf ⟨P x₀ y, x₀, Set.mem_univ _, rfl⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    change T.stop x₀ y ≤ P x y
    rw [blind.1 x₀ x y, ← exactP x y]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun s _ => T.step_nonneg x i y s)
  calc
    price P Set.univ ≤ 1 - ∑ y, T.stop x₀ y :=
      sub_le_sub_left (Finset.sum_le_sum fun y _ => common y) _
    _ = ∑ i, T.first x₀ i := by linarith [T.mass norm exactP x₀]
    _ ≤ ∑ i, T.hit (u i) {i} := by
      apply Finset.sum_le_sum
      intro i _
      rw [blind.2 x₀ (u i) i]
      exact T.first_le_hit _ _

end Runs
end Root

/-- A finite-width binary symmetric channel. Width zero is included. -/
structure Noise where
  p : ℝ
  pos : 0 < p
  small : p ≤ 1 / 2

namespace Noise
variable (n : Noise)

def q : ℝ := 1 - n.p
def c : ℝ := 1 - 2 * n.p

theorem p_le_q : n.p ≤ n.q := by unfold q; linarith [n.small]
theorem q_pos : 0 < n.q := n.pos.trans_le n.p_le_q
theorem c_nonneg : 0 ≤ n.c := by unfold c; linarith [n.small]

/-- The probability that input x is observed as z. -/
def bit (x z : Bool) : ℝ := if x = z then n.q else n.p

theorem bit_sum (x : Bool) : n.bit x true + n.bit x false = 1 := by
  cases x <;> simp [bit, q]

/-- A free coordinate contributes exactly one. -/
def factor (z : Option Bool) (x : Bool) : ℝ :=
  match z with
  | none => 1
  | some b => n.bit x b

def low (z : Option Bool) : ℝ := if z.isSome then n.p else 1
def high (z : Option Bool) : ℝ := if z.isSome then n.q else 1

theorem low_pos (z : Option Bool) : 0 < n.low z := by
  cases z <;> simp [low, n.pos]

theorem bounds (z : Option Bool) (x : Bool) :
    n.low z ≤ n.factor z x ∧ n.factor z x ≤ n.high z := by
  cases z with
  | none => simp [low, high, factor]
  | some b =>
    by_cases h : x = b <;> simp [factor, bit, low, high, h, n.p_le_q]

theorem factor_pos (z : Option Bool) (x : Bool) : 0 < n.factor z x :=
  (n.low_pos z).trans_le (n.bounds z x).1

theorem factor_low (z : Option Bool) :
    n.factor z (!(z.getD false)) = n.low z := by
  cases z <;> simp [factor, bit, low]

theorem factor_high (z : Option Bool) :
    n.factor z (z.getD false) = n.high z := by
  cases z <;> simp [factor, bit, high]

/-- Parameterize the noise by the book's nonnegative log-width cap. -/
def thermal (d : ℝ) (hd : 0 ≤ d) : Noise where
  p := 1 / (Real.exp d + 1)
  pos := one_div_pos.mpr (by linarith [Real.one_le_exp hd])
  small := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.one_le_exp hd])

theorem thermal_c (d : ℝ) (hd : 0 ≤ d) :
    (thermal d hd).c = Real.tanh (d / 2) := by
  have he : Real.exp d * Real.exp (-(d / 2)) = Real.exp (d / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, ← he,
    div_div_div_comm, div_self (by norm_num : (2 : ℝ) ≠ 0), div_one,
    ← sub_one_mul, ← add_one_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  unfold c thermal
  dsimp
  field_simp
  ring

theorem thermal_p (d : ℝ) (hd : 0 ≤ d) :
    (thermal d hd).p = (1 - Real.tanh (d / 2)) / 2 := by
  rw [← thermal_c d hd]
  unfold c
  ring

theorem tanh_half_pos {d : ℝ} (hd : 0 < d) : 0 < Real.tanh (d / 2) := by
  have hp : (thermal d hd.le).p < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.one_lt_exp_iff.mpr hd])
  rw [← thermal_c d hd.le]
  unfold c
  linarith

/-- The extremal ratio is exactly exp d on fixed positions. -/
theorem thermal_width (d : ℝ) (hd : 0 ≤ d) (z : Option Bool) :
    let f := (thermal d hd).factor z
    Real.log (max (f false) (f true) / min (f false) (f true)) =
      if z.isSome then d else 0 := by
  have h := (thermal d hd).p_le_q
  have hr : (thermal d hd).q / (thermal d hd).p = Real.exp d := by
    rw [div_eq_iff (thermal d hd).pos.ne']
    unfold q thermal
    dsimp
    field_simp
  rcases z with _ | (_ | _) <;>
    simp [factor, bit, max_eq_left h, max_eq_right h, min_eq_left h, min_eq_right h, hr]

end Noise

section Boxes

open scoped Classical
variable {I Y : Type} [Fintype I]

/-- All completions with the same coordinates outside A. -/
def fiber (A : Set I) (x : I → Bool) : Set (I → Bool) :=
  {u | ∀ i, i ∉ A → u i = x i}

def boxMass (n : I → Noise) (z : I → Option Bool) (x : I → Bool) : ℝ :=
  ∏ i, (n i).factor (z i) (x i)

def channel (n : I → Noise) (B : Y → I → Option Bool) (x : I → Bool) (y : Y) : ℝ :=
  boxMass n (B y) x

def floorMass (n : I → Noise) (z : I → Option Bool) (A : Set I) (x : I → Bool) : ℝ :=
  ∏ i, if i ∈ A then (n i).low (z i) else (n i).factor (z i) (x i)

variable (n : I → Noise) (z : I → Option Bool)

theorem box_pos (x : I → Bool) : 0 < boxMass n z x :=
  Finset.prod_pos fun i _ => (n i).factor_pos _ _

/-- The minimizing completion depends on the answer's box. -/
theorem box_least (A : Set I) (x : I → Bool) :
    IsLeast (boxMass n z '' fiber A x) (floorMass n z A x) := by
  constructor
  · refine ⟨fun i => if i ∈ A then !(z i).getD false else x i, ?_, ?_⟩
    · intro i hi
      exact if_neg hi
    · apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ A <;> simp [hi, Noise.factor_low]
  · rintro _ ⟨u, hu, rfl⟩
    unfold floorMass boxMass
    apply Finset.prod_le_prod
    · intro i _
      split
      · exact ((n i).low_pos _).le
      · exact ((n i).factor_pos _ _).le
    · intro i _
      split
      · exact ((n i).bounds _ _).1
      · next hi => rw [hu i hi]

/-- Least mass on the entire input cube. -/
theorem box_range_least :
    IsLeast (Set.range (boxMass n z)) (∏ i, (n i).low (z i)) := by
  have all : fiber Set.univ (fun _ : I => false) = Set.univ := by
    ext u
    simp [fiber]
  have h := box_least n z Set.univ (fun _ => false)
  rw [all, Set.image_univ] at h
  simpa [floorMass] using h

/-- Greatest mass of a box, attained by matching its fixed bits. -/
theorem box_greatest :
    IsGreatest (Set.range (boxMass n z)) (∏ i, (n i).high (z i)) := by
  constructor
  · exact ⟨fun i => (z i).getD false,
      Finset.prod_congr rfl fun i _ => (n i).factor_high (z i)⟩
  · rintro _ ⟨x, rfl⟩
    exact Finset.prod_le_prod (fun i _ => ((n i).factor_pos _ _).le)
      (fun i _ => ((n i).bounds _ _).2)

/-- Fix all coordinates other than i. Averaging the two rows with coefficient
p gives the common mass on pinned answers. A free answer keeps its full mass. -/
theorem singleton_floor (i : I) (x : I → Bool) :
    floorMass n z {i} x =
      (n i).p * (boxMass n z (Function.update x i false) +
                 boxMass n z (Function.update x i true)) +
      (n i).c * (if z i = none then boxMass n z x else 0) := by
  let rest := ∏ j ∈ Finset.univ.erase i, (n j).factor (z j) (x j)
  have split_prod (f : I → ℝ)
      (hf : ∀ j, j ≠ i → f j = (n j).factor (z j) (x j)) :
      ∏ j, f j = f i * rest := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact congrArg (f i * ·) (Finset.prod_congr rfl fun j hj =>
      hf j (Finset.mem_erase.mp hj).1)
  have pinned (b : Bool) :
      boxMass n z (Function.update x i b) = (n i).factor (z i) b * rest := by
    unfold boxMass
    rw [split_prod _ (fun j hj => by rw [Function.update_noteq hj]), Function.update_same]
  have free : boxMass n z x = (n i).factor (z i) (x i) * rest :=
    split_prod _ fun _ _ => rfl
  have least : floorMass n z {i} x = (n i).low (z i) * rest := by
    unfold floorMass
    rw [split_prod _ (fun j hj => by simp [hj])]
    simp
  rw [least, pinned, pinned, free]
  rcases z i with _ | (_ | _) <;>
    simp [Noise.low, Noise.factor, Noise.bit, Noise.c, Noise.q, -mul_eq_mul_left_iff] <;> ring

variable [Fintype Y] (B : Y → I → Option Bool)

/-- For any normalized box channel, the price is the contrast times
the probability of an answer that fixes the coordinate. -/
theorem singleton_price (norm : ∀ x, ∑ y, channel n B x y = 1)
    (i : I) (x : I → Bool) :
    price (channel n B) (fiber {i} x) =
      (n i).c * (1 - ∑ y, if B y i = none then channel n B x y else 0) := by
  have key (y : Y) :
      sInf ((fun u => channel n B u y) '' fiber {i} x) =
        (n i).p * (channel n B (Function.update x i false) y +
                   channel n B (Function.update x i true) y) +
        (n i).c * (if B y i = none then channel n B x y else 0) :=
    (box_least n (B y) {i} x).csInf_eq.trans (singleton_floor n (B y) i x)
  unfold price
  simp_rw [key]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, norm, norm]
  unfold Noise.c
  ring

theorem full_price :
    price (channel n B) Set.univ = 1 - ∑ y, ∏ i, (n i).low (B y i) := by
  unfold price
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [Set.image_univ]
  exact (box_range_least n (B y)).csInf_eq

end Boxes

namespace Five

abbrev Addr := Fin 3
abbrev Answer := Fin 5
abbrev Input := Addr → Bool
abbrev Bits := Bool × Bool × Bool

/-- Answer order: 000, *01, 1*0, 01*, 111. -/
def cell : Bits → Answer
  | (false, false, false) => 0
  | (_, false, true) => 1
  | (true, _, false) => 2
  | (false, true, _) => 3
  | (true, true, true) => 4

def boxes : Answer → Addr → Option Bool :=
  ![![some false, some false, some false],
    ![none, some false, some true],
    ![some true, none, some false],
    ![some false, some true, none],
    ![some true, some true, some true]]

def coords (z : Bits) : Input := ![z.1, z.2.1, z.2.2]

theorem partition : ∀ (z : Bits) (y : Answer),
    cell z = y ↔ ∀ i, boxes y i = none ∨ boxes y i = some (coords z i) := by
  decide

variable (n : Addr → Noise)

/-- Three independent noisy observations before reporting their cell. -/
def atom (x : Input) (z : Bits) : ℝ :=
  (n 0).bit (x 0) z.1 * (n 1).bit (x 1) z.2.1 * (n 2).bit (x 2) z.2.2

def law (x : Input) (y : Answer) : ℝ :=
  ∑ z : Bits, if cell z = y then atom n x z else 0

theorem atom_pos (x : Input) (z : Bits) : 0 < atom n x z :=
  mul_pos (mul_pos ((n 0).factor_pos (some z.1) (x 0))
                   ((n 1).factor_pos (some z.2.1) (x 1)))
          ((n 2).factor_pos (some z.2.2) (x 2))

theorem atom_sum (x : Input) : ∑ z, atom n x z = 1 := by
  calc
    _ = ∏ i, ((n i).bit (x i) true + (n i).bit (x i) false) := by
      simp only [atom, Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_three]
      ring
    _ = 1 := by simp [Noise.bit_sum]

theorem law_sum (x : Input) : ∑ y, law n x y = 1 := by
  unfold law
  rw [Finset.sum_comm]
  simpa using atom_sum n x

/-- Equation (19) with unit weights, derived by summing over noisy triples. -/
theorem law_product (x : Input) (y : Answer) :
    law n x y = ∏ i, (n i).factor (boxes y i) (x i) := by
  fin_cases y <;>
    simp (config := { decide := true }) [law, atom, cell, boxes, Noise.factor,
      Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_three,
      ← add_mul, ← mul_add, Noise.bit_sum]

theorem law_eq_channel : law n = channel n boxes :=
  funext fun x => funext fun y => law_product n x y

theorem law_pos (x : Input) (y : Answer) : 0 < law n x y := by
  rw [law_eq_channel]
  exact box_pos n (boxes y) x

theorem law_extrema (y : Answer) :
    IsLeast (Set.range fun x => law n x y) (∏ i, (n i).low (boxes y i)) ∧
    IsGreatest (Set.range fun x => law n x y) (∏ i, (n i).high (boxes y i)) := by
  rw [law_eq_channel]
  exact ⟨box_range_least n (boxes y), box_greatest n (boxes y)⟩

/-- Cyclic order chosen so that the free edge fixes next to 0 and prev to 1. -/
def next : Addr → Addr := ![1, 2, 0]
def prev : Addr → Addr := ![2, 0, 1]
def edge : Addr → Answer := ![1, 2, 3]

theorem unique_free : ∀ (i : Addr) (y : Answer), boxes y i = none ↔ y = edge i := by
  decide

theorem edge_mass (i : Addr) (x : Input) :
    law n x (edge i) =
      (n (next i)).bit (x (next i)) false * (n (prev i)).bit (x (prev i)) true := by
  rw [law_product, Fin.prod_univ_three]
  fin_cases i <;> simp [edge, next, prev, boxes, Noise.factor, mul_comm]

def h (i : Addr) (x : Input) : ℝ := price (law n) (fiber {i} x)
def H (i : Addr) : ℝ := sInf (Set.range (h n i))
def R : ℝ := price (law n) Set.univ

/-- The price at each outside setting, before minimizing. -/
theorem h_eq (i : Addr) (x : Input) :
    h n i x = (n i).c * (1 - law n x (edge i)) := by
  have norm : ∀ u, ∑ y, channel n boxes u y = 1 := by
    rw [← law_eq_channel]
    exact law_sum n
  unfold h
  rw [law_eq_channel, singleton_price n boxes norm]
  simp_rw [unique_free]
  simp

/-- The two outside inputs can maximize the chance of the free edge together. -/
def outside (i : Addr) : Input := fun j => (boxes (edge i) j).getD false

theorem edge_high (i : Addr) :
    (∏ j, (n j).high (boxes (edge i) j)) = (n (next i)).q * (n (prev i)).q := by
  rw [Fin.prod_univ_three]
  fin_cases i <;> simp [edge, next, prev, boxes, Noise.high, mul_comm]

theorem h_outside (i : Addr) :
    h n i (outside i) = (n i).c * (1 - (n (next i)).q * (n (prev i)).q) := by
  rw [h_eq, law_product, ← edge_high]
  simp only [outside, Noise.factor_high]

theorem h_least (i : Addr) : IsLeast (Set.range (h n i)) (h n i (outside i)) := by
  refine ⟨⟨outside i, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [h_outside, h_eq, ← edge_high, law_eq_channel]
  apply mul_le_mul_of_nonneg_left _ (n i).c_nonneg
  exact sub_le_sub_left ((box_greatest n (boxes (edge i))).2 ⟨x, rfl⟩) _

theorem H_eq (i : Addr) :
    H n i = (n i).c * (1 - (n (next i)).q * (n (prev i)).q) :=
  (h_least n i).csInf_eq.trans (h_outside n i)

theorem R_eq :
    R n = 1 - ((n 0).p * (n 1).p + (n 0).p * (n 2).p + (n 1).p * (n 2).p)
            - 2 * (n 0).p * (n 1).p * (n 2).p := by
  unfold R
  rw [law_eq_channel, full_price, Fin.sum_univ_five]
  simp [Fin.prod_univ_three, boxes, Noise.low]
  ring

theorem gap :
    R n - ∑ i, H n i = (n 0).c * (n 1).c * (n 2).c := by
  rw [R_eq, Fin.sum_univ_three, H_eq, H_eq, H_eq]
  simp [next, prev, Noise.c, Noise.q]
  ring

/-- The full output law on arbitrary events. -/
theorem law_event (x : Input) (S : Finset Answer) :
    ∑ y ∈ S, law n x y = ∑ z, if cell z ∈ S then atom n x z else 0 := by
  unfold law
  rw [Finset.sum_comm]
  simp

/-- Actual excess on one input and one group of addresses. -/
def excess (P : Input → Answer → ℝ) (T : Runs Input Addr Answer)
    (x : Input) (A : Set Addr) : ℝ :=
  T.hit x A - price P (fiber A x)

variable (T : Runs Input Addr Answer)

/-- Three specific outside settings witness the obstruction in aggregate. -/
theorem sum_excess (exactP : T.Exact (law n)) (blind : T.Blind) :
    (n 0).c * (n 1).c * (n 2).c ≤
      ∑ i, excess (law n) T (outside i) {i} := by
  have root : R n ≤ ∑ i, T.hit (outside i) {i} :=
    T.root_bound (law_sum n) exactP blind (outside 0) outside
  rw [← gap]
  change _ ≤ ∑ i, (T.hit (outside i) {i} - h n i (outside i))
  rw [Finset.sum_sub_distrib]
  have hmin (i : Addr) : H n i = h n i (outside i) := (h_least n i).csInf_eq
  simp_rw [hmin]
  exact sub_le_sub_right root _

/-- A single address at its own minimizing input already suffices. -/
theorem witness (exactP : T.Exact (law n)) (blind : T.Blind) :
    ∃ i, (n 0).c * (n 1).c * (n 2).c / 3 ≤
      excess (law n) T (outside i) {i} := by
  by_contra h
  have less (i : Addr) : excess (law n) T (outside i) {i} <
      (n 0).c * (n 1).c * (n 2).c / 3 :=
    lt_of_not_ge fun hi => h ⟨i, hi⟩
  have hs := sum_excess n T exactP blind
  rw [Fin.sum_univ_three] at hs
  linarith [less 0, less 1, less 2]

/-- The hypothesis only needs singleton bounds, at the same outside settings
as their comparators. An all-subset guarantee implies this immediately. -/
theorem delta_lower (exactP : T.Exact (law n)) (blind : T.Blind)
    (δ : ℝ) (cap : ∀ x i, T.hit x {i} - h n i x ≤ δ) :
    (n 0).c * (n 1).c * (n 2).c / 3 ≤ δ := by
  obtain ⟨i, hi⟩ := witness n T exactP blind
  exact hi.trans (cap (outside i) i)

/-- Equation (19) and the width constraint of Theorem 4. -/
def Admissible (d : Addr → ℝ) (P : Input → Answer → ℝ) : Prop :=
  (∀ x, ∑ y, P x y = 1) ∧
  ∃ (w : Answer → ℝ) (F : Addr → Answer → Bool → ℝ),
    (∀ y, 0 < w y) ∧ (∀ i y b, 0 < F i y b) ∧
    (∀ i y, Real.log (max (F i y false) (F i y true) /
                       min (F i y false) (F i y true)) ≤ d i) ∧
    ∀ x y, P x y = w y * ∏ i, F i y (x i)

variable (d : Addr → ℝ) (hd : ∀ i, 0 ≤ d i)

def thermalNoise (i : Addr) := Noise.thermal (d i) (hd i)

theorem admissible : Admissible d (law (thermalNoise d hd)) := by
  refine ⟨law_sum _, fun _ => 1, fun i y => (thermalNoise d hd i).factor (boxes y i),
    fun _ => one_pos, fun i y b => (thermalNoise d hd i).factor_pos _ _, ?_, ?_⟩
  · intro i y
    have hw := Noise.thermal_width (d i) (hd i) (boxes y i)
    dsimp only at hw
    unfold thermalNoise
    rw [hw]
    split
    · exact le_rfl
    · exact hd i
  · intro x y
    rw [one_mul, law_product]

/-- The lower-bound direction of (20), uniformly over all finite width caps.
The run summary can be more permissive than a randomized decision tree. -/
theorem thermal_lower (exactP : T.Exact (law (thermalNoise d hd))) (blind : T.Blind)
    (δ : ℝ) (cap : ∀ x A, excess (law (thermalNoise d hd)) T x A ≤ δ) :
    (∏ i, Real.tanh (d i / 2)) / 3 ≤ δ := by
  have hδ := delta_lower (thermalNoise d hd) T exactP blind δ (fun x i => cap x {i})
  simpa only [thermalNoise, Noise.thermal_c, Fin.prod_univ_three] using hδ

/-- The finite maximum in the book, including all input/group pairs. -/
def worst (P : Input → Answer → ℝ) (U : Runs Input Addr Answer) : ℝ :=
  sSup (Set.range fun a : Input × Set Addr => excess P U a.1 a.2)

theorem worst_attained (P : Input → Answer → ℝ) :
    IsGreatest (Set.range fun a : Input × Set Addr => excess P T a.1 a.2) (worst P T) := by
  unfold worst
  exact ⟨(Set.range_nonempty _).csSup_mem (Set.finite_range _),
    fun _ ha => le_csSup (Set.finite_range _).bddAbove ha⟩

/-- A normalized example exists in the comparison class: query address
zero first, touch all addresses, then use the target row for the answer. -/
theorem feasible : ∃ U : Runs Input Addr Answer, U.Exact (law n) ∧ U.Blind := by
  let U : Runs Input Addr Answer := {
    stop := fun _ _ => 0
    step := fun x i y s => if i = 0 then (if s = Finset.univ then law n x y else 0) else 0
    stop_nonneg := fun _ _ => le_rfl
    step_nonneg := fun x _ y _ => ite_nonneg (ite_nonneg (law_pos n x y).le le_rfl) le_rfl }
  refine ⟨U, ?_, fun _ _ _ => rfl, ?_⟩
  · intro x y
    simp [U]
  · intro x x' i
    by_cases hi : i = 0 <;> simp [Runs.first, U, hi, law_sum]

/-- Five strictly positive answers force the stated worst-case excess for
every exact protocol with an input-independent first action. -/
theorem lower_example :
    ∃ P : Input → Answer → ℝ, Admissible d P ∧
      (∃ U : Runs Input Addr Answer, U.Exact P ∧ U.Blind) ∧
      ∀ U : Runs Input Addr Answer, U.Exact P → U.Blind →
        (∏ i, Real.tanh (d i / 2)) / 3 ≤ worst P U := by
  refine ⟨law (thermalNoise d hd), admissible d hd, feasible _, ?_⟩
  intro U ex blind
  apply thermal_lower U d hd ex blind
  intro x A
  exact (worst_attained U _).2 ⟨(x, A), rfl⟩

/-- Negative control. If only first *addresses* must have the same
probabilities, a purported zero-read procedure can use the hidden row in
its immediate answer. It passes those weaker tests even at excess zero. -/
theorem addresses_alone_fail :
    ∃ U : Runs Input Addr Answer, U.Exact (law n) ∧
      (∀ x x' i, U.first x i = U.first x' i) ∧
      (∀ x A, U.hit x A = 0) ∧ (∀ x A, excess (law n) U x A ≤ 0) := by
  let U : Runs Input Addr Answer := {
    stop := law n
    step := fun _ _ _ _ => 0
    stop_nonneg := fun x y => (law_pos n x y).le
    step_nonneg := fun _ _ _ _ => le_rfl }
  have hz (x : Input) (A : Set Addr) : U.hit x A = 0 := by simp [Runs.hit, U]
  refine ⟨U, ?_, fun _ _ _ => rfl, hz, ?_⟩
  · intro x y
    simp [U]
  · intro x A
    unfold excess
    rw [hz, sub_nonpos]
    exact price_nonneg _ _ x (fun _ _ => rfl) (law_sum n x)

/-- For arbitrarily small strictly positive widths, the weaker root condition
really violates the claimed inequality. No such summary has a blind root. -/
theorem strict_failure (positive : ∀ i, 0 < d i) :
    ∃ U : Runs Input Addr Answer, U.Exact (law (thermalNoise d hd)) ∧
      (∀ x x' i, U.first x i = U.first x' i) ∧ ¬ U.Blind ∧
      worst (law (thermalNoise d hd)) U < (∏ i, Real.tanh (d i / 2)) / 3 := by
  obtain ⟨U, ex, addr, _, cap⟩ := addresses_alone_fail (thermalNoise d hd)
  have pos : 0 < (∏ i, Real.tanh (d i / 2)) / 3 :=
    div_pos (Finset.prod_pos fun i _ => Noise.tanh_half_pos (positive i)) (by norm_num)
  refine ⟨U, ex, addr, fun blind => pos.not_le (thermal_lower U d hd ex blind 0 cap), ?_⟩
  obtain ⟨a, ha⟩ := (worst_attained U (law (thermalNoise d hd))).1
  rw [← ha]
  exact (cap a.1 a.2).trans_lt pos

end Five

#print axioms Runs.root_bound
#print axioms Noise.thermal_c
#print axioms Noise.thermal_p
#print axioms Noise.thermal_width
#print axioms box_least
#print axioms singleton_price
#print axioms Five.partition
#print axioms Five.law_event
#print axioms Five.law_product
#print axioms Five.law_pos
#print axioms Five.law_extrema
#print axioms Five.law_sum
#print axioms Five.admissible
#print axioms Five.edge_mass
#print axioms Five.h_eq
#print axioms Five.H_eq
#print axioms Five.R_eq
#print axioms Five.gap
#print axioms Five.sum_excess
#print axioms Five.witness
#print axioms Five.delta_lower
#print axioms Five.thermal_lower
#print axioms Five.lower_example
#print axioms Five.addresses_alone_fail
#print axioms Five.strict_failure

end CubeEx
