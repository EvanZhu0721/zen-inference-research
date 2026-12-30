import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Two-address read costs

The index order is answer, first value, second value. A split at an answer
records the masses completing it with zero or one distinct read. All remaining
mass at that answer uses both addresses.
-/

open scoped BigOperators
noncomputable section

namespace Diagonal

variable {I J Y : Type*}

structure Split (I J : Type*) where
  z : ℝ
  f : I → ℝ
  g : J → ℝ

/-- The one-read masses depend only on what was read. The final inequality
leaves a nonnegative mass for two reads at every input. -/
structure Feasible (p : I → J → ℝ) (s : Split I J) : Prop where
  noRead : 0 ≤ s.z
  first : ∀ i, 0 ≤ s.f i
  second : ∀ j, 0 ≤ s.g j
  fits : ∀ i j, s.z + s.f i + s.g j ≤ p i j

def reads (p : I → J → ℝ) (s : Split I J) (i : I) (j : J) : ℝ :=
  s.f i + s.g j + 2 * (p i j - s.z - s.f i - s.g j)

variable [Fintype Y]

structure Laws (P : Y → I → J → ℝ) : Prop where
  nonneg : ∀ y i j, 0 ≤ P y i j
  total : ∀ i j, ∑ y, P y i j = 1

def Valid (P : Y → I → J → ℝ) (S : Y → Split I J) : Prop :=
  ∀ y, Feasible (P y) (S y)

def expected (P : Y → I → J → ℝ) (S : Y → Split I J) (i : I) (j : J) : ℝ :=
  ∑ y, reads (P y) (S y) i j

section FiniteValues

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def low (w : I → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty w

theorem low_le (w : I → ℝ) (i : I) : low w ≤ w i :=
  Finset.inf'_le w (Finset.mem_univ i)

theorem le_low {w : I → ℝ} {x : ℝ} (h : ∀ i, x ≤ w i) : x ≤ low w :=
  Finset.le_inf' _ _ fun i _ => h i

def row (p : I → J → ℝ) (i : I) := low (p i)
def col (p : I → J → ℝ) (j : J) := low (fun i => p i j)
def common (p : I → J → ℝ) := low (row p)
def deficit (p : I → J → ℝ) (i : I) (j : J) :=
  max (row p i + col p j - common p - p i j) 0

variable {p : I → J → ℝ} {s : Split I J}

theorem row_le (p : I → J → ℝ) (i : I) (j : J) : row p i ≤ p i j :=
  low_le (p i) j

theorem col_le (p : I → J → ℝ) (i : I) (j : J) : col p j ≤ p i j :=
  low_le (fun x => p x j) i

theorem common_le_row (p : I → J → ℝ) (i : I) : common p ≤ row p i :=
  low_le (row p) i

theorem common_le_col (p : I → J → ℝ) (j : J) : common p ≤ col p j :=
  le_low fun i => (common_le_row p i).trans (row_le p i j)

/-- Recover the full interface of the chapter, including all minima. -/
theorem four_bounds (h : Feasible p s) (i : I) (j : J) :
    s.z ≤ common p ∧ s.z + s.f i ≤ row p i ∧ s.z + s.g j ≤ col p j ∧
    s.z + s.f i + s.g j ≤ p i j := by
  have hf (k : I) : s.z + s.f k ≤ row p k :=
    le_low fun l => by linarith only [h.fits k l, h.second l]
  exact ⟨le_low fun k => by linarith only [hf k, h.first k], hf i,
    le_low fun k => by linarith only [h.fits k j, h.first k], h.fits i j⟩

/-- Relative to two reads, neither of the two caps on savings can be exceeded. -/
theorem leaf_bound (h : Feasible p s) (i : I) (j : J) :
    2 * p i j - row p i - col p j + deficit p i j ≤ reads p s i j := by
  obtain ⟨hz, hf, hg, hp⟩ := four_bounds h i j
  unfold reads deficit
  rw [← le_sub_iff_add_le', max_le_iff]
  constructor <;> linarith only [hz, hf, hg, hp]

/-- A deficit never consumes more than the available row surplus. -/
theorem deficit_le (p : I → J → ℝ) (i : I) (j : J) :
    deficit p i j ≤ row p i - common p := by
  apply max_le
  · linarith only [col_le p i j]
  · exact sub_nonneg.mpr (common_le_row p i)

theorem deficit_nonneg (p : I → J → ℝ) (i : I) (j : J) :
    0 ≤ deficit p i j := le_max_right _ _

theorem deficit_ge (p : I → J → ℝ) (i : I) (j : J) :
    row p i + col p j - common p - p i j ≤ deficit p i j := le_max_left _ _

theorem common_nonneg (hp : ∀ i j, 0 ≤ p i j) : 0 ≤ common p :=
  le_low fun i => le_low fun j => hp i j


/-- At a designated input spend the deficit entirely on the row. -/
def designated (p : I → J → ℝ) (i : I) (j : J) : Split I J := by
  classical
  exact ⟨common p, fun k => if k = i then row p i - common p - deficit p i j else 0,
    fun l => if l = j then col p j - common p else 0⟩

theorem designated_fits (hp : ∀ i j, 0 ≤ p i j) (i : I) (j : J) :
    Feasible p (designated p i j) := by
  classical
  refine ⟨common_nonneg hp, ?_, ?_, ?_⟩
  · intro k
    simp only [designated]
    split
    · exact sub_nonneg.mpr (deficit_le p i j)
    · exact le_rfl
  · intro l
    simp only [designated]
    split
    · exact sub_nonneg.mpr (common_le_col p j)
    · exact le_rfl
  · intro k l
    simp only [designated]
    by_cases hk : k = i <;> by_cases hl : l = j <;> simp only [hk, hl, ↓reduceIte]
    · linarith only [deficit_ge p i j]
    · linarith only [row_le p i l, deficit_nonneg p i j]
    · linarith only [col_le p k j]
    · linarith only [common_le_row p k, row_le p k l]

theorem designated_reads (p : I → J → ℝ) (i : I) (j : J) :
    reads p (designated p i j) i j =
      2 * p i j - row p i - col p j + deficit p i j := by
  simp only [reads, designated, ↓reduceIte]
  linarith

variable {P : Y → I → J → ℝ} {S : Y → Split I J}

/-- Both maxima are affordable together before observing either address.
Choose the maximizing row and column independently and use that input. -/
theorem root_budget (hP : Laws P) (hS : Valid P S) :
    (∑ y, (S y).z) +
      Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ y, (S y).f i) +
      Finset.univ.sup' Finset.univ_nonempty (fun j => ∑ y, (S y).g j) ≤ 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => ∑ y, (S y).f i)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j => ∑ y, (S y).g j)
  rw [hi, hj, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← hP.total i j]
  exact Finset.sum_le_sum fun y _ => (hS y).fits i j

/-- Equation (4), for arbitrary finite nonempty value alphabets. The set
contains the costs of splits required to fit the entire table. -/
theorem formula_four (hP : Laws P) (i : I) (j : J) :
    IsLeast {r : ℝ | ∃ S, Valid P S ∧ expected P S i j = r}
      ((1 - ∑ y, row (P y) i) + (1 - ∑ y, col (P y) j) +
        ∑ y, deficit (P y) i j) := by
  have total :
      (∑ y, (2 * P y i j - row (P y) i - col (P y) j + deficit (P y) i j)) =
        (1 - ∑ y, row (P y) i) + (1 - ∑ y, col (P y) j) +
          ∑ y, deficit (P y) i j := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hP.total]
    linarith
  constructor
  · refine ⟨fun y => designated (P y) i j, fun y => designated_fits (hP.nonneg y) i j, ?_⟩
    exact (Finset.sum_congr rfl fun y _ => designated_reads (P y) i j).trans total
  · rintro _ ⟨S, hS, rfl⟩
    rw [← total]
    exact Finset.sum_le_sum fun y _ => leaf_bound (hS y) i j

end FiniteValues


section Square

/-- True denotes plus. The two mixed inputs have the same law. -/
def cell (a q b : ℝ) : Bool → Bool → ℝ
  | true, true => a
  | false, false => b
  | _, _ => q

def square (A Q B : Y → ℝ) (y : Y) := cell (A y) (Q y) (B y)

theorem low_bool (w : Bool → ℝ) : low w = min (w true) (w false) := by
  refine le_antisymm (le_min (low_le w true) (low_le w false)) (le_low ?_)
  intro i
  cases i
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem row_plus (a q b : ℝ) : row (cell a q b) true = min a q :=
  low_bool _

theorem row_minus (a q b : ℝ) : row (cell a q b) false = min b q :=
  (low_bool _).trans (min_comm q b)

theorem col_eq_row (a q b : ℝ) (i : Bool) :
    col (cell a q b) i = row (cell a q b) i := by
  have h : (fun j => cell a q b j i) = cell a q b i := by
    funext j
    cases i <;> cases j <;> rfl
  exact congrArg low h

theorem common_cell (a q b : ℝ) :
    common (cell a q b) = min (min a q) (min b q) := by
  rw [common, low_bool, row_plus, row_minus]

/-- Split each diagonal deficit equally between its two one-read branches. -/
def halfMass (p : Bool → Bool → ℝ) (i : Bool) :=
  row p i - common p - deficit p i i / 2

def balanced (p : Bool → Bool → ℝ) : Split Bool Bool :=
  ⟨common p, halfMass p, halfMass p⟩

theorem halfMass_nonneg (p : Bool → Bool → ℝ) (i : Bool) : 0 ≤ halfMass p i := by
  unfold halfMass
  linarith only [deficit_le p i i, deficit_nonneg p i i]

/-- The mixed cell fits even before subtracting either half deficit. -/
theorem mixed_cap (a q b : ℝ) :
    row (cell a q b) true + row (cell a q b) false - common (cell a q b) ≤ q := by
  rw [row_plus, row_minus, common_cell]
  rcases le_total (min a q) (min b q) with h | h
  · rw [min_eq_left h]
    linarith only [min_le_right b q]
  · rw [min_eq_right h]
    linarith only [min_le_right a q]

theorem balanced_fits {a q b : ℝ} (hp : ∀ i j, 0 ≤ cell a q b i j) :
    Feasible (cell a q b) (balanced (cell a q b)) := by
  let p := cell a q b
  have diag (i : Bool) : common p + halfMass p i + halfMass p i ≤ p i i := by
    have h := deficit_ge p i i
    rw [show col p i = row p i from col_eq_row a q b i] at h
    unfold halfMass
    linarith only [h]
  have mix : common p + halfMass p true + halfMass p false ≤ q := by
    have h : row p true + row p false - common p ≤ q := mixed_cap a q b
    unfold halfMass
    linarith only [h, deficit_nonneg p true true, deficit_nonneg p false false]
  refine ⟨common_nonneg hp, halfMass_nonneg p, halfMass_nonneg p, ?_⟩
  intro i j
  change common p + halfMass p i + halfMass p j ≤ p i j
  cases i <;> cases j
  · exact diag false
  · rw [add_right_comm]
    exact mix
  · exact mix
  · exact diag true

/-- A centered charge. Its sum is the expected cost at the first diagonal. -/
def charge (a q b : ℝ) : ℝ := max |a - q| (-(b - q))

theorem abs_difference (a q : ℝ) : |a - q| = a + q - 2 * min a q := by
  rcases le_total a q with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

/-- A charge needs the signed correction at this leaf. The correction
vanishes only after summing laws of equal total mass. -/
theorem center_leaf (a q b : ℝ) :
    2 * a - min a q - min a q +
      max (min a q + min a q - min (min a q) (min b q) - a) 0 =
    charge a q b + (a - q) := by
  have mag := abs_difference a q
  have hm : min a q ≤ a := min_le_left _ _
  unfold charge
  rw [min_comm b q, ← min_assoc, min_assoc a q q, min_self]
  rcases le_total (min a q) b with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : min a q + min a q - min a q - a ≤ 0),
      max_eq_left (by linarith : -(b - q) ≤ |a - q|)]
    linarith
  · rw [min_eq_right h]
    rcases le_total (-(b - q)) |a - q| with t | t
    · rw [max_eq_left t, max_eq_right (by linarith : min a q + min a q - b - a ≤ 0)]
      linarith
    · rw [max_eq_right t, max_eq_left (by linarith : 0 ≤ min a q + min a q - b - a)]
      linarith


/-- The two specializations of the uncentered bound from (4). -/
theorem diagonal_values (a q b : ℝ) (i : Bool) :
    let p := cell a q b
    2 * p i i - row p i - col p i + deficit p i i =
      charge (p i i) q (p (!i) (!i)) + (p i i - q) := by
  dsimp only
  unfold deficit
  rw [col_eq_row, common_cell]
  cases i
  · rw [row_minus, min_comm (min a q) (min b q)]
    exact center_leaf b q a
  · rw [row_plus]
    exact center_leaf a q b

theorem diagonal_leaf_bounds {a q b : ℝ} {s : Split Bool Bool}
    (h : Feasible (cell a q b) s) :
    charge a q b + (a - q) ≤ reads (cell a q b) s true true ∧
    charge b q a + (b - q) ≤ reads (cell a q b) s false false :=
  ⟨(diagonal_values a q b true).symm.le.trans (leaf_bound h true true),
   (diagonal_values a q b false).symm.le.trans (leaf_bound h false false)⟩

theorem balanced_leaf (a q b : ℝ) (i : Bool) :
    let p := cell a q b
    reads p (balanced p) i i = charge (p i i) q (p (!i) (!i)) + (p i i - q) := by
  dsimp only
  refine Eq.trans ?_ (diagonal_values a q b i)
  unfold reads
  simp only [balanced, halfMass, col_eq_row]
  linarith


end Square

section Totals

variable {P : Y → I → J → ℝ}

theorem expected_expand (hP : Laws P) (S : Y → Split I J) (i : I) (j : J) :
    expected P S i j =
      2 - 2 * (∑ y, (S y).z) - (∑ y, (S y).f i) - (∑ y, (S y).g j) := by
  simp only [expected, reads, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hP.total]
  linarith

/-- Every split, even an asymmetric one, has the same total cost on both
diagonals of a rectangle of normalized laws. -/
theorem rectangle (hP : Laws P) (S : Y → Split I J) (i k : I) (j l : J) :
    expected P S i l + expected P S k j = expected P S i j + expected P S k l := by
  simp only [expected_expand hP]
  linarith

def diagonalCost (A Q B : Y → ℝ) := ∑ y, charge (A y) (Q y) (B y)

variable {A Q B : Y → ℝ}

theorem center_sum (B : Y → ℝ) (hA : ∑ y, A y = 1) (hQ : ∑ y, Q y = 1) :
    (∑ y, (charge (A y) (Q y) (B y) + (A y - Q y))) = diagonalCost A Q B := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hA, hQ, sub_self, add_zero]
  rfl

theorem diagonal_bounds (hP : Laws (square A Q B)) {S : Y → Split Bool Bool}
    (hS : Valid (square A Q B) S) :
    diagonalCost A Q B ≤ expected (square A Q B) S true true ∧
    diagonalCost B Q A ≤ expected (square A Q B) S false false := by
  have hA : ∑ y, A y = 1 := hP.total true true
  have hQ : ∑ y, Q y = 1 := hP.total true false
  have hB : ∑ y, B y = 1 := hP.total false false
  rw [← center_sum B hA hQ, ← center_sum A hB hQ]
  exact ⟨Finset.sum_le_sum fun y _ => (diagonal_leaf_bounds (hS y)).1,
    Finset.sum_le_sum fun y _ => (diagonal_leaf_bounds (hS y)).2⟩

def average (A Q B : Y → ℝ) := (diagonalCost A Q B + diagonalCost B Q A) / 2

/-- The same split realizes both minima and equalizes the two mixed costs. -/
theorem simultaneous (hP : Laws (square A Q B)) :
    let P := square A Q B
    let S := fun y => balanced (P y)
    Valid P S ∧
    expected P S true true = diagonalCost A Q B ∧
    expected P S false false = diagonalCost B Q A ∧
    expected P S true false = average A Q B ∧
    expected P S false true = average A Q B := by
  let P := square A Q B
  let S := fun y => balanced (P y)
  have hA : ∑ y, A y = 1 := hP.total true true
  have hQ : ∑ y, Q y = 1 := hP.total true false
  have hB : ∑ y, B y = 1 := hP.total false false
  have plus : expected P S true true = diagonalCost A Q B := by
    rw [← center_sum B hA hQ]
    exact Finset.sum_congr rfl fun y _ => balanced_leaf (A y) (Q y) (B y) true
  have minus : expected P S false false = diagonalCost B Q A := by
    rw [← center_sum A hB hQ]
    exact Finset.sum_congr rfl fun y _ => balanced_leaf (A y) (Q y) (B y) false
  have eqMix : expected P S true false = expected P S false true := by
    apply Finset.sum_congr rfl
    intro y _
    simp only [S, P, square, reads, balanced, cell]
    linarith
  have sumMix : expected P S true false + expected P S false true =
      expected P S true true + expected P S false false :=
    rectangle hP S true false true false
  rw [plus, minus] at sumMix
  refine ⟨fun y => balanced_fits (hP.nonneg y), plus, minus, ?_, ?_⟩ <;>
    unfold average <;> linarith only [eqMix, sumMix]

/-- Upper bounds on every input, measured in expected distinct reads. -/
def budgets (P : Y → I → J → ℝ) : Set ℝ :=
  {r | ∃ S, Valid P S ∧ ∀ i j, expected P S i j ≤ r}

theorem minimax (hP : Laws (square A Q B)) :
    IsLeast (budgets (square A Q B)) (max (diagonalCost A Q B) (diagonalCost B Q A)) := by
  constructor
  · obtain ⟨hv, ha, hb, hab, hba⟩ := simultaneous hP
    refine ⟨_, hv, ?_⟩
    have h := le_max_left (diagonalCost A Q B) (diagonalCost B Q A)
    have k := le_max_right (diagonalCost A Q B) (diagonalCost B Q A)
    intro i j
    cases i <;> cases j
    · exact hb.le.trans k
    · rw [hba, average]
      linarith only [h, k]
    · rw [hab, average]
      linarith only [h, k]
    · exact ha.le.trans h
  · rintro _ ⟨S, hv, hr⟩
    obtain ⟨ha, hb⟩ := diagonal_bounds hP hv
    exact max_le (ha.trans (hr true true)) (hb.trans (hr false false))

end Totals


section Variation

/-- Total variation uses half of the L¹ distance. -/
def tv (A B : Y → ℝ) := (∑ y, |A y - B y|) / 2

def midpoint (A B : Y → ℝ) (y : Y) := (A y + B y) / 2

def excess (A Q B : Y → ℝ) := ∑ y, max (min (A y) (B y) - Q y) 0

/-- Order the endpoints. The smaller charge is an absolute deviation.
The larger is half the span plus the deviation of the midpoint. -/
theorem ordered_charges {a b : ℝ} (q : ℝ) (h : a ≤ b) :
    charge a q b = |a - q| ∧
    charge b q a = (b - a) / 2 + |(a + b) / 2 - q| := by
  have hn : -(b - q) ≤ -(a - q) := by linarith
  constructor
  · exact max_eq_left (hn.trans (neg_le_abs _))
  · unfold charge
    rw [abs_eq_max_neg (a := b - q), max_assoc, max_eq_right hn]
    rcases le_total 0 ((a + b) / 2 - q) with t | t
    · rw [abs_of_nonneg t, max_eq_left (by linarith : -(a - q) ≤ b - q)]
      linarith
    · rw [abs_of_nonpos t, max_eq_right (by linarith : b - q ≤ -(a - q))]
      linarith

theorem ordered_identity {a b : ℝ} (q : ℝ) (h : a ≤ b) :
    charge a q b + charge b q a + ((a + b) / 2 - q) =
      |a - b| + |(a + b) / 2 - q| + 2 * max (min a b - q) 0 := by
  obtain ⟨ha, hb⟩ := ordered_charges q h
  rw [ha, hb, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
  rcases le_total 0 (a - q) with t | t
  · rw [abs_of_nonneg t, max_eq_left t]
    linarith
  · rw [abs_of_nonpos t, max_eq_right t]
    linarith

/-- The signed midpoint term must be kept until the laws are summed. -/
theorem variation_leaf (a q b : ℝ) :
    charge a q b + charge b q a + ((a + b) / 2 - q) =
      |a - b| + |(a + b) / 2 - q| + 2 * max (min a b - q) 0 := by
  rcases le_total a b with h | h
  · exact ordered_identity q h
  · rw [add_comm (charge a q b), add_comm a b, abs_sub_comm a b, min_comm a b]
    exact ordered_identity q h

variable {A Q B : Y → ℝ}

/-- The excess has coefficient one. The two distances each have factor 1/2. -/
theorem variation_identity (hP : Laws (square A Q B)) :
    average A Q B = tv A B + tv (midpoint A B) Q + excess A Q B := by
  have hA : ∑ y, A y = 1 := hP.total true true
  have hQ : ∑ y, Q y = 1 := hP.total true false
  have hB : ∑ y, B y = 1 := hP.total false false
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun y _ => variation_leaf (A y) (Q y) (B y))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, hA, hQ, hB] at h
  unfold average diagonalCost tv midpoint excess
  linarith only [h]

theorem excess_nonneg (A Q B : Y → ℝ) : 0 ≤ excess A Q B :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem excess_zero_iff :
    excess A Q B = 0 ↔ ∀ y, min (A y) (B y) ≤ Q y := by
  unfold excess
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_right _ _)]
  constructor
  · intro h y
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq (h y (Finset.mem_univ y)))
  · intro h y _
    exact max_eq_right (sub_nonpos.mpr (h y))


/-- Any relabeling exchanging the endpoints and preserving Q suffices.
In particular the relabeling can be an involution. -/
theorem reflection_equal (e : Y ≃ Y)
    (ha : ∀ y, A (e y) = B y) (hq : ∀ y, Q (e y) = Q y)
    (hb : ∀ y, B (e y) = A y) :
    diagonalCost A Q B = diagonalCost B Q A := by
  unfold diagonalCost
  rw [← e.sum_comp (fun y => charge (A y) (Q y) (B y))]
  exact Finset.sum_congr rfl fun y _ => by rw [ha, hq, hb]

/-- The variation formula is a worst-input lower bound. Its slack is exactly
half the absolute difference of the two diagonal minima. -/
theorem minimax_variation (hP : Laws (square A Q B)) :
    IsLeast (budgets (square A Q B))
      (tv A B + tv (midpoint A B) Q + excess A Q B +
        |diagonalCost A Q B - diagonalCost B Q A| / 2) := by
  have h : ∀ x y : ℝ, (x + y) / 2 + |x - y| / 2 = max x y := by
    intro x y
    rcases le_total x y with t | t
    · rw [max_eq_right t, abs_of_nonpos (sub_nonpos.mpr t)]
      linarith
    · rw [max_eq_left t, abs_of_nonneg (sub_nonneg.mpr t)]
      linarith
  rw [← variation_identity hP, average, h]
  exact minimax hP

theorem reflection (hP : Laws (square A Q B)) (e : Y ≃ Y)
    (ha : ∀ y, A (e y) = B y) (hq : ∀ y, Q (e y) = Q y)
    (hb : ∀ y, B (e y) = A y) :
    let P := square A Q B
    let S := fun y => balanced (P y)
    let t := tv A B + tv (midpoint A B) Q + excess A Q B
    IsLeast (budgets P) t ∧ Valid P S ∧ ∀ i j, expected P S i j = t := by
  have h := reflection_equal e ha hq hb
  have hm := minimax_variation hP
  rw [h, sub_self, abs_zero, zero_div, add_zero] at hm
  obtain ⟨hv, hu, hd, hl, hr⟩ := simultaneous hP
  refine ⟨hm, hv, ?_⟩
  intro i j
  rw [← variation_identity hP]
  cases i <;> cases j
  · rw [hd, average, h]
    linarith
  · exact hr
  · exact hl
  · rw [hu, average, h]
    linarith

end Variation


section Mixed

variable {A Q B : Y → ℝ}

theorem tv_overlap (ha : ∑ y, A y = 1) (hq : ∑ y, Q y = 1) :
    tv A Q = 1 - ∑ y, min (A y) (Q y) := by
  simp only [tv, abs_difference, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ha, hq]
  linarith

theorem mixed_deficits (a q b : ℝ) :
    deficit (cell a q b) true false = 0 ∧ deficit (cell a q b) false true = 0 := by
  unfold deficit
  rw [col_eq_row, col_eq_row, add_comm (row (cell a q b) false)]
  exact ⟨max_eq_right (sub_nonpos.mpr (mixed_cap a q b)),
    max_eq_right (sub_nonpos.mpr (mixed_cap a q b))⟩

/-- Price of designating just one mixed input. Its optimizer may differ
from the common optimizer for the two diagonal inputs. -/
theorem mixed_minima (hP : Laws (square A Q B)) :
    let P := square A Q B
    let t := tv A Q + tv B Q
    IsLeast {r : ℝ | ∃ S, Valid P S ∧ expected P S true false = r} t ∧
    IsLeast {r : ℝ | ∃ S, Valid P S ∧ expected P S false true = r} t := by
  have hA : ∑ y, A y = 1 := hP.total true true
  have hQ : ∑ y, Q y = 1 := hP.total true false
  have hB : ∑ y, B y = 1 := hP.total false false
  have hl := formula_four hP true false
  have hr := formula_four hP false true
  have dl (a q b : ℝ) := (mixed_deficits a q b).1
  have dr (a q b : ℝ) := (mixed_deficits a q b).2
  simp only [square, dl, dr, Finset.sum_const_zero, add_zero, col_eq_row,
    row_plus, row_minus] at hl hr
  dsimp only
  rw [tv_overlap hA hQ, tv_overlap hB hQ]
  exact ⟨hl, by rw [add_comm]; exact hr⟩

end Mixed

/-! A reflected counterexample to individual mixed optimality.
In the order (none, some true, some false), the laws are
A = (1,1,0)/2, Q = (0,1,1)/2 and B = (1,0,1)/2. -/
namespace Example

def left : Option Bool → ℝ
  | some false => 0
  | _ => 1 / 2

def middle : Option Bool → ℝ
  | none => 0
  | _ => 1 / 2

def right : Option Bool → ℝ
  | some true => 0
  | _ => 1 / 2

def flipSign : Option Bool ≃ Option Bool :=
  Equiv.swap (some true) (some false)

theorem laws : Laws (square left middle right) := by
  constructor
  · rintro (_ | (_ | _)) i j <;> cases i <;> cases j <;>
      norm_num [square, cell, left, right, middle]
  · intro i j
    cases i <;> cases j <;>
      norm_num [Fintype.sum_option, Fintype.sum_bool, square, cell, left, right, middle]

/-- At the third answer the raw diagonal contribution is zero, even
though its centered charge is positive. Dropping the signed term in the
variation identity also fails at this same answer. -/
theorem omitted_corrections :
    let a := left (some false)
    let q := middle (some false)
    let b := right (some false)
    let p := cell a q b
    Feasible p (balanced p) ∧ reads p (balanced p) true true = 0 ∧
    charge a q b = 1 / 2 ∧
    (charge a q b + charge b q a) / 2 ≠
      |a - b| / 2 + |(a + b) / 2 - q| / 2 + max (min a b - q) 0 := by
  refine ⟨balanced_fits (laws.nonneg (some false)), ?_⟩
  dsimp only [left, middle, right]
  rw [balanced_leaf]
  norm_num [cell, charge, abs_eq_max_neg, max_def, min_def]

theorem counterexample :
    let P := square left middle right
    let S := fun y => balanced (P y)
    IsLeast (budgets P) (3 / 2) ∧ Valid P S ∧ (∀ i j, expected P S i j = 3 / 2) ∧
    IsLeast {r : ℝ | ∃ T, Valid P T ∧ expected P T true false = r} 1 ∧
    IsLeast {r : ℝ | ∃ T, Valid P T ∧ expected P T false true = r} 1 ∧
    excess left middle right = 1 / 2 := by
  have ha : ∀ y, left (flipSign y) = right y := by rintro (_ | (_ | _)) <;> rfl
  have hq : ∀ y, middle (flipSign y) = middle y := by rintro (_ | (_ | _)) <;> rfl
  have hb : ∀ y, right (flipSign y) = left y := by rintro (_ | (_ | _)) <;> rfl
  obtain ⟨hm, hv, he⟩ := reflection laws flipSign ha hq hb
  obtain ⟨hl, hr⟩ := mixed_minima laws
  have hmix : tv left middle + tv right middle = 1 := by
    norm_num [tv, Fintype.sum_option, Fintype.sum_bool, left, middle, right, abs_eq_max_neg,
      max_def]
  have hpay : excess left middle right = 1 / 2 := by
    norm_num [excess, Fintype.sum_option, Fintype.sum_bool, left, middle, right, min_def, max_def]
  have htotal : tv left right + tv (midpoint left right) middle + excess left middle right =
      3 / 2 := by
    rw [hpay]
    norm_num [tv, midpoint, Fintype.sum_option, Fintype.sum_bool, left, middle, right,
      abs_eq_max_neg, max_def]
  rw [hmix] at hl hr
  rw [htotal] at hm
  exact ⟨hm, hv, fun i j => (he i j).trans htotal, hl, hr, hpay⟩

end Example

end Diagonal


#print axioms Diagonal.formula_four
#print axioms Diagonal.root_budget
#print axioms Diagonal.diagonal_leaf_bounds
#print axioms Diagonal.balanced_fits
#print axioms Diagonal.diagonal_bounds
#print axioms Diagonal.rectangle
#print axioms Diagonal.simultaneous
#print axioms Diagonal.minimax
#print axioms Diagonal.variation_leaf
#print axioms Diagonal.variation_identity
#print axioms Diagonal.excess_zero_iff
#print axioms Diagonal.minimax_variation
#print axioms Diagonal.reflection
#print axioms Diagonal.mixed_minima
#print axioms Diagonal.Example.omitted_corrections
#print axioms Diagonal.Example.counterexample
