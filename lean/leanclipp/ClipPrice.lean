import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Clipping prices for two addresses

Each output has its own cost matrix. A feasible pair of nonnegative masses
satisfies the clipped bound. Conversely one shift per output, followed by
taking positive parts, dominates every clipped signed pair in every cell.
-/

open Finset

namespace Matched

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- Upper bound from the cell itself and the two separate address minima. -/
noncomputable def clipped (p : I → J → ℝ) (i : I) (j : J) :=
  min (p i j) (univ.inf' univ_nonempty (p i) +
    univ.inf' univ_nonempty (fun a => p a j))

/-- Each nonnegative mass fits every cell that shares its address. -/
theorem clip_dom (p : I → J → ℝ) (u : I → ℝ) (v : J → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hp : ∀ i j, u i + v j ≤ p i j) :
    ∀ i j, u i + v j ≤ clipped p i j := by
  intro i j
  refine le_min (hp i j) (add_le_add ?_ ?_)
  · exact le_inf' _ _ fun b _ => (le_add_of_nonneg_right (hv b)).trans (hp i b)
  · exact le_inf' _ _ fun a _ => (le_add_of_nonneg_left (hu a)).trans (hp a j)

/-- A cellwise additive bound can be split into two individual bounds by
a single scalar shift. Take the largest shift allowed by the rows. -/
theorem shift_bounds (u m : I → ℝ) (v n : J → ℝ)
    (h : ∀ i j, u i + v j ≤ m i + n j) :
    ∃ a : ℝ, (∀ i, u i + a ≤ m i) ∧ ∀ j, v j - a ≤ n j := by
  let a := univ.inf' univ_nonempty (fun i => m i - u i)
  have row (i : I) : u i + a ≤ m i :=
    le_sub_iff_add_le'.mp (inf'_le (fun k => m k - u k) (mem_univ i))
  have col (j : J) : v j - a ≤ n j := by
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    refine le_inf' _ _ fun i _ => ?_
    rw [le_sub_iff_add_le', ← add_sub_assoc, sub_le_iff_le_add]
    exact h i j
  exact ⟨a, row, col⟩

/-- The sum of positive parts is the maximum of the four possible subsums. -/
private theorem parts_fit {x z c : ℝ} (hc : 0 ≤ c) (hx : x ≤ c) (hz : z ≤ c)
    (hxz : x + z ≤ c) : max x 0 + max z 0 ≤ c := by
  rw [← max_add_add_right, ← max_add_add_left, add_zero, zero_add]
  exact max_le (max_le hxz hx) (max_le hz hc)

/-- Shift into the separate address bounds, then take positive parts. -/
theorem clip_shift (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (u : I → ℝ) (v : J → ℝ) (h : ∀ i j, u i + v j ≤ clipped p i j) :
    ∃ (f : I → ℝ) (g : J → ℝ),
      (∀ i, 0 ≤ f i) ∧ (∀ j, 0 ≤ g j) ∧
      (∀ i j, u i + v j ≤ f i + g j ∧ f i + g j ≤ p i j) := by
  let m (i : I) := univ.inf' univ_nonempty (p i)
  let n (j : J) := univ.inf' univ_nonempty (fun i => p i j)
  obtain ⟨a, row, col⟩ :=
    shift_bounds u m v n (fun i j => (h i j).trans (min_le_right _ _))
  refine ⟨fun i => max (u i + a) 0, fun j => max (v j - a) 0,
    fun _ => le_max_right _ _, fun _ => le_max_right _ _, ?_⟩
  intro i j
  have eq : (u i + a) + (v j - a) = u i + v j := by
    rw [add_assoc, add_sub_cancel]
  constructor
  · exact eq.ge.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact parts_fit (hp i j)
      ((row i).trans (inf'_le (p i) (mem_univ j)))
      ((col j).trans (inf'_le (fun k => p k j) (mem_univ i)))
      (eq.le.trans ((h i j).trans (min_le_left _ _)))

/-- Feasibility at an early-stop threshold is unchanged by replacing
nonnegative masses with signed potentials for the clipped costs. -/
theorem clip_table {Y : Type} [Fintype Y] (p : Y → I → J → ℝ)
    (hp : ∀ y i j, 0 ≤ p y i j) (t : ℝ) :
    (∃ (u : Y → I → ℝ) (v : Y → J → ℝ),
      (∀ y i j, u y i + v y j ≤ clipped (p y) i j) ∧
      ∀ i j, t ≤ ∑ y, (u y i + v y j)) ↔
    ∃ (u : Y → I → ℝ) (v : Y → J → ℝ),
      (∀ y i, 0 ≤ u y i) ∧ (∀ y j, 0 ≤ v y j) ∧
      (∀ y i j, u y i + v y j ≤ p y i j) ∧
      ∀ i j, t ≤ ∑ y, (u y i + v y j) := by
  constructor
  · rintro ⟨u, v, h, ht⟩
    choose f g hf hg hfg using fun y => clip_shift (p y) (hp y) (u y) (v y) (h y)
    refine ⟨f, g, hf, hg, fun y i j => (hfg y i j).2, ?_⟩
    exact fun i j => (ht i j).trans (sum_le_sum fun y _ => (hfg y i j).1)
  · rintro ⟨u, v, hu, hv, h, ht⟩
    exact ⟨u, v, fun y => clip_dom (p y) (u y) (v y) (hu y) (hv y) (h y), ht⟩

/-- Under nonnegative marginals of equal total mass, the two feasible
sets have the same weighted objective thresholds. No coupling is needed. -/
theorem clip_weighted (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (r : I → ℝ) (s : J → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j)
    (hm : (∑ i, r i) = ∑ j, s j) (t : ℝ) :
    (∃ (u : I → ℝ) (v : J → ℝ), (∀ i j, u i + v j ≤ clipped p i j) ∧
      t ≤ (∑ i, r i * u i) + ∑ j, s j * v j) ↔
    ∃ (f : I → ℝ) (g : J → ℝ), (∀ i, 0 ≤ f i) ∧ (∀ j, 0 ≤ g j) ∧
      (∀ i j, f i + g j ≤ p i j) ∧ t ≤ (∑ i, r i * f i) + ∑ j, s j * g j := by
  constructor
  · rintro ⟨u, v, h, ht⟩
    obtain ⟨f, g, hf, hg, hfg⟩ := clip_shift p hp u v h
    refine ⟨f, g, hf, hg, fun i j => (hfg i j).2, ht.trans ?_⟩
    obtain ⟨a, row, col⟩ := shift_bounds u f v g (fun i j => (hfg i j).1)
    have hrow := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (row i) (hr i)
    have hcol := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (col j) (hs j)
    have bound := add_le_add hrow hcol
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hm] at bound
    rwa [add_assoc, add_sub_cancel] at bound
  · rintro ⟨f, g, hf, hg, h, ht⟩
    exact ⟨f, g, clip_dom p f g hf hg h, ht⟩

section Equalization

variable {Y : Type} [Fintype Y]

/-- Thin an entire vector by a common factor. A zero total forces a zero
target, so that case needs no division. -/
theorem trim_mass (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (a : ℝ)
    (ha : 0 ≤ a) (h : a ≤ ∑ y, w y) :
    ∃ f : Y → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ w y) ∧ (∑ y, f y) = a := by
  rcases (ha.trans h).eq_or_lt with hzero | hpos
  · exact ⟨w, fun y => ⟨hw y, le_rfl⟩, le_antisymm (hzero.ge.trans ha) h⟩
  · refine ⟨fun y => (a / ∑ z, w z) * w y, fun y => ?_, ?_⟩
    · exact ⟨mul_nonneg (div_nonneg ha hpos.le) (hw y),
        mul_le_of_le_one_left (hw y) ((div_le_one hpos).mpr h)⟩
    · rw [← mul_sum, div_mul_cancel₀ _ hpos.ne']

/-- The worst early-stop rate is attained at a pair of independently
minimizing addresses. This identity also holds for signed entries. -/
theorem worst_rate (u : Y → I → ℝ) (v : Y → J → ℝ) :
    IsLeast (Set.range (fun x : I × J => ∑ y, (u y x.1 + v y x.2)))
      (univ.inf' univ_nonempty (fun i => ∑ y, u y i) +
       univ.inf' univ_nonempty (fun j => ∑ y, v y j)) := by
  constructor
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => ∑ y, u y i)
    obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (fun j => ∑ y, v y j)
    refine ⟨(i, j), ?_⟩
    simp only [sum_add_distrib, hi, hj]
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    simp only [sum_add_distrib]
    exact add_le_add (inf'_le (fun k => ∑ y, u y k) (mem_univ i))
      (inf'_le (fun k => ∑ y, v y k) (mem_univ j))

/-- Keep exactly the requested rate by decreasing individual masses only.
The first branch uses as much of the target as its smallest row allows. -/
theorem equalize_table (u : Y → I → ℝ) (v : Y → J → ℝ)
    (hu : ∀ y i, 0 ≤ u y i) (hv : ∀ y j, 0 ≤ v y j)
    (t : ℝ) (ht : 0 ≤ t) (h : ∀ i j, t ≤ ∑ y, (u y i + v y j)) :
    ∃ (f : Y → I → ℝ) (g : Y → J → ℝ) (a b : ℝ),
      (∀ y i, 0 ≤ f y i ∧ f y i ≤ u y i) ∧
      (∀ y j, 0 ≤ g y j ∧ g y j ≤ v y j) ∧
      0 ≤ a ∧ 0 ≤ b ∧ a + b = t ∧
      (∀ i, (∑ y, f y i) = a) ∧ (∀ j, (∑ y, g y j) = b) ∧
      ∀ i j, (∑ y, (f y i + g y j)) = t := by
  let U (i : I) := ∑ y, u y i
  let V (j : J) := ∑ y, v y j
  let a := min t (univ.inf' univ_nonempty U)
  let b := t - a
  have ha : 0 ≤ a := le_min ht (le_inf' _ _ fun i _ => sum_nonneg fun y _ => hu y i)
  have hb : 0 ≤ b := sub_nonneg.mpr (min_le_left _ _)
  have row (i : I) : a ≤ U i := (min_le_right _ _).trans (inf'_le U (mem_univ i))
  have col (j : J) : b ≤ V j := by
    change t - a ≤ V j
    rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
    refine le_min (sub_le_self _ (sum_nonneg fun y _ => hv y j)) ?_
    refine le_inf' _ _ fun i _ => sub_le_iff_le_add.mpr ?_
    simpa only [U, V, sum_add_distrib] using h i j
  choose f hf hf' using fun i => trim_mass (fun y => u y i) (fun y => hu y i) a ha (row i)
  choose g hg hg' using fun j => trim_mass (fun y => v y j) (fun y => hv y j) b hb (col j)
  refine ⟨fun y i => f i y, fun y j => g j y, a, b, fun y i => hf i y, fun y j => hg j y,
    ha, hb, add_sub_cancel a t, hf', hg', ?_⟩
  intro i j
  rw [sum_add_distrib, hf', hg']
  exact add_sub_cancel a t

/-- For nonnegative thresholds the signed test gives a feasible table
with constant branch totals and exactly the specified rate at every cell. -/
theorem clip_table_exact (p : Y → I → J → ℝ) (hp : ∀ y i j, 0 ≤ p y i j)
    (t : ℝ) (ht : 0 ≤ t) :
    (∃ (u : Y → I → ℝ) (v : Y → J → ℝ),
      (∀ y i j, u y i + v y j ≤ clipped (p y) i j) ∧
      ∀ i j, t ≤ ∑ y, (u y i + v y j)) ↔
    ∃ (f : Y → I → ℝ) (g : Y → J → ℝ) (a b : ℝ),
      (∀ y i, 0 ≤ f y i) ∧ (∀ y j, 0 ≤ g y j) ∧
      (∀ y i j, f y i + g y j ≤ p y i j) ∧
      0 ≤ a ∧ 0 ≤ b ∧ a + b = t ∧
      (∀ i, (∑ y, f y i) = a) ∧ (∀ j, (∑ y, g y j) = b) ∧
      ∀ i j, (∑ y, (f y i + g y j)) = t := by
  rw [clip_table p hp t]
  constructor
  · rintro ⟨u, v, hu, hv, h, hrate⟩
    obtain ⟨f, g, a, b, hf, hg, totals⟩ := equalize_table u v hu hv t ht hrate
    refine ⟨f, g, a, b, fun y i => (hf y i).1, fun y j => (hg y j).1, ?_, totals⟩
    exact fun y i j => (add_le_add (hf y i).2 (hg y j).2).trans (h y i j)
  · rintro ⟨f, g, _, _, hf, hg, h, _, _, _, _, _, hrate⟩
    exact ⟨f, g, hf, hg, h, fun i j => (hrate i j).ge⟩

/-- For a normalized table, trim both branches to their original minima.
The residual is nonnegative, and its total at every cell is the greatest
original probability of needing both addresses. -/
theorem equalize_worst (p : Y → I → J → ℝ) (hnorm : ∀ i j, (∑ y, p y i j) = 1)
    (u : Y → I → ℝ) (v : Y → J → ℝ)
    (hu : ∀ y i, 0 ≤ u y i) (hv : ∀ y j, 0 ≤ v y j)
    (h : ∀ y i j, u y i + v y j ≤ p y i j) :
    let a := univ.inf' univ_nonempty (fun i => ∑ y, u y i)
    let b := univ.inf' univ_nonempty (fun j => ∑ y, v y j)
    ∃ (f : Y → I → ℝ) (g : Y → J → ℝ),
      (∀ y i, 0 ≤ f y i ∧ f y i ≤ u y i) ∧
      (∀ y j, 0 ≤ g y j ∧ g y j ≤ v y j) ∧
      (∀ i, (∑ y, f y i) = a) ∧ (∀ j, (∑ y, g y j) = b) ∧
      (∀ i j, (∑ y, (f y i + g y j)) = a + b) ∧
      (∀ y i j, 0 ≤ p y i j - (f y i + g y j)) ∧
      (∀ i j, (∑ y, (p y i j - (f y i + g y j))) = 1 - (a + b)) ∧
      IsGreatest (Set.range (fun x : I × J => 1 - ∑ y, (u y x.1 + v y x.2)))
        (1 - (a + b)) := by
  intro a b
  have ha : 0 ≤ a := le_inf' _ _ fun i _ => sum_nonneg fun y _ => hu y i
  have hb : 0 ≤ b := le_inf' _ _ fun j _ => sum_nonneg fun y _ => hv y j
  choose f hf hf' using fun i => trim_mass (fun y => u y i) (fun y => hu y i) a ha
    (inf'_le (fun k => ∑ y, u y k) (mem_univ i))
  choose g hg hg' using fun j => trim_mass (fun y => v y j) (fun y => hv y j) b hb
    (inf'_le (fun k => ∑ y, v y k) (mem_univ j))
  have rate (i : I) (j : J) : (∑ y, (f i y + g j y)) = a + b := by
    rw [sum_add_distrib, hf', hg']
  refine ⟨fun y i => f i y, fun y j => g j y, fun y i => hf i y, fun y j => hg j y,
    hf', hg', rate, ?_, ?_, ?_⟩
  · exact fun y i j => sub_nonneg.mpr
      ((add_le_add (hf i y).2 (hg j y).2).trans (h y i j))
  · intro i j
    rw [sum_sub_distrib, hnorm, rate]
  · have least := worst_rate u v
    constructor
    · obtain ⟨x, hx⟩ := least.1
      exact ⟨x, congrArg (fun r : ℝ => 1 - r) hx⟩
    · rintro _ ⟨x, rfl⟩
      exact sub_le_sub_left (least.2 ⟨x, rfl⟩) 1

end Equalization

section AndExample

/-- Deterministic Boolean AND, indexed by output first. -/
noncomputable def andLaw (y i j : Bool) : ℝ := if y = (i && j) then 1 else 0

theorem and_normalized :
    (∀ y i j, 0 ≤ andLaw y i j) ∧ (∀ i j, (∑ y, andLaw y i j) = 1) := by
  constructor
  · intro y i j
    unfold andLaw
    split <;> simp
  · intro i j
    rw [Fintype.sum_bool]
    unfold andLaw
    cases i && j <;> simp

/-- Omitting the clip gives a spurious half unit of guaranteed early stopping.
The first equivalence allows signed potentials under the raw costs. The
second uses the clipped costs, hence also covers nonnegative masses. -/
theorem and_gap (t : ℝ) :
    ((∃ u v : Bool → Bool → ℝ,
        (∀ y i j, u y i + v y j ≤ andLaw y i j) ∧
        ∀ i j, t ≤ ∑ y, (u y i + v y j)) ↔ t ≤ 1 / 2) ∧
    ((∃ u v : Bool → Bool → ℝ,
        (∀ y i j, u y i + v y j ≤ clipped (andLaw y) i j) ∧
        ∀ i j, t ≤ ∑ y, (u y i + v y j)) ↔ t ≤ 0) := by
  have hp := and_normalized.1
  rw [clip_table andLaw hp t]
  simp only [Fintype.sum_bool]
  constructor
  · constructor
    · rintro ⟨u, v, h, ht⟩
      -- Charge the false output on the diagonal, the true output off it.
      have hff : u false false + v false false ≤ 1 := h false false false
      have htt : u false true + v false true ≤ 0 := h false true true
      have hft : u true false + v true true ≤ 0 := h true false true
      have htf : u true true + v true false ≤ 0 := h true true false
      linarith only [hff, htt, hft, htf, ht false false, ht true true]
    · intro ht
      let u (y i : Bool) : ℝ := if y = i then 1 / 2 else 0
      let v (y j : Bool) : ℝ := if j then 0 else if y then -(1 / 2) else 1 / 2
      refine ⟨u, v, ?_, ?_⟩
      · intro y i j
        cases y <;> cases i <;> cases j <;> norm_num [u, v, andLaw]
      · intro i j
        apply ht.trans
        cases i <;> cases j <;> norm_num [u, v]
  · constructor
    · rintro ⟨u, v, hu, hv, h, ht⟩
      -- At (true,true) neither single address certifies the true output.
      have hrow : u true true ≤ 0 :=
        (le_add_of_nonneg_right (hv true false)).trans (h true true false)
      have hcol : v true true ≤ 0 :=
        (le_add_of_nonneg_left (hu true false)).trans (h true false true)
      have hcell : u false true + v false true ≤ 0 := h false true true
      exact (ht true true).trans (add_nonpos (add_nonpos hrow hcol) hcell)
    · intro ht
      refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => le_rfl, ?_, ?_⟩
      · simpa only [zero_add] using hp
      · intro _ _
        simpa only [zero_add] using ht

end AndExample

#print axioms clip_dom
#print axioms shift_bounds
#print axioms parts_fit
#print axioms clip_shift
#print axioms clip_table
#print axioms clip_weighted
#print axioms trim_mass
#print axioms worst_rate
#print axioms equalize_table
#print axioms clip_table_exact
#print axioms equalize_worst
#print axioms and_normalized
#print axioms and_gap

end Matched
