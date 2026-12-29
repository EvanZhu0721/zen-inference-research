import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Packing and the scalar deficit inequality

The rows of a packing are coordinates. A column spends its weight on every
coordinate in its support. We first prove the accounting identity on any
finite family of columns, then specialize to differences of binary strings.
All sums are finite and all logarithms are natural.
-/

noncomputable section

open Finset

namespace VanishDual

variable {α ι : Type*}

/-- The price of a column with support `D z` at coordinate prices `t`. -/
def distance (D : α → Finset ι) (t : ι → ℝ) (z : α) : ℝ :=
  ∑ i ∈ D z, t i

/-- The total linear cost, with no mesh restriction on coordinate prices. -/
def cost [Fintype ι] (w t : ι → ℝ) : ℝ := ∑ i, w i * t i

theorem distance_nonneg {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i)
    (D : α → Finset ι) (z : α) : 0 ≤ distance D t z :=
  sum_nonneg fun i _ => ht i

section Capacity

variable [Fintype ι] [DecidableEq ι]

/-- We impose no condition on the values of `u` outside the columns `S`. -/
structure Packing (S : Finset α) (D : α → Finset ι) (w : ι → ℝ) (u : α → ℝ) : Prop where
  nonneg : ∀ z ∈ S, 0 ≤ u z
  capacity : ∀ i, (∑ z ∈ S, if i ∈ D z then u z else 0) ≤ w i

variable {S : Finset α} {D : α → Finset ι} {w t : ι → ℝ} {u : α → ℝ}

theorem Packing.capacity_nonneg (p : Packing S D w u) (i : ι) : 0 ≤ w i := by
  refine le_trans (sum_nonneg ?_) (p.capacity i)
  intro z hz
  split
  · exact p.nonneg z hz
  · exact le_rfl

/-- Double counting with the incidence relation left explicit. -/
theorem sum_distance_eq (S : Finset α) (D : α → Finset ι) (u : α → ℝ) (t : ι → ℝ) :
    ∑ z ∈ S, u z * distance D t z =
      ∑ i, (∑ z ∈ S, if i ∈ D z then u z else 0) * t i := by
  simp_rw [sum_mul]
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun z _ => ?_
  simp [distance, mul_sum, ite_mul, ← sum_filter]

theorem Packing.payment_le (p : Packing S D w u) (ht : ∀ i, 0 ≤ t i) :
    ∑ z ∈ S, u z * distance D t z ≤ cost w t := by
  rw [sum_distance_eq]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (p.capacity i) (ht i)

/-- Nonempty supports are needed for this step, but not for double counting. -/
theorem Packing.mass_le (p : Packing S D w u) (hne : ∀ z ∈ S, (D z).Nonempty) :
    ∑ z ∈ S, u z ≤ ∑ i, w i := by
  let one : ι → ℝ := fun _ => 1
  have h : ∀ i, 0 ≤ one i := fun _ => zero_le_one
  calc
    _ ≤ ∑ z ∈ S, u z * distance D one z := by
      refine sum_le_sum fun z hz => le_mul_of_one_le_right (p.nonneg z hz) ?_
      obtain ⟨i, hi⟩ := hne z hz
      exact single_le_sum (f := one) (fun j _ => h j) hi
    _ ≤ cost w one := p.payment_le h
    _ = _ := by simp [cost, one]

end Capacity

section Blocks

/-- The bad columns and the later objectives, with no double counting. -/
structure Blocks (S B : Finset α) (F : ℕ → Finset α) (r : ℕ) : Prop where
  bad : B ⊆ S
  later : ∀ j < r, F j ⊆ S
  separate : ∀ j < r, Disjoint B (F j)
  unique : Set.PairwiseDisjoint (↑(range r)) F

/-- The value of this particular packing at the supplied levels. -/
def value (B : Finset α) (F : ℕ → Finset α) (r : ℕ) (u : α → ℝ) (L : ℕ → ℝ) : ℝ :=
  (∑ z ∈ B, u z) * L 0 + ∑ j ∈ range r, (∑ z ∈ F j, u z) * L (j + 1)

/-- Keep the positive part inside the sum, as in (3). -/
def deficits (F : ℕ → Finset α) (r : ℕ) (u : α → ℝ) (L : ℕ → ℝ) (δ : α → ℝ) : ℝ :=
  ∑ j ∈ range r, ∑ z ∈ F j, u z * max (L (j + 1) - δ z) 0

variable {S B : Finset α} {F : ℕ → Finset α} {r : ℕ}
  {u δ : α → ℝ} {L : ℕ → ℝ} {d : ℝ}

theorem Blocks.sum_le (q : Blocks S B F r) {f : α → ℝ} (hf : ∀ z ∈ S, 0 ≤ f z) :
    (∑ z ∈ B, f z) + (∑ j ∈ range r, ∑ z ∈ F j, f z) ≤ ∑ z ∈ S, f z := by
  classical
  have disj : Disjoint B ((range r).biUnion F) := by
    refine disjoint_left.mpr fun z hz h => ?_
    obtain ⟨j, hj, hjz⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (q.separate j (mem_range.mp hj)) hz hjz
  rw [← sum_biUnion q.unique, ← sum_union disj]
  refine sum_le_sum_of_subset_of_nonneg (union_subset q.bad ?_) (fun z hz _ => hf z hz)
  intro z hz
  obtain ⟨j, hj, hjz⟩ := mem_biUnion.mp hz
  exact q.later j (mem_range.mp hj) hjz

theorem Blocks.deficits_nonneg (q : Blocks S B F r) (hu : ∀ z ∈ S, 0 ≤ u z) :
    0 ≤ deficits F r u L δ := by
  refine sum_nonneg fun j hj => sum_nonneg fun z hz => ?_
  exact mul_nonneg (hu z (q.later j (mem_range.mp hj) hz)) (le_max_right _ _)

/-- The certificate constraint can miss its target by a common amount `d`.
The other constraints have separate deficits. No optimality is required. -/
theorem Blocks.value_le (q : Blocks S B F r) (hu : ∀ z ∈ S, 0 ≤ u z)
    (hδ : ∀ z ∈ S, 0 ≤ δ z) (hb : ∀ z ∈ B, L 0 - d ≤ δ z) :
    value B F r u L ≤
      (∑ z ∈ S, u z * δ z) + ((∑ z ∈ B, u z) * d + deficits F r u L δ) := by
  have first : (∑ z ∈ B, u z) * L 0 ≤
      (∑ z ∈ B, u z * δ z) + (∑ z ∈ B, u z) * d := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (hb z hz)) (hu z (q.bad hz))
  have rest : (∑ j ∈ range r, (∑ z ∈ F j, u z) * L (j + 1)) ≤
      (∑ j ∈ range r, ∑ z ∈ F j, u z * δ z) + deficits F r u L δ := by
    unfold deficits
    rw [← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    rw [← mul_add, add_comm (δ z)]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (le_max_left _ _))
      (hu z (q.later j (mem_range.mp hj) hz))
  have total := q.sum_le (f := fun z => u z * δ z) fun z hz =>
    mul_nonneg (hu z hz) (hδ z hz)
  unfold value
  refine (add_le_add first rest).trans ?_
  rw [add_add_add_comm]
  exact add_le_add_right total _

variable [Fintype ι] [DecidableEq ι] {D : α → Finset ι} {w t : ι → ℝ}

/-- Equation (3) for any incidence pattern and any levels. -/
theorem Packing.scalar (p : Packing S D w u) (q : Blocks S B F r)
    (ht : ∀ i, 0 ≤ t i) (hb : ∀ z ∈ B, L 0 - d ≤ distance D t z) :
    value B F r u L - cost w t ≤
      (∑ z ∈ B, u z) * d + deficits F r u L (distance D t) := by
  have h := q.value_le p.nonneg (fun z _ => distance_nonneg ht D z) hb
  rw [sub_le_iff_le_add, add_comm]
  exact h.trans (add_le_add_right (p.payment_le ht) _)

/-- In particular the exact distance constraints (2) imply weak duality. -/
theorem Packing.weak_duality (p : Packing S D w u) (q : Blocks S B F r)
    (ht : ∀ i, 0 ≤ t i) (hb : ∀ z ∈ B, L 0 ≤ distance D t z)
    (hf : ∀ j < r, ∀ z ∈ F j, L (j + 1) ≤ distance D t z) :
    value B F r u L ≤ cost w t := by
  have hzero : deficits F r u L (distance D t) = 0 := by
    refine sum_eq_zero fun j hj => sum_eq_zero fun z hz => ?_
    rw [max_eq_right (sub_nonpos.mpr (hf j (mem_range.mp hj) z hz)), mul_zero]
  have h := p.scalar (L := L) (d := 0) q ht (by simpa using hb)
  rw [hzero, mul_zero, add_zero] at h
  exact sub_nonpos.mp h

end Blocks

section Selection

/-- Maximize the raw shortfall only over positive weights. A positive
weighted sum supplies a witness even when the original family may be empty. -/
theorem weighted_maximum {s : Finset α} {v a : α → ℝ} {W : ℝ}
    (hv : ∀ z ∈ s, 0 ≤ v z) (hw : ∑ z ∈ s, v z ≤ W)
    (hp : 0 < ∑ z ∈ s, v z * max (a z) 0) :
    ∃ z ∈ s, 0 < v z ∧ 0 < a z ∧ (∀ y ∈ s, 0 < v y → a y ≤ a z) ∧
      (∑ y ∈ s, v y * max (a y) 0) ≤ W * a z := by
  let active := s.filter fun z => 0 < v z
  have hne : active.Nonempty := by
    by_contra hempty
    apply (ne_of_gt hp)
    refine sum_eq_zero fun z hz => ?_
    have h : ¬0 < v z := fun hvz => hempty ⟨z, mem_filter.mpr ⟨hz, hvz⟩⟩
    rw [le_antisymm (le_of_not_gt h) (hv z hz), zero_mul]
  obtain ⟨z, hz, hmax⟩ := exists_max_image active a hne
  have hbest : ∀ y ∈ s, 0 < v y → a y ≤ a z :=
    fun y hy hyv => hmax y (mem_filter.mpr ⟨hy, hyv⟩)
  have hbound : (∑ y ∈ s, v y * max (a y) 0) ≤ W * max (a z) 0 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (le_max_right _ _))
    rw [sum_mul]
    refine sum_le_sum fun y hy => ?_
    rcases (hv y hy).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (max_le_max (hbest y hy h) le_rfl) h.le
  have hpos : 0 < a z := by
    by_contra h
    rw [max_eq_right (le_of_not_gt h), mul_zero] at hbound
    exact hp.not_le hbound
  rw [max_eq_left hpos.le] at hbound
  exact ⟨z, (mem_filter.mp hz).1, (mem_filter.mp hz).2, hpos, hbest, hbound⟩

/-- An actual layer and point attaining the largest supported deficit. -/
def Largest (F : ℕ → Finset α) (r : ℕ) (u : α → ℝ) (L : ℕ → ℝ)
    (δ : α → ℝ) (j : ℕ) (z : α) : Prop :=
  j < r ∧ z ∈ F j ∧ 0 < u z ∧ 0 < L (j + 1) - δ z ∧
    ∀ k < r, ∀ y ∈ F k, 0 < u y → L (k + 1) - δ y ≤ L (j + 1) - δ z

variable {S B : Finset α} {F : ℕ → Finset α} {r : ℕ}
  {u δ : α → ℝ} {L : ℕ → ℝ} {d W : ℝ}

theorem Blocks.largest (q : Blocks S B F r) (hu : ∀ z ∈ S, 0 ≤ u z)
    (hw : ∑ z ∈ S, u z ≤ W) (hp : 0 < deficits F r u L δ) :
    ∃ j z, Largest F r u L δ j z ∧ deficits F r u L δ ≤ W * (L (j + 1) - δ z) := by
  let pairs := (range r).sigma fun j => F j
  let v := fun p : Σ _ : ℕ, α => u p.2
  let a := fun p : Σ _ : ℕ, α => L (p.1 + 1) - δ p.2
  have hv : ∀ p ∈ pairs, 0 ≤ v p := by
    intro p h
    obtain ⟨hj, hz⟩ := mem_sigma.mp h
    exact hu _ (q.later _ (mem_range.mp hj) hz)
  have hsum : ∑ p ∈ pairs, v p ≤ W := by
    dsimp only [pairs]
    rw [sum_sigma]
    exact (le_add_of_nonneg_left (sum_nonneg (s := B) fun z hz => hu z (q.bad hz))).trans
      ((q.sum_le hu).trans hw)
  have heq : (∑ p ∈ pairs, v p * max (a p) 0) = deficits F r u L δ := by
    dsimp only [pairs]
    rw [sum_sigma]
    rfl
  obtain ⟨⟨j, z⟩, hm, hweight, hpos, hmax, hbound⟩ :=
    weighted_maximum (a := a) hv hsum (heq.symm ▸ hp)
  obtain ⟨hj, hz⟩ := mem_sigma.mp hm
  rw [heq] at hbound
  refine ⟨j, z, ⟨mem_range.mp hj, hz, hweight, hpos, ?_⟩, hbound⟩
  exact fun k hk y hy => hmax ⟨k, y⟩ (mem_sigma.mpr ⟨mem_range.mpr hk, hy⟩)

variable [Fintype ι] [DecidableEq ι] {D : α → Finset ι} {w t : ι → ℝ}

theorem Packing.positive_part (p : Packing S D w u) (q : Blocks S B F r)
    (ht : ∀ i, 0 ≤ t i) (hd : 0 ≤ d) (hb : ∀ z ∈ B, L 0 - d ≤ distance D t z) :
    max (value B F r u L - cost w t) 0 ≤
      (∑ z ∈ B, u z) * d + deficits F r u L (distance D t) := by
  refine max_le (p.scalar q ht hb) (add_nonneg (mul_nonneg ?_ hd) (q.deficits_nonneg p.nonneg))
  exact sum_nonneg fun z hz => p.nonneg z (q.bad hz)

/-- No division by total capacity, no assumption that a later layer exists. -/
theorem Packing.alternative (p : Packing S D w u) (q : Blocks S B F r)
    (hne : ∀ z ∈ S, (D z).Nonempty) (ht : ∀ i, 0 ≤ t i)
    (hd : 0 ≤ d) (hb : ∀ z ∈ B, L 0 - d ≤ distance D t z) :
    let H := max (value B F r u L - cost w t) 0
    H ≤ 2 * (∑ z ∈ B, u z) * d ∨
      ∃ j z, Largest F r u L (distance D t) j z ∧
        H ≤ 2 * (∑ i, w i) * (L (j + 1) - distance D t z) := by
  intro H
  have h := p.positive_part q ht hd hb
  change H ≤ _ at h
  rcases le_or_gt H (2 * (∑ z ∈ B, u z) * d) with hsmall | hlarge
  · exact Or.inl hsmall
  have hpos : 0 < deficits F r u L (distance D t) := by
    linarith only [h, hlarge, show 0 ≤ H from le_max_right _ _]
  obtain ⟨j, z, hbest, hbound⟩ := q.largest p.nonneg (p.mass_le hne) hpos
  exact Or.inr ⟨j, z, hbest, by linarith only [h, hlarge, hbound]⟩

end Selection

section Cube

variable [Fintype ι]

/-- The signs are encoded by the two values of `Bool`. -/
def diff (x z : ι → Bool) : Finset ι := univ.filter fun i => x i ≠ z i

theorem diff_nonempty {x z : ι → Bool} (hz : z ≠ x) : (diff x z).Nonempty := by
  by_contra hempty
  apply hz
  funext i
  by_contra h
  exact hempty ⟨i, mem_filter.mpr ⟨mem_univ _, Ne.symm h⟩⟩

variable {t : ι → ℝ}

/-- The center need not be the point whose packing is being evaluated. -/
theorem distance_triangle (ht : ∀ i, 0 ≤ t i) (s x z : ι → Bool) :
    distance (diff s) t z ≤ distance (diff s) t x + distance (diff x) t z := by
  simp only [distance, diff, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : s i = x i
  · simp [h]
  by_cases h' : x i = z i
  · simp [h']
  simp only [if_pos h, if_pos h']
  split
  · exact le_add_of_nonneg_right (ht i)
  · exact add_nonneg (ht i) (ht i)

/-- The denominator in the product kernel of §1. -/
def normalizer (t : ι → ℝ) : ℝ := ∏ i, (1 + Real.exp (-t i))

def K (s : ι → Bool) (t : ι → ℝ) (x : ι → Bool) : ℝ :=
  Real.exp (-distance (diff s) t x) / normalizer t

theorem normalizer_pos (t : ι → ℝ) : 0 < normalizer t :=
  prod_pos fun i _ => add_pos zero_lt_one (Real.exp_pos (-t i))

theorem K_pos (s : ι → Bool) (t : ι → ℝ) (x : ι → Bool) : 0 < K s t x :=
  div_pos (Real.exp_pos _) (normalizer_pos t)

/-- The log ratio is exactly a difference of distances to the same center. -/
theorem log_ratio_eq (s : ι → Bool) (t : ι → ℝ) (x z : ι → Bool) :
    Real.log (K s t x / K s t z) = distance (diff s) t z - distance (diff s) t x := by
  rw [Real.log_div (K_pos s t x).ne' (K_pos s t z).ne']
  simp only [K, Real.log_div (Real.exp_pos _).ne' (normalizer_pos t).ne', Real.log_exp]
  abel

theorem log_ratio_le (ht : ∀ i, 0 ≤ t i) (s x z : ι → Bool) :
    Real.log (K s t x / K s t z) ≤ distance (diff x) t z := by
  rw [log_ratio_eq, sub_le_iff_le_add, add_comm]
  exact distance_triangle ht s x z

theorem K_lower (ht : ∀ i, 0 ≤ t i) (s x z : ι → Bool) :
    K s t x * Real.exp (-distance (diff x) t z) ≤ K s t z := by
  rw [← Real.exp_log (K_pos s t x), ← Real.exp_add, ← Real.exp_log (K_pos s t z),
    Real.exp_le_exp]
  have h := log_ratio_le ht s x z
  rw [Real.log_div (K_pos s t x).ne' (K_pos s t z).ne'] at h
  linarith only [h]

variable [DecidableEq ι]

/-- The numerator factors, and each binary sum gives its exact denominator. -/
theorem K_sum (s : ι → Bool) (t : ι → ℝ) : ∑ x, K s t x = 1 := by
  let f := fun (i : ι) (b : Bool) => Real.exp (-(if s i ≠ b then t i else 0))
  have factor : ∀ x : ι → Bool, Real.exp (-distance (diff s) t x) = ∏ i, f i (x i) := by
    intro x
    unfold distance diff
    rw [sum_filter, ← sum_neg_distrib, Real.exp_sum]
  have binary : ∀ i, (∑ b, f i b) = 1 + Real.exp (-t i) := by
    intro i
    rw [Fintype.sum_bool]
    cases h : s i <;> simp [f, h, add_comm]
  unfold K
  rw [← sum_div]
  simp_rw [factor]
  rw [← Fintype.prod_sum f]
  simp_rw [binary]
  exact div_self (normalizer_pos t).ne'

theorem K_le_one (s : ι → Bool) (t : ι → ℝ) (x : ι → Bool) : K s t x ≤ 1 := by
  rw [← K_sum s t]
  exact single_le_sum (f := K s t) (fun y _ => (K_pos s t y).le) (mem_univ x)

end Cube

section Certificate

/-- Literal recursion for the levels. Only positivity of ε is used at level 0. -/
def levels (ε : ℝ) : ℕ → ℝ
  | 0 => Real.log (1 / ε)
  | j + 1 => Real.log (levels ε j)

/-- Zero for an empty bad set, independently of any convention for log zero. -/
def penalty (P : α → ℝ) (B : Finset α) (ε : ℝ) : ℝ :=
  if B.Nonempty then max (Real.log ((∑ z ∈ B, P z) / ε)) 0 else 0

def slack (P : α → ℝ) (B : Finset α) (ε : ℝ) (x : α) : ℝ :=
  penalty P B ε - Real.log (P x)

variable {P : α → ℝ} {B : Finset α} {ε : ℝ} {x z : α}

theorem penalty_nonneg (P : α → ℝ) (B : Finset α) (ε : ℝ) :
    0 ≤ penalty P B ε := by
  unfold penalty
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem penalty_le (hp : ∀ y, 0 < P y) (he : 0 < ε) (B : Finset α) :
    penalty P B ε ≤ (∑ y ∈ B, P y) / ε := by
  unfold penalty
  split
  · rename_i h
    have hpos := div_pos (sum_pos (fun y _ => hp y) h) he
    exact max_le ((Real.log_le_sub_one_of_pos hpos).trans (sub_le_self _ zero_le_one)) hpos.le
  · exact div_nonneg (sum_nonneg fun y _ => (hp y).le) he.le

theorem slack_nonneg (hx : 0 < P x) (hx' : P x ≤ 1) (B : Finset α) (ε : ℝ) :
    0 ≤ slack P B ε x :=
  sub_nonneg.mpr ((Real.log_nonpos hx.le hx').trans (penalty_nonneg P B ε))

/-- This part uses only the mass of a single bad point relative to the bad set. -/
theorem certificate_log (hp : ∀ y, 0 < P y) (he : 0 < ε) (hz : z ∈ B) (x : α) :
    levels ε 0 - slack P B ε x ≤ Real.log (P x / P z) := by
  have hmass := single_le_sum (f := P) (fun y _ => (hp y).le) hz
  have h : Real.log (P z / ε) ≤ penalty P B ε := by
    rw [penalty, if_pos (show B.Nonempty from ⟨z, hz⟩)]
    exact (Real.log_le_log (div_pos (hp z) he)
      (div_le_div_of_nonneg_right hmass he.le)).trans (le_max_left _ _)
  rw [Real.log_div (hp z).ne' he.ne'] at h
  rw [levels, slack, Real.log_div (hp x).ne' (hp z).ne', Real.log_div one_ne_zero he.ne',
    Real.log_one]
  linarith only [h]

theorem certificate_distance [Fintype ι] {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i)
    (he : 0 < ε) (s x : ι → Bool) {B : Finset (ι → Bool)} {z : ι → Bool} (hz : z ∈ B) :
    levels ε 0 - slack (K s t) B ε x ≤ distance (diff x) t z :=
  (certificate_log (K_pos s t) he hz x).trans (log_ratio_le ht s x z)

end Certificate

section Objectives

/-- Strictly cheaper at the first unequal coefficient, with good points only. -/
def cheaper (G : Finset α) (c : ℕ → α → ℝ) (x : α) (j : ℕ) : Finset α := by
  classical
  exact G.filter fun z => (∀ k < j, c k z = c k x) ∧ c j z < c j x

variable {G : Finset α} {c : ℕ → α → ℝ} {x z : α} {j k r : ℕ}

theorem mem_cheaper : z ∈ cheaper G c x j ↔
    z ∈ G ∧ (∀ k < j, c k z = c k x) ∧ c j z < c j x := by
  classical
  exact mem_filter

theorem cheaper_disjoint (G : Finset α) (c : ℕ → α → ℝ) (x : α) (h : j < k) :
    Disjoint (cheaper G c x j) (cheaper G c x k) := by
  refine disjoint_left.mpr fun z hj hk => ?_
  exact (mem_cheaper.mp hj).2.2.ne ((mem_cheaper.mp hk).2.1 j h)

variable [Fintype α] [DecidableEq α]

/-- This also rules out spending capacity on the reference point. -/
theorem objective_blocks (hx : x ∈ G) (c : ℕ → α → ℝ) (r : ℕ) :
    Blocks (univ.erase x) Gᶜ (cheaper G c x) r where
  bad := by
    intro z hz
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    exact fun heq => (mem_compl.mp hz) (heq.symm ▸ hx)
  later := by
    intro j _ z hz
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    exact fun heq => (mem_cheaper.mp hz).2.2.ne (congrArg (c j) heq)
  separate := by
    intro j _
    exact disjoint_left.mpr fun z hz h => (mem_compl.mp hz) (mem_cheaper.mp h).1
  unique := by
    intro j _ k _ hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact cheaper_disjoint G c x h
    · exact (cheaper_disjoint G c x h).symm

/-- The only link needed to interpret a packing's objective as the manuscript's
coefficient sum. A single vector realizes all the listed masses. -/
structure Records (G : Finset α) (c : ℕ → α → ℝ) (r : ℕ) (x : α) (u : α → ℝ) : Prop where
  initial : c 0 x = ∑ z ∈ Gᶜ, u z
  next : ∀ j < r, c (j + 1) x = ∑ z ∈ cheaper G c x j, u z

def V (c : ℕ → α → ℝ) (r : ℕ) (ε : ℝ) (x : α) : ℝ :=
  ∑ j ∈ range (r + 1), c j x * levels ε j

theorem Records.value_eq {u : α → ℝ} (m : Records G c r x u) (ε : ℝ) :
    V c r ε x = value Gᶜ (cheaper G c x) r u (levels ε) := by
  rw [V, value, sum_range_succ', add_comm, m.initial]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj => by rw [m.next j (mem_range.mp hj)])

end Objectives

section Component

variable [Fintype ι] [DecidableEq ι]
  {s x : ι → Bool} {G : Finset (ι → Bool)} {u : (ι → Bool) → ℝ}
  {c : ℕ → (ι → Bool) → ℝ} {w t : ι → ℝ} {r : ℕ} {ε : ℝ}

theorem cube_supports (x : ι → Bool) :
    ∀ z ∈ univ.erase x, (diff x z).Nonempty :=
  fun _ hz => diff_nonempty (mem_erase.mp hz).1

/-- Equation (3), with the log certificate derived from the actual product
kernel and the layer partition derived from the first strict comparison. -/
theorem equation_three (p : Packing (univ.erase x) (diff x) w u)
    (hx : x ∈ G) (m : Records G c r x u) (ht : ∀ i, 0 ≤ t i) (he : 0 < ε)
    (s : ι → Bool) :
    V c r ε x - cost w t ≤ c 0 x * slack (K s t) Gᶜ ε x +
      deficits (cheaper G c x) r u (levels ε) (distance (diff x) t) := by
  rw [m.value_eq, m.initial]
  exact p.scalar (objective_blocks hx c r) ht fun _ hz => certificate_distance ht he s x hz

theorem component_positive_part (p : Packing (univ.erase x) (diff x) w u)
    (hx : x ∈ G) (m : Records G c r x u) (ht : ∀ i, 0 ≤ t i) (he : 0 < ε)
    (s : ι → Bool) :
    max (V c r ε x - cost w t) 0 ≤ c 0 x * slack (K s t) Gᶜ ε x +
      deficits (cheaper G c x) r u (levels ε) (distance (diff x) t) := by
  rw [m.value_eq, m.initial]
  exact p.positive_part (objective_blocks hx c r) ht
    (slack_nonneg (K_pos s t x) (K_le_one s t x) _ _) fun _ hz => certificate_distance ht he s x hz

/-- Either charge directly or exhibit a largest positive supported deficit. -/
theorem component_alternative (p : Packing (univ.erase x) (diff x) w u)
    (hx : x ∈ G) (m : Records G c r x u) (ht : ∀ i, 0 ≤ t i) (he : 0 < ε)
    (s : ι → Bool) :
    let H := max (V c r ε x - cost w t) 0
    H ≤ 2 * c 0 x * slack (K s t) Gᶜ ε x ∨
      ∃ j z, Largest (cheaper G c x) r u (levels ε) (distance (diff x) t) j z ∧
        H ≤ 2 * (∑ i, w i) * (levels ε (j + 1) - distance (diff x) t z) := by
  rw [m.value_eq, m.initial]
  exact p.alternative (objective_blocks hx c r) (cube_supports x) ht
    (slack_nonneg (K_pos s t x) (K_le_one s t x) _ _) fun _ hz => certificate_distance ht he s x hz

end Component

/-!
## A two-coordinate stress test

The mass of a later objective alone does not determine its correction in (3).
We will keep every recorded coefficient fixed and replace just the weights
in that correction by a feasible vector with the same later mass.
-/
namespace SplitWeights

abbrev Point := Bool → Bool

def x : Point := fun _ => false
def bad : Point := fun i => i
def y : Point := fun i => !i
def z : Point := fun _ => true
def good : Finset Point := ({bad} : Finset Point)ᶜ
def w (i : Bool) : ℝ := if i then 2 else 1
def prices (a : ℝ) (i : Bool) : ℝ := if i then a else 0

def c (j : ℕ) (v : Point) : ℝ :=
  if j = 0 then (if v = x then 2 else 1) else (if j = 1 ∧ v = x then 1 else 0)

def joint (v : Point) : ℝ := if v = bad then 2 else if v = y then 1 else 0
def other (v : Point) : ℝ := if v = z then 1 else 0

private theorem columns : univ.erase x = {bad, y, z} := by
  ext v
  have hv : v = x ∨ v = bad ∨ v = y ∨ v = z := by
    cases ha : v false <;> cases hb : v true
    · left; funext i; cases i <;> assumption
    · right; left; funext i; cases i <;> assumption
    · right; right; left; funext i; cases i <;> assumption
    · right; right; right; funext i; cases i <;> assumption
  rcases hv with rfl | rfl | rfl | rfl <;> decide

private theorem x_good : x ∈ good := by decide

private theorem later : cheaper good c x 0 = {y, z} := by
  ext v
  constructor
  · intro h
    have hm := (objective_blocks x_good c 1).later 0 zero_lt_one h
    rw [columns] at hm
    rcases mem_insert.mp hm with he | hv
    · exact False.elim ((mem_compl.mp (mem_cheaper.mp h).1) (mem_singleton.mpr he))
    · exact hv
  · intro h
    simp only [mem_insert, mem_singleton] at h
    have hgood : v ∈ good := by rcases h with rfl | rfl <;> decide
    have hne : v ≠ x := by rcases h with rfl | rfl <;> decide
    exact mem_cheaper.mpr ⟨hgood, by simp, by simp [c, hne, one_lt_two]⟩

private theorem row_load (v : Point → ℝ) (i : Bool) :
    (∑ q ∈ univ.erase x, if i ∈ diff x q then v q else 0) =
      (if i then v bad else v y) + v z := by
  have hby : bad ≠ y := by decide
  have hbz : bad ≠ z := by decide
  have hyz : y ≠ z := by decide
  rw [columns]
  cases i <;> simp [hby, hbz, hyz, diff, x, show bad false = false from rfl,
    show bad true = true from rfl, show y false = true from rfl, show y true = false from rfl,
    show z false = true from rfl, show z true = true from rfl]

private theorem feasible :
    Packing (univ.erase x) (diff x) w joint ∧ Packing (univ.erase x) (diff x) w other := by
  have hby : bad ≠ y := by decide
  have hbz : bad ≠ z := by decide
  have hyz : y ≠ z := by decide
  constructor
  · constructor
    · intro v _
      unfold joint
      split
      · exact zero_le_two
      split <;> simp
    · intro i
      rw [row_load]
      cases i <;> simp [hby.symm, hbz.symm, hyz.symm, joint, w]
  · constructor
    · intro v _
      unfold other
      split <;> simp
    · intro i
      rw [row_load]
      cases i <;> simp [hbz, hyz, other, w, one_le_two]

/-- The two recorded masses are upper bounds even when optimized separately
at x. The joint vector attains both. The other vector loses the first one. -/
theorem objective_bounds {v : Point → ℝ} (p : Packing (univ.erase x) (diff x) w v) :
    (∑ q ∈ goodᶜ, v q) ≤ c 0 x ∧ (∑ q ∈ cheaper good c x 0, v q) ≤ c 1 x ∧
      (∑ q ∈ goodᶜ, other q) < c 0 x := by
  have ht := p.capacity true
  have hf := p.capacity false
  rw [row_load] at ht hf
  have hz := p.nonneg z (by decide)
  have hyz : y ≠ z := by decide
  have hbz : bad ≠ z := by decide
  rw [later]
  simp [good, c, hyz, other, hbz, hbz.symm, zero_lt_two]
  exact ⟨(le_add_of_nonneg_right hz).trans ht, hf⟩

private theorem masses : Records good c 1 x joint ∧
    c 1 x = ∑ v ∈ cheaper good c x 0, other v := by
  have hne : y ≠ z := by decide
  have hy : y ≠ bad := by decide
  have hz : z ≠ bad := by decide
  constructor
  · constructor
    · simp [good, c, joint]
    · intro j hj
      have h : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
      rw [h, later]
      simp [c, joint, hy, hz, hne, hne.symm]
  · rw [later]
    simp [c, other, hne]

private theorem slack_bound {a : ℝ} (ha : 0 ≤ a) :
    slack (K x (prices a)) goodᶜ (Real.exp (-a)) x ≤ 3 := by
  have hdx : distance (diff x) (prices a) x = 0 := by simp [distance, diff]
  have hdb : distance (diff x) (prices a) bad = a := by
    simp [distance, diff, sum_filter, Fintype.sum_bool, prices, x, bad]
  have heq : normalizer (prices a) = (1 + Real.exp (-a)) * 2 := by
    simp [normalizer, Fintype.prod_bool, prices, one_add_one_eq_two]
  have hlo : 1 ≤ normalizer (prices a) := by
    rw [heq]
    linarith only [Real.exp_pos (-a)]
  have hhi : normalizer (prices a) ≤ 4 := by
    rw [heq]
    have h := Real.exp_le_exp.mpr (neg_nonpos.mpr ha)
    rw [Real.exp_zero] at h
    linarith only [h]
  have hle : K x (prices a) bad ≤ Real.exp (-a) := by
    rw [K, hdb]
    exact div_le_self (Real.exp_pos _).le hlo
  have hp : penalty (K x (prices a)) goodᶜ (Real.exp (-a)) = 0 := by
    have hlog := Real.log_nonpos
      (div_nonneg (K_pos x (prices a) bad).le (Real.exp_pos (-a)).le)
      ((div_le_one (Real.exp_pos (-a))).mpr hle)
    simp [penalty, good, max_eq_right hlog]
  rw [slack, hp, K, hdx, neg_zero, Real.exp_zero, Real.log_div one_ne_zero
    (normalizer_pos _).ne', Real.log_one, zero_sub, zero_sub, neg_neg]
  linarith only [Real.log_le_sub_one_of_pos (normalizer_pos (prices a)), hhi]

/-- Even with the correct later mass, substituting another feasible vector
only in the deficit sum can make the asserted upper bound strictly false.
The parameter `a` is level zero, and the reference point is the center. -/
theorem split_fails {a : ℝ} (ha : 0 < a) (hlog : 6 < Real.log a) :
    let ε := Real.exp (-a)
    let t := prices a
    x ∈ good ∧ 0 < ε ∧ (∀ i, 0 ≤ t i) ∧
    Packing (univ.erase x) (diff x) w joint ∧ Records good c 1 x joint ∧
    Packing (univ.erase x) (diff x) w other ∧ (c 1 x = ∑ v ∈ cheaper good c x 0, other v) ∧
    c 0 x * slack (K x t) goodᶜ ε x + deficits (cheaper good c x) 1 other (levels ε)
      (distance (diff x) t) < V c 1 ε x - cost w t := by
  intro ε t
  refine ⟨x_good, Real.exp_pos _, ?_, feasible.1, masses.1, feasible.2, masses.2, ?_⟩
  · intro i
    cases i <;> simp [t, prices, ha.le]
  have h0 : levels ε 0 = a := by
    rw [levels, Real.log_div one_ne_zero (Real.exp_pos _).ne', Real.log_one, Real.log_exp,
      zero_sub, neg_neg]
  have h1 : levels ε 1 = Real.log a := by rw [levels, h0]
  have hdz : distance (diff x) t z = a := by
    simp [distance, diff, sum_filter, Fintype.sum_bool, t, prices, x, z]
  have hn : y ≠ z := by decide
  have hsmall : Real.log a - a ≤ 0 := by linarith only [Real.log_le_sub_one_of_pos ha]
  have hzero : deficits (cheaper good c x) 1 other (levels ε) (distance (diff x) t) = 0 := by
    simp [deficits, sum_range_succ, later, hn, other, hdz, h1, max_eq_right hsmall]
  have hV : V c 1 ε x = 2 * a + Real.log a := by simp [V, sum_range_succ, c, h0, h1]
  have hT : cost w t = 2 * a := by simp [cost, Fintype.sum_bool, w, t, prices]
  rw [hzero, hV, hT, show c 0 x = 2 by simp [c]]
  have hd : slack (K x t) goodᶜ ε x ≤ 3 := slack_bound ha.le
  linarith only [hd, hlog]

theorem split_parameter : 0 < Real.exp 7 ∧ 6 < Real.log (Real.exp 7) := by
  rw [Real.log_exp]
  exact ⟨Real.exp_pos _, by norm_num⟩

end SplitWeights

end VanishDual

#print axioms VanishDual.sum_distance_eq
#print axioms VanishDual.Packing.payment_le
#print axioms VanishDual.Packing.mass_le
#print axioms VanishDual.Packing.weak_duality
#print axioms VanishDual.Packing.scalar
#print axioms VanishDual.Packing.positive_part
#print axioms VanishDual.weighted_maximum
#print axioms VanishDual.Packing.alternative
#print axioms VanishDual.K_sum
#print axioms VanishDual.log_ratio_eq
#print axioms VanishDual.log_ratio_le
#print axioms VanishDual.K_lower
#print axioms VanishDual.penalty_le
#print axioms VanishDual.certificate_distance
#print axioms VanishDual.objective_blocks
#print axioms VanishDual.equation_three
#print axioms VanishDual.component_positive_part
#print axioms VanishDual.component_alternative
#print axioms VanishDual.SplitWeights.objective_bounds
#print axioms VanishDual.SplitWeights.split_fails
#print axioms VanishDual.SplitWeights.split_parameter
