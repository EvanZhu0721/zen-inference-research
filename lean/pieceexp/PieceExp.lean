import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite exponential pieces for Chapter 6

Fix one output. Indices are score terms, not addresses. The empty subset
supplies the public constant. We remove it and the selected linear parts
before grouping or taking maxima. All sums here are finite.
-/

open Finset
open Real (exp)

noncomputable section
namespace PieceExp

variable {ι : Type*} {J D B : Finset ι} {z w c : ι → ℝ}

/-- Weight of the subset of factors in which we selected the increment. -/
def term (z : ι → ℝ) (B : Finset ι) : ℝ :=
  ∏ j ∈ B, (exp (z j) - 1)

theorem expand (J : Finset ι) (z : ι → ℝ) :
    exp (∑ j ∈ J, z j) = ∑ B ∈ J.powerset, term z B := by
  classical
  rw [Real.exp_sum]
  simpa [term] using Finset.prod_add (fun j => exp (z j) - 1) (fun _ => (1 : ℝ)) J

/-- The tangent error of exp increases on the nonnegative half-line. -/
theorem tangent_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ exp x - 1 - x ∧ exp x - 1 - x ≤ exp y - 1 - y := by
  have h : 1 ≤ exp x := by linarith [Real.add_one_le_exp x]
  have step : y - x ≤ exp (y - x) - 1 := by
    linarith [Real.add_one_le_exp (y - x)]
  have hmul := mul_le_mul_of_nonneg_right h ((sub_nonneg.mpr hxy).trans step)
  rw [one_mul, mul_sub, ← Real.exp_add, add_sub_cancel, mul_one] at hmul
  constructor <;> linarith [Real.add_one_le_exp x]

variable [DecidableEq ι]

/-- Residual weight. Only a designated singleton loses a linear term. -/
def piece (D : Finset ι) (z : ι → ℝ) (B : Finset ι) : ℝ :=
  term z B - (if B = ∅ then 1 else 0) -
    ∑ j ∈ D, if B = {j} then z j else 0

@[simp] theorem piece_empty (D : Finset ι) (z : ι → ℝ) : piece D z ∅ = 0 := by
  simp [piece, term]
  exact sum_eq_zero fun j _ => if_neg (Ne.symm (singleton_ne_empty j))

theorem piece_single (z : ι → ℝ) {j : ι} (hj : j ∈ D) :
    piece D z {j} = exp (z j) - 1 - z j := by
  simp [piece, term, hj]

theorem piece_other (D : Finset ι) (z : ι → ℝ) (hne : B ≠ ∅)
    (h : ∀ j ∈ D, B ≠ {j}) : piece D z B = term z B := by
  unfold piece
  rw [if_neg hne, sum_eq_zero (fun j hj => if_neg (h j hj)), sub_zero, sub_zero]

/-- Local hypotheses suffice. No assumption is made on indices outside B. -/
theorem piece_bounds (D : Finset ι) (hz : ∀ j ∈ B, 0 ≤ z j)
    (hzw : ∀ j ∈ B, z j ≤ w j) :
    0 ≤ piece D z B ∧ piece D z B ≤ piece D w B := by
  by_cases he : B = ∅
  · simp [he]
  by_cases hs : ∃ j ∈ D, B = {j}
  · obtain ⟨j, hj, rfl⟩ := hs
    rw [piece_single z hj, piece_single w hj]
    exact tangent_bounds (hz j (mem_singleton_self j)) (hzw j (mem_singleton_self j))
  have ho : ∀ j ∈ D, B ≠ {j} := fun j hj h => hs ⟨j, hj, h⟩
  rw [piece_other D z he ho, piece_other D w he ho]
  have hn : ∀ j ∈ B, 0 ≤ exp (z j) - 1 := by
    intro j hj
    linarith [hz j hj, Real.add_one_le_exp (z j)]
  exact ⟨prod_nonneg hn, prod_le_prod hn
    (fun j hj => sub_le_sub_right (Real.exp_le_exp.mpr (hzw j hj)) _)⟩

/-- Only the scores in B affect this piece. -/
theorem piece_congr (D : Finset ι) (h : ∀ j ∈ B, z j = w j) :
    piece D z B = piece D w B := by
  unfold piece term
  rw [prod_congr (s₁ := B) (s₂ := B) rfl
    (fun j hj => congrArg (fun x => exp x - 1) (h j hj))]
  congr 1
  refine sum_congr rfl ?_
  intro j _
  by_cases he : B = {j}
  · rw [if_pos he, if_pos he, h j (by simp [he])]
  · rw [if_neg he, if_neg he]

/-- A test function accounts for the constant and singleton withdrawals exactly. -/
theorem weighted_split (hD : D ⊆ J) (z : ι → ℝ) (f : Finset ι → ℝ) :
    ∑ B ∈ J.powerset, f B * piece D z B =
      (∑ B ∈ J.powerset, f B * term z B) - f ∅ - ∑ j ∈ D, f {j} * z j := by
  simp only [piece, mul_sub, sum_sub_distrib, mul_sum, mul_ite, mul_zero, mul_one]
  rw [sum_ite_eq', if_pos (mem_powerset.mpr (empty_subset J)), sum_comm (s := J.powerset)
    (t := D)]
  congr 1
  refine sum_congr rfl ?_
  intro j hj
  rw [sum_ite_eq', if_pos (mem_powerset.mpr (singleton_subset_iff.mpr (hD hj)))]

theorem split_exp (hD : D ⊆ J) (z : ι → ℝ) :
    exp (∑ j ∈ J, z j) =
      1 + (∑ j ∈ D, z j) + ∑ B ∈ J.powerset, piece D z B := by
  have h := weighted_split hD z (fun _ => 1)
  simp only [one_mul, ← expand] at h
  linarith

/-- Omit every index satisfying P to compute the mass missing them all.
This covers both a marked factor and a marked address. -/
theorem marked_any (J : Finset ι) (w : ι → ℝ) (P : ι → Prop) [DecidablePred P] :
    ∑ B ∈ J.powerset, (if ∃ j ∈ B, P j then term w B else 0) =
      exp (∑ j ∈ J, w j) * (1 - exp (-(∑ j ∈ J.filter P, w j))) := by
  have omit : J.powerset.filter (fun B => ¬ ∃ j ∈ B, P j) =
      (J.filter (fun j => ¬ P j)).powerset := by
    ext B
    rw [mem_filter, mem_powerset, mem_powerset]
    constructor
    · rintro ⟨hsub, hn⟩ j hj
      exact mem_filter.mpr ⟨hsub hj, fun hp => hn ⟨j, hj, hp⟩⟩
    · intro hsub
      exact ⟨fun _ hj => (mem_filter.mp (hsub hj)).1,
        fun ⟨_, hj, hp⟩ => (mem_filter.mp (hsub hj)).2 hp⟩
  have h := sum_filter_add_sum_filter_not J.powerset (fun B => ∃ j ∈ B, P j) (term w)
  rw [omit, ← expand, ← expand, sum_filter] at h
  have sub : ∑ j ∈ J.filter (fun j => ¬ P j), w j =
      (∑ j ∈ J, w j) + -(∑ j ∈ J.filter P, w j) := by
    linarith only [sum_filter_add_sum_filter_not J P w]
  rw [sub, Real.exp_add] at h
  rw [mul_sub, mul_one]
  exact eq_sub_of_add_eq h

theorem marked {j : ι} (hj : j ∈ J) (w : ι → ℝ) :
    ∑ B ∈ J.powerset, (if j ∈ B then term w B else 0) =
      exp (∑ i ∈ J, w i) * (1 - exp (-w j)) := by
  have he : J.filter (fun i => i = j) = {j} := by
    ext i
    simp only [mem_filter, mem_singleton]
    exact ⟨And.right, fun h => ⟨h.symm ▸ hj, h⟩⟩
  simpa only [exists_eq_right, he, sum_singleton] using marked_any J w (fun i => i = j)

/-- The exact bill charges each selected index once, even if supports overlap. -/
theorem price_exact (hD : D ⊆ J) (w c : ι → ℝ) :
    ∑ B ∈ J.powerset, (∑ j ∈ B, c j) * piece D w B =
      exp (∑ j ∈ J, w j) * (∑ j ∈ J, c j * (1 - exp (-w j))) -
        ∑ j ∈ D, c j * w j := by
  rw [weighted_split hD]
  simp only [sum_empty, sub_zero, sum_singleton]
  congr 1
  calc
    _ = ∑ B ∈ J.powerset, ∑ j ∈ J, c j * (if j ∈ B then term w B else 0) := by
      refine sum_congr rfl ?_
      intro B hB
      rw [sum_mul]
      have he : J.filter (fun j => j ∈ B) = B := by
        ext j
        exact mem_filter.trans ⟨And.right, fun hj => ⟨mem_powerset.mp hB hj, hj⟩⟩
      simp only [mul_ite, mul_zero, ← sum_filter, he]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl ?_
      intro j hj
      rw [← mul_sum, marked hj]
      ring

/-- The analytic relaxation loses the saving from repeated powers of one factor. -/
theorem price_relax (hD : D ⊆ J) (hc : ∀ j ∈ J, 0 ≤ c j) (w : ι → ℝ) :
    exp (∑ j ∈ J, w j) * (∑ j ∈ J, c j * (1 - exp (-w j))) -
        (∑ j ∈ D, c j * w j) ≤
      (exp (∑ j ∈ J, w j) - 1) * (∑ j ∈ D, c j * w j) +
        exp (∑ j ∈ J, w j) * (∑ j ∈ J \ D, c j * w j) := by
  have h : ∑ j ∈ J, c j * (1 - exp (-w j)) ≤ ∑ j ∈ J, c j * w j := by
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hc j hj)
    linarith [Real.add_one_le_exp (-w j)]
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (∑ j ∈ J, w j)).le
  rw [sum_sdiff_eq_sub hD]
  linarith

/-- A cheaper subset tariff can be substituted only on the inequality side. -/
theorem price_cap (hD : D ⊆ J) (hw : ∀ j ∈ J, 0 ≤ w j) (p : Finset ι → ℝ)
    (hp : ∀ B ∈ J.powerset, p B ≤ ∑ j ∈ B, c j) :
    ∑ B ∈ J.powerset, p B * piece D w B ≤
      exp (∑ j ∈ J, w j) * (∑ j ∈ J, c j * (1 - exp (-w j))) -
        ∑ j ∈ D, c j * w j := by
  rw [← price_exact hD]
  refine sum_le_sum fun B hB => mul_le_mul_of_nonneg_right (hp B hB) ?_
  exact (piece_bounds D (fun j hj => hw j (mem_powerset.mp hB hj)) (w := w)
    (fun _ _ => le_rfl)).1

section Groups

variable {κ : Type*} [DecidableEq κ]

/-- Group by any key, typically the union of the selected supports. -/
def grouped (J D : Finset ι) (key : Finset ι → κ) (z : ι → ℝ) (s : κ) : ℝ :=
  ∑ B ∈ J.powerset.filter (fun B => key B = s), piece D z B

theorem grouped_weighted (J D : Finset ι) (key : Finset ι → κ) (z : ι → ℝ)
    (p : κ → ℝ) :
    ∑ s ∈ J.powerset.image key, p s * grouped J D key z s =
      ∑ B ∈ J.powerset, p (key B) * piece D z B := by
  have hm : ∀ B ∈ J.powerset, key B ∈ J.powerset.image key :=
    fun _ hB => mem_image_of_mem key hB
  rw [← sum_fiberwise_of_maps_to hm (fun B => p (key B) * piece D z B)]
  refine sum_congr rfl fun s _ => ?_
  rw [grouped, mul_sum]
  refine sum_congr rfl fun B hB => ?_
  rw [(mem_filter.mp hB).2]

theorem grouped_split (hD : D ⊆ J) (key : Finset ι → κ) (z : ι → ℝ) :
    exp (∑ j ∈ J, z j) = 1 + (∑ j ∈ D, z j) +
      ∑ s ∈ J.powerset.image key, grouped J D key z s := by
  have h := grouped_weighted J D key z (fun _ => 1)
  simp only [one_mul] at h
  rw [h, split_exp hD]

theorem grouped_bounds (D : Finset ι) (key : Finset ι → κ) (s : κ)
    (hz : ∀ j ∈ J, 0 ≤ z j) (hzw : ∀ j ∈ J, z j ≤ w j) :
    0 ≤ grouped J D key z s ∧ grouped J D key z s ≤ grouped J D key w s := by
  have localBound : ∀ B ∈ J.powerset.filter (fun B => key B = s),
      0 ≤ piece D z B ∧ piece D z B ≤ piece D w B := by
    intro B hB
    have hsub := mem_powerset.mp (mem_filter.mp hB).1
    exact piece_bounds D (fun j hj => hz j (hsub hj)) (fun j hj => hzw j (hsub hj))
  exact ⟨sum_nonneg fun B hB => (localBound B hB).1,
    sum_le_sum fun B hB => (localBound B hB).2⟩

/-- Scaled pointwise cover of a shifted exponential. No normalization or
choice of a maximizing input is needed for this identity. -/
theorem cover (hD : D ⊆ J) (key : Finset ι → κ) {q : ℝ} (a : ℝ) (hq : 0 ≤ q)
    (hz : ∀ j ∈ J, 0 ≤ z j) (hzw : ∀ j ∈ J, z j ≤ w j) :
    let r := q * exp (-a)
    q * exp (-a + ∑ j ∈ J, z j) =
      r + (∑ j ∈ D, r * z j) + (∑ s ∈ J.powerset.image key, r * grouped J D key z s) ∧
    0 ≤ r ∧ (∀ j ∈ D, 0 ≤ r * z j) ∧
    ∀ s, 0 ≤ r * grouped J D key z s ∧
      r * grouped J D key z s ≤ r * grouped J D key w s := by
  have hr := mul_nonneg hq (Real.exp_pos (-a)).le
  refine ⟨?_, hr, fun j hj => mul_nonneg hr (hz j (hD hj)), fun s => ?_⟩
  · rw [Real.exp_add, ← mul_assoc, grouped_split hD key, mul_add, mul_add, mul_one,
      mul_sum, mul_sum]
  · have hs := grouped_bounds D key s hz hzw
    exact ⟨mul_nonneg hr hs.1, mul_le_mul_of_nonneg_left hs.2 hr⟩

theorem grouped_price (hD : D ⊆ J) (hw : ∀ j ∈ J, 0 ≤ w j)
    (key : Finset ι → κ) (p : κ → ℝ)
    (hp : ∀ B ∈ J.powerset, p (key B) ≤ ∑ j ∈ B, c j) :
    ∑ s ∈ J.powerset.image key, p s * grouped J D key w s ≤
      exp (∑ j ∈ J, w j) * (∑ j ∈ J, c j * (1 - exp (-w j))) -
        ∑ j ∈ D, c j * w j := by
  rw [grouped_weighted]
  exact price_cap hD hw (fun B => p (key B)) hp

variable {ξ υ : Type*} {X : Finset ξ} {Y : Finset υ}
  {r : υ → ℝ} {Z : υ → ξ → ι → ℝ} {W : υ → ι → ℝ}

/-- One maximum for each key, taken *after* summing over subsets and outputs.
The same input must be used at every output inside this maximum. -/
def groupMass (J D : Finset ι) (key : Finset ι → κ) (hX : X.Nonempty)
    (Y : Finset υ) (r : υ → ℝ) (Z : υ → ξ → ι → ℝ) (s : κ) : ℝ :=
  X.sup' hX fun x => ∑ y ∈ Y, r y * grouped J D key (Z y x) s

theorem groupMass_bounds (D : Finset ι) (key : Finset ι → κ) (hX : X.Nonempty)
    (hr : ∀ y ∈ Y, 0 ≤ r y)
    (hz : ∀ y ∈ Y, ∀ x ∈ X, ∀ j ∈ J, 0 ≤ Z y x j)
    (hzw : ∀ y ∈ Y, ∀ x ∈ X, ∀ j ∈ J, Z y x j ≤ W y j) (s : κ) :
    0 ≤ groupMass J D key hX Y r Z s ∧
      groupMass J D key hX Y r Z s ≤ ∑ y ∈ Y, r y * grouped J D key (W y) s := by
  unfold groupMass
  constructor
  · obtain ⟨x, hx⟩ := hX
    refine le_trans ?_ (le_sup' _ hx)
    exact sum_nonneg fun y hy => mul_nonneg (hr y hy)
      (grouped_bounds D key s (hz y hy x hx) (hzw y hy x hx)).1
  · refine sup'_le hX _ fun x hx => sum_le_sum fun y hy => ?_
    exact mul_le_mul_of_nonneg_left
      (grouped_bounds D key s (hz y hy x hx) (hzw y hy x hx)).2 (hr y hy)

/-- A common comparison for union prices and additive prices. The envelope
is summed over outputs after bounding each maximum. -/
theorem groupMass_envelope (D : Finset ι) (key : Finset ι → κ) (hX : X.Nonempty)
    (hr : ∀ y ∈ Y, 0 ≤ r y)
    (hz : ∀ y ∈ Y, ∀ x ∈ X, ∀ j ∈ J, 0 ≤ Z y x j)
    (hzw : ∀ y ∈ Y, ∀ x ∈ X, ∀ j ∈ J, Z y x j ≤ W y j)
    (p : κ → ℝ) (hn : ∀ s, 0 ≤ p s) :
    ∑ s ∈ J.powerset.image key, p s * groupMass J D key hX Y r Z s ≤
      ∑ y ∈ Y, r y * ∑ s ∈ J.powerset.image key, p s * grouped J D key (W y) s := by
  calc
    _ ≤ ∑ s ∈ J.powerset.image key, p s *
        ∑ y ∈ Y, r y * grouped J D key (W y) s := by
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (groupMass_bounds D key hX hr hz hzw s).2 (hn s)
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- A grouped finite wheel pays at most the additive envelope. -/
theorem groupMass_price (hD : D ⊆ J) (key : Finset ι → κ) (hX : X.Nonempty)
    (hr : ∀ y ∈ Y, 0 ≤ r y)
    (hz : ∀ y ∈ Y, ∀ x ∈ X, ∀ j ∈ J, 0 ≤ Z y x j)
    (hzw : ∀ y ∈ Y, ∀ x ∈ X, ∀ j ∈ J, Z y x j ≤ W y j)
    (p : κ → ℝ) (hn : ∀ s, 0 ≤ p s)
    (hp : ∀ B ∈ J.powerset, p (key B) ≤ ∑ j ∈ B, c j) :
    ∑ s ∈ J.powerset.image key, p s * groupMass J D key hX Y r Z s ≤
      ∑ y ∈ Y, r y * (exp (∑ j ∈ J, W y j) *
        (∑ j ∈ J, c j * (1 - exp (-W y j))) - ∑ j ∈ D, c j * W y j) := by
  refine le_trans (groupMass_envelope D key hX hr hz hzw p hn) ?_
  obtain ⟨x, hx⟩ := hX
  refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (hr y hy)
  exact grouped_price hD
    (fun j hj => (hz y hy x hx j hj).trans (hzw y hy x hx j hj)) key p hp

end Groups

section Addresses

variable {α : Type*} [DecidableEq α]

/-- A group is addressed by its union, including the possible empty union. -/
def support (S : ι → Finset α) (B : Finset ι) : Finset α := B.biUnion S

def hits (A s : Finset α) : ℝ := (s ∩ A).card

theorem hits_singleton (A : Finset α) (i : α) :
    hits A {i} = if i ∈ A then 1 else 0 := by
  by_cases hi : i ∈ A
  · rw [hits, inter_eq_left.mpr (singleton_subset_iff.mpr hi), if_pos hi]
    simp
  · have he : ({i} : Finset α) ∩ A = ∅ := by
      ext j
      simp only [mem_inter, mem_singleton, not_mem_empty, iff_false]
      rintro ⟨rfl, hj⟩
      exact hi hj
    simp [hits, he, hi]

theorem hits_le (A : Finset α) (S : ι → Finset α) (B : Finset ι) :
    hits A (support S B) ≤ ∑ j ∈ B, hits A (S j) := by
  unfold hits support
  rw [biUnion_inter, ← Nat.cast_sum, Nat.cast_le]
  exact card_biUnion_le

/-- Scores may use different types of private data at different addresses. -/
theorem grouped_local {τ : α → Type*} (S : ι → Finset α) (D : Finset ι)
    (u : ((i : α) → τ i) → ι → ℝ)
    (hu : ∀ j ∈ J, ∀ x x', (∀ i ∈ S j, x i = x' i) → u x j = u x' j)
    {s : Finset α} {x x' : (i : α) → τ i} (he : ∀ i ∈ s, x i = x' i) :
    grouped J D (support S) (u x) s = grouped J D (support S) (u x') s := by
  refine sum_congr rfl fun B hB => piece_congr D ?_
  obtain ⟨hsub, hkey⟩ := mem_filter.mp hB
  intro j hj
  refine hu j (mem_powerset.mp hsub hj) x x' fun i hi => he i ?_
  rw [← hkey]
  exact mem_biUnion.mpr ⟨j, hj, hi⟩

/-- Exact union envelope. The exponential discount is applied to the total
width at each address, so even overlapping supports need no subset enumeration
to evaluate this bill. This is still an envelope before input maxima. -/
theorem union_exact (hD : D ⊆ J) (w : ι → ℝ) (A : Finset α) (S : ι → Finset α) :
    ∑ s ∈ J.powerset.image (support S), hits A s * grouped J D (support S) w s =
      exp (∑ j ∈ J, w j) *
        (∑ i ∈ A, (1 - exp (-(∑ j ∈ J.filter (fun j => i ∈ S j), w j)))) -
        ∑ j ∈ D, hits A (S j) * w j := by
  have he : hits A (support S ∅) = 0 := by simp [support, hits]
  have hs : ∀ j, support S {j} = S j := fun j => by simp [support]
  rw [grouped_weighted, weighted_split hD]
  simp only [he, hs, sub_zero]
  congr 1
  calc
    _ = ∑ B ∈ J.powerset, ∑ i ∈ A, (if ∃ j ∈ B, i ∈ S j then term w B else 0) := by
      refine sum_congr rfl fun B _ => ?_
      have h : A.filter (fun i => ∃ j ∈ B, i ∈ S j) = support S B ∩ A := by
        ext i
        simp only [support, mem_filter, mem_inter, mem_biUnion, and_comm]
      rw [← sum_filter, h, sum_const, nsmul_eq_mul, hits]
    _ = _ := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun i _ => marked_any J w (fun j => i ∈ S j)

/-- Strict obstruction to calling the additive bill the union price.
Two distinct positive-width factors share a charged address. Even if both
are designated, the two-element subset retains its full product. -/
theorem overlap_strict (hD : D ⊆ J) (hw : ∀ j ∈ J, 0 ≤ w j)
    (A : Finset α) (S : ι → Finset α) {i k : ι} (hi : i ∈ J) (hk : k ∈ J)
    (hne : i ≠ k) (hwi : 0 < w i) (hwk : 0 < w k)
    (hover : ((S i ∩ A) ∩ (S k ∩ A)).Nonempty) :
    ∑ s ∈ J.powerset.image (support S), hits A s * grouped J D (support S) w s <
      exp (∑ j ∈ J, w j) * (∑ j ∈ J, hits A (S j) * (1 - exp (-w j))) -
        ∑ j ∈ D, hits A (S j) * w j := by
  rw [grouped_weighted, ← price_exact hD w (fun j => hits A (S j))]
  refine sum_lt_sum ?_ ?_
  · intro B hB
    exact mul_le_mul_of_nonneg_right (hits_le A S B)
      (piece_bounds D (fun j hj => hw j (mem_powerset.mp hB hj)) (w := w)
        (fun _ _ => le_rfl)).1
  refine ⟨{i, k}, mem_powerset.mpr (insert_subset hi (singleton_subset_iff.mpr hk)),
    mul_lt_mul_of_pos_right ?_ ?_⟩
  · unfold hits support
    rw [biUnion_inter, biUnion_insert, singleton_biUnion, ← Nat.cast_sum, Nat.cast_lt,
      sum_insert (by simp [hne]), sum_singleton, ← card_union_add_card_inter]
    exact Nat.lt_add_of_pos_right (card_pos.mpr hover)
  · have ho : ∀ j ∈ D, ({i, k} : Finset ι) ≠ {j} := by
      intro j _ he
      have h₁ : i = j := mem_singleton.mp (by rw [← he]; simp)
      have h₂ : k = j := mem_singleton.mp (by rw [← he]; simp)
      exact hne (h₁.trans h₂.symm)
    rw [piece_other D w (by simp) ho, term, prod_insert (by simp [hne]), prod_singleton]
    exact mul_pos (by linarith [Real.add_one_le_exp (w i)])
      (by linarith [Real.add_one_le_exp (w k)])

/-- Equation (2), residual part of its upper bound. Widths add to a+b at
each output. Neither endpoint parameter is required to be nonnegative. -/
theorem chapter_bound {ξ υ : Type*} {X : Finset ξ} {Y : Finset υ}
    {q a b : υ → ℝ} {Z : υ → ξ → ι → ℝ} {W : υ → ι → ℝ}
    (hD : D ⊆ J) (A : Finset α) (S : ι → Finset α) (hX : X.Nonempty)
    (hq : ∀ y ∈ Y, 0 ≤ q y)
    (hz : ∀ y ∈ Y, ∀ x ∈ X, ∀ j ∈ J, 0 ≤ Z y x j)
    (hzw : ∀ y ∈ Y, ∀ x ∈ X, ∀ j ∈ J, Z y x j ≤ W y j)
    (hwidth : ∀ y ∈ Y, ∑ j ∈ J, W y j = a y + b y) :
    ∑ s ∈ J.powerset.image (support S),
      hits A s * groupMass J D (support S) hX Y (fun y => q y * exp (-a y)) Z s ≤
    ∑ y ∈ Y, q y * ((exp (b y) - exp (-a y)) * (∑ j ∈ D, hits A (S j) * W y j) +
      exp (b y) * (∑ j ∈ J \ D, hits A (S j) * W y j)) := by
  have hr : ∀ y ∈ Y, 0 ≤ q y * exp (-a y) :=
    fun y hy => mul_nonneg (hq y hy) (Real.exp_pos _).le
  have hn : ∀ s, 0 ≤ hits A s := fun _ => Nat.cast_nonneg _
  refine le_trans (groupMass_price (c := fun j => hits A (S j)) hD (support S) hX
    hr hz hzw (hits A) hn (fun B _ => hits_le A S B)) ?_
  refine sum_le_sum fun y hy => ?_
  have he : exp (-a y) * exp (∑ j ∈ J, W y j) = exp (b y) := by
    rw [← Real.exp_add, hwidth y hy, neg_add_cancel_left]
  refine le_trans (mul_le_mul_of_nonneg_left
    (price_relax (c := fun j => hits A (S j)) hD (fun j _ => hn (S j)) (W y)) (hr y hy)) ?_
  rw [← he]
  exact le_of_eq (by ring)

end Addresses

#print axioms expand
#print axioms tangent_bounds
#print axioms piece_empty
#print axioms piece_single
#print axioms piece_other
#print axioms piece_bounds
#print axioms piece_congr
#print axioms weighted_split
#print axioms split_exp
#print axioms marked_any
#print axioms marked
#print axioms price_exact
#print axioms price_relax
#print axioms price_cap
#print axioms grouped_weighted
#print axioms grouped_split
#print axioms grouped_bounds
#print axioms cover
#print axioms grouped_price
#print axioms groupMass_bounds
#print axioms groupMass_envelope
#print axioms groupMass_price
#print axioms hits_singleton
#print axioms hits_le
#print axioms grouped_local
#print axioms union_exact
#print axioms overlap_strict
#print axioms chapter_bound

end PieceExp
