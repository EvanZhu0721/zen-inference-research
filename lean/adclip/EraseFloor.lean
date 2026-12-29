import MarginalCover
import TailThinning

/-!
# Removing a common answer mass from a one-read allocation

Sections 6–7 of *Should a sampler answer before it reads?*, equation (10).
All bounds start with an arbitrary feasible allocation. The product of the
input alphabets lets us minimize every coordinate term for one answer at once.
-/

open Finset SquareFlow
open PrivateRead.MarginalCover PrivateRead.TailThinning

noncomputable section
namespace PrivateRead.EraseFloor

variable {Q A Y : Type} [Fintype Q] [DecidableEq Q]
  [Fintype A] [Nonempty A] [Fintype Y] [Nonempty Y]
variable {P : (Q → A) → Y → ℝ} {f : Q → A → Y → ℝ} {c : Q → ℝ}

/-- The constant part available at a single coordinate, for one answer. -/
def blockMin (f : Q → A → Y → ℝ) (i : Q) (y : Y) : ℝ :=
  least (fun v => f i v y)

/-- The sum of the constant parts, denoted by ℓ in §6. -/
def ell (f : Q → A → Y → ℝ) (y : Y) : ℝ := ∑ i, blockMin f i y

theorem blockMin_le (f : Q → A → Y → ℝ) (i : Q) (v : A) (y : Y) :
    blockMin f i y ≤ f i v y :=
  least_le (fun w => f i w y) v

theorem blockMin_nonneg (hf : Feasible P f c) (i : Q) (y : Y) :
    0 ≤ blockMin f i y := by
  obtain ⟨v, hv⟩ := least_attained (fun w => f i w y)
  rw [blockMin, hv]
  exact hf.nonneg i v y

/-- The minimizing word may depend on the answer. -/
theorem joint_min (f : Q → A → Y → ℝ) (y : Y) :
    ∃ x : Q → A, (∀ i, blockMin f i y = f i (x i) y) ∧
      ell f y = ∑ i, f i (x i) y := by
  have h (i : Q) : ∃ v, blockMin f i y = f i v y :=
    least_attained (fun v => f i v y)
  let x i := Classical.choose (h i)
  have hx (i : Q) : blockMin f i y = f i (x i) y := Classical.choose_spec (h i)
  exact ⟨x, hx, sum_congr rfl fun i _ => hx i⟩

/-- The additive minimum formula also holds for signed blocks. -/
theorem ell_eq_floor (f : Q → A → Y → ℝ) (y : Y) :
    ell f y = floorMass (fun x y => ∑ i, f i (x i) y) y := by
  apply le_antisymm
  · obtain ⟨z, hz⟩ := least_attained (fun x : Q → A => ∑ i, f i (x i) y)
    rw [floorMass, hz]
    exact sum_le_sum fun i _ => blockMin_le f i (z i) y
  · obtain ⟨x, _, hx⟩ := joint_min f y
    rw [hx]
    exact least_le (fun z : Q → A => ∑ i, f i (z i) y) x

theorem ell_le_floor (hf : Feasible P f c) (y : Y) : ell f y ≤ floorMass P y := by
  obtain ⟨x, hx⟩ := least_attained (fun x => P x y)
  rw [floorMass, hx, ell_eq_floor]
  exact (least_le (fun z : Q → A => ∑ i, f i (z i) y) x).trans (hf.fits x y)

/-- The row residual has the same total on every input. -/
theorem residual_total (hm : ∀ x, ∑ y, P x y = 1) (hf : Feasible P f c) (x : Q → A) :
    ∑ y, (P x y - ∑ i, f i (x i) y) = 1 - ∑ i, c i := by
  rw [sum_sub_distrib, hm, sum_comm]
  simp only [hf.total]

/-- At the minimizing word the residual for this answer pays the entire gap. -/
theorem gap_bounds (hm : ∀ x, ∑ y, P x y = 1) (hf : Feasible P f c) (y : Y) :
    0 ≤ floorMass P y - ell f y ∧
      floorMass P y - ell f y ≤ min (floorMass P y) (1 - ∑ i, c i) := by
  refine ⟨sub_nonneg.mpr (ell_le_floor hf y), le_min
    (sub_le_self _ (sum_nonneg fun i _ => blockMin_nonneg hf i y)) ?_⟩
  obtain ⟨x, _, hx⟩ := joint_min f y
  rw [hx, ← residual_total hm hf x]
  refine (sub_le_sub (least_le (fun z => P z y) x) le_rfl).trans ?_
  exact single_le_sum (fun z _ => sub_nonneg.mpr (hf.fits x z)) (mem_univ y)

/-! ## Clipping after removal of constant parts

For each answer split its reservation into constants b from the blocks and
a nonnegative excess e. At full reservation take b = blockMin f and e = g - ℓ.
-/

variable {a e : Y → ℝ} {b : Q → Y → ℝ}

/-- Loss at a symbol of a block, excluding its removed constant part. -/
def loss (f : Q → A → Y → ℝ) (b : Q → Y → ℝ) (e : Y → ℝ)
    (i : Q) (v : A) (y : Y) : ℝ := min (f i v y - b i y) (e y)

def clipped (f : Q → A → Y → ℝ) (b : Q → Y → ℝ) (e : Y → ℝ)
    (i : Q) (v : A) (y : Y) : ℝ := max (f i v y - b i y - e y) 0

theorem clipped_total (hf : Feasible P f c) (b : Q → Y → ℝ) (e : Y → ℝ)
    (i : Q) (v : A) :
    ∑ y, clipped f b e i v y = c i - (∑ y, b i y) - ∑ y, loss f b e i v y := by
  rw [← hf.total i v, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold clipped loss
  rcases le_total (f i v y - b i y) (e y) with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

/-- Deducting e at every coordinate pays e once in the joint capacity.
This also covers a word on which every term is clipped to zero. -/
theorem clipped_fits (hf : Feasible P f c) (ha : ∀ y, a y ≤ floorMass P y)
    (hb : ∀ i v y, b i y ≤ f i v y) (he : ∀ y, 0 ≤ e y)
    (hs : ∀ y, (∑ i, b i y) + e y = a y) (x : Q → A) (y : Y) :
    ∑ i, clipped f b e i (x i) y ≤ P x y - a y := by
  have hxy := (ha y).trans (least_le (fun z => P z y) x)
  rw [← hs y, ← sub_sub]
  refine retained_le (fun i => f i (x i) y - b i y) _ _ _
    (fun i => sub_nonneg.mpr (hb i (x i) y)) (he y) ?_ ?_ (fun _ => le_rfl)
  · exact le_sub_iff_add_le'.mpr ((hs y).le.trans hxy)
  · rw [sum_sub_distrib]
    exact sub_le_sub (hf.fits x y) le_rfl

/-- Trim to the smallest surviving total in each block. The exact extra loss
is the largest symbol loss, as used at the start of §7. -/
theorem clip_blocks (hf : Feasible P f c) (ha : ∀ y, a y ≤ floorMass P y)
    (hb : ∀ i v y, b i y ≤ f i v y) (he : ∀ y, 0 ≤ e y)
    (hs : ∀ y, (∑ i, b i y) + e y = a y) :
    ∃ f', Feasible (fun x y => P x y - a y) f'
        (fun i => c i - (∑ y, b i y) - peak (loss f b e i)) ∧
      ∀ i v y, f' i v y ≤ clipped f b e i v y := by
  let w i := c i - (∑ y, b i y) - peak (loss f b e i)
  have hn (i : Q) (v : A) (y : Y) : 0 ≤ clipped f b e i v y := le_max_right _ _
  have hl (i : Q) (v : A) : w i ≤ ∑ y, clipped f b e i v y := by
    rw [clipped_total hf]
    exact sub_le_sub le_rfl (le_peak (loss f b e i) v)
  have hw (i : Q) : 0 ≤ w i := by
    obtain ⟨v, hv⟩ := peak_attained (loss f b e i)
    dsimp only [w]
    rw [hv, ← clipped_total hf]
    exact sum_nonneg fun y _ => hn i v y
  obtain ⟨f', hf', hsub⟩ := trim hn hl (clipped_fits hf ha hb he hs)
  have hw' : (fun i => max (w i) 0) = w := funext fun i => max_eq_left (hw i)
  rw [hw'] at hf'
  exact ⟨f', hf', hsub⟩

/-- The worst symbol loses at most the sum of the answer excesses. -/
theorem loss_le (f : Q → A → Y → ℝ) (b : Q → Y → ℝ) (e : Y → ℝ) (i : Q) :
    peak (loss f b e i) ≤ ∑ y, e y := by
  obtain ⟨v, hv⟩ := peak_attained (loss f b e i)
  rw [hv]
  exact sum_le_sum fun _ _ => min_le_right _ _

/-- Charge the excess once per coordinate and credit it once at the root. -/
private theorem balance (c : Q → ℝ) (hs : ∀ y, (∑ i, b i y) + e y = a y) :
    1 - (∑ y, a y) - ((1 - ∑ i, c i) + ((Fintype.card Q : ℝ) - 1) * ∑ y, e y) =
      ∑ i, (c i - (∑ y, b i y) - ∑ y, e y) := by
  have credit : (∑ i, ∑ y, b i y) + (∑ y, e y) = ∑ y, a y := by
    rw [sum_comm, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => hs y
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← credit]
  ring

/-- This transfer needs no normalization or optimality hypothesis. -/
theorem reaches_split (hf : Feasible P f c) (ha : ∀ y, a y ≤ floorMass P y)
    (hb : ∀ i v y, b i y ≤ f i v y) (he : ∀ y, 0 ≤ e y)
    (hs : ∀ y, (∑ i, b i y) + e y = a y) :
    Reaches (fun x y => P x y - a y)
      (1 - (∑ y, a y) - ((1 - ∑ i, c i) + ((Fintype.card Q : ℝ) - 1) * ∑ y, e y)) := by
  obtain ⟨f', hf', _⟩ := clip_blocks hf ha hb he hs
  refine ⟨f', _, hf', (balance c hs).le.trans ?_⟩
  exact sum_le_sum fun i _ => sub_le_sub le_rfl (loss_le f b e i)

/-- Full reservation with the allocation's actual answer gaps. -/
theorem reaches_gap (hf : Feasible P f c) :
    Reaches (fun x y => P x y - floorMass P y)
      (1 - commonMass P - ((1 - ∑ i, c i) +
        ((Fintype.card Q : ℝ) - 1) * ∑ y, (floorMass P y - ell f y))) := by
  apply reaches_split (b := blockMin f) hf (fun _ => le_rfl) (blockMin_le f)
    (fun y => sub_nonneg.mpr (ell_le_floor hf y))
  exact fun y => add_sub_cancel _ _

/-- For a partial reservation only the part above ℓ needs clipping. A smaller
reservation can be funded by thinning the constants alone, answer by answer. -/
theorem reaches_excess (hf : Feasible P f c) (ha0 : ∀ y, 0 ≤ a y)
    (ha : ∀ y, a y ≤ floorMass P y) :
    Reaches (fun x y => P x y - a y)
      (1 - (∑ y, a y) - ((1 - ∑ i, c i) +
        ((Fintype.card Q : ℝ) - 1) * ∑ y, max (a y - ell f y) 0)) := by
  have part (y : Y) := takeMass (fun i => blockMin f i y)
    (fun i => blockMin_nonneg hf i y) (min (a y) (ell f y))
    (le_min (ha0 y) (sum_nonneg fun i _ => blockMin_nonneg hf i y)) (min_le_right _ _)
  let b i y := Classical.choose (part y) i
  have hb (i : Q) (v : A) (y : Y) : b i y ≤ f i v y :=
    ((Classical.choose_spec (part y)).2.1 i).trans (blockMin_le f i v y)
  refine reaches_split hf ha hb (fun _ => le_max_right _ _) ?_
  intro y
  have hs : (∑ i, b i y) = min (a y) (ell f y) := (Classical.choose_spec (part y)).2.2
  rw [hs]
  rcases le_total (a y) (ell f y) with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]

/-! ## Equation (10) -/

private theorem relax (hr : 1 < Fintype.card Q) {R : (Q → A) → Y → ℝ}
    {s t E E' : ℝ} (hw : Reaches R (1 - s - (t + ((Fintype.card Q : ℝ) - 1) * E)))
    (hle : E ≤ E') : Reaches R (1 - s - (t + ((Fintype.card Q : ℝ) - 1) * E')) := by
  have hr' : (1 : ℝ) < Fintype.card Q := by exact_mod_cast hr
  obtain ⟨f', c', hf', hw'⟩ := hw
  refine ⟨f', c', hf', le_trans (sub_le_sub le_rfl (add_le_add le_rfl ?_)) hw'⟩
  exact mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hr'.le)

/-- The answer-wise bound also holds for any partial reservation. -/
theorem reaches_reserve (hr : 1 < Fintype.card Q) (hm : ∀ x, ∑ y, P x y = 1)
    (hf : Feasible P f c) (ha0 : ∀ y, 0 ≤ a y) (ha : ∀ y, a y ≤ floorMass P y) :
    Reaches (fun x y => P x y - a y)
      (1 - (∑ y, a y) - ((1 - ∑ i, c i) +
        ((Fintype.card Q : ℝ) - 1) * ∑ y, min (a y) (1 - ∑ i, c i))) := by
  refine relax hr (reaches_excess hf ha0 ha) (sum_le_sum fun y _ => ?_)
  obtain ⟨h0, hle⟩ := gap_bounds hm hf y
  have ht := hle.trans (min_le_right _ _)
  refine le_min (max_le (sub_le_self _ ?_) (ha0 y))
    (max_le ((sub_le_sub (ha y) le_rfl).trans ht) (h0.trans ht))
  exact sum_nonneg fun i _ => blockMin_nonneg hf i y

/-- Equation (10), first inequality, at the full common mass. -/
theorem reaches_floor (hr : 1 < Fintype.card Q) (hm : ∀ x, ∑ y, P x y = 1)
    (hf : Feasible P f c) :
    Reaches (fun x y => P x y - floorMass P y)
      (1 - commonMass P - ((1 - ∑ i, c i) + ((Fintype.card Q : ℝ) - 1) *
        ∑ y, min (floorMass P y) (1 - ∑ i, c i))) :=
  relax hr (reaches_gap hf) (sum_le_sum fun y _ => (gap_bounds hm hf y).2)

/-- Equation (10), second inequality. Here R = 1 + (r - 1) k. -/
theorem reaches_Rt (hr : 1 < Fintype.card Q) (hm : ∀ x, ∑ y, P x y = 1)
    (hf : Feasible P f c) :
    Reaches (fun x y => P x y - floorMass P y)
      (1 - commonMass P -
        (1 + ((Fintype.card Q : ℝ) - 1) * (Fintype.card Y : ℝ)) * (1 - ∑ i, c i)) := by
  rw [add_mul, one_mul, mul_assoc]
  refine relax hr (reaches_floor hr hm hf) ?_
  calc
    _ ≤ ∑ _y : Y, (1 - ∑ i, c i) := sum_le_sum fun _ _ => min_le_right _ _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-! ## When the R t bound has slack -/

private theorem tight_sum {I : Type} [Fintype I] {p q : I → ℝ} (h : ∀ i, p i ≤ q i)
    (hs : (∑ i, q i) ≤ ∑ i, p i) (i : I) : p i = q i := by
  have heq := (sum_le_sum (s := univ) fun j _ => h j).antisymm hs
  exact (sum_eq_sum_iff_of_le fun j _ => h j).mp heq i (mem_univ i)

/-- The first necessity step of §7, without assuming equality or optimality.
Either a residual allocation strictly beats the R t threshold or every
answer gap is t and each block has one symbol paying t for all answers. -/
theorem rt_alternative (hr : 1 < Fintype.card Q) (hm : ∀ x, ∑ y, P x y = 1)
    (hf : Feasible P f c) :
    let t := 1 - ∑ i, c i
    let R := 1 + ((Fintype.card Q : ℝ) - 1) * (Fintype.card Y : ℝ)
    (∃ f' c', Feasible (fun x y => P x y - floorMass P y) f' c' ∧
      1 - commonMass P - R * t < ∑ i, c' i) ∨
    ((∀ y, floorMass P y - ell f y = t) ∧
      ∀ i, ∃ v, ∀ y, t ≤ f i v y - blockMin f i y) := by
  intro t R
  let e y := floorMass P y - ell f y
  have hs (y : Y) : (∑ i, blockMin f i y) + e y = floorMass P y := add_sub_cancel _ _
  obtain ⟨f', hf', _⟩ := clip_blocks hf (fun _ => le_rfl) (blockMin_le f)
    (fun y => (gap_bounds hm hf y).1) hs
  let d i := c i - ∑ y, blockMin f i y
  let w i := d i - peak (loss f (blockMin f) e i)
  rcases lt_or_ge (1 - commonMass P - R * t) (∑ i, w i) with hlt | hcap
  · exact Or.inl ⟨f', w, hf', hlt⟩
  have hl (i : Q) : d i - (∑ y, e y) ≤ w i := sub_le_sub le_rfl (loss_le _ _ _ i)
  have total : 1 - commonMass P - (t + ((Fintype.card Q : ℝ) - 1) * ∑ y, e y) =
      ∑ i, (d i - ∑ y, e y) := balance c hs
  have ht (y : Y) : e y ≤ t := (gap_bounds hm hf y).2.trans (min_le_right _ _)
  have sat : ∀ y, e y = t := by
    refine tight_sum ht ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    have hr' : (1 : ℝ) < Fintype.card Q := by exact_mod_cast hr
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hr')
    have h := total.le.trans ((sum_le_sum fun i _ => hl i).trans hcap)
    dsimp only [R] at h
    linarith only [h]
  refine Or.inr ⟨sat, fun i => ?_⟩
  have htotal : (∑ i, w i) ≤ ∑ i, (d i - ∑ y, e y) := by
    rw [← total]
    simp only [sat, sum_const, card_univ, nsmul_eq_mul]
    simpa only [R, add_mul, one_mul, mul_assoc] using hcap
  have hi := tight_sum hl htotal i
  obtain ⟨v, hv⟩ := peak_attained (loss f (blockMin f) e i)
  have paid : (∑ y, e y) ≤ ∑ y, loss f (blockMin f) e i v y := by
    dsimp only [w] at hi
    rw [hv] at hi
    linarith only [hi]
  refine ⟨v, fun y => ?_⟩
  have hy := tight_sum (p := loss f (blockMin f) e i v) (q := e)
    (fun _ => min_le_right _ _) paid y
  exact ((hy.trans (sat y)).symm.le).trans (min_le_left _ _)

#print axioms ell_eq_floor
#print axioms gap_bounds
#print axioms clip_blocks
#print axioms reaches_split
#print axioms reaches_gap
#print axioms reaches_excess
#print axioms reaches_reserve
#print axioms reaches_floor
#print axioms reaches_Rt
#print axioms rt_alternative

end PrivateRead.EraseFloor
