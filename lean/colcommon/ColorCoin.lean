import GateHeight
import UnreadFraction

/-!
# From disjoint computation to finite sampling

The entire random tape, including both possible paid answers, is drawn
before seeing the input. A fixed tape specifies a partition and a function
on masks. The specification of the target occurs only in correctness proofs.
-/

noncomputable section
namespace Unread
namespace ColorCoin

open Finset
open scoped Classical

variable {Q R S Y : Type}

/-- A partition indexed by representatives. Every realized mask is inhabited. -/
structure Partition (Q : Type) where
  cell : Bits Q → Mask Q
  hit : ∀ x, Color.Holds (cell x) x
  stable : ∀ x z, Color.Holds (cell x) z → cell z = cell x

/-- Even with many representatives, exactly one realized mask covers a point. -/
theorem Partition.unique (P : Partition Q) (x : Bits Q) :
    ∃! M, M ∈ Set.range P.cell ∧ Color.Holds M x := by
  refine ⟨P.cell x, ⟨⟨x, rfl⟩, P.hit x⟩, ?_⟩
  rintro _ ⟨⟨z, rfl⟩, hx⟩
  exact (P.stable z x hx).symm

/-- The empty partial assignment includes every input. -/
def blank (Q : Type) : Partition Q where
  cell _ := full Q
  hit _ _ := rfl
  stable _ _ _ := rfl

theorem width_blank [Fintype Q] (x : Bits Q) : width ((blank Q).cell x) = 0 := by
  simp [blank, width, free, full]

/-- On a finite cube even the space of complete codes is finite. In
particular the seed space may be the subtype of all regular codes, with
an arbitrary probability vector on that subtype. -/
theorem codes_finite (Q : Type) [Fintype Q] : Finite (Color.Code Q) := by
  let pack (P : Color.Code Q) := (P.tag, P.cell, P.ext)
  apply Finite.of_injective pack
  rintro ⟨t, c, e⟩ ⟨t', c', e'⟩ h
  simp only [pack, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

/-- Forget the colors and extension families. -/
def cells {f : Bits Q → Bool} {P : Color.Code Q} (h : Color.Regular f P) :
    Partition Q where
  cell := P.cell
  hit := h.hit
  stable x z hz := (h.same x z hz).2.2

/-- A single off-line Boolean table works for all seeds, even on repeated
masks. To show existence we select one allowed bit per coordinate. No
condition is imposed on the table for masks outside the partitions. -/
theorem labels_exist {f : Bits Q → Bool} {P : R → Color.Code Q}
    (h : ∀ r, Color.Regular f (P r)) :
    ∃ label : Mask Q → Bool, ∀ r x, label ((P r).cell x) = f x := by
  let fill : Mask Q → Bits Q := fun M q => !(M q false)
  refine ⟨fun M => f (fill M), fun r x => ((h r).same x _ ?_).1⟩
  intro q
  have hx := (h r).hit x q
  dsimp only [fill]
  cases hq : (P r).cell x q false with
  | true => exact hq
  | false =>
    cases hb : x q with
    | false => rw [hb, hq] at hx; contradiction
    | true => rw [hb] at hx; exact hx

/-- Probability vector on a finite space. -/
structure IsLaw {I : Type} [Fintype I] (p : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

/-- Private coins followed by a deterministic readout of the cell.
Neither the tape law nor the readout takes the hidden input as an argument. -/
structure Sampler (S Q Y : Type) [Fintype S] where
  weight : S → ℝ
  valid : IsLaw weight
  part : S → Partition Q
  emit : S → Mask Q → Y

namespace Sampler
variable [Fintype S] (A : Sampler S Q Y)

def answer (s : S) (x : Bits Q) : Y := A.emit s ((A.part s).cell x)

theorem constant_on_cell (s : S) (x z : Bits Q)
    (hz : Color.Holds ((A.part s).cell x) z) : A.answer s z = A.answer s x := by
  unfold answer
  rw [(A.part s).stable x z hz]

def law (x : Bits Q) (y : Y) : ℝ :=
  ∑ s, if A.answer s x = y then A.weight s else 0

theorem law_valid [Fintype Y] (x : Bits Q) : IsLaw (A.law x) where
  nn y := sum_nonneg fun s _ => by
    split
    · exact A.valid.nn s
    · exact le_rfl
  total := by
    unfold law
    rw [sum_comm]
    simpa using A.valid.total

def cost [Fintype Q] (x : Bits Q) : ℝ :=
  ∑ s, A.weight s * width ((A.part s).cell x)

/-- Probability of obtaining the empty partial assignment. -/
def blankMass (x : Bits Q) : ℝ :=
  ∑ s, if (A.part s).cell x = full Q then A.weight s else 0

/-- For any two inputs the contribution of empty records is common to
both output laws. This bounds the probability of reading nothing, not the
expected width conditional on a nonempty record. -/
theorem blankMass_le [Fintype Y] (x z : Bits Q) :
    A.blankMass x ≤ 1 - Fraction.tv (A.law x) (A.law z) := by
  let g (s : S) (y : Y) :=
    if (A.part s).cell x = full Q then
      if A.answer s x = y then A.weight s else 0
    else 0
  have sublaw (t : Bits Q) (y : Y) : ∑ s, g s y ≤ A.law t y := by
    refine sum_le_sum fun s _ => ?_
    by_cases h : (A.part s).cell x = full Q
    · have ht : Color.Holds ((A.part s).cell x) t := h.symm ▸ (blank Q).hit t
      simp only [g, if_pos h, A.constant_on_cell s x t ht, le_refl]
    · simp only [g, if_neg h]
      split
      · exact A.valid.nn s
      · exact le_rfl
  have total : A.blankMass x = ∑ y, ∑ s, g s y := by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : (A.part s).cell x = full Q <;> simp [g, h]
  rw [total, Fraction.tv_eq_gap _ _ (A.law_valid x).total (A.law_valid z).total,
    sub_sub_cancel]
  exact sum_le_sum fun y _ => le_min (sublaw x y) (sublaw z y)

end Sampler

/-! ## A coupling with a separate free branch -/

variable (K : Bool → Y → ℝ)

def common (y : Y) : ℝ := min (K false y) (K true y)

def residual (b : Bool) (y : Y) : ℝ := K b y - common K y

theorem residual_nn (b : Bool) (y : Y) : 0 ≤ residual K b y := by
  apply sub_nonneg.mpr
  cases b
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Positive residuals on the two sides never use the same symbol. -/
theorem residual_exclusive (y : Y) : residual K false y = 0 ∨ residual K true y = 0 := by
  rcases le_total (K false y) (K true y) with h | h
  · left
    simp [residual, common, min_eq_left h]
  · right
    simp [residual, common, min_eq_right h]

variable [Fintype Y]

abbrev delta : ℝ := Fraction.tv (K false) (K true)

variable {K}

theorem common_total (hK : ∀ b, IsLaw (K b)) :
    ∑ y, common K y = 1 - delta K := by
  unfold delta common
  rw [Fraction.tv_eq_gap _ _ (hK false).total (hK true).total, sub_sub_cancel]

theorem common_nn (hK : ∀ b, IsLaw (K b)) (y : Y) : 0 ≤ common K y :=
  le_min ((hK false).nn y) ((hK true).nn y)

theorem residual_total (hK : ∀ b, IsLaw (K b)) (b : Bool) :
    ∑ y, residual K b y = delta K := by
  unfold residual
  rw [sum_sub_distrib, (hK b).total, common_total hK, sub_sub_cancel]

theorem delta_bounds (hK : ∀ b, IsLaw (K b)) : 0 ≤ delta K ∧ delta K ≤ 1 := by
  constructor
  · rw [← residual_total hK false]
    exact sum_nonneg fun y _ => residual_nn K false y
  · apply sub_nonneg.mp
    rw [← common_total hK]
    exact sum_nonneg fun y _ => common_nn hK y

theorem zero_residual (hK : ∀ b, IsLaw (K b)) (hz : delta K = 0) (b : Bool) (y : Y) :
    residual K b y = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun z _ => residual_nn K b z)).mp
    ((residual_total hK b).trans hz) y (mem_univ _)

theorem unit_no_common (hK : ∀ b, IsLaw (K b)) (hu : delta K = 1) (y : Y) :
    common K y = 0 := by
  have h := common_total hK
  rw [hu, sub_self] at h
  exact (sum_eq_zero_iff_of_nonneg (fun z _ => common_nn hK z)).mp h y (mem_univ _)

/-- Joint *unconditional* mass of two pre-sampled paid answers. The paid
branch has mass δ, so the product of residuals needs just one divisor δ. -/
def pairMass (K : Bool → Y → ℝ) (z : Y × Y) : ℝ :=
  if delta K = 0 then 0 else residual K false z.1 * residual K true z.2 / delta K

theorem pair_nn (hK : ∀ b, IsLaw (K b)) (z : Y × Y) : 0 ≤ pairMass K z := by
  unfold pairMass
  split
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (residual_nn ..) (residual_nn ..)) (delta_bounds hK).1

theorem pair_diagonal (K : Bool → Y → ℝ) (y : Y) : pairMass K (y,y) = 0 := by
  rcases residual_exclusive K y with h | h <;> simp [pairMass, h]

theorem row_sum (hK : ∀ b, IsLaw (K b)) (y : Y) :
    ∑ z, pairMass K (y,z) = residual K false y := by
  by_cases hz : delta K = 0
  · simp [pairMass, hz, zero_residual hK hz]
  simp only [pairMass, if_neg hz, ← sum_div, ← mul_sum, residual_total hK]
  exact mul_div_cancel_right₀ _ hz

theorem col_sum (hK : ∀ b, IsLaw (K b)) (y : Y) :
    ∑ z, pairMass K (z,y) = residual K true y := by
  by_cases hz : delta K = 0
  · simp [pairMass, hz, zero_residual hK hz]
  simp only [pairMass, if_neg hz, ← sum_div, ← sum_mul, residual_total hK]
  rw [mul_comm, mul_div_cancel_right₀ _ hz]

theorem pair_total (hK : ∀ b, IsLaw (K b)) : ∑ z, pairMass K z = delta K := by
  rw [Fintype.sum_prod_type]
  simp only [row_sum hK, residual_total hK]

def pick (b : Bool) (z : Y × Y) : Y := if b then z.2 else z.1

theorem marginal (hK : ∀ b, IsLaw (K b)) (b : Bool) (y : Y) :
    (∑ z, if pick b z = y then pairMass K z else 0) = residual K b y := by
  cases b
  · rw [Fintype.sum_prod_type, sum_comm]
    simp [pick, row_sum hK]
  · rw [Fintype.sum_prod_type]
    simp [pick, col_sum hK]

/-! ## The tape and its two branches -/

/-- A free symbol, or a computation seed with two candidate symbols. -/
abbrev Tape (R Y : Type) := Y ⊕ (R × (Y × Y))

def weight (w : R → ℝ) (K : Bool → Y → ℝ) : Tape R Y → ℝ
  | .inl y => common K y
  | .inr (r,z) => w r * pairMass K z

theorem paid_seed (w : R → ℝ) (hK : ∀ b, IsLaw (K b)) (r : R) :
    ∑ z, weight w K (.inr (r,z)) = delta K * w r := by
  simp only [weight, ← mul_sum, pair_total hK, mul_comm]

theorem zero_no_paid (w : R → ℝ) (hz : delta K = 0) (u : R × (Y × Y)) :
    weight w K (.inr u) = 0 := by
  simp [weight, pairMass, hz]

theorem unit_no_free (w : R → ℝ) (hK : ∀ b, IsLaw (K b)) (hu : delta K = 1) (y : Y) :
    weight w K (.inl y) = 0 := unit_no_common hK hu y

variable [Fintype R] {w : R → ℝ}

theorem paid_total (hw : IsLaw w) (hK : ∀ b, IsLaw (K b)) :
    ∑ u, weight w K (.inr u) = delta K := by
  rw [Fintype.sum_prod_type]
  simp only [paid_seed w hK, ← mul_sum, hw.total, mul_one]

theorem tape_valid (hw : IsLaw w) (hK : ∀ b, IsLaw (K b)) :
    IsLaw (weight w K) where
  nn s := by
    rcases s with y | ⟨r,z⟩
    · exact common_nn hK y
    · exact mul_nonneg (hw.nn r) (pair_nn hK z)
  total := by
    rw [Fintype.sum_sum_type, paid_total hw hK]
    exact (congrArg (· + delta K) (common_total hK)).trans (sub_add_cancel _ _)

/-- No evaluation of the target is part of this sampler. A fixed tape
selects the partition before its cell is reported. The left branch ignores
even the mask. On the right branch the only observation is a table bit. -/
def sample (hw : IsLaw w) (hK : ∀ b, IsLaw (K b))
    (P : R → Partition Q) (label : Mask Q → Bool) : Sampler (Tape R Y) Q Y where
  weight := weight w K
  valid := tape_valid hw hK
  part
    | .inl _ => blank Q
    | .inr (r,_) => P r
  emit
    | .inl y, _ => y
    | .inr (_,z), M => pick (label M) z

theorem sample_law (hw : IsLaw w) (hK : ∀ b, IsLaw (K b))
    (P : R → Partition Q) (label : Mask Q → Bool) (x : Bits Q) (b : Bool)
    (hb : ∀ r, label ((P r).cell x) = b) (y : Y) :
    (sample hw hK P label).law x y = K b y := by
  have paid (r : R) :
      (∑ z, if pick b z = y then weight w K (.inr (r,z)) else 0) =
        w r * residual K b y := by
    rw [← marginal hK b y, mul_sum]
    simp only [weight, mul_ite, mul_zero]
  unfold Sampler.law
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ a, if a = y then common K a else 0) +
    (∑ r, ∑ z, if pick (label ((P r).cell x)) z = y then weight w K (.inr (r,z)) else 0) = _
  simp only [Fintype.sum_ite_eq', hb, paid, ← sum_mul, hw.total, one_mul]
  exact add_sub_cancel _ _

/-- A record charge may depend on the whole mask. Only its value at the
empty partial assignment matters for removing the free contribution. -/
theorem sample_charge (hw : IsLaw w) (hK : ∀ b, IsLaw (K b))
    (P : R → Partition Q) (label : Mask Q → Bool) (x : Bits Q)
    (charge : Mask Q → ℝ) (h0 : charge (full Q) = 0) :
    let A := sample hw hK P label
    ∑ s, A.weight s * charge ((A.part s).cell x) =
      delta K * ∑ r, w r * charge ((P r).cell x) := by
  dsimp only
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ y, common K y * charge (full Q)) +
    (∑ r, ∑ z, weight w K (.inr (r,z)) * charge ((P r).cell x)) = _
  simp only [h0, mul_zero, sum_const_zero, zero_add, ← sum_mul, paid_seed w hK, mul_assoc,
    ← mul_sum]

/-- If the labels separate two inputs, every computation partition
separates them. Thus no paid tape can add another empty record. -/
theorem sample_blankMass (hw : IsLaw w) (hK : ∀ b, IsLaw (K b))
    (P : R → Partition Q) (label : Mask Q → Bool) (x z : Bits Q)
    (h : ∀ r, label ((P r).cell x) ≠ label ((P r).cell z)) :
    (sample hw hK P label).blankMass x = 1 - delta K := by
  have ne (r : R) : (P r).cell x ≠ full Q := by
    intro he
    have hz : Color.Holds ((P r).cell x) z := by rw [he]; exact (blank Q).hit z
    exact h r (congrArg label ((P r).stable x z hz).symm)
  unfold Sampler.blankMass
  rw [Fintype.sum_sum_type]
  change (∑ y, if full Q = full Q then common K y else 0) +
    (∑ u : R × (Y × Y), if (P u.1).cell x = full Q then weight w K (.inr u) else 0) = _
  simp [ne, common_total hK]

variable [Fintype Q]

theorem sample_cost (hw : IsLaw w) (hK : ∀ b, IsLaw (K b))
    (P : R → Partition Q) (label : Mask Q → Bool) (x : Bits Q) :
    (sample hw hK P label).cost x = delta K * ∑ r, w r * width ((P r).cell x) :=
  sample_charge hw hK P label x width (width_blank x)

/-- The same sampler meets the overlap bound on empty records whenever
the target takes both values. A constant target does not require a query. -/
theorem realize_with_blank {f : Bits Q → Bool} {P : R → Color.Code Q}
    (hw : IsLaw w) (hK : ∀ b, IsLaw (K b)) (hP : ∀ r, Color.Regular f (P r)) :
    ∃ A : Sampler (Tape R Y) Q Y,
      (∀ x y, A.law x y = K (f x) y) ∧
      (∀ x, A.cost x = delta K * ∑ r, w r * width ((P r).cell x)) ∧
      ∀ x z, f x ≠ f z → A.blankMass x = 1 - delta K := by
  obtain ⟨label, hl⟩ := labels_exist hP
  let parts := fun r => cells (hP r)
  refine ⟨sample hw hK parts label,
    fun x => sample_law hw hK parts label x (f x) (fun r => hl r x),
    sample_cost hw hK parts label, fun x z hxz => ?_⟩
  exact sample_blankMass hw hK parts label x z fun r => by
    change label ((P r).cell x) ≠ label ((P r).cell z)
    rwa [hl, hl]

/-- Pointwise exact simulation and pointwise cost for one and the same
randomized disjoint partition. No distribution on inputs is required. -/
theorem realize {f : Bits Q → Bool} {P : R → Color.Code Q}
    (hw : IsLaw w) (hK : ∀ b, IsLaw (K b)) (hP : ∀ r, Color.Regular f (P r)) :
    ∃ A : Sampler (Tape R Y) Q Y,
      (∀ x y, A.law x y = K (f x) y) ∧
      ∀ x, A.cost x = delta K * ∑ r, w r * width ((P r).cell x) := by
  obtain ⟨A, hA, hc, _⟩ := realize_with_blank hw hK hP
  exact ⟨A, hA, hc⟩

/-- Uniform seeds, written as a sum divided by the number of shifts.
The caller can rewrite the sum on any desired subset of inputs. -/
theorem realize_uniform {f : Bits Q → Bool} {P : R → Color.Code Q}
    (hR : Fintype.card R ≠ 0) (hK : ∀ b, IsLaw (K b)) (hP : ∀ r, Color.Regular f (P r)) :
    ∃ A : Sampler (Tape R Y) Q Y,
      (∀ x y, A.law x y = K (f x) y) ∧
      ∀ x, A.cost x = delta K * ((∑ r, width ((P r).cell x)) / Fintype.card R) := by
  let w : R → ℝ := fun _ => (Fintype.card R : ℝ)⁻¹
  have hw : IsLaw w := by
    refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
    have hn : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast hR
    simp [w, hn]
  obtain ⟨A, hA, hc⟩ := realize hw hK hP
  refine ⟨A, hA, fun x => ?_⟩
  simp only [hc, w, div_eq_inv_mul, ← mul_sum]

/-! ## What can be inferred from the partition alone? -/

/-- The same complete partition, tags and extensions included, can be
regular for every Boolean function. When the laws differ, a fixed sampler
independent of the labeling cannot serve all such specifications. -/
theorem orientation_obstruction (Q S : Type) [Fintype S] (hne : K false ≠ K true) :
    ∃ P : Color.Code Q, (∀ f, Color.Regular f P) ∧
      ¬ ∃ A : Sampler S Q Y, ∀ f, Color.Regular f P →
        ∀ x y, A.law x y = K (f x) y := by
  let P : Color.Code Q := ⟨fun _ => 0, Fraction.point, fun _ _ => Fraction.point⟩
  have hit (x : Bits Q) : Color.Holds (Fraction.point x) x :=
    fun q => by simp [Fraction.point]
  have same (x z : Bits Q) (hz : Color.Holds (Fraction.point x) z) : z = x := by
    funext q
    simpa [Fraction.point] using hz q
  have reg (f : Bits Q → Bool) : Color.Regular f P := by
    refine ⟨hit, ?_, fun _ _ x _ => hit x, ?_⟩
    · intro x z hz
      rw [same x z hz]
      exact ⟨rfl, rfl, rfl⟩
    · intro b c x z hx hz
      rw [same x z hz]
      exact ⟨hx, rfl⟩
  refine ⟨P, reg, ?_⟩
  rintro ⟨A, ha⟩
  let x : Bits Q := fun _ => false
  apply hne
  funext y
  exact (ha (fun _ => false) (reg _) x y).symm.trans (ha (fun _ => true) (reg _) x y)

#print axioms Partition.unique
#print axioms codes_finite
#print axioms labels_exist
#print axioms Sampler.blankMass_le
#print axioms zero_no_paid
#print axioms unit_no_free
#print axioms sample_charge
#print axioms realize_with_blank
#print axioms realize
#print axioms realize_uniform
#print axioms orientation_obstruction

end ColorCoin
end Unread
