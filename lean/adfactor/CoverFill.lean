import MarginalCover
import TailThinning

/-!
Balancing a marginal cover on a finite product.

Give the excess coupling of each answer to all the other answers. The
price identity keeps the exact saving from skipping the donor itself.
-/

open Finset SquareFlow
open scoped Classical
noncomputable section

namespace PrivateRead.CoverFill
open MarginalCover

variable {Q A Y : Type} [Fintype Q] [Fintype A] [Fintype Y] [DecidableEq Q]

/-! ### Coupling equal-mass coordinate measures -/

/-- Realize coordinate laws on full inputs. Tally the seeds that produce
the same input before taking a marginal in the sense of MarginalCover. -/
theorem joint_law [Nonempty A] (p : Q → Law A) :
    ∃ w : Law (Q → A), ∀ i v, marginal w.prob i v = (p i).prob v := by
  obtain ⟨D, hD⟩ := Draw.table (fun i => Draw.sample (p i))
  refine ⟨TailThinning.tally D id, fun i v => ?_⟩
  let f (a : A) := if a = v then (1 : ℝ) else 0
  calc
    marginal (TailThinning.tally D id).prob i v =
        ∑ x, (TailThinning.tally D id).prob x * f (x i) := by
          simp [marginal, f, mul_ite]
    _ = D.mean (fun x => f (x i)) :=
      TailThinning.tally_mean D id id (fun x => f (x i)) (fun _ => rfl)
    _ = (Draw.sample (p i)).mean f := hD i f
    _ = (p i).prob v := by simp [Draw.mean, Draw.sample, f, mul_ite]

/-- The fallback law in each conditional is immaterial when s = 0.
The resulting joint measure is then identically zero. -/
theorem joint_measure [Nonempty A] (w : Q → A → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hn : ∀ i v, 0 ≤ w i v) (ht : ∀ i, ∑ v, w i v = s) :
    ∃ ξ : (Q → A) → ℝ, (∀ x, 0 ≤ ξ x) ∧ (∑ x, ξ x) = s ∧
      ∀ i v, marginal ξ i v = w i v := by
  let fallback := Law.point (Classical.arbitrary A)
  let p i := Law.condition (w i) (hn i) s (ht i) fallback
  obtain ⟨d, hd⟩ := joint_law p
  refine ⟨fun x => s * d.prob x, fun x => mul_nonneg hs (d.nonneg x), ?_, ?_⟩
  · rw [← mul_sum, d.mass, mul_one]
  · intro i v
    calc
      marginal (fun x => s * d.prob x) i v = s * marginal d.prob i v := by
        simp [marginal, mul_sum, mul_ite]
      _ = w i v := by
        rw [hd]
        exact Law.condition_apply (w i) (hn i) s (ht i) fallback v

/-! ### The excess of a cover -/

def excess (μ : Y → (Q → A) → ℝ) (y : Y) := (∑ x, μ y x) - 1

def L (μ : Y → (Q → A) → ℝ) := 1 + ∑ y, excess μ y

/-- Only the coordinate marginals and nonnegativity constrain the
donors. In particular, no pointwise bound by the cover is required. -/
structure ExcessCoupling (ρ : Q → A → ℝ) (μ ξ : Y → (Q → A) → ℝ) : Prop where
  nonneg : ∀ y x, 0 ≤ ξ y x
  marg : ∀ y i v, marginal (ξ y) i v = marginal (μ y) i v - ρ i v

variable {ρ σ : Q → A → ℝ} {μ ξ π : Y → (Q → A) → ℝ}

theorem excess_total (h : Covers ρ μ) (y : Y) (i : Q) :
    ∑ v, (marginal (μ y) i v - ρ i v) = excess μ y := by
  rw [sum_sub_distrib, sum_marginal, h.law_total, excess]

theorem exists_excess [Nonempty Q] [Nonempty A] (h : Covers ρ μ) :
    ∃ ξ, ExcessCoupling ρ μ ξ := by
  have donor (y : Y) := joint_measure (fun i v => marginal (μ y) i v - ρ i v)
    (excess μ y) (sub_nonneg.mpr (h.one_le y))
    (fun i v => sub_nonneg.mpr (h.dominates y i v)) (excess_total h y)
  choose ξ hn _ht hm using donor
  exact ⟨ξ, hn, hm⟩

theorem ExcessCoupling.mass [Nonempty Q] (e : ExcessCoupling ρ μ ξ)
    (h : Covers ρ μ) (y : Y) : ∑ x, ξ y x = excess μ y := by
  rw [← sum_marginal (ξ y) (Classical.arbitrary Q)]
  simp only [e.marg, excess_total h]

theorem ExcessCoupling.zero [Nonempty Q] (e : ExcessCoupling ρ μ ξ)
    (h : Covers ρ μ) (y : Y) (hy : ∑ x, μ y x = 1) (x : Q → A) : ξ y x = 0 := by
  have hz : ∑ z, ξ y z = 0 := by rw [e.mass h, excess, hy, sub_self]
  exact (sum_eq_zero_iff_of_nonneg (fun z _ => e.nonneg y z)).mp hz x (mem_univ x)

theorem one_le_L [Nonempty Q] (h : Covers ρ μ) : 1 ≤ L μ :=
  le_add_of_nonneg_right (sum_nonneg fun y _ => sub_nonneg.mpr (h.one_le y))

theorem L_le (cap : ∀ y, (∑ x, μ y x) ≤ (Fintype.card Q : ℝ)) :
    L μ ≤ 1 + ((Fintype.card Q : ℝ) - 1) * Fintype.card Y := by
  apply add_le_add_left
  calc
    ∑ y, excess μ y ≤ ∑ _y : Y, ((Fintype.card Q : ℝ) - 1) :=
      sum_le_sum fun y _ => sub_le_sub_right (cap y) 1
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-! ### The balanced plans -/

/-- Subtract the donor once to send it to precisely the other answers. -/
def fill (μ ξ : Y → (Q → A) → ℝ) (y : Y) (x : Q → A) :=
  (μ y x + ((∑ z, ξ z x) - ξ y x)) / L μ

/-- The common marginal can differ from the original lower bound ρ.
It is independent of the choice of excess couplings. -/
def shared (ρ : Q → A → ℝ) (μ : Y → (Q → A) → ℝ) (i : Q) (v : A) :=
  (ρ i v + ∑ z, (marginal (μ z) i v - ρ i v)) / L μ

structure Balanced (σ : Q → A → ℝ) (π : Y → (Q → A) → ℝ) : Prop where
  nonneg : ∀ y x, 0 ≤ π y x
  mass : ∀ y, ∑ x, π y x = 1
  common : ∀ y i v, marginal (π y) i v = σ i v

theorem Balanced.covers [Nonempty Y] (b : Balanced σ π) : Covers σ π where
  law_nonneg i v := by
    rw [← b.common (Classical.arbitrary Y)]
    apply sum_nonneg
    intro x _
    split
    · exact b.nonneg _ _
    · exact le_rfl
  law_total i := by
    simp_rw [← b.common (Classical.arbitrary Y) i]
    rw [sum_marginal, b.mass]
  nonneg := b.nonneg
  dominates y i v := (b.common y i v).ge

/-- Test against any function of the input. Keeping the donor on the
left gives the same accounting for mass, coordinate fibers and cost. -/
theorem fill_test (hL : 0 < L μ) (ξ : Y → (Q → A) → ℝ) (y : Y)
    (f : (Q → A) → ℝ) :
    L μ * (∑ x, fill μ ξ y x * f x) + (∑ x, ξ y x * f x) =
      (∑ x, μ y x * f x) + ∑ z, ∑ x, ξ z x * f x := by
  rw [sum_comm, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← mul_assoc, ← sum_mul, ← add_mul, ← add_mul, fill,
    mul_div_cancel₀ _ hL.ne', add_assoc, sub_add_cancel]

theorem fill_balanced [Nonempty Q] (h : Covers ρ μ) (e : ExcessCoupling ρ μ ξ) :
    Balanced (shared ρ μ) (fill μ ξ) := by
  have hL := lt_of_lt_of_le zero_lt_one (one_le_L h)
  constructor
  · intro y x
    have hy : ξ y x ≤ ∑ z, ξ z x :=
      single_le_sum (f := fun z => ξ z x) (fun z _ => e.nonneg z x) (mem_univ y)
    exact div_nonneg (add_nonneg (h.nonneg y x) (sub_nonneg.mpr hy)) hL.le
  · intro y
    have ht := fill_test hL ξ y (fun _ => 1)
    simp only [mul_one, e.mass h] at ht
    apply mul_left_cancel₀ hL.ne'
    rw [mul_one]
    unfold L excess at ht ⊢
    linarith only [ht]
  · intro y i v
    have ht := fill_test hL ξ y (fun x => if x i = v then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at ht
    change L μ * marginal (fill μ ξ y) i v + marginal (ξ y) i v =
      marginal (μ y) i v + ∑ z, marginal (ξ z) i v at ht
    simp only [e.marg] at ht
    apply (eq_div_iff hL.ne').2
    rw [mul_comm]
    linarith only [ht]

/-! ### Cost of balancing -/

variable {R P : (Q → A) → Y → ℝ} {m t : ℝ}

/-- The exact correction is the price the donors would have paid at
their own answers. This identity even allows signed constant-row tables. -/
theorem price_identity [Nonempty Q] (h : Covers ρ μ) (e : ExcessCoupling ρ μ ξ)
    (row : ∀ x, ∑ y, R x y = m) :
    L μ * (m - price R (fill μ ξ)) = m - price R μ + price R ξ := by
  have hL := lt_of_lt_of_le zero_lt_one (one_le_L h)
  have cost : (∑ y, ∑ z, ∑ x, ξ z x * R x y) = (∑ z, excess μ z) * m := by
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro z _
    rw [sum_comm, ← e.mass h, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum, row]
  have total := sum_congr (s₁ := univ) rfl
    (fun y _ => fill_test hL ξ y (fun x => R x y))
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, cost] at total
  change L μ * price R (fill μ ξ) + price R ξ =
    price R μ + (∑ z, excess μ z) * m at total
  unfold L at total ⊢
  linarith only [total]

theorem gap_le [Nonempty Q] (h : Covers ρ μ) (e : ExcessCoupling ρ μ ξ)
    (hR : ∀ x y, 0 ≤ R x y) (row : ∀ x, ∑ y, R x y = m) :
    m - price R μ ≤ L μ * (m - price R (fill μ ξ)) := by
  rw [price_identity h e row]
  exact le_add_of_nonneg_right (sum_nonneg fun y _ =>
    sum_nonneg fun x _ => mul_nonneg (e.nonneg y x) (hR x y))

variable [Nonempty A] [Nonempty Y]

/-- One family of probability plans works simultaneously for all
nonnegative price tables of constant row sum. The mass bounds have the
form returned by MarginalCover.optimum. -/
theorem balance (hr : 1 < Fintype.card Q) (h : Covers ρ μ)
    (bounds : ∀ y, 1 ≤ ∑ x, μ y x ∧ (∑ x, μ y x) ≤ (Fintype.card Q : ℝ)) :
    1 ≤ L μ ∧ L μ ≤ 1 + ((Fintype.card Q : ℝ) - 1) * Fintype.card Y ∧
    ∃ π : Y → (Q → A) → ℝ, Covers (shared ρ μ) π ∧
      (∀ y, ∑ x, π y x = 1) ∧
      (∀ y i v, marginal (π y) i v = shared ρ μ i v) ∧
      ∀ (R : (Q → A) → Y → ℝ) (m : ℝ),
        (∀ x y, 0 ≤ R x y) → (∀ x, ∑ y, R x y = m) →
        m - price R μ ≤ L μ * (m - price R π) := by
  letI : Nonempty Q := Fintype.card_pos_iff.mp (lt_trans Nat.zero_lt_one hr)
  obtain ⟨ξ, e⟩ := exists_excess h
  have b := fill_balanced h e
  exact ⟨one_le_L h, L_le (fun y => (bounds y).2), fill μ ξ, b.covers,
    b.mass, b.common, fun _ _ hR row => gap_le h e hR row⟩

/-! ### Application to the one-read allocation in (8) -/

/-- Subtracting a fixed answer vector saves exactly its total on
unit-mass plans, even when the input distributions differ by answer. -/
theorem price_sub (P : (Q → A) → Y → ℝ) (a : Y → ℝ)
    (mass : ∀ y, ∑ x, π y x = 1) :
    price (fun x y => P x y - a y) π = price P π - ∑ y, a y := by
  simp only [price, mul_sub, sum_sub_distrib, ← sum_mul, mass, one_mul]

/-- A packing of weight at least 1 - t before reserving a gives a
packing within [1 + (r - 1) k] t of the remaining row mass afterwards. -/
theorem reserve_factor (hr : 1 < Fintype.card Q) (row : ∀ x, ∑ y, P x y = 1)
    (a : Y → ℝ) (ha : ∀ x y, a y ≤ P x y) (start : Reaches P (1 - t)) :
    Reaches (fun x y => P x y - a y)
      (1 - (∑ y, a y) - (1 + ((Fintype.card Q : ℝ) - 1) * Fintype.card Y) * t) := by
  letI : Nonempty Q := Fintype.card_pos_iff.mp (lt_trans Nat.zero_lt_one hr)
  obtain ⟨f, c, hf, hw⟩ := start
  have ht : 0 ≤ t := by
    let x := TailThinning.base Q A
    have hs := sum_le_sum (s := univ) (fun y _ => hf.fits x y)
    rw [sum_comm, row] at hs
    simp_rw [hf.total] at hs
    linarith only [hw, hs]
  let R (x : Q → A) (y : Y) := P x y - a y
  have hR : ∀ x y, 0 ≤ R x y := fun x y => sub_nonneg.mpr (ha x y)
  have rowR (x) : ∑ y, R x y = 1 - ∑ y, a y := by
    dsimp only [R]
    rw [sum_sub_distrib, row]
  apply (reaches_iff_bounded hR _).2
  intro ρ μ h cap
  obtain ⟨lo, hi, π, cov, mass, _, gap⟩ :=
    balance hr h (fun y => ⟨h.one_le y, cap y⟩)
  have plan : 1 - (∑ y, a y) - price R π ≤ t := by
    dsimp only [R]
    rw [price_sub P a mass]
    linarith only [hw, weak_duality hf cov]
  have bound := (gap R _ hR rowR).trans
    ((mul_le_mul_of_nonneg_left plan (zero_le_one.trans lo)).trans
      (mul_le_mul_of_nonneg_right hi ht))
  exact sub_le_comm.mp bound

/-- Endpoint a = g of the allocation bound, with the same floor and
common mass used in TailThinning. -/
theorem floor_factor (hr : 1 < Fintype.card Q) (row : ∀ x, ∑ y, P x y = 1)
    (start : Reaches P (1 - t)) :
    Reaches (fun x y => P x y - TailThinning.floorMass P y)
      (1 - TailThinning.commonMass P -
        (1 + ((Fintype.card Q : ℝ) - 1) * Fintype.card Y) * t) :=
  reserve_factor hr row (TailThinning.floorMass P)
    (fun x y => least_le (fun z => P z y) x) start

/-! ### Why the common marginal must be allowed to move -/

private theorem marginal_point (p : Q → A) (i : Q) (v : A) :
    marginal (Law.point p).prob i v = (Law.point (p i)).prob v := by
  unfold marginal
  rw [sum_eq_single_of_mem p (mem_univ p)]
  · simp [Law.point]
  · intro x _ hx
    simp [Law.point, Ne.symm hx]

/-- Deterministic coordinate laws leave no freedom in the joint law. -/
theorem Balanced.point (p : Q → A)
    (b : Balanced (fun i => (Law.point (p i)).prob) π) (y : Y) :
    π y = (Law.point p).prob := by
  have outside (x : Q → A) (hx : x ≠ p) : π y x = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hz : marginal (π y) i (x i) = 0 := by
      rw [b.common]
      simp [Law.point, Ne.symm hi]
    have le : π y x ≤ marginal (π y) i (x i) := by
      let f (z : Q → A) := if z i = x i then π y z else 0
      have hn (z) (_ : z ∈ univ) : 0 ≤ f z := by
        dsimp only [f]
        split
        · exact b.nonneg _ _
        · exact le_rfl
      simpa only [f, if_pos rfl] using single_le_sum hn (mem_univ x)
    exact (le.trans_eq hz).antisymm (b.nonneg y x)
  have hp := b.mass y
  rw [sum_eq_single_of_mem p (mem_univ p) (fun x _ hx => outside x hx)] at hp
  funext x
  by_cases hx : x = p
  · subst x
    simp [Law.point, hp]
  · simp [Law.point, outside x hx, Ne.symm hx]

/-- For every r ≥ 2 a zero-price cover can have deterministic lower
marginals. Keeping those marginals forces every plan to pay one. -/
theorem fixed_marginals_fail (hr : 1 < Fintype.card Q) :
    ∃ (R : (Q → Bool) → Bool → ℝ) (ρ : Q → Bool → ℝ) (μ : Bool → (Q → Bool) → ℝ),
      (∀ x y, 0 ≤ R x y) ∧ (∀ x, ∑ y, R x y = 1) ∧ Covers ρ μ ∧
      (∀ y, 1 ≤ ∑ x, μ y x ∧ (∑ x, μ y x) ≤ (Fintype.card Q : ℝ)) ∧
      price R μ = 0 ∧ (∃ π : Bool → (Q → Bool) → ℝ, Balanced ρ π) ∧
      ∀ π, Balanced ρ π → price R π = 1 ∧ L μ * (1 - price R π) < 1 - price R μ := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hr
  let o : Q → Bool := fun _ => false
  let p : Q → Bool := fun k => decide (k = i)
  let q : Q → Bool := fun k => !(p k)
  have hp : p ≠ o := fun h => by simpa [p, o] using congrFun h i
  have hq : q ≠ o := fun h => by simpa [q, p, o, hij.symm] using congrFun h j
  let R (x : Q → Bool) (y : Bool) : ℝ :=
    if y then (Law.point o).prob x else 1 - (Law.point o).prob x
  let ρ (k : Q) := (Law.point (o k)).prob
  let μ (y : Bool) (x : Q → Bool) :=
    if y then (Law.point p).prob x + (Law.point q).prob x else (Law.point o).prob x
  have free : price R μ = 0 := by
    simp [price, Fintype.sum_bool, μ, R, Law.point, add_mul, ite_mul, hp, hq]
  refine ⟨R, ρ, μ, ?_, ?_, ?_, ?_, free, ?_, ?_⟩
  · intro x y
    cases y <;> by_cases hx : o = x <;> simp [R, Law.point, hx]
  · intro x
    simp [Fintype.sum_bool, R]
  · refine ⟨fun k => (Law.point (o k)).nonneg, fun k => (Law.point (o k)).mass, ?_, ?_⟩
    · intro y x
      cases y
      · exact (Law.point o).nonneg x
      · exact add_nonneg ((Law.point p).nonneg x) ((Law.point q).nonneg x)
    · intro y k v
      cases y
      · exact (marginal_point o k v).ge
      · have add : marginal (μ true) k v =
            marginal (Law.point p).prob k v + marginal (Law.point q).prob k v := by
          unfold marginal
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro x _
          by_cases hx : x k = v <;> simp [μ, hx]
        rw [add, marginal_point, marginal_point]
        cases h : p k <;> cases v <;> simp [ρ, o, Law.point, q, h]
  · have hn : 2 ≤ Fintype.card Q := hr
    have h2 : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast hn
    intro y
    cases y <;> simp only [μ, Bool.false_eq_true, if_false, if_true,
      sum_add_distrib, Law.mass] <;> constructor <;> linarith only [h2]
  · exact ⟨fun _ => (Law.point o).prob, fun _ => (Law.point o).nonneg,
      fun _ => (Law.point o).mass, fun _ => marginal_point o⟩
  · intro π b
    have paid : price R π = 1 := by
      simp [price, Fintype.sum_bool, b.point o, R, Law.point, ite_mul]
    simp [paid, free]

#print axioms joint_measure
#print axioms ExcessCoupling.zero
#print axioms fill_balanced
#print axioms price_identity
#print axioms gap_le
#print axioms balance
#print axioms reserve_factor
#print axioms floor_factor
#print axioms fixed_marginals_fail

end PrivateRead.CoverFill
