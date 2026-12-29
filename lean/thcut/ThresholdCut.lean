import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Instances.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Threshold cut for mixtures of finite laws

The rows of M are outcomes and its columns are the fixed tests.
The inverse B acts on laws. All costs and weights are real. Infinite
families use unconditional sums. No real-valued sum represents infinity.
-/

noncomputable section
namespace ThresholdCut
open Finset Matrix

variable {X : Type*} [Fintype X]

/-- A probability vector on the whole finite outcome space. -/
structure Prob (v : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ v x
  total : ∑ x, v x = 1

theorem Prob.le_one {v : X → ℝ} (h : Prob v) (x : X) : v x ≤ 1 := by
  rw [← h.total]
  exact single_le_sum (fun i _ => h.nonneg i) (mem_univ x)

/-- A column stochastic matrix preserves even signed mass. -/
theorem mass_mulVec {A : Matrix X X ℝ} (h : ∀ j, ∑ i, A i j = 1)
    (v : X → ℝ) : ∑ i, (A *ᵥ v) i = ∑ i, v i := by
  simp only [mulVec, dotProduct]
  rw [sum_comm]
  simp_rw [← sum_mul, h, one_mul]

variable [DecidableEq X] {M B : Matrix X X ℝ} {r : ℝ} {R D : X → ℝ}

/-- The bound is on every absolute row sum of B - I, as in (10). -/
structure Channel (M B : Matrix X X ℝ) (r : ℝ) : Prop where
  columns : ∀ j, Prob (fun i => M i j)
  rows : ∀ i, ∑ j, M i j = 1
  mb : M * B = 1
  bm : B * M = 1
  close : ∀ i, ∑ j, |(B - 1) i j| ≤ r / 2

namespace Channel

theorem inverse_rows (h : Channel M B r) (i : X) : ∑ j, B i j = 1 := by
  have hm : M *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) := by
    ext x
    simpa [mulVec, dotProduct] using h.rows x
  have he := mulVec_mulVec (fun _ => (1 : ℝ)) B M
  rw [hm, h.bm, one_mulVec] at he
  simpa [mulVec, dotProduct] using congrFun he i

theorem inverse_mass (h : Channel M B r) (v : X → ℝ) :
    ∑ i, (B *ᵥ v) i = ∑ i, v i := by
  have ha := mass_mulVec (A := M) (fun j => (h.columns j).total) (B *ᵥ v)
  rw [mulVec_mulVec, h.mb, one_mulVec] at ha
  exact ha.symm

theorem inverse_cols (h : Channel M B r) (j : X) : ∑ i, B i j = 1 := by
  simpa [mulVec_single, Pi.single_apply] using h.inverse_mass (Pi.single j 1)

/-- Exact signed-row identity used in the review. -/
theorem excess (h : Channel M B r) (i : X) :
    ∑ j, max (-B i j) 0 = ((∑ j, |B i j|) - 1) / 2 := by
  have e (a : ℝ) : max (-a) 0 = (|a| - a) / 2 := by
    rcases le_total a 0 with ha | ha
    · rw [max_eq_left (neg_nonneg.mpr ha), abs_of_nonpos ha]
      ring
    · rw [max_eq_right (neg_nonpos.mpr ha), abs_of_nonneg ha]
      ring
  simp_rw [e]
  rw [← sum_div, sum_sub_distrib, h.inverse_rows]

/-- The triangle inequality and (10) bound the excess absolute mass. -/
theorem negative_mass (h : Channel M B r) (i : X) :
    ∑ j, max (-B i j) 0 ≤ r / 4 := by
  have he (j : X) : |B i j| ≤ |(B - 1) i j| + (1 : Matrix X X ℝ) i j := by
    have hu : 0 ≤ (1 : Matrix X X ℝ) i j := by
      rw [Matrix.one_apply]
      split <;> norm_num
    simpa only [Matrix.sub_apply, sub_add_cancel, abs_of_nonneg hu] using
      abs_add ((B - 1) i j) ((1 : Matrix X X ℝ) i j)
  have hs := sum_le_sum (s := univ) (fun j _ => he j)
  have ho : ∑ j, (1 : Matrix X X ℝ) i j = 1 := by simp [Matrix.one_apply]
  rw [sum_add_distrib, ho] at hs
  rw [h.excess]
  linarith [h.close i]

/-- Lower bound for any vector in a box, including unnormalized tails. -/
theorem box_lower (h : Channel M B r) {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hfloor : ∀ j, l ≤ D j) (hceil : ∀ j, D j ≤ u) (i : X) :
    l - r / 4 * u ≤ (B *ᵥ D) i := by
  have hp (j : X) : B i j * l - max (-B i j) 0 * u ≤ B i j * D j := by
    rcases le_total 0 (B i j) with hb | hb
    · exact (sub_le_self _ (mul_nonneg (le_max_right _ _) hu)).trans
        (mul_le_mul_of_nonneg_left (hfloor j) hb)
    · have hdif : D j - l ≤ u := by linarith [hceil j]
      rw [max_eq_left (neg_nonneg.mpr hb)]
      linarith [mul_le_mul_of_nonpos_left hdif hb]
  have hs := sum_le_sum (s := univ) (fun j _ => hp j)
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, h.inverse_rows, one_mul] at hs
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (h.negative_mass i) hu) l).trans hs

theorem lower (h : Channel M B r) {l : ℝ} (hl : 0 ≤ l)
    (hd : Prob D) (hfloor : ∀ j, l ≤ D j) (i : X) :
    l - r / 4 ≤ (B *ᵥ D) i := by
  simpa only [mul_one] using h.box_lower hl zero_le_one hfloor hd.le_one i

theorem margin (h : Channel M B r) (hr : 0 ≤ r)
    (hR : Prob R) (hmin : ∀ j, r ≤ R j) (i : X) :
    3 * r / 4 ≤ (B *ᵥ R) i := by
  linarith [h.lower hr hR hmin i]

theorem floor_any (h : Channel M B r) (hd : Prob D) (i : X) :
    -(r / 4) ≤ (B *ᵥ D) i := by
  simpa using h.lower le_rfl hd hd.nonneg i

/-- The calibrated weights are nonnegative, sum to 4/3, and give the exact law. -/
theorem calibrate (h : Channel M B r) (hr : 0 ≤ r)
    (hR : Prob R) (hmin : ∀ j, r ≤ R j) (hd : Prob D) :
    let v := D + (1 / 3 : ℝ) • R
    (∀ i, 0 ≤ (B *ᵥ v) i) ∧ (∑ i, (B *ᵥ v) i) = 4 / 3 ∧ M *ᵥ B *ᵥ v = v := by
  dsimp only
  refine ⟨fun i => ?_, ?_, by rw [mulVec_mulVec, h.mb, one_mulVec]⟩
  · rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [h.margin hr hR hmin i, h.floor_any hd i]
  · rw [h.inverse_mass]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum, hd.total, hR.total]
    norm_num

end Channel

/-- A coefficient works for all probability laws precisely when it works
for the point masses. The entrywise form also handles unnormalized tails. -/
def Covers (B : Matrix X X ℝ) (R : X → ℝ) (t : ℝ) : Prop :=
  ∀ i j, 0 ≤ B i j + t * (B *ᵥ R) i

variable {t : ℝ}

theorem Covers.weighted (hc : Covers B R t) {Y : X → ℝ} (hy : ∀ j, 0 ≤ Y j)
    {g : ℝ} (hg : ∑ j, Y j = g) (i : X) :
    0 ≤ (B *ᵥ (Y + (t * g) • R)) i := by
  have hs := sum_nonneg (s := univ)
    (fun j _ => mul_nonneg (hc i j) (hy j))
  simp only [add_mul, sum_add_distrib, ← mul_sum, hg] at hs
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_right_comm t g]
  exact hs

theorem covers_iff :
    Covers B R t ↔ ∀ v : X → ℝ, Prob v → ∀ i, 0 ≤ (B *ᵥ (v + t • R)) i := by
  constructor
  · intro hc v hv i
    simpa only [mul_one] using hc.weighted hv.nonneg hv.total i
  · intro hv i j
    have hp : Prob (Pi.single j (1 : ℝ)) := by
      constructor
      · intro k
        rw [Pi.single_apply]
        split <;> norm_num
      · simp [Pi.single_apply]
    simpa only [mulVec_add, mulVec_single, mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_one] using hv _ hp i

theorem Channel.third (h : Channel M B r) (hr : 0 ≤ r)
    (hR : Prob R) (hmin : ∀ j, r ≤ R j) : Covers B R (1 / 3) :=
  covers_iff.mpr fun _ hd => (h.calibrate hr hR hmin hd).1

/-- The maximum ratio in the review is attained, works, and is the least
nonnegative coefficient. The witness gives a worst-case point mass. -/
theorem Channel.sharp [Nonempty X] (h : Channel M B r) (hr : 0 < r)
    (hR : Prob R) (hmin : ∀ j, r ≤ R j) :
    ∃ i j : X, let u := max (-B i j) 0 / (B *ᵥ R) i
               0 ≤ u ∧ u ≤ 1 / 3 ∧
               ∀ a : ℝ, 0 ≤ a → (Covers B R a ↔ u ≤ a) := by
  have pos (i : X) : 0 < (B *ᵥ R) i := by linarith [h.margin hr.le hR hmin i]
  let ratio := fun p : X × X => max (-B p.1 p.2) 0 / (B *ᵥ R) p.1
  obtain ⟨⟨i,j⟩, _, hbig⟩ := exists_max_image univ ratio univ_nonempty
  have iffMax (a : ℝ) (ha : 0 ≤ a) : Covers B R a ↔ ratio (i,j) ≤ a := by
    constructor
    · intro hc
      apply (div_le_iff (pos i)).mpr
      exact max_le (by linarith [hc i j]) (mul_nonneg ha (pos i).le)
    · intro hb x y
      have he : max (-B x y) 0 ≤ a * (B *ᵥ R) x :=
        (div_le_iff (pos x)).mp ((hbig (x,y) (mem_univ _)).trans hb)
      linarith [le_max_left (-B x y) 0]
  exact ⟨i, j, div_nonneg (le_max_right _ _) (pos i).le,
    (iffMax _ (by norm_num : (0:ℝ) ≤ 1 / 3)).mp (h.third hr.le hR hmin), iffMax⟩

section Tensor

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Equal signs are the diagonal of a binary symmetric channel.
Parameters greater than one encode signed inverse entries. -/
def bit (m : ℝ) (x y : Bool) : ℝ :=
  if x = y then (1 + m) / 2 else (1 - m) / 2

def cube (m : I → ℝ) : Matrix (I → Bool) (I → Bool) ℝ :=
  Matrix.of fun x y => ∏ i, bit (m i) (x i) (y i)

theorem bit_sum (m : ℝ) (x : Bool) : ∑ y, bit m x y = 1 := by
  cases x <;> simp [Fintype.sum_bool, bit] <;> ring

theorem bit_pair (a b : ℝ) (hab : a * b = 1) (x y : Bool) :
    ∑ z, bit a x z * bit b z y = if x = y then 1 else 0 := by
  cases x <;> cases y <;> simp [Fintype.sum_bool, bit] <;> linarith

theorem cube_mul {a b : I → ℝ} (hab : ∀ i, a i * b i = 1) :
    cube a * cube b = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [cube, Matrix.of_apply, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => bit (a i) (x i) z * bit (b i) z (y i))]
  simp_rw [fun i => bit_pair (a i) (b i) (hab i)]
  split
  · subst y
    simp
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem cube_rows (m : I → ℝ) (x : I → Bool) : ∑ y, cube m x y = 1 := by
  simp only [cube, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun i y => bit (m i) (x i) y)]
  simp only [bit_sum, prod_const_one]

theorem cube_prob {m : I → ℝ} (hm : ∀ i, 0 ≤ m i) (hu : ∀ i, m i ≤ 1)
    (y : I → Bool) : Prob (fun x => cube m x y) := by
  constructor
  · intro x
    apply prod_nonneg
    intro i _
    unfold bit
    split <;> linarith [hm i, hu i]
  · have hsym (x : I → Bool) : cube m x y = cube m y x := by
      simp only [cube, Matrix.of_apply, bit, eq_comm]
    simp_rw [hsym]
    exact cube_rows m y

theorem bit_abs (m : ℝ) (hm : 1 ≤ m) (x : Bool) : ∑ y, |bit m x y| = m := by
  cases x <;> simp [Fintype.sum_bool, bit,
    abs_of_nonneg (by linarith : 0 ≤ (1 + m) / 2),
    abs_of_nonpos (by linarith : (1 - m) / 2 ≤ 0)] <;> ring

theorem cube_abs {u : I → ℝ} (hu : ∀ i, 1 ≤ u i) (x : I → Bool) :
    ∑ y, |cube u x y| = ∏ i, u i := by
  simp only [cube, Matrix.of_apply, abs_prod]
  rw [← Fintype.prod_sum (fun i y => |bit (u i) (x i) y|)]
  simp_rw [fun i => bit_abs (u i) (hu i)]

/-- Exact identity, before using the threshold inequality. -/
theorem cube_error {u : I → ℝ} (hu : ∀ i, 1 ≤ u i) (x : I → Bool) :
    ∑ y, |(cube u - 1) x y| = (∏ i, u i) - 1 := by
  have ha := cube_abs hu x
  have diag : 1 ≤ cube u x x := by
    have hh : (∏ _i : I, (1 : ℝ)) ≤ cube u x x := by
      apply prod_le_prod (fun _ _ => zero_le_one)
      intro i _
      simp only [bit, if_true]
      linarith [hu i]
    simpa using hh
  have he (y : I → Bool) :
      |(cube u - 1) x y| = |cube u x y| - (if x = y then 1 else 0) := by
    rw [Matrix.sub_apply, Matrix.one_apply]
    by_cases hy : x = y
    · subst y
      simp only [if_true, abs_of_nonneg (sub_nonneg.mpr diag),
        abs_of_nonneg (zero_le_one.trans diag)]
    · simp [hy]
  simp only [he, sum_sub_distrib, ha, sum_ite_eq, mem_univ, if_true]

theorem cube_channel {m : I → ℝ} (hp : ∀ i, 0 < m i) (hu : ∀ i, m i ≤ 1)
    (hcut : (∏ i, (m i)⁻¹) - 1 ≤ r / 2) :
    Channel (cube m) (cube (fun i => (m i)⁻¹)) r := by
  refine ⟨cube_prob (fun i => (hp i).le) hu, cube_rows m,
    cube_mul (fun i => mul_inv_cancel (hp i).ne'),
    cube_mul (fun i => inv_mul_cancel (hp i).ne'), fun x => ?_⟩
  rw [cube_error (fun i => one_le_inv (hp i) (hu i))]
  exact hcut

end Tensor

/-- Even under (10), the unaugmented inverse of a point mass can be negative. -/
theorem raw_inverse_counterexample :
    ∃ (A E : Matrix Bool Bool ℝ) (v d : Bool → ℝ),
      Channel A E (1 / 2) ∧ Prob v ∧ (∀ i, 1 / 2 ≤ v i) ∧
      Prob d ∧ (E *ᵥ d) false = -(1 / 8) := by
  let A : Matrix Bool Bool ℝ := Matrix.of (bit (4 / 5))
  let E : Matrix Bool Bool ℝ := Matrix.of (bit (5 / 4))
  refine ⟨A, E, fun _ => 1 / 2, Pi.single true 1, ?_, ?_, fun _ => le_rfl, ?_, ?_⟩
  · constructor
    · intro j
      constructor
      · intro i
        cases i <;> cases j <;> norm_num [A, bit]
      · cases j <;> norm_num [A, bit, Fintype.sum_bool]
    · exact bit_sum _
    · ext i j
      exact bit_pair _ _ (by norm_num : (4 / 5 : ℝ) * (5 / 4) = 1) i j
    · ext i j
      exact bit_pair _ _ (by norm_num : (5 / 4 : ℝ) * (4 / 5) = 1) i j
    · intro i
      cases i <;> norm_num [E, bit, Fintype.sum_bool, Matrix.one_apply, abs_of_neg,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 8)]
  · constructor <;> norm_num [Fintype.sum_bool]
  · constructor
    · intro i
      cases i <;> simp [Pi.single_apply]
    · simp [Pi.single_apply]
  · norm_num [mulVec_single, E, bit]

section Mixtures

variable {J : Type*} {K : J → X → ℝ} {w C : J → ℝ} {q : ℝ}

/-- Subprobability feasibility in (4). K j x is the probability of x in column j.
The cap at x is F x, before normalizing the weights. -/
structure Feasible (K : J → X → ℝ) (F : X → ℝ) (q : ℝ) (w : J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ w j
  mass : HasSum w q
  cap : ∀ x, (∑' j, w j * K j x) ≤ F x

theorem sum_law (hk : ∀ j, Prob (K j)) (hw : ∀ j, 0 ≤ w j)
    (hm : HasSum w q) (x : X) : Summable (fun j => w j * K j x) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (hw j) ((hk j).nonneg x))
    (fun j => mul_le_of_le_one_right (hw j) ((hk j).le_one x)) hm.summable

theorem law_mass (hk : ∀ j, Prob (K j)) (hw : ∀ j, 0 ≤ w j)
    (hm : HasSum w q) : ∑ x, (∑' j, w j * K j x) = q := by
  have hs := hasSum_sum (s := univ) (f := fun x j => w j * K j x)
    (fun x _ => (sum_law hk hw hm x).hasSum)
  exact hs.unique (hm.congr_fun (fun j => by rw [← mul_sum, (hk j).total, mul_one]))

variable [DecidableEq J]

/-- Discard the entire complement of s. It need not have finite support. -/
def tail (s : Finset J) (w : J → ℝ) (j : J) : ℝ := if j ∈ s then 0 else w j

theorem tail_nonneg (s : Finset J) (hw : ∀ j, 0 ≤ w j) (j : J) : 0 ≤ tail s w j := by
  unfold tail
  split
  · exact le_rfl
  · exact hw j

theorem tail_sum (s : Finset J) (hm : HasSum w q) :
    HasSum (tail s w) (q - ∑ j ∈ s, w j) := by
  have h0 : HasSum (fun j => if j ∈ s then w j else 0) (∑ j ∈ s, w j) := by
    have ha := hasSum_sum_of_ne_finset_zero (f := fun j => if j ∈ s then w j else 0)
      (s := s) (fun j hj => if_neg hj)
    rwa [sum_congr rfl (fun j hj => if_pos hj : ∀ j ∈ s, (if j ∈ s then w j else 0) = w j)] at ha
  apply (hm.sub h0).congr_fun
  intro j
  by_cases hj : j ∈ s <;> simp [tail, hj]

theorem split_sum (s : Finset J) (f : J → ℝ) (h : Summable (fun j => w j * f j)) :
    (∑ j ∈ s, w j * f j) + (∑' j, tail s w j * f j) = (∑' j, w j * f j) := by
  have hs := tail_sum s h.hasSum
  have he : (fun j => tail s w j * f j) = tail s (fun j => w j * f j) := by
    ext j
    by_cases hj : j ∈ s <;> simp [tail, hj]
  rw [he, hs.tsum_eq, add_sub_cancel]

/-- Strict comparison witnessed by a finite partial sum even if the old
cost diverges. Only positive-mass discarded columns need a strict gap. -/
theorem tail_cost_strict {s : Finset J} {g L : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hc : ∀ j, 0 ≤ C j)
    (hm : HasSum (tail s w) g) (hg : 0 < g)
    (hex : ∀ j ∉ s, 0 < w j → L < C j) :
    ∃ u : Finset J, (∑ j ∈ s, w j * C j) + g * L < ∑ j ∈ u, w j * C j := by
  let f := fun j => (if j ∈ s then w j * C j else 0) + tail s w j * L
  have hk := hasSum_sum_of_ne_finset_zero (f := fun j => if j ∈ s then w j * C j else 0)
    (s := s) (fun j hj => if_neg hj)
  rw [sum_congr rfl (show ∀ j ∈ s, (if j ∈ s then w j * C j else 0) = w j * C j
    from fun j hj => if_pos hj)] at hk
  have hf : HasSum f ((∑ j ∈ s, w j * C j) + g * L) := hk.add (hm.mul_right L)
  have hle (j : J) : f j ≤ w j * C j := by
    by_cases hj : j ∈ s
    · simp [f, tail, hj]
    · rcases (hw j).eq_or_lt with hz | hp
      · simp [f, tail, hj, ← hz]
      · simpa [f, tail, hj] using (mul_le_mul_of_nonneg_left (hex j hj hp).le hp.le)
  obtain ⟨i, hi⟩ : ∃ i, 0 < tail s w i := by
    by_contra! hn
    have hz : g ≤ 0 := hasSum_le hn hm hasSum_zero
    exact hg.not_le hz
  have hlt : f i < w i * C i := by
    by_cases hj : i ∈ s
    · simp [tail, hj] at hi
    · simp only [tail, if_neg hj] at hi
      simpa [f, tail, hj] using mul_lt_mul_of_pos_left (hex i hj hi) hi
  by_contra! hn
  have hs := summable_of_sum_le (fun j => mul_nonneg (hw j) (hc j)) hn
  exact (hasSum_lt hle hlt hf hs.hasSum).not_le (hasSum_le_of_sum_le hs.hasSum hn)

/-- Isolate a discarded block of any positive mass g. D is its conditional
law. The actual added weights cost strictly less than a finite partial cost
of the block, even for infinite expected cost. -/
theorem augment {g c₀ : ℝ} (h : Channel M B r) (hR : Prob R) (hcov : Covers B R t)
    (hk : ∀ j, Prob (K j)) (hw : ∀ j, 0 ≤ w j) (hg : 0 < g) (hm : HasSum w g)
    (hc : ∀ j, 0 ≤ C j) (hex : ∀ j, 0 < w j → (1 + t) * c₀ < C j) :
    let Y := fun x => ∑' j, w j * K j x
    let D := fun x => Y x / g
    let a := g • (B *ᵥ (D + t • R))
    Prob D ∧ (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = g * (1 + t) ∧
      M *ᵥ a = Y + (t * g) • R ∧
      ∃ u : Finset J, (∑ i, a i * c₀) < ∑ j ∈ u, w j * C j := by
  intro Y D a
  have hY (x : X) : 0 ≤ Y x := tsum_nonneg (fun j => mul_nonneg (hw j) ((hk j).nonneg x))
  have hmass : ∑ x, Y x = g := law_mass hk hw hm
  have hD : Prob D := by
    refine ⟨fun x => div_nonneg (hY x) hg.le, ?_⟩
    dsimp only [D]
    rw [← sum_div, hmass, div_self hg.ne']
  have ha : a = B *ᵥ (Y + (t * g) • R) := by
    have he : g • D = Y := by
      ext x
      exact mul_div_cancel₀ _ hg.ne'
    dsimp only [a]
    rw [← mulVec_smul, smul_add, he, smul_smul, mul_comm g t]
  have hat : ∑ i, a i = g * (1 + t) := by
    rw [ha, h.inverse_mass]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum, hmass, hR.total]
    ring
  refine ⟨hD, ?_, hat, ?_, ?_⟩
  · rw [ha]
    exact hcov.weighted hY hmass
  · rw [ha, mulVec_mulVec, h.mb, one_mulVec]
  · have hm0 : HasSum (tail ∅ w) g := by simpa [tail] using hm
    obtain ⟨u, hu⟩ := tail_cost_strict hw hc hm0 hg (fun j _ => hex j)
    exact ⟨u, by simpa [← sum_mul, hat, mul_assoc] using hu⟩

/-- Put fixed tests back into the original index space. Repeated indices
are combined, so injectivity or disjointness from the kept part is unnecessary. -/
def deposit (slot : X → J) (a : X → ℝ) (j : J) : ℝ :=
  ∑ i, if slot i = j then a i else 0

theorem deposit_nonneg (slot : X → J) {a : X → ℝ} (ha : ∀ i, 0 ≤ a i)
    (j : J) : 0 ≤ deposit slot a j := by
  apply sum_nonneg
  intro i _
  split
  · exact ha i
  · exact le_rfl

theorem deposit_sum {s : Finset J} {slot : X → J} (hs : ∀ i, slot i ∈ s)
    (a : X → ℝ) (f : J → ℝ) :
    ∑ j ∈ s, deposit slot a j * f j = ∑ i, a i * f (slot i) := by
  simp only [deposit, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, hs, if_true]

def replaceOn (s : Finset J) (w : J → ℝ) (slot : X → J) (a : X → ℝ)
    (z : ℝ) (j : J) : ℝ :=
  if j ∈ s then (w j + deposit slot a j) / z else 0

theorem replace_sum {s : Finset J} {slot : X → J} (hs : ∀ i, slot i ∈ s)
    (w : J → ℝ) (a : X → ℝ) (z : ℝ) (f : J → ℝ) :
    ∑ j ∈ s, replaceOn s w slot a z j * f j =
      ((∑ j ∈ s, w j * f j) + (∑ i, a i * f (slot i))) / z := by
  calc
    _ = ∑ j ∈ s, (w j * f j + deposit slot a j * f j) / z := by
      apply sum_congr rfl
      intro j hj
      rw [replaceOn, if_pos hj, div_mul_eq_mul_div, add_mul]
    _ = _ := by rw [← sum_div, sum_add_distrib, deposit_sum hs]

variable {s : Finset J} {F : X → ℝ} {slot : X → J} {c₀ : ℝ}

/-- The finite LP still uses the original column labels. -/
structure OnList (s : Finset J) (K : J → X → ℝ) (F : X → ℝ)
    (q : ℝ) (w : J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ w j
  outside : ∀ j ∉ s, w j = 0
  mass : ∑ j ∈ s, w j = q
  cap : ∀ x, ∑ j ∈ s, w j * K j x ≤ F x

theorem OnList.feasible (h : OnList s K F q w) : Feasible K F q w := by
  refine ⟨h.nonneg, ?_, fun x => ?_⟩
  · rw [← h.mass]
    exact hasSum_sum_of_ne_finset_zero h.outside
  · have hs := hasSum_sum_of_ne_finset_zero (s := s) (f := fun j => w j * K j x)
      (fun j hj => by simp only [h.outside j hj, zero_mul])
    rw [hs.tsum_eq]
    exact h.cap x

theorem OnList.cost (h : OnList s K F q w) (C : J → ℝ) :
    HasSum (fun j => w j * C j) (∑ j ∈ s, w j * C j) :=
  hasSum_sum_of_ne_finset_zero (fun j hj => by rw [h.outside j hj, zero_mul])

/-- Test labels implementing the columns of the common fixed channel. -/
structure Fixed (s : Finset J) (K : J → X → ℝ) (C : J → ℝ)
    (slot : X → J) (M : Matrix X X ℝ) (c₀ : ℝ) : Prop where
  inside : ∀ i, slot i ∈ s
  kernel : ∀ i x, K (slot i) x = M x i
  price : ∀ i, C (slot i) = c₀

theorem Fixed.law (h : Fixed s K C slot M c₀) (a : X → ℝ) (x : X) :
    ∑ i, a i * K (slot i) x = (M *ᵥ a) x := by
  simp only [mulVec, dotProduct, h.kernel, mul_comm]

/-- A feasible reference point at every admissible mass q. -/
theorem reference (h : Channel M B r) (hR : Prob R) (hr : 0 ≤ r)
    (hmin : ∀ i, r ≤ R i) (fix : Fixed s K C slot M c₀)
    (hq : 0 ≤ q) (hfit : ∀ x, q * R x ≤ F x) :
    OnList s K F q (deposit slot (q • (B *ᵥ R))) := by
  refine ⟨deposit_nonneg _ (fun i => mul_nonneg hq
    (le_trans (by positivity) (h.margin hr hR hmin i))), ?_, ?_, ?_⟩
  · intro j hj
    apply sum_eq_zero
    intro i _
    exact if_neg (fun he : slot i = j => hj (he ▸ fix.inside i))
  · have hs := deposit_sum fix.inside (q • (B *ᵥ R)) (fun _ => 1)
    simpa only [mul_one, Pi.smul_apply, smul_eq_mul, ← mul_sum, h.inverse_mass, hR.total] using hs
  · intro x
    rw [deposit_sum fix.inside _ (fun j => K j x), fix.law, mulVec_smul, mulVec_mulVec,
      h.mb, one_mulVec, Pi.smul_apply, smul_eq_mul]
    exact hfit x

/-- g is discarded mass on the scale of (4). The normalized fraction
is g/q. Real division at q=0 is harmless because then g=0. -/
structure Replacement (s : Finset J) (K : J → X → ℝ) (C : J → ℝ)
    (F R : X → ℝ) (t c₀ q g : ℝ) (w v : J → ℝ) : Prop where
  tailMass : HasSum (tail s w) g
  range : 0 ≤ g ∧ g ≤ q
  plan : OnList s K F q v
  law : ∀ x, ∑ j ∈ s, v j * K j x =
    ((∑' j, w j * K j x) + t * g * R x) / (1 + t * (g / q))
  price : ∑ j ∈ s, v j * C j =
    ((∑ j ∈ s, w j * C j) + g * ((1 + t) * c₀)) / (1 + t * (g / q))
  strict : 0 < g → ∃ u : Finset J,
    (∑ j ∈ s, w j * C j) + g * ((1 + t) * c₀) < ∑ j ∈ u, w j * C j
  dominates : ∃ u : Finset J, ∑ j ∈ s, v j * C j ≤ ∑ j ∈ u, w j * C j

/-- Nonnegativity is only needed for the actual discarded submeasure. -/
def SafeTail (s : Finset J) (K : J → X → ℝ) (w : J → ℝ) (B : Matrix X X ℝ)
    (R : X → ℝ) (q t : ℝ) : Prop :=
  let Y := fun x => ∑' j, tail s w j * K j x
  let g := q - ∑ j ∈ s, w j
  ∀ i, 0 ≤ (B *ᵥ (Y + (t * g) • R)) i

/-- Replace an arbitrary expensive complement in one operation.
No summability of w*C is needed. -/
theorem replace_safe (h : Channel M B r) (hR : Prob R) (ht : 0 ≤ t)
    (hsafe : SafeTail s K w B R q t) (fix : Fixed s K C slot M c₀)
    (hk : ∀ j, Prob (K j)) (hc : ∀ j, 0 ≤ C j)
    (hex : ∀ j ∉ s, 0 < w j → (1 + t) * c₀ < C j)
    (hfit : ∀ x, q * R x ≤ F x) (hw : Feasible K F q w) :
    ∃ v, Replacement s K C F R t c₀ q (q - ∑ j ∈ s, w j) w v := by
  let g := q - ∑ j ∈ s, w j
  have hm : HasSum (tail s w) g := tail_sum s hw.mass
  have hn := tail_nonneg s hw.nonneg
  have hg : 0 ≤ g := hm.nonneg hn
  have hgq : g ≤ q := sub_le_self _ (sum_nonneg (fun j _ => hw.nonneg j))
  have hq : 0 ≤ q := hg.trans hgq
  have hfrac : g / q * q = g := by
    rcases hq.eq_or_lt with he | hp
    · have hz : g = 0 := le_antisymm (hgq.trans he.ge) hg
      simp [hz]
    · exact div_mul_cancel₀ _ hp.ne'
  let z := 1 + t * (g / q)
  have hz1 : 1 ≤ z := le_add_of_nonneg_right (mul_nonneg ht (div_nonneg hg hq))
  have hz : 0 < z := zero_lt_one.trans_le hz1
  let Y := fun x => ∑' j, tail s w j * K j x
  have hYm : ∑ x, Y x = g := law_mass hk hn hm
  let a := B *ᵥ (Y + (t * g) • R)
  have ha (i : X) : 0 ≤ a i := hsafe i
  have ham : ∑ i, a i = g * (1 + t) := by
    dsimp only [a]
    rw [h.inverse_mass]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hYm, hR.total]
    ring
  let v := replaceOn s w slot a z
  have hv (j : J) : 0 ≤ v j := by
    dsimp only [v, replaceOn]
    split
    · exact div_nonneg (add_nonneg (hw.nonneg j) (deposit_nonneg _ ha j)) hz.le
    · exact le_rfl
  have hl (x : X) : ∑ j ∈ s, v j * K j x =
      ((∑' j, w j * K j x) + t * g * R x) / z := by
    dsimp only [v]
    rw [replace_sum fix.inside w a z (fun j => K j x), fix.law]
    dsimp only [a, Y]
    rw [mulVec_mulVec, h.mb, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← add_assoc, split_sum s (fun j => K j x) (sum_law hk hw.nonneg hw.mass x)]
  have hplan : OnList s K F q v := by
    refine ⟨hv, fun j hj => if_neg hj, ?_, fun x => ?_⟩
    · have hs := replace_sum fix.inside w a z (fun _ => 1)
      simp only [mul_one, ham] at hs
      dsimp only [v]
      rw [hs, div_eq_iff hz.ne']
      change (∑ j ∈ s, w j) + g * (1 + t) = q * (1 + t * (g / q))
      have he : q * (t * (g / q)) = t * g := by rw [mul_comm q, mul_assoc, hfrac]
      rw [mul_add q, he]
      dsimp only [g]
      ring
    · rw [hl, div_le_iff hz]
      have haux := mul_le_mul_of_nonneg_left (hfit x) (mul_nonneg ht (div_nonneg hg hq))
      rw [← mul_assoc, mul_assoc t (g / q) q, hfrac] at haux
      change _ ≤ F x * (1 + t * (g / q))
      linarith [hw.cap x]
  have hp : ∑ j ∈ s, v j * C j =
      ((∑ j ∈ s, w j * C j) + g * ((1 + t) * c₀)) / z := by
    dsimp only [v]
    rw [replace_sum fix.inside]
    simp only [fix.price, ← sum_mul, ham, mul_assoc]
  have hs := fun hpos : 0 < g => tail_cost_strict hw.nonneg hc hm hpos hex
  refine ⟨v, hm, ⟨hg, hgq⟩, hplan, hl, hp, hs, ?_⟩
  have hcost := sum_nonneg (s := s) (fun j _ => mul_nonneg (hv j) (hc j))
  have hbound := (le_mul_of_one_le_right hcost hz1).trans (le_of_eq ((eq_div_iff hz.ne').mp hp))
  rcases hg.eq_or_lt with he | hpos
  · exact ⟨s, by simpa [← he] using hbound⟩
  · obtain ⟨u, hu⟩ := hs hpos
    exact ⟨u, hbound.trans hu.le⟩

/-- Replace an arbitrary expensive complement in one operation.
No summability of w*C is needed. -/
theorem replace (h : Channel M B r) (hR : Prob R) (ht : 0 ≤ t)
    (hcov : Covers B R t) (fix : Fixed s K C slot M c₀)
    (hk : ∀ j, Prob (K j)) (hc : ∀ j, 0 ≤ C j)
    (hex : ∀ j ∉ s, 0 < w j → (1 + t) * c₀ < C j)
    (hfit : ∀ x, q * R x ≤ F x) (hw : Feasible K F q w) :
    ∃ v, Replacement s K C F R t c₀ q (q - ∑ j ∈ s, w j) w v := by
  apply replace_safe h hR ht _ fix hk hc hex hfit hw
  have hn := tail_nonneg s hw.nonneg
  exact hcov.weighted (fun x => tsum_nonneg (fun j => mul_nonneg (hn j) ((hk j).nonneg x)))
    (law_mass hk hn (tail_sum s hw.mass))

variable {g : ℝ} {v : J → ℝ}

/-- The book's probability-scale law. -/
theorem Replacement.normalized (h : Replacement s K C F R t c₀ q g w v)
    (hq : 0 < q) (x : X) :
    0 ≤ g / q ∧ g / q ≤ 1 ∧
    (∑ j ∈ s, v j * K j x) / q =
      ((∑' j, w j * K j x) / q + t * (g / q) * R x) / (1 + t * (g / q)) := by
  refine ⟨div_nonneg h.range.1 hq.le, (div_le_one hq).mpr h.range.2, ?_⟩
  rw [h.law, div_right_comm, add_div]
  congr 2
  ring

/-- Strict improvement in the usual real-valued objective when the old
cost is finite. The statement with partial sums applies without this condition. -/
theorem Replacement.cheaper (h : Replacement s K C F R t c₀ q g w v)
    (ht : 0 ≤ t) (hw : ∀ j, 0 ≤ w j) (hc : ∀ j, 0 ≤ C j)
    (hg : 0 < g) {p : ℝ} (hp : HasSum (fun j => w j * C j) p) :
    (∑ j ∈ s, v j * C j) < p := by
  obtain ⟨u, hu⟩ := h.strict hg
  have hq := h.range.1.trans h.range.2
  have hz : 1 ≤ 1 + t * (g / q) := le_add_of_nonneg_right (mul_nonneg ht (div_nonneg hg.le hq))
  have hn := sum_nonneg (s := s) (fun j _ => mul_nonneg (h.plan.nonneg j) (hc j))
  have he := (eq_div_iff (zero_lt_one.trans_le hz).ne').mp h.price
  have hlo := (le_mul_of_one_le_right hn hz).trans he.le
  exact (hlo.trans_lt hu).trans_le (sum_le_hasSum u (fun j _ => mul_nonneg (hw j) (hc j)) hp)

private theorem closed_all {A L : Type*} [TopologicalSpace A] (p : A → L → Prop)
    (h : ∀ i, IsClosed {a | p a i}) : IsClosed {a | ∀ i, p a i} := by
  simp only [Set.setOf_forall]
  exact isClosed_iInter h

theorem compact_plans (s : Finset J) (K : J → X → ℝ) (F : X → ℝ) (q : ℝ) (hq : 0 ≤ q) :
    IsCompact {w | OnList s K F q w} := by
  have hbox : IsCompact (Set.univ.pi (fun _ : J => Set.Icc (0:ℝ) q)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply hbox.of_isClosed_subset
  · have hn : IsClosed {w : J → ℝ | ∀ j, 0 ≤ w j} :=
      closed_all _ (fun j => isClosed_le continuous_const (continuous_apply j))
    have hout : IsClosed {w : J → ℝ | ∀ j, j ∉ s → w j = 0} := by
      apply closed_all
      intro j
      by_cases hj : j ∈ s
      · simp [hj]
      · simp only [hj, not_false_eq_true, true_implies]
        exact isClosed_eq (continuous_apply j) continuous_const
    have hm : IsClosed {w : J → ℝ | ∑ j ∈ s, w j = q} :=
      isClosed_eq (continuous_finset_sum s (fun j _ => continuous_apply j)) continuous_const
    have hl : IsClosed {w : J → ℝ | ∀ x, ∑ j ∈ s, w j * K j x ≤ F x} :=
      closed_all _ (fun x => isClosed_le (continuous_finset_sum s
        (fun j _ => (continuous_apply j).mul continuous_const)) continuous_const)
    have e : {w | OnList s K F q w} =
        {w : J → ℝ | ∀ j, 0 ≤ w j} ∩ ({w | ∀ j, j ∉ s → w j = 0} ∩
        ({w | ∑ j ∈ s, w j = q} ∩ {w | ∀ x, ∑ j ∈ s, w j * K j x ≤ F x})) := by
      ext w
      exact ⟨fun h => ⟨h.nonneg, h.outside, h.mass, h.cap⟩,
        fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
    rw [e]
    exact hn.inter (hout.inter (hm.inter hl))
  · intro w hw j _
    have h : OnList s K F q w := hw
    refine ⟨h.nonneg j, ?_⟩
    by_cases hj : j ∈ s
    · exact (single_le_sum (fun i _ => h.nonneg i) hj).trans h.mass.le
    · rw [h.outside j hj]
      exact hq

/-- A finite feasible plan with cost at most a finite partial cost of
every feasible competitor. This compares against divergent series as well. -/
structure Optimal (s : Finset J) (K : J → X → ℝ) (C : J → ℝ)
    (F : X → ℝ) (q : ℝ) (v : J → ℝ) : Prop where
  plan : OnList s K F q v
  best : ∀ w, Feasible K F q w → ∃ u : Finset J, ∑ j ∈ s, v j * C j ≤ ∑ j ∈ u, w j * C j

theorem Optimal.le (h : Optimal s K C F q v) (hc : ∀ j, 0 ≤ C j)
    (hw : Feasible K F q w) {p : ℝ} (hp : HasSum (fun j => w j * C j) p) :
    ∑ j ∈ s, v j * C j ≤ p := by
  obtain ⟨u, hu⟩ := h.best w hw
  exact hu.trans (sum_le_hasSum u (fun j _ => mul_nonneg (hw.nonneg j) (hc j)) hp)

theorem optimal_of_dominance (hq : 0 ≤ q) (href : ∃ v, OnList s K F q v)
    (dom : ∀ w, Feasible K F q w → ∃ v, OnList s K F q v ∧
      ∃ u : Finset J, (∑ j ∈ s, v j * C j) ≤ ∑ j ∈ u, w j * C j) :
    ∃ v, Optimal s K C F q v := by
  have hcont : Continuous (fun w : J → ℝ => ∑ j ∈ s, w j * C j) :=
    continuous_finset_sum s (fun j _ => (continuous_apply j).mul continuous_const)
  obtain ⟨v, hv, hbest⟩ := (compact_plans s K F q hq).exists_isMinOn
    href hcont.continuousOn
  refine ⟨v, hv, fun w hw => ?_⟩
  obtain ⟨u, hu, d, hd⟩ := dom w hw
  have hmincost : (∑ j ∈ s, v j * C j) ≤ ∑ j ∈ s, u j * C j := hbest hu
  exact ⟨d, hmincost.trans hd⟩

/-- The same list works simultaneously at all admissible read budgets. -/
def Cut (s : Finset J) (K : J → X → ℝ) (C : J → ℝ)
    (F R : X → ℝ) (t c₀ q₀ : ℝ) : Prop :=
  (∀ j, j ∈ s ↔ C j ≤ (1 + t) * c₀) ∧
  ∀ q : ℝ, 0 ≤ q → q ≤ q₀ →
    (∀ w, Feasible K F q w →
      ∃ v, Replacement s K C F R t c₀ q (q - ∑ j ∈ s, w j) w v) ∧
    (∃ v, Optimal s K C F q v)

theorem cut_of_cover (h : Channel M B r) (hr : 0 ≤ r)
    (hR : Prob R) (hmin : ∀ x, r ≤ R x) (ht : 0 ≤ t) (hcov : Covers B R t)
    (fix : Fixed s K C slot M c₀) (hk : ∀ j, Prob (K j)) (hc : ∀ j, 0 ≤ C j)
    (hs : ∀ j, j ∈ s ↔ C j ≤ (1 + t) * c₀)
    {q₀ : ℝ} (hF : ∀ x, F x = q₀ * R x) :
    Cut s K C F R t c₀ q₀ := by
  refine ⟨hs, ?_⟩
  intro q hq hle
  have hfit (x : X) : q * R x ≤ F x := by
    rw [hF]
    exact mul_le_mul_of_nonneg_right hle (hR.nonneg x)
  have hrpl := fun w (hw : Feasible K F q w) =>
    replace h hR ht hcov fix hk hc
      (fun j hj _ => lt_of_not_ge fun he => hj ((hs j).mpr he)) hfit hw
  refine ⟨hrpl, ?_⟩
  have href := reference h hR hr hmin fix hq hfit
  apply optimal_of_dominance hq ⟨_, href⟩
  intro w hw
  obtain ⟨v, hv⟩ := hrpl w hw
  exact ⟨v, hv.plan, hv.dominates⟩

/-! ### Extra bound under simultaneous sign reversal -/

/-- A symmetry of the capacity and the priced dictionary. -/
structure Reflection (K : J → X → ℝ) (C : J → ℝ) (F : X → ℝ)
    (σ : X → X) (τ : J ≃ J) : Prop where
  apart : ∀ x, σ x ≠ x
  twice : ∀ j, τ (τ j) = j
  same : ∀ x, F (σ x) = F x
  kernel : ∀ j x, K (τ j) x = K j (σ x)
  price : ∀ j, C (τ j) = C j

variable {σ : X → X} {τ : J ≃ J}

def average (τ : J ≃ J) (w : J → ℝ) (j : J) : ℝ :=
  (w j + w (τ j)) * (1 / 2)

/-- Two distinct atoms with the same mass each take at most half. -/
theorem pair_bound {Y : X → ℝ} (hn : ∀ x, 0 ≤ Y x)
    (hd : ∀ x, σ x ≠ x) (hs : ∀ x, Y (σ x) = Y x) (x : X) :
    Y x ≤ (∑ y, Y y) / 2 := by
  have hh := sum_le_sum_of_subset_of_nonneg (f := Y) (subset_univ {σ x, x})
    (fun y _ _ => hn y)
  rw [sum_pair (hd x), hs] at hh
  linarith

/-- With a paired reference alone, t = 2/7 covers even asymmetric D. -/
theorem Channel.paired_cover (h : Channel M B r) (hr : 0 ≤ r)
    (hmin : ∀ x, r ≤ R x) (hhalf : ∀ x, R x ≤ 1 / 2) :
    Covers B R (2 / 7) := by
  apply covers_iff.mpr
  intro d hd i
  have hb := h.box_lower hr (by norm_num : (0:ℝ) ≤ 1 / 2) hmin hhalf i
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [h.floor_any hd i]

theorem Reflection.feasible (e : Reflection K C F σ τ) (hk : ∀ j, Prob (K j))
    (hw : Feasible K F q w) : Feasible K F q (average τ w) := by
  have hm : HasSum (fun j => w (τ j)) q := τ.hasSum_iff.mpr hw.mass
  refine ⟨fun j => mul_nonneg (add_nonneg (hw.nonneg j) (hw.nonneg (τ j))) (by norm_num),
    ?_, fun x => ?_⟩
  · have hh := (hw.mass.add hm).mul_right (1 / 2)
    rwa [show (q + q) * (1 / 2) = q by ring] at hh
  · have ha := (sum_law hk hw.nonneg hw.mass x).hasSum
    have hb := τ.hasSum_iff.mpr (sum_law hk hw.nonneg hw.mass (σ x)).hasSum
    have he : HasSum (fun j => average τ w j * K j x)
        (((∑' j, w j * K j x) + (∑' j, w j * K j (σ x))) * (1 / 2)) := by
      apply ((ha.add hb).mul_right (1 / 2)).congr_fun
      intro j
      dsimp only [average, Function.comp_apply]
      rw [← e.kernel, e.twice]
      ring
    rw [he.tsum_eq]
    have hc := hw.cap (σ x)
    rw [e.same] at hc
    linarith [hw.cap x]

/-- Averaging cannot increase cost. A finite bound survives the reindexing. -/
theorem Reflection.partial (e : Reflection K C F σ τ) (hn : ∀ j, 0 ≤ w j)
    (hc : ∀ j, 0 ≤ C j) (u : Finset J) :
    ∃ z : Finset J, (∑ j ∈ u, average τ w j * C j) ≤ ∑ j ∈ z, w j * C j := by
  let z := u ∪ u.image τ
  have h0 (j : J) := mul_nonneg (hn j) (hc j)
  have hsub (d : Finset J) (h : d ⊆ z) : (∑ j ∈ d, w j * C j) ≤ ∑ j ∈ z, w j * C j :=
    sum_le_sum_of_subset_of_nonneg h (fun j _ _ => h0 j)
  have hl := hsub u (subset_union_left)
  have hr := hsub (u.image τ) (subset_union_right)
  rw [sum_image τ.injective.injOn] at hr
  simp only [e.price] at hr
  refine ⟨z, ?_⟩
  have he (j : J) : average τ w j * C j = (w j * C j + w (τ j) * C j) * (1 / 2) := by
    unfold average
    ring
  simp only [he, ← sum_mul, sum_add_distrib]
  linarith

/-- Both the reference and the discarded part now occur in equal pairs. -/
theorem Reflection.safe (e : Reflection K C F σ τ) (h : Channel M B r)
    (hr : 0 ≤ r) (hmin : ∀ x, r ≤ R x) (hhalf : ∀ x, R x ≤ 1 / 2)
    (hk : ∀ j, Prob (K j)) (hw : Feasible K F q (average τ w))
    (hs : ∀ j, τ j ∈ s ↔ j ∈ s) :
    SafeTail s K (average τ w) B R q (1 / 7) := by
  let a := tail s (average τ w)
  let g := q - ∑ j ∈ s, average τ w j
  have hm : HasSum a g := tail_sum s hw.mass
  have hn := tail_nonneg s hw.nonneg
  have hg := hm.nonneg hn
  let Y := fun x => ∑' j, a j * K j x
  have hY (x : X) : 0 ≤ Y x := tsum_nonneg (fun j => mul_nonneg (hn j) ((hk j).nonneg x))
  have hy (x : X) : Y (σ x) = Y x := by
    have ha (j : J) : a (τ j) = a j := by simp [a, tail, hs, average, e.twice, add_comm]
    dsimp only [Y]
    rw [← τ.tsum_eq (fun j => a j * K j x)]
    simp only [ha, e.kernel]
  have hceil (x : X) : Y x ≤ g / 2 := by
    have hh := pair_bound hY e.apart hy x
    rw [show (∑ i, Y i) = g from law_mass hk hn hm] at hh
    exact hh
  intro i
  change 0 ≤ (B *ᵥ (Y + ((1 / 7) * g) • R)) i
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := h.box_lower hr (by norm_num : (0:ℝ) ≤ 1 / 2) hmin hhalf i
  have h2 := h.box_lower le_rfl (div_nonneg hg (by norm_num : (0:ℝ) ≤ 2)) hY hceil i
  linarith [mul_le_mul_of_nonneg_left h1 hg]

end Mixtures

section Thresholds

open Filter

/-- Reciprocal likelihood ratio of a single positive reply. -/
def odds (l : ℝ) : ℝ := (1 - l) / (1 + l)

/-- Reliability at integer threshold k, including k=0 and exact replies. -/
def reliability (l : ℝ) (k : ℕ) : ℝ :=
  (1 - odds l ^ k) / (1 + odds l ^ k)

theorem odds_range {l : ℝ} (hp : 0 < l) (hu : l ≤ 1) :
    0 ≤ odds l ∧ odds l < 1 := by
  unfold odds
  exact ⟨div_nonneg (sub_nonneg.mpr hu) (by linarith),
    (div_lt_iff (by linarith : 0 < 1 + l)).mpr (by linarith)⟩

/-- For noisy replies this is exactly tanh(k atanh l), with atanh
written as the real half log odds. -/
theorem reliability_tanh {l : ℝ} (hp : 0 < l) (hu : l < 1) (k : ℕ) :
    reliability l k = Real.tanh (k * (Real.log ((1 + l) / (1 - l)) / 2)) := by
  let x : ℝ := k * (Real.log ((1 + l) / (1 - l)) / 2)
  have ho : 0 < odds l := div_pos (by linarith) (by linarith)
  have hl : Real.log (odds l) = -Real.log ((1 + l) / (1 - l)) := by
    rw [← Real.log_inv, inv_div]
    rfl
  have he : odds l ^ k = Real.exp (-x) / Real.exp x := by
    rw [← Real.exp_sub, show -x - x = (k:ℝ) * Real.log (odds l) by
      rw [hl]
      dsimp only [x]
      ring, Real.exp_nat_mul, Real.exp_log ho]
  change (1 - odds l ^ k) / (1 + odds l ^ k) = Real.tanh x
  rw [he, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp

theorem reliability_zero (l : ℝ) : reliability l 0 = 0 := by simp [reliability]

theorem reliability_exact {k : ℕ} (hk : 0 < k) : reliability 1 k = 1 := by
  simp [reliability, odds, zero_pow hk.ne']

theorem reliability_lower {l : ℝ} (hp : 0 < l) (hu : l ≤ 1) {k : ℕ} (hk : 0 < k) :
    l ≤ reliability l k := by
  obtain ⟨h0,h1⟩ := odds_range hp hu
  have he := pow_le_pow_of_le_one h0 h1.le (show 1 ≤ k from hk)
  rw [pow_one] at he
  have hh : odds l ^ k * (1 + l) ≤ 1 - l := (le_div_iff (by linarith : 0 < 1 + l)).mp he
  apply (le_div_iff (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg h0 k))).mpr
  linarith

theorem reliability_range {l : ℝ} (hp : 0 < l) (hu : l ≤ 1) (k : ℕ) :
    0 ≤ reliability l k ∧ reliability l k ≤ 1 := by
  have ho := pow_nonneg (odds_range hp hu).1 k
  constructor
  · cases k with
    | zero => rw [reliability_zero]
    | succ n => exact hp.le.trans (reliability_lower hp hu (Nat.succ_pos n))
  · exact (div_le_iff (by linarith : 0 < 1 + odds l ^ k)).mpr (by linarith)

theorem reliability_limit {l : ℝ} (hp : 0 < l) (hu : l ≤ 1) :
    Tendsto (reliability l) atTop (nhds 1) := by
  obtain ⟨h0,h1⟩ := odds_range hp hu
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hh := (hc.sub hz).div (hc.add hz) (by norm_num)
  simpa only [sub_zero, add_zero, div_one, Pi.div_def, reliability] using hh

variable {I : Type*} [Fintype I] {L : I → ℝ}

/-- Finite coordinates allow a common sufficiently large noisy threshold.
Exact positions use one. -/
theorem thresholds_exist (hp : ∀ i, 0 < L i) (hu : ∀ i, L i ≤ 1) (hr : 0 < r) :
    ∃ d : I → ℕ, (∀ i, 0 < d i) ∧ (∀ i, L i = 1 → d i = 1) ∧
      (∏ i, (reliability (L i) (d i))⁻¹) - 1 ≤ r / 2 := by
  let d := fun (i : I) (n : ℕ) => if L i = 1 then 1 else n
  have hi (i : I) : Tendsto (fun n => (reliability (L i) (d i n))⁻¹) atTop (nhds 1) := by
    by_cases he : L i = 1
    · simp only [d, he, if_true, reliability_exact Nat.one_pos, inv_one]
      exact tendsto_const_nhds
    · simpa only [d, if_neg he, inv_one] using
        (reliability_limit (hp i) (hu i)).inv₀ one_ne_zero
  have hall := tendsto_finset_prod (f := fun i n => (reliability (L i) (d i n))⁻¹)
    (a := fun _ => 1) univ (fun i _ => hi i)
  rw [prod_const_one] at hall
  have he : ∀ᶠ n in atTop, (∏ i, (reliability (L i) (d i n))⁻¹) < 1 + r / 2 :=
    hall.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n, hn, hb⟩ := ((eventually_gt_atTop 0).and he).exists
  refine ⟨fun i => d i n, ?_, ?_, by linarith⟩
  · intro i
    dsimp only [d]
    split <;> simp [hn]
  · intro i h
    simp [d, h]

def charge (L : I → ℝ) (k : I → ℕ) : ℝ :=
  ∑ i, (k i : ℝ) * reliability (L i) (k i) / L i

theorem charge_lower (hp : ∀ i, 0 < L i) (hu : ∀ i, L i ≤ 1) (k : I → ℕ) :
    (∑ i, (k i : ℝ)) ≤ charge L k := by
  apply sum_le_sum
  intro i _
  by_cases hz : k i = 0
  · simp [hz]
  · apply (le_div_iff (hp i)).mpr
    exact mul_le_mul_of_nonneg_left (reliability_lower (hp i) (hu i) (Nat.pos_of_ne_zero hz))
      (Nat.cast_nonneg _)

theorem charge_nonneg (hp : ∀ i, 0 < L i) (hu : ∀ i, L i ≤ 1) (k : I → ℕ) :
    0 ≤ charge L k :=
  (sum_nonneg (fun _ _ => Nat.cast_nonneg _)).trans (charge_lower hp hu k)

variable {J : Type*} {sign : J → I → Bool} {level : J → I → ℕ}

/-- Works for any subset of the sign/threshold pairs, including the
restriction to zero or one at exact positions. -/
theorem finite_prices (hp : ∀ i, 0 < L i) (hu : ∀ i, L i ≤ 1)
    (hinj : Function.Injective (fun j => (sign j, level j))) (b : ℝ) :
    {j | charge L (level j) ≤ b}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt b
  have hfin := (Set.finite_univ (α := I → Bool)).prod
    (Set.Finite.pi (fun _ : I => Set.finite_le_nat n))
  apply (hfin.preimage hinj.injOn).subset
  intro j hj
  refine ⟨Set.mem_univ _, fun i _ => ?_⟩
  have hb : (∑ a, (level j a : ℝ)) ≤ b := (charge_lower hp hu _).trans hj
  have hi : (level j i : ℝ) ≤ b :=
    (single_le_sum (fun a _ => Nat.cast_nonneg (level j a)) (mem_univ i)).trans hb
  exact Nat.cast_le.mp (hi.trans hn.le)

/-- Column labels in (4). At an exact position only zero and one are legal. -/
def Component (L : I → ℝ) :=
  {p : (I → Bool) × (I → ℕ) // ∀ i, L i = 1 → p.2 i ≤ 1}

instance [DecidableEq I] : DecidableEq (Component L) := by
  unfold Component
  infer_instance

def signs (j : Component L) : I → Bool := j.val.1

def levels (j : Component L) : I → ℕ := j.val.2

def price (j : Component L) : ℝ := charge L (levels j)

def kernel (j : Component L) (x : I → Bool) : ℝ :=
  cube (fun i => reliability (L i) (levels j i)) x (signs j)

variable [DecidableEq I]

theorem kernel_prob (hp : ∀ i, 0 < L i) (hu : ∀ i, L i ≤ 1) (j : Component L) :
    Prob (kernel j) :=
  cube_prob (m := fun i => reliability (L i) (levels j i))
    (fun i => (reliability_range (hp i) (hu i) _).1)
    (fun i => (reliability_range (hp i) (hu i) _).2) (signs j)

def target (F : X → ℝ) (x : X) : ℝ := F x / ∑ y, F y

theorem target_prob {F : X → ℝ} (hf : ∀ x, 0 ≤ F x) (hq : 0 < ∑ x, F x) :
    Prob (target F) := by
  refine ⟨fun x => div_nonneg (hf x) hq.le, ?_⟩
  unfold target
  rw [← sum_div, div_self hq.ne']

/-- Pointwise formulation of the threshold test against the minimum. -/
def Admissible (L : I → ℝ) (F : (I → Bool) → ℝ) (d : I → ℕ) : Prop :=
  (∀ i, 0 < d i) ∧ (∀ i, L i = 1 → d i = 1) ∧
  ∀ x, (∏ i, (reliability (L i) (d i))⁻¹) - 1 ≤ target F x / 2

variable {F : (I → Bool) → ℝ} {d : I → ℕ}

theorem admissible_exists (hp : ∀ i, 0 < L i) (hu : ∀ i, L i ≤ 1)
    (hf : ∀ x, 0 < F x) : ∃ d, Admissible L F d := by
  obtain ⟨x, _, hx⟩ := exists_min_image univ (target F) univ_nonempty
  have hq : 0 < ∑ y, F y := sum_pos (fun y _ => hf y) univ_nonempty
  have hpos : 0 < target F x := div_pos (hf x) hq
  obtain ⟨d, hd, he, hbound⟩ := thresholds_exist hp hu hpos
  exact ⟨d, hd, he, fun y => hbound.trans (div_le_div_of_nonneg_right
    (hx y (mem_univ y)) (by norm_num))⟩

/-- Separate the construction of the common list and channel from the
choice of a compensation coefficient. -/
theorem dictionary (hp : ∀ i, 0 < L i) (hu : ∀ i, L i ≤ 1)
    (hf : ∀ x, 0 ≤ F x) (hq : 0 < ∑ x, F x) (hd : Admissible L F d)
    (ht : 0 ≤ t) :
    ∃ (s : Finset (Component L)) (slot : (I → Bool) → Component L)
      (A E : Matrix (I → Bool) (I → Bool) ℝ) (b : ℝ),
      (∀ j, j ∈ s ↔ price j ≤ (1 + t) * charge L d) ∧
      Fixed s kernel price slot A (charge L d) ∧ Channel A E b ∧
      0 ≤ b ∧ ∀ x, b ≤ target F x := by
  obtain ⟨x, _, hx⟩ := exists_min_image univ (target F) univ_nonempty
  have hR := target_prob hf hq
  let m := fun i => reliability (L i) (d i)
  have hm (i : I) : 0 < m i := (hp i).trans_le (reliability_lower (hp i) (hu i) (hd.1 i))
  have h := cube_channel hm (fun i => (reliability_range (hp i) (hu i) _).2) (hd.2.2 x)
  have hmin := fun y => hx y (mem_univ _)
  have hfin : {j : Component L | price j ≤ (1 + t) * charge L d}.Finite := by
    apply finite_prices (sign := signs) (level := levels) hp hu
    intro a b hab
    exact Subtype.ext hab
  let s := hfin.toFinset
  have hs (j : Component L) : j ∈ s ↔ price j ≤ (1 + t) * charge L d := hfin.mem_toFinset
  let slot := fun y : I → Bool =>
    (⟨(y,d), fun i hi => (hd.2.1 i hi).le⟩ : Component L)
  have hfix : Fixed s kernel price slot (cube m) (charge L d) := by
    refine ⟨fun i => (hs _).mpr ?_, fun _ _ => rfl, fun _ => rfl⟩
    change charge L d ≤ (1 + t) * charge L d
    exact le_mul_of_one_le_left (charge_nonneg hp hu d) (le_add_of_nonneg_right ht)
  exact ⟨s, slot, _, _, _, hs, hfix, h, hR.nonneg x, hmin⟩

/-- Chapter 7, Theorem 4, for the actual space of binary threshold tests.
The list contains every column at equality. It is chosen before q. -/
theorem theorem4 (hp : ∀ i, 0 < L i) (hu : ∀ i, L i ≤ 1)
    (hf : ∀ x, 0 ≤ F x) (hq : 0 < ∑ x, F x) (hd : Admissible L F d) :
    ∃ s : Finset (Component L),
      (∀ j, j ∈ s ↔ price j ≤ 4 * charge L d / 3) ∧
      Cut s kernel price F (target F) (1 / 3) (charge L d) (∑ x, F x) := by
  obtain ⟨s, slot, A, E, b, hs, hfix, h, hb, hmin⟩ :=
    dictionary hp hu hf hq hd (by norm_num : (0:ℝ) ≤ 1 / 3)
  have hR := target_prob hf hq
  refine ⟨s, ?_, cut_of_cover h hb hR hmin (by norm_num) (h.third hb hR hmin)
    hfix (kernel_prob hp hu) (fun j => charge_nonneg hp hu (levels j)) hs
    (fun y => (mul_div_cancel₀ (F y) hq.ne').symm)⟩
  intro j
  rw [hs, show (1 + 1 / 3 : ℝ) * charge L d = 4 * charge L d / 3 by ring]

/-! ### The additional symmetry of the two-face capacity -/

def opposite (x : I → Bool) : I → Bool := fun i => !(x i)

theorem opposite_twice (x : I → Bool) : opposite (opposite x) = x := by
  ext i
  simp [opposite]

def reverseSigns (j : Component L) : Component L :=
  ⟨(opposite (signs j), levels j), j.property⟩

theorem reverse_twice (j : Component L) : reverseSigns (reverseSigns j) = j := by
  apply Subtype.ext
  exact Prod.ext (opposite_twice (signs j)) rfl

def reversal (L : I → ℝ) : Component L ≃ Component L :=
  ⟨reverseSigns, reverseSigns, reverse_twice, reverse_twice⟩

/-- A face law P and its simultaneous sign reversal have an even overlap. -/
theorem overlap_even (P : (I → Bool) → ℝ) (x : I → Bool) :
    min (P (opposite x)) (P (opposite (opposite x))) = min (P x) (P (opposite x)) := by
  rw [opposite_twice, min_comm]

theorem opposite_ne [Nonempty I] (x : I → Bool) : opposite x ≠ x := by
  intro hx
  obtain ⟨i⟩ := ‹Nonempty I›
  have hi := congrFun hx i
  simp [opposite] at hi

theorem reflection [Nonempty I] (L : I → ℝ) (he : ∀ x, F (opposite x) = F x) :
    Reflection kernel price F opposite (reversal L) := by
  refine ⟨opposite_ne, reverse_twice, he, ?_, fun _ => rfl⟩
  intro j x
  change (∏ i, bit (reliability (L i) (levels j i)) (x i) (!(signs j i))) =
    ∏ i, bit (reliability (L i) (levels j i)) (!(x i)) (signs j i)
  apply prod_congr rfl
  intro i _
  cases x i <;> cases signs j i <;> simp [bit]

theorem target_half [Nonempty I] (he : ∀ x, F (opposite x) = F x)
    (hR : Prob (target F)) (x : I → Bool) : target F x ≤ 1 / 2 := by
  have hs (y : I → Bool) : target F (opposite y) = target F y := by
    simp only [target, he]
  have hh := pair_bound hR.nonneg opposite_ne hs x
  rwa [hR.total] at hh

/-- A stronger cutoff with the original, unsymmetrized replacement law. -/
theorem paired_cut [Nonempty I] (hp : ∀ i, 0 < L i) (hu : ∀ i, L i ≤ 1)
    (hf : ∀ x, 0 ≤ F x) (hq : 0 < ∑ x, F x) (hd : Admissible L F d)
    (he : ∀ x, F (opposite x) = F x) :
    ∃ s : Finset (Component L),
      (∀ j, j ∈ s ↔ price j ≤ 9 * charge L d / 7) ∧
      Cut s kernel price F (target F) (2 / 7) (charge L d) (∑ x, F x) := by
  obtain ⟨s, slot, A, E, b, hs, hfix, h, hb, hmin⟩ :=
    dictionary hp hu hf hq hd (by norm_num : (0:ℝ) ≤ 2 / 7)
  have hR := target_prob hf hq
  refine ⟨s, ?_, cut_of_cover h hb hR hmin (by norm_num)
    (h.paired_cover hb hmin (target_half he hR)) hfix (kernel_prob hp hu)
    (fun j => charge_nonneg hp hu (levels j)) hs
    (fun y => (mul_div_cancel₀ (F y) hq.ne').symm)⟩
  intro j
  rw [hs, show (1 + 2 / 7 : ℝ) * charge L d = 9 * charge L d / 7 by ring]

/-- At 8/7 first average the plan with its simultaneous sign reversal.
The replacement law refers to that average. Optimality compares with
every original plan, including nonsymmetric and divergent competitors. -/
theorem symmetric_cut [Nonempty I] (hp : ∀ i, 0 < L i) (hu : ∀ i, L i ≤ 1)
    (hf : ∀ x, 0 ≤ F x) (hq : 0 < ∑ x, F x) (hd : Admissible L F d)
    (he : ∀ x, F (opposite x) = F x) :
    ∃ s : Finset (Component L),
      (∀ j, j ∈ s ↔ price j ≤ 8 * charge L d / 7) ∧
      ∀ q : ℝ, 0 ≤ q → q ≤ ∑ x, F x →
        (∀ w, Feasible kernel F q (w : Component L → ℝ) →
          let u := average (reversal L) w
          ∃ v, Replacement s kernel price F (target F) (1 / 7) (charge L d) q
            (q - ∑ j ∈ s, u j) u v) ∧ (∃ v, Optimal s kernel price F q v) := by
  obtain ⟨s, slot, A, E, b, hs, hfix, h, hb, hmin⟩ :=
    dictionary hp hu hf hq hd (by norm_num : (0:ℝ) ≤ 1 / 7)
  have hR := target_prob hf hq
  have e := reflection L he
  have hk := kernel_prob hp hu
  have hc (j : Component L) : 0 ≤ price j := charge_nonneg hp hu (levels j)
  have hstable (j : Component L) : reversal L j ∈ s ↔ j ∈ s := by
    rw [hs, hs, e.price]
  refine ⟨s, ?_, ?_⟩
  · intro j
    rw [hs, show (1 + 1 / 7 : ℝ) * charge L d = 8 * charge L d / 7 by ring]
  intro q h0 hle
  have hfit (x : I → Bool) : q * target F x ≤ F x :=
    (mul_le_mul_of_nonneg_right hle (hR.nonneg x)).trans (mul_div_cancel₀ (F x) hq.ne').le
  have step (w : Component L → ℝ) (hw : Feasible kernel F q w) :
      let u := average (reversal L) w
      ∃ v, Replacement s kernel price F (target F) (1 / 7) (charge L d) q
        (q - ∑ j ∈ s, u j) u v := by
    have hw' := e.feasible hk hw
    have safe := e.safe h hb hmin (target_half he hR) hk hw' hstable
    exact replace_safe h hR (by norm_num) safe hfix hk hc
      (fun j hj _ => lt_of_not_ge fun hle' => hj ((hs j).mpr hle')) hfit hw'
  refine ⟨step, ?_⟩
  have href := reference h hR hb hmin hfix h0 hfit
  apply optimal_of_dominance h0 ⟨_, href⟩
  intro w hw
  obtain ⟨v, hv⟩ := step w hw
  obtain ⟨u, hu⟩ := hv.dominates
  obtain ⟨z, hz⟩ := e.partial hw.nonneg hc u
  exact ⟨v, hv.plan, z, hu.trans hz⟩

/-- Equation (1) with the sign of H absorbed into b, and 1/2 inside
each coordinate factor. -/
def face (b : ℝ) (x : I → Bool) : ℝ :=
  ∏ i, (1 + b * (if x i then 1 else -1)) / 2

def overlap (b : ℝ) (x : I → Bool) : ℝ := min (face b x) (face (-b) x)

theorem face_flip (b : ℝ) (x : I → Bool) : face (-b) x = face b (opposite x) := by
  apply prod_congr rfl
  intro i _
  have hbit (y : Bool) :
      (1 + -b * (if y then 1 else -1)) / 2 = (1 + b * (if !y then 1 else -1)) / 2 := by
    cases y <;> simp
  exact hbit (x i)

theorem book_capacity {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    (∀ x : I → Bool, 0 < overlap b x) ∧
    (∀ x : I → Bool, overlap b (opposite x) = overlap b x) := by
  have hp (x : I → Bool) : 0 < face b x := by
    apply prod_pos
    intro i _
    split <;> linarith
  constructor
  · intro x
    rw [overlap, face_flip]
    exact lt_min (hp x) (hp _)
  · intro x
    simp only [overlap, face_flip b]
    exact overlap_even (face b) x

/-- Direct specialization to (1) and (4). The data are just b and the
coordinate reliabilities. The same thresholds work for all three cuts. -/
theorem book_optimum [Nonempty I] {b : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hp : ∀ i, 0 < L i) (hu : ∀ i, L i ≤ 1) :
    ∃ d : I → ℕ, Admissible L (overlap b) d ∧
      ∃ s : Finset (Component L),
        (∀ j, j ∈ s ↔ price j ≤ 8 * charge L d / 7) ∧
        ∀ q : ℝ, 0 ≤ q → q ≤ ∑ x : I → Bool, overlap b x →
          ∃ v, Optimal s kernel price (overlap b) q v := by
  obtain ⟨hf, he⟩ := book_capacity (I := I) hb hb'
  have hq : 0 < ∑ x : I → Bool, overlap b x := sum_pos (fun x _ => hf x) univ_nonempty
  obtain ⟨d, hd⟩ := admissible_exists hp hu hf
  obtain ⟨s, hs, hopt⟩ := symmetric_cut hp hu (fun x => (hf x).le) hq hd he
  exact ⟨d, hd, s, hs, fun q h0 hle => (hopt q h0 hle).2⟩

end Thresholds

end ThresholdCut

-- Kernel dependency audit for the main results and the counterexample.
#print axioms ThresholdCut.Channel.calibrate
#print axioms ThresholdCut.Channel.sharp
#print axioms ThresholdCut.raw_inverse_counterexample
#print axioms ThresholdCut.cube_channel
#print axioms ThresholdCut.augment
#print axioms ThresholdCut.replace
#print axioms ThresholdCut.Replacement.normalized
#print axioms ThresholdCut.Replacement.cheaper
#print axioms ThresholdCut.Optimal.le
#print axioms ThresholdCut.cut_of_cover
#print axioms ThresholdCut.reliability_tanh
#print axioms ThresholdCut.admissible_exists
#print axioms ThresholdCut.theorem4
#print axioms ThresholdCut.paired_cut
#print axioms ThresholdCut.symmetric_cut
#print axioms ThresholdCut.book_optimum
