import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-!
# Boolean restrictions and alternating coefficients

Coordinates are labelled by an arbitrary finite type. A face has its own input
type: the functions from the retained coordinates to Bool. Integer signs refer
to the 0/1 monomial basis. No normalization by the size of the cube occurs.
-/

open Finset

namespace OCRstr

abbrev Gate (ι : Type*) := (ι → Bool) → Bool

def bit (v : Bool) : ℤ := if v then 1 else 0

def sign (v : Bool) : ℤ := if v then 1 else -1

variable {ι : Type*} [DecidableEq ι]

/-- Insert the free bits and leave every other coordinate at its given value. -/
def fill (S : Finset ι) (b : ι → Bool) (z : S → Bool) (i : ι) : Bool :=
  if h : i ∈ S then z ⟨i, h⟩ else b i

@[simp] theorem fill_free (S : Finset ι) (b : ι → Bool) (z : S → Bool) (i : S) :
    fill S b z i = z i := by simp [fill]

theorem fill_fixed (S : Finset ι) (b : ι → Bool) (z : S → Bool) {i : ι} (hi : i ∉ S) :
    fill S b z i = b i := by simp [fill, hi]

def restrict (F : Gate ι) (S : Finset ι) (b : ι → Bool) : Gate S :=
  fun z => F (fill S b z)

variable [Fintype ι]

/-- The full alternating sum, with a minus for every zero input bit. -/
def top (F : Gate ι) : ℤ :=
  ∑ x : ι → Bool, (∏ i, sign (x i)) * bit (F x)

theorem top_eq_sum (F : Gate ι) :
    top F = ∑ x : ι → Bool,
      (-1 : ℤ) ^ (Fintype.card ι - (univ.filter fun i => x i = true).card) * bit (F x) := by
  refine sum_congr rfl fun x _ => congrArg (· * bit (F x)) ?_
  have hc : (univ.filter fun i => ¬ x i = true) = (univ.filter fun i => x i = true)ᶜ := by
    ext
    simp
  simp only [sign, prod_ite, prod_const_one, one_mul, prod_const, hc, card_compl]

/-! A second indexing of the same sum uses the ambient cube. Off the face
the weight vanishes. This lets us compose restrictions without relabelling. -/

def factor (S : Finset ι) (b : ι → Bool) (i : ι) (v : Bool) : ℤ :=
  if i ∈ S then sign v else if v = b i then 1 else 0

def weight (S : Finset ι) (b x : ι → Bool) : ℤ :=
  ∏ i, factor S b i (x i)

theorem agrees_of_weight_ne {S : Finset ι} {b x : ι → Bool} (h : weight S b x ≠ 0) :
    ∀ i ∉ S, x i = b i := by
  intro i hi
  by_contra hne
  exact h (prod_eq_zero (mem_univ i) (by simp [factor, hi, hne]))

private theorem weight_fill (S : Finset ι) (b : ι → Bool) (z : S → Bool) :
    weight S b (fill S b z) = ∏ i : S, sign (z i) := by
  calc
    _ = ∏ i, if i ∈ S then sign (fill S b z i) else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [factor, hi, fill]
    _ = ∏ i : S, sign (fill S b z i) := by
      rw [prod_ite_mem, univ_inter, prod_coe_sort S (fun i => sign (fill S b z i))]
    _ = _ := by simp

theorem top_restrict_eq (F : Gate ι) (S : Finset ι) (b : ι → Bool) :
    top (restrict F S b) = ∑ x : ι → Bool, weight S b x * bit (F x) := by
  let D := univ.filter fun x : ι → Bool => ∀ i ∉ S, x i = b i
  calc
    _ = ∑ x ∈ D, weight S b x * bit (F x) := by
      refine sum_bij (fun z _ => fill S b z) ?_ ?_ ?_ ?_
      · exact fun z _ => mem_filter.mpr ⟨mem_univ _, fun _ hi => fill_fixed S b z hi⟩
      · intro z _ w _ heq
        funext i
        simpa using congrFun heq i.val
      · intro x hx
        refine ⟨fun i => x i, mem_univ _, ?_⟩
        funext i
        by_cases hi : i ∈ S
        · simp [fill, hi]
        · exact (fill_fixed S b _ hi).trans ((mem_filter.mp hx).2 i hi).symm
      · intro z _
        rw [weight_fill]
        rfl
    _ = _ := by
      refine sum_subset (subset_univ _) fun x hx hD => ?_
      have hz : weight S b x = 0 := by
        by_contra hw
        exact hD (mem_filter.mpr ⟨hx, agrees_of_weight_ne hw⟩)
      rw [hz, zero_mul]

theorem top_univ (F : Gate ι) (b : ι → Bool) :
    top (restrict F univ b) = top F := by
  rw [top_restrict_eq]
  simp [weight, factor, top]

/-- Take the differences on K first, then on M minus K. The ambient
sum assigns zero weight to any change outside the removed coordinates. -/
theorem top_split (F : Gate ι) {K M : Finset ι} (hKM : K ⊆ M) (b : ι → Bool) :
    top (restrict F M b) =
      ∑ x : ι → Bool, weight (M \ K) b x * top (restrict F K x) := by
  have compose (y : ι → Bool) :
      weight M b y = ∑ x : ι → Bool, weight (M \ K) b x * weight K x y := by
    let g (i : ι) (v : Bool) :=
      factor (M \ K) b i v * (if i ∈ K then sign (y i) else if y i = v then 1 else 0)
    calc
      _ = ∏ i, ∑ v : Bool, g i v := by
        refine prod_congr rfl fun i _ => ?_
        by_cases hk : i ∈ K
        · cases hb : b i <;> simp [g, factor, hk, hKM hk, hb, Fintype.sum_bool]
        · cases hy : y i <;> simp [g, factor, hk, hy, Fintype.sum_bool]
      _ = _ := by
        rw [Fintype.prod_sum g]
        exact sum_congr rfl fun _ _ => prod_mul_distrib
  simp only [top_restrict_eq, compose, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Any prescribed subset works. The witness keeps the original outside
assignment and can even keep its irrelevant entries on K. -/
theorem exists_preserving {F : Gate ι} {K M : Finset ι} (hKM : K ⊆ M)
    {b : ι → Bool} (h : top (restrict F M b) ≠ 0) :
    ∃ x : ι → Bool, (∀ i ∉ M \ K, x i = b i) ∧ top (restrict F K x) ≠ 0 := by
  rw [top_split F hKM b] at h
  obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hw, ht⟩ := mul_ne_zero_iff.mp hx
  exact ⟨x, agrees_of_weight_ne hw, ht⟩

theorem exists_on (F : Gate ι) (h : top F ≠ 0) (K : Finset ι) :
    ∃ x : ι → Bool, top (restrict F K x) ≠ 0 := by
  have hfull : top (restrict F univ (fun _ => false)) ≠ 0 := by rwa [top_univ]
  obtain ⟨x, _, hx⟩ := exists_preserving (subset_univ K) hfull
  exact ⟨x, hx⟩

theorem exists_of_card_le (F : Gate ι) (h : top F ≠ 0) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ K : Finset ι, K.card = k ∧ ∃ x : ι → Bool, top (restrict F K x) ≠ 0 := by
  have hu : k ≤ (univ : Finset ι).card := by rwa [card_univ]
  obtain ⟨K, _, hK⟩ := exists_subset_card_eq hu
  exact ⟨K, hK, exists_on F h K⟩

/-! ## Connection to the ordinary real multilinear expansion -/

noncomputable section

def monomial (T : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ T, (bit (x i) : ℝ)

def Represents (F : Gate ι) (c : Finset ι → ℝ) : Prop :=
  ∀ x, (bit (F x) : ℝ) = ∑ T, c T * monomial T x

/-- A missing free variable cancels the whole monomial. The remaining
fixed variables contribute their actual 0/1 product. -/
theorem test_monomial (S T : Finset ι) (b : ι → Bool) :
    (∑ x, (weight S b x : ℝ) * monomial T x) =
      if S ⊆ T then monomial (T \ S) b else 0 := by
  let g (i : ι) (v : Bool) : ℝ :=
    (factor S b i v : ℝ) * (if i ∈ T then (bit v : ℝ) else 1)
  have hp : (∑ x, (weight S b x : ℝ) * monomial T x) = ∏ i, ∑ v, g i v := by
    rw [Fintype.prod_sum g]
    refine sum_congr rfl fun x _ => ?_
    simp only [g, prod_mul_distrib, prod_ite_mem, univ_inter, weight, monomial, Int.cast_prod]
  rw [hp]
  split
  · rename_i h
    calc
      _ = ∏ i, if i ∈ T \ S then (bit (b i) : ℝ) else 1 := by
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S
        · simp [g, Fintype.sum_bool, hi, h hi, factor, bit, sign]
        · cases hb : b i <;> simp [g, Fintype.sum_bool, hi, hb, factor, bit]
      _ = _ := by rw [prod_ite_mem, univ_inter, monomial]
  · rename_i h
    obtain ⟨i, hs, ht⟩ := not_subset.mp h
    exact prod_eq_zero (mem_univ i) (by simp [g, Fintype.sum_bool, hs, ht, factor, sign])

theorem Represents.top_restrict {F : Gate ι} {c : Finset ι → ℝ}
    (hc : Represents F c) (S : Finset ι) (b : ι → Bool) :
    (top (restrict F S b) : ℝ) =
      ∑ T, c T * (if S ⊆ T then monomial (T \ S) b else 0) := by
  unfold Represents at hc
  simp only [top_restrict_eq, Int.cast_sum, Int.cast_mul, hc, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← test_monomial, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Inclusion-maximal support suffices, even in the presence of larger
incomparable monomials. The assignment outside M is universal here. -/
theorem Represents.top_of_maximal {F : Gate ι} {c : Finset ι → ℝ}
    (hc : Represents F c) {M : Finset ι} (hm : ∀ T, M ⊂ T → c T = 0) (b : ι → Bool) :
    (top (restrict F M b) : ℝ) = c M := by
  rw [hc.top_restrict, sum_eq_single M]
  · simp [monomial]
  · intro T _ hne
    by_cases h : M ⊆ T
    · rw [hm T (Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm hne⟩), zero_mul]
    · rw [if_neg h, mul_zero]
  · simp

theorem Represents.top_full {F : Gate ι} {c : Finset ι → ℝ} (hc : Represents F c) :
    (top F : ℝ) = c univ := by
  rw [← top_univ F (fun _ => false)]
  exact hc.top_of_maximal (fun T h => (h.2 (subset_univ T)).elim) _

/-- Preserve the chosen outer assignment while passing from a maximum
degree support M to a prescribed K inside it. -/
theorem Represents.exists_on_subset {F : Gate ι} {c : Finset ι → ℝ} (hc : Represents F c)
    {M K : Finset ι} (hM : c M ≠ 0) (hdeg : ∀ T, M.card < T.card → c T = 0)
    (hKM : K ⊆ M) (b : ι → Bool) :
    ∃ x : ι → Bool, (∀ i ∉ M \ K, x i = b i) ∧ top (restrict F K x) ≠ 0 := by
  apply exists_preserving hKM
  have eqM := hc.top_of_maximal (M := M) (fun T h => hdeg T (card_lt_card h)) b
  intro hz
  exact hM (eqM.symm.trans (by rw [hz, Int.cast_zero]))

/-- Here m is the degree, i.e. the size of M, even when the original
gate has more than m inputs. The conclusion counts the free labels. -/
theorem Represents.exists_of_card_le {F : Gate ι} {c : Finset ι → ℝ} (hc : Represents F c)
    {M : Finset ι} (hM : c M ≠ 0) (hdeg : ∀ T, M.card < T.card → c T = 0)
    {k : ℕ} (hk : k ≤ M.card) (b : ι → Bool) :
    ∃ K ⊆ M, Fintype.card ↥K = k ∧
      ∃ x : ι → Bool, (∀ i ∉ M \ K, x i = b i) ∧ top (restrict F K x) ≠ 0 := by
  obtain ⟨K, hKM, hK⟩ := exists_subset_card_eq hk
  exact ⟨K, hKM, (Fintype.card_coe K).trans hK, hc.exists_on_subset hM hdeg hKM b⟩

/-! Interpolation is proved here so the polynomial interpretation is
available for every gate, even without a supplied coefficient table. -/

/-- Expand the point indicator for y in the monomial basis. In one bit
the two factors are x and 1 - x. -/
private theorem expand_indicator (x y : ι → Bool) :
    (∑ S : Finset ι, (weight S (fun _ => false) y : ℝ) * monomial S x) =
      if x = y then 1 else 0 := by
  let f (i : ι) : ℝ := (sign (y i) : ℝ) * (bit (x i) : ℝ)
  let g (i : ι) : ℝ := if y i = false then 1 else 0
  calc
    _ = ∏ i, (f i + g i) := by
      rw [Fintype.prod_add]
      refine sum_congr rfl fun S _ => ?_
      have hw : (weight S (fun _ => false) y : ℝ) =
          (∏ i ∈ S, (sign (y i) : ℝ)) * ∏ i ∈ Sᶜ, g i := by
        unfold weight
        rw [Int.cast_prod, ← prod_mul_prod_compl S]
        congr 1
        · exact prod_congr rfl fun i hi => by simp [factor, hi]
        · exact prod_congr rfl fun i hi => by simp [factor, mem_compl.mp hi, g]
      rw [hw, mul_right_comm]
      simp only [f, monomial, prod_mul_distrib]
    _ = ∏ i, if x i = y i then (1 : ℝ) else 0 := by
      refine prod_congr rfl fun i _ => ?_
      cases hx : x i <;> cases hy : y i <;> simp [f, g, sign, bit, hx, hy]
    _ = _ := by
      rw [Fintype.prod_boole]
      exact if_congr ⟨funext, congrFun⟩ rfl rfl

theorem interpolation (F : Gate ι) :
    Represents F (fun S => (top (restrict F S (fun _ => false)) : ℝ)) := by
  intro x
  simp only [top_restrict_eq, Int.cast_sum, Int.cast_mul, sum_mul]
  rw [sum_comm]
  symm
  calc
    _ = ∑ y : ι → Bool, (if x = y then 1 else 0 : ℝ) * bit (F y) := by
      refine sum_congr rfl fun y _ => ?_
      rw [← expand_indicator, sum_mul]
      exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
    _ = _ := by simp

/-- Extracting any coefficient only requires the face with the other bits
set to zero. This also gives uniqueness and integrality in the real basis. -/
theorem Represents.coeff_eq {F : Gate ι} {c : Finset ι → ℝ} (hc : Represents F c)
    (S : Finset ι) :
    c S = (top (restrict F S (fun _ => false)) : ℝ) := by
  rw [hc.top_restrict, sum_eq_single S]
  · simp [monomial]
  · intro T _ hne
    by_cases h : S ⊆ T
    · obtain ⟨i, ht, hs⟩ := not_subset.mp (show ¬ T ⊆ S from fun h' => hne (Subset.antisymm h' h))
      rw [if_pos h, monomial, prod_eq_zero (mem_sdiff.mpr ⟨ht, hs⟩) (by simp [bit]), mul_zero]
    · rw [if_neg h, mul_zero]
  · simp

/-- Two-bit AND. The second bit must be fixed to true for a nonzero
coefficient of the first. The labels false and true name the two inputs. -/
theorem and_boundary :
    let F : Gate Bool := fun x => x false && x true
    top F = 1 ∧ ∀ b, top (restrict F {false} b) = bit (b true) := by
  intro F
  have hc : Represents F (fun T => if T = univ then 1 else 0) := by
    intro x
    simp [F, monomial, Fintype.prod_bool]
    cases x false <;> cases x true <;> simp [bit]
  constructor
  · apply Int.cast_injective (α := ℝ)
    rw [hc.top_full]
    simp
  · intro b
    apply Int.cast_injective (α := ℝ)
    rw [hc.top_restrict]
    have hdiff : (univ : Finset Bool) \ {false} = {true} := by
      ext i
      cases i <;> simp
    rw [sum_eq_single univ]
    · rw [if_pos rfl, one_mul, if_pos (subset_univ _), hdiff]
      simp [monomial]
    · intro T _ hne
      rw [if_neg hne, zero_mul]
    · simp

end

#print axioms top_eq_sum
#print axioms top_restrict_eq
#print axioms top_split
#print axioms exists_preserving
#print axioms exists_on
#print axioms exists_of_card_le
#print axioms Represents.top_restrict
#print axioms Represents.top_of_maximal
#print axioms Represents.top_full
#print axioms Represents.exists_on_subset
#print axioms Represents.exists_of_card_le
#print axioms interpolation
#print axioms Represents.coeff_eq
#print axioms and_boundary

end OCRstr
